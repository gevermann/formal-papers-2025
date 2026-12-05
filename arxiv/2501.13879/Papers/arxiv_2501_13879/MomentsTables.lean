module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André F. B. Menezes, Andrew C. Parnell,
   Keefe Murphy, "Finite mixture representations of zero-and-$N$-inflated distributions for
   count-compositional data", arXiv:2501.13879 (v2), https://arxiv.org/abs/2501.13879, DOI:
   https://doi.org/10.1016/j.jmva.2025.105492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13879.Moments
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Theoretical Moment and Covariance Tables for $\mathrm{ZANIM}$ and $\mathrm{ZANIDM}$

This module formalizes all numerical evaluations, 3-decimal rounding intervals, dispersion and
zero-inflation comparisons, and pairwise covariance signs from Tables 1–2 of
`arXiv:2501.13879v2` at $d = 3$, $N = 30$, $\bm{\theta} = (1/20, 7/10, 1/4)$,
$\bm{\alpha} = (2, 28, 10)$, and $\bm{\zeta} = (1/20, 3/20, 1/10)$, verified under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2501_13879.table1_zanim_zanidm_means`: Table 1 category means ($2.320$,
  $18.496$, $9.161$) and ZANIM/ZANIDM equality.
* `Papers.arxiv_2501_13879.table1_zanim_zanidm_variances`: Table 1 category variances and strict
  ZANIDM variance dominance.
* `Papers.arxiv_2501_13879.table1_zanim_zanidm_dispersionIndex`: Table 1 Puig-Valero dispersion
  indices and $1 < \mathrm{DI}_{\mathrm{ZANIM}} < \mathrm{DI}_{\mathrm{ZANIDM}}$.
* `Papers.arxiv_2501_13879.table1_zanim_zanidm_zeroInflationIndex`: Table 1 zero-inflation
  indices (`Real.log`/`Real.exp` Taylor bounds) and category comparisons.
* `Papers.arxiv_2501_13879.table2_zanim_covariances` and
  `Papers.arxiv_2501_13879.table2_zanidm_covariances`: Table 2 pairwise covariances and signs
  across all three distinct category pairs.

## Source correspondence

* Section 3.2 prose on $\mathrm{DI}$ / $\mathrm{ZI}$ and overdispersion (L694–704, L723–725,
  L742–745), Table 1 (`\label{tab:theoretical_moments}`, L705–723), and Table 2
  (`\label{tab:theoretical_covariance}`, L726–742) in `00__main_arXiv.tex`.

## Formalization notes

The prose at `00__main_arXiv.tex` L703–704 states that $\mathrm{ZI}[Y_j]$ matches for both
distributions outside $j = 1$, whereas Table 1 (L719–720) reports $0.749$ vs. $0.750$ at
$j = 3$; `table1_zanim_zanidm_zeroInflationIndex` verifies the exact Table 1 intervals and strict
inequality at $j = 3$. See `Papers/arxiv_2501_13879/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2501_13879

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal unitInterval

private lemma marginalZeroSubsets_fin3_eq (j : Fin 3) :
    marginalZeroSubsets j = (Finset.univ.erase j).image fun k ↦ ({k} : Finset (Fin 3)) := by
  ext S; simp only [mem_marginalZeroSubsets_iff, Finset.mem_image, Finset.mem_erase,
    Finset.mem_univ, and_true]
  refine ⟨fun ⟨h1, h2, hj⟩ ↦ ?_, fun ⟨k, hkj, hS⟩ ↦ hS ▸ ⟨by simp, by simp,
    Finset.notMem_singleton.mpr hkj.symm⟩⟩
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  exact ⟨k, fun hkj ↦ hj (hkj ▸ Finset.mem_singleton_self _), rfl⟩

private lemma pairZeroSubsets_fin3_eq {j h m : Fin 3} (hjm : j ≠ m) (hhm : h ≠ m)
    (hcover : ∀ k : Fin 3, k = j ∨ k = h ∨ k = m) : pairZeroSubsets j h = {{m}} := by
  ext R; simp only [mem_pairZeroSubsets_iff, Finset.mem_singleton]
  refine ⟨fun ⟨h1, h2, hj, hh⟩ ↦ ?_, fun hR ↦ hR ▸
    ⟨by simp, by simp, Finset.notMem_singleton.mpr hjm, Finset.notMem_singleton.mpr hhm⟩⟩
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (by omega : R.card = 1)
  rcases hcover k with rfl | rfl | rfl
  · exact absurd (Finset.mem_singleton_self _) hj
  · exact absurd (Finset.mem_singleton_self _) hh
  · rfl

private lemma etaSubset_singleton_fin3 (z : Fin 3 → ℝ) (k : Fin 3) :
    etaSubset z {k} = z k * ∏ m : Fin 3, if m ≠ k then 1 - z m else 1 := by
  rw [etaSubset_def, Finset.prod_singleton, ← Finset.prod_filter]
  congr 1; refine Finset.prod_congr ?_ fun _ _ ↦ rfl; ext m; simp

private lemma erase_eq_filter_ne {d : ℕ} (j : Fin d) :
    (Finset.univ : Finset (Fin d)).erase j = Finset.univ.filter (· ≠ j) := by ext; simp

private lemma erase_sdiff_singleton_eq_filter {d : ℕ} (j k : Fin d) :
    ((Finset.univ : Finset (Fin d)).erase j) \ {k} = Finset.univ.filter (fun m ↦ m ≠ j ∧ m ≠ k) :=
  by ext; simp [and_comm]

private lemma erase₂_sdiff_singleton_eq_filter {d : ℕ} (j h k : Fin d) :
    (((Finset.univ : Finset (Fin d)).erase j).erase h) \ {k} =
      Finset.univ.filter (fun m ↦ m ≠ h ∧ m ≠ j ∧ m ≠ k) := by ext; simp [and_assoc]

private lemma measure_real_eval_eq_zero {d : ℕ} (μ : Measure (Fin d → ℕ)) (j : Fin d) :
    μ.real {y : Fin d → ℕ | y j = 0} = (μ.map (fun y ↦ y j)).real {0} := by
  rw [Measure.real_def, Measure.real_def,
    Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton 0)]
  rfl

private lemma beta_add_nat_div_beta (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    beta a ((N : ℝ) + b) / beta a b =
      ∏ r ∈ Finset.range N, (b + (r : ℝ)) / (a + b + (r : ℝ)) := by
  induction N with
  | zero =>
    have hb0 : beta a b ≠ 0 := (beta_pos ha hb).ne'
    simp [div_self hb0]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.cast_succ]
    have h1 : beta a ((n : ℝ) + 1 + b) =
        ((n : ℝ) + b) / (a + ((n : ℝ) + b)) * beta a ((n : ℝ) + b) := by
      rw [beta_comm a ((n : ℝ) + 1 + b), beta_comm a ((n : ℝ) + b),
        show ((n : ℝ) + 1 + b) = ((n : ℝ) + b) + 1 by ring,
        beta_add_one_left (by positivity) (by positivity)]
      ring
    rw [h1]; field_simp [(by positivity : a + ((n : ℝ) + b) ≠ 0)]; ring

private def expPoly6 (u : ℝ) : ℝ :=
  1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120

private lemma expPoly6_sum_eq (u : ℝ) :
    ∑ m ∈ Finset.range 6, u ^ m / (m.factorial : ℝ) = expPoly6 u := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, expPoly6]
  norm_num [Nat.factorial]

private lemma expPoly6_le_exp {u : ℝ} (hu : 0 ≤ u) : expPoly6 u ≤ Real.exp u := by
  rw [← expPoly6_sum_eq u]
  exact Real.sum_le_exp_of_nonneg hu 6

private lemma exp_le_expUpper6 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ expPoly6 u + u ^ 6 * 7 / 4320 := by
  have hbound := Real.exp_bound' hu0 hu1 (n := 6) (by decide)
  rw [expPoly6_sum_eq u] at hbound
  have hnum : ((6 : ℕ) + 1 : ℝ) = 7 := by norm_num
  have hden : ((6 : ℕ).factorial : ℝ) * (6 : ℕ) = 4320 := by norm_num [Nat.factorial]
  linarith [show u ^ 6 * ((6 : ℕ) + 1) / (((6 : ℕ).factorial : ℝ) * (6 : ℕ)) =
    u ^ 6 * 7 / 4320 by rw [hnum, hden]]

private lemma lt_log_of_lt_expPoly6 {p a : ℝ} (hp : 0 < p) (ha0 : a ≤ 0)
    (h : 1 / p < (expPoly6 ((-a) / 4)) ^ 4) : a < Real.log p := by
  have hu : 0 ≤ (-a) / 4 := by linarith
  have hexp_eq : Real.exp (-a) = (Real.exp ((-a) / 4)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hpoly_nonneg : 0 ≤ expPoly6 ((-a) / 4) := by dsimp [expPoly6]; positivity
  have hpow : (expPoly6 ((-a) / 4)) ^ 4 ≤ Real.exp (-a) := by
    rw [hexp_eq]; exact pow_le_pow_left₀ hpoly_nonneg (expPoly6_le_exp hu) 4
  have h1 : 1 / p < Real.exp (-a) := lt_of_lt_of_le h hpow
  have h2 : Real.exp a < p := by
    rw [show a = -(-a) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hp]
    simpa [one_div] using h1
  exact Real.exp_lt_exp.mp (by rwa [Real.exp_log hp])

private lemma log_lt_of_expUpper6_lt {p a : ℝ} (hp : 0 < p) (ha0 : a ≤ 0) (ha4 : -a ≤ 4)
    (h : (expPoly6 ((-a) / 4) + ((-a) / 4) ^ 6 * 7 / 4320) ^ 4 < 1 / p) : Real.log p < a := by
  have hu0 : 0 ≤ (-a) / 4 := by linarith
  have hu1 : (-a) / 4 ≤ 1 := by linarith
  have hexp_eq : Real.exp (-a) = (Real.exp ((-a) / 4)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hpow : Real.exp (-a) ≤ (expPoly6 ((-a) / 4) + ((-a) / 4) ^ 6 * 7 / 4320) ^ 4 := by
    rw [hexp_eq]; exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_expUpper6 hu0 hu1) 4
  have h1 : Real.exp (-a) < 1 / p := lt_of_le_of_lt hpow h
  have h2 : p < Real.exp a := by
    rw [show a = -(-a) by ring, Real.exp_neg, lt_inv_comm₀ hp (Real.exp_pos _)]
    simpa [one_div] using h1
  exact Real.exp_lt_exp.mp (by rwa [Real.exp_log hp])

private lemma table1_simplex_eq :
    let lam : Fin 3 → ℝ := ![1, 14, 5]
    let α : Fin 3 → ℝ := ![2, 28, 10]
    have hlam : ∀ i : Fin 3, 0 < lam i := fun i ↦ by fin_cases i <;> dsimp [lam] <;> norm_num
    have hα : ∀ i : Fin 3, 0 < α i := fun i ↦ by fin_cases i <;> dsimp [α] <;> norm_num
    simplexOfRates lam hlam = simplexOfRates α hα := by
  intro lam α hlam hα
  refine StdSimplex.ext (Finsupp.ext fun i ↦ NNReal.coe_injective ?_)
  fin_cases i <;>
    simp only [simplexOfRates_weights_apply, Fin.sum_univ_three, lam, α,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
    norm_num

private lemma sum_erase_fin3 (j : Fin 3) (f : Fin 3 → ℝ) :
    ∑ k ∈ (Finset.univ : Finset (Fin 3)).erase j, f k =
      (if (0 : Fin 3) ≠ j then f 0 else 0) + (if (1 : Fin 3) ≠ j then f 1 else 0) +
        (if (2 : Fin 3) ≠ j then f 2 else 0) := by
  rw [erase_eq_filter_ne, Finset.sum_filter, Fin.sum_univ_three]

private lemma table1_etaAllActive_eq :
    let ζ : Fin 3 → I := ![⟨1 / 20, by norm_num⟩, ⟨3 / 20, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    etaAllActive (zetaReal ζ) = 2907 / 4000 := by
  intro ζ; simp [etaAllActive_def, Fin.prod_univ_three, zetaReal_apply, ζ]; norm_num

private lemma table1_etaSingleActive_eq (j : Fin 3) :
    let ζ : Fin 3 → I := ![⟨1 / 20, by norm_num⟩, ⟨3 / 20, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    etaSingleActive (zetaReal ζ) j =
      if j = 0 then 57 / 4000 else if j = 1 then 17 / 4000 else 27 / 4000 := by
  intro ζ; fin_cases j <;> simp [etaSingleActive_def, erase_eq_filter_ne, Finset.prod_filter,
    Fin.prod_univ_three, zetaReal_apply, ζ] <;> norm_num

private lemma table1_etaSubset_singleton_eq (k : Fin 3) :
    let ζ : Fin 3 → I := ![⟨1 / 20, by norm_num⟩, ⟨3 / 20, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    etaSubset (zetaReal ζ) {k} =
      if k = 0 then 153 / 4000 else if k = 1 then 513 / 4000 else 323 / 4000 := by
  intro ζ; fin_cases k <;>
    simp [etaSubset_singleton_fin3, Fin.prod_univ_three, zetaReal_apply, ζ] <;> norm_num

private lemma table1_theta_weights_eq :
    let lam : Fin 3 → ℝ := ![1, 14, 5]
    ∀ (hlam : ∀ i : Fin 3, 0 < lam i) (j : Fin 3),
      ((simplexOfRates lam hlam).weights j : ℝ) =
        if j = 0 then 1 / 20 else if j = 1 then 7 / 10 else 1 / 4 := by
  intro lam hlam j; fin_cases j <;>
    simp [simplexOfRates_weights_apply, Fin.sum_univ_three, lam] <;> norm_num

private lemma table1_reducedTheta_singleton_eq :
    let lam : Fin 3 → ℝ := ![1, 14, 5]
    ∀ (hlam : ∀ i : Fin 3, 0 < lam i) {k j : Fin 3}, k ≠ j →
      reducedTheta (simplexOfRates lam hlam) {k} j =
        if k = 0 then (if j = 1 then 14 / 19 else 5 / 19)
        else if k = 1 then (if j = 0 then 1 / 6 else 5 / 6)
        else (if j = 0 then 1 / 15 else 14 / 15) := by
  intro lam hlam k j hkj; fin_cases k <;> fin_cases j <;>
    first
    | exact absurd rfl hkj
    | (simp [reducedTheta_def, simplexOfRates_weights_apply, Fin.sum_univ_three, lam]; norm_num)

/-- Table 1 category means: matching $\mathrm{ZANIM}$ and
$\mathrm{ZANIDM}$ expectations with exact rational values and 3-decimal bounds ($2.320$,
$18.496$, $9.161$). -/
theorem table1_zanim_zanidm_means :
    let lam : Fin 3 → ℝ := ![1, 14, 5]
    have hlam : ∀ i : Fin 3, 0 < lam i := fun i ↦ by fin_cases i <;> dsimp [lam] <;> norm_num
    let θ : StdSimplex ℝ≥0 (Fin 3) := simplexOfRates lam hlam
    let α : Fin 3 → ℝ := ![2, 28, 10]
    let ζ : Fin 3 → I := ![⟨1 / 20, by norm_num⟩, ⟨3 / 20, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    ((θ.weights 0 : ℝ) = 1 / 20 ∧ (θ.weights 1 : ℝ) = 7 / 10 ∧ (θ.weights 2 : ℝ) = 1 / 4) ∧
    (∀ j : Fin 3,
      ∫ y : Fin 3 → ℕ, (y j : ℝ) ∂zanimMeasure 30 θ ζ =
        ∫ y : Fin 3 → ℕ, (y j : ℝ) ∂zanidmMeasure 30 α ζ) ∧
    ∫ y : Fin 3 → ℕ, (y 0 : ℝ) ∂zanimMeasure 30 θ ζ = 18563 / 8000 ∧
      ∫ y : Fin 3 → ℕ, (y 0 : ℝ) ∂zanimMeasure 30 θ ζ ∈ Ioo (23195 / 10000) (23205 / 10000) ∧
    ∫ y : Fin 3 → ℕ, (y 1 : ℝ) ∂zanimMeasure 30 θ ζ = 1405679 / 76000 ∧
      ∫ y : Fin 3 → ℕ, (y 1 : ℝ) ∂zanimMeasure 30 θ ζ ∈ Ioo (184955 / 10000) (184965 / 10000) ∧
    ∫ y : Fin 3 → ℕ, (y 2 : ℝ) ∂zanimMeasure 30 θ ζ = 55701 / 6080 ∧
      ∫ y : Fin 3 → ℕ, (y 2 : ℝ) ∂zanimMeasure 30 θ ζ ∈ Ioo (91605 / 10000) (91615 / 10000) := by
  intro lam hlam θ α ζ
  have hα : ∀ i : Fin 3, 0 < α i := fun i ↦ by fin_cases i <;> dsimp [α] <;> norm_num
  have hθ := simplexOfRates_weights_pos lam hlam
  have heq : θ = simplexOfRates α hα := table1_simplex_eq
  have hw : (θ.weights 0 : ℝ) = 1 / 20 ∧ (θ.weights 1 : ℝ) = 7 / 10 ∧
      (θ.weights 2 : ℝ) = 1 / 4 :=
    ⟨by rw [show θ = simplexOfRates lam hlam from rfl, table1_theta_weights_eq hlam]; norm_num,
      by rw [show θ = simplexOfRates lam hlam from rfl, table1_theta_weights_eq hlam]; norm_num,
      by rw [show θ = simplexOfRates lam hlam from rfl, table1_theta_weights_eq hlam]; norm_num⟩
  have hm (j : Fin 3) : ∫ y : Fin 3 → ℕ, (y j : ℝ) ∂zanimMeasure 30 θ ζ =
      if j = 0 then 18563 / 8000 else if j = 1 then 1405679 / 76000 else 55701 / 6080 := by
    rw [integral_eval_zanimMeasure (by decide) 30 θ hθ ζ j, marginalZeroSubsets_fin3_eq,
      Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h),
      table1_etaAllActive_eq, table1_etaSingleActive_eq, table1_theta_weights_eq hlam]
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [table1_etaSubset_singleton_eq,
        table1_reducedTheta_singleton_eq hlam (Finset.ne_of_mem_erase hk)]]
    rw [sum_erase_fin3]; fin_cases j <;> norm_num
  have h0 : ∫ y : Fin 3 → ℕ, (y 0 : ℝ) ∂zanimMeasure 30 θ ζ = 18563 / 8000 := by simpa using hm 0
  have h1 : ∫ y : Fin 3 → ℕ, (y 1 : ℝ) ∂zanimMeasure 30 θ ζ = 1405679 / 76000 := by simpa using hm 1
  have h2 : ∫ y : Fin 3 → ℕ, (y 2 : ℝ) ∂zanimMeasure 30 θ ζ = 55701 / 6080 := by simpa using hm 2
  refine ⟨hw, fun j ↦ ?_, h0, ?_, h1, ?_, h2, ?_⟩
  · rw [heq]; exact integral_eval_zanimMeasure_simplexOfRates_eq_zanidmMeasure (by decide) 30 hα ζ j
  · rw [h0]; constructor <;> norm_num
  · rw [h1]; constructor <;> norm_num
  · rw [h2]; constructor <;> norm_num

/-- Table 1 variances: exact rational values, 3-decimal bounds
($14.326, 16.392; 69.178, 72.723; 50.409, 54.658$), and strict ZANIDM > ZANIM variance
dominance across all three categories. -/
theorem table1_zanim_zanidm_variances :
    let lam : Fin 3 → ℝ := ![1, 14, 5]
    have hlam : ∀ i : Fin 3, 0 < lam i := fun i ↦ by fin_cases i <;> dsimp [lam] <;> norm_num
    let θ : StdSimplex ℝ≥0 (Fin 3) := simplexOfRates lam hlam
    let α : Fin 3 → ℝ := ![2, 28, 10]
    let ζ : Fin 3 → I := ![⟨1 / 20, by norm_num⟩, ⟨3 / 20, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    (∀ j : Fin 3,
      Var[fun y : Fin 3 → ℕ ↦ (y j : ℝ); zanimMeasure 30 θ ζ] <
        Var[fun y : Fin 3 → ℕ ↦ (y j : ℝ); zanidmMeasure 30 α ζ]) ∧
    Var[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ); zanimMeasure 30 θ ζ] = 2750596693 / 192000000 ∧
      Var[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ); zanimMeasure 30 θ ζ] ∈
        Ioo (143255 / 10000) (143265 / 10000) ∧
    Var[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ); zanidmMeasure 30 α ζ] = 17333669853213 / 1057472000000 ∧
      Var[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ); zanidmMeasure 30 α ζ] ∈
        Ioo (163915 / 10000) (163925 / 10000) ∧
    Var[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ); zanimMeasure 30 θ ζ] = 1198722543277 / 17328000000 ∧
      Var[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ); zanimMeasure 30 θ ζ] ∈
        Ioo (691775 / 10000) (691785 / 10000) ∧
    Var[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ); zanidmMeasure 30 α ζ] =
        6940481270713557 / 95436848000000 ∧
      Var[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ); zanidmMeasure 30 α ζ] ∈
        Ioo (727225 / 10000) (727235 / 10000) ∧
    Var[fun y : Fin 3 → ℕ ↦ (y 2 : ℝ); zanimMeasure 30 θ ζ] = 1863457047 / 36966400 ∧
      Var[fun y : Fin 3 → ℕ ↦ (y 2 : ℝ); zanimMeasure 30 θ ζ] ∈
        Ioo (504085 / 10000) (504095 / 10000) ∧
    Var[fun y : Fin 3 → ℕ ↦ (y 2 : ℝ); zanidmMeasure 30 α ζ] = 1076941262547 / 19703091200 ∧
      Var[fun y : Fin 3 → ℕ ↦ (y 2 : ℝ); zanidmMeasure 30 α ζ] ∈
        Ioo (546575 / 10000) (546585 / 10000) := by
  intro lam hlam θ α ζ
  have hα : ∀ i : Fin 3, 0 < α i := fun i ↦ by fin_cases i <;> dsimp [α] <;> norm_num
  have hθ := simplexOfRates_weights_pos lam hlam
  have hζlt : ∀ i : Fin 3, (ζ i : ℝ) < 1 := fun i ↦ by fin_cases i <;> dsimp [ζ] <;> norm_num
  have heq : θ = simplexOfRates α hα := table1_simplex_eq
  have hvz (j : Fin 3) : Var[fun y : Fin 3 → ℕ ↦ (y j : ℝ); zanimMeasure 30 θ ζ] =
      if j = 0 then 2750596693 / 192000000 else
        if j = 1 then 1198722543277 / 17328000000 else 1863457047 / 36966400 := by
    fin_cases j <;> dsimp only <;>
    · rw [variance_eval_zanimMeasure (by decide) 30 θ hθ ζ _]
      simp_rw [marginalZeroSubsets_fin3_eq,
        Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h),
        etaSubset_singleton_fin3, etaSingleActive_def, etaAllActive_def, reducedTheta_def,
        erase_eq_filter_ne, Finset.sum_filter, Finset.prod_filter]
      dsimp [θ, lam, ζ]
      simp only [simplexOfRates_weights_apply, Finset.sum_singleton, Fin.prod_univ_three,
        Fin.sum_univ_three, zetaReal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num
  have hvd (j : Fin 3) : Var[fun y : Fin 3 → ℕ ↦ (y j : ℝ); zanidmMeasure 30 α ζ] =
      if j = 0 then 17333669853213 / 1057472000000 else
        if j = 1 then 6940481270713557 / 95436848000000 else 1076941262547 / 19703091200 := by
    fin_cases j <;> dsimp only <;>
    · rw [variance_eval_zanidmMeasure (by decide) 30 hα ζ _]
      simp_rw [marginalZeroSubsets_fin3_eq,
        Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h),
        etaSubset_singleton_fin3, etaSingleActive_def, etaAllActive_def, alphaSum_def,
        alphaOtherSum_def, alphaMarginalSubsetSum_def, erase_sdiff_singleton_eq_filter,
        erase_eq_filter_ne, Finset.sum_filter, Finset.prod_filter]
      dsimp [α, ζ]
      simp only [Fin.prod_univ_three, Fin.sum_univ_three, zetaReal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
  have hz0 : Var[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ); zanimMeasure 30 θ ζ] = 2750596693 / 192000000 :=
    by simpa using hvz 0
  have hd0 : Var[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ); zanidmMeasure 30 α ζ] =
      17333669853213 / 1057472000000 := by simpa using hvd 0
  have hz1 : Var[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ); zanimMeasure 30 θ ζ] =
      1198722543277 / 17328000000 := by simpa using hvz 1
  have hd1 : Var[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ); zanidmMeasure 30 α ζ] =
      6940481270713557 / 95436848000000 := by simpa using hvd 1
  have hz2 : Var[fun y : Fin 3 → ℕ ↦ (y 2 : ℝ); zanimMeasure 30 θ ζ] =
      1863457047 / 36966400 := by simpa using hvz 2
  have hd2 : Var[fun y : Fin 3 → ℕ ↦ (y 2 : ℝ); zanidmMeasure 30 α ζ] =
      1076941262547 / 19703091200 := by simpa using hvd 2
  refine ⟨fun j ↦ ?_, hz0, ?_, hd0, ?_, hz1, ?_, hd1, ?_, hz2, ?_, hd2, ?_⟩
  · rw [heq]; exact variance_eval_zanimMeasure_simplexOfRates_lt_zanidmMeasure (by decide)
      (by decide) hα hζlt j
  · rw [hz0]; constructor <;> norm_num
  · rw [hd0]; constructor <;> norm_num
  · rw [hz1]; constructor <;> norm_num
  · rw [hd1]; constructor <;> norm_num
  · rw [hz2]; constructor <;> norm_num
  · rw [hd2]; constructor <;> norm_num

/-- Table 1 Puig-Valero dispersion indices: exact rational
values, 3-decimal bounds ($6.174, 7.064; 3.740, 3.932; 5.502, 5.966$), and overdispersion
ordering $1 < \mathrm{DI}_{\mathrm{ZANIM}}[Y_j] < \mathrm{DI}_{\mathrm{ZANIDM}}[Y_j]$. -/
theorem table1_zanim_zanidm_dispersionIndex :
    let lam : Fin 3 → ℝ := ![1, 14, 5]
    have hlam : ∀ i : Fin 3, 0 < lam i := fun i ↦ by fin_cases i <;> dsimp [lam] <;> norm_num
    let θ : StdSimplex ℝ≥0 (Fin 3) := simplexOfRates lam hlam
    let α : Fin 3 → ℝ := ![2, 28, 10]
    let ζ : Fin 3 → I := ![⟨1 / 20, by norm_num⟩, ⟨3 / 20, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    (∀ j : Fin 3,
      1 < dispersionIndex (zanimMeasure 30 θ ζ) j ∧
        dispersionIndex (zanimMeasure 30 θ ζ) j < dispersionIndex (zanidmMeasure 30 α ζ) j) ∧
    dispersionIndex (zanimMeasure 30 θ ζ) 0 = 144768247 / 23448000 ∧
      dispersionIndex (zanimMeasure 30 θ ζ) 0 ∈ Ioo (61735 / 10000) (61745 / 10000) ∧
    dispersionIndex (zanidmMeasure 30 α ζ) 0 = 912298413327 / 129143768000 ∧
      dispersionIndex (zanidmMeasure 30 α ζ) 0 ∈ Ioo (70635 / 10000) (70645 / 10000) ∧
    dispersionIndex (zanimMeasure 30 θ ζ) 1 = 70513090781 / 18852636000 ∧
      dispersionIndex (zanimMeasure 30 θ ζ) 1 ∈ Ioo (37395 / 10000) (37405 / 10000) ∧
    dispersionIndex (zanidmMeasure 30 α ζ) 1 = 408263604159621 / 103834034876000 ∧
      dispersionIndex (zanidmMeasure 30 α ζ) 1 ∈ Ioo (39315 / 10000) (39325 / 10000) ∧
    dispersionIndex (zanimMeasure 30 θ ζ) 2 = 207050783 / 37629120 ∧
      dispersionIndex (zanimMeasure 30 θ ζ) 2 ∈ Ioo (55015 / 10000) (55025 / 10000) ∧
    dispersionIndex (zanidmMeasure 30 α ζ) 2 = 119660140283 / 20056320960 ∧
      dispersionIndex (zanidmMeasure 30 α ζ) 2 ∈ Ioo (59655 / 10000) (59665 / 10000) := by
  intro lam hlam θ α ζ
  have hα : ∀ i : Fin 3, 0 < α i := fun i ↦ by fin_cases i <;> dsimp [α] <;> norm_num
  have hζlt : ∀ i : Fin 3, (ζ i : ℝ) < 1 := fun i ↦ by fin_cases i <;> dsimp [ζ] <;> norm_num
  have heq : θ = simplexOfRates α hα := table1_simplex_eq
  have hm := table1_zanim_zanidm_means
  have hv := table1_zanim_zanidm_variances
  have h0z : dispersionIndex (zanimMeasure 30 θ ζ) 0 = 144768247 / 23448000 := by
    rw [dispersionIndex_def, hv.2.1, hm.2.2.1]; norm_num
  have h0d : dispersionIndex (zanidmMeasure 30 α ζ) 0 = 912298413327 / 129143768000 := by
    rw [dispersionIndex_def, hv.2.2.2.1, ← hm.2.1 0, hm.2.2.1]; norm_num
  have h1z : dispersionIndex (zanimMeasure 30 θ ζ) 1 = 70513090781 / 18852636000 := by
    rw [dispersionIndex_def, hv.2.2.2.2.2.1, hm.2.2.2.2.1]; norm_num
  have h1d : dispersionIndex (zanidmMeasure 30 α ζ) 1 = 408263604159621 / 103834034876000 := by
    rw [dispersionIndex_def, hv.2.2.2.2.2.2.2.1, ← hm.2.1 1, hm.2.2.2.2.1]; norm_num
  have h2z : dispersionIndex (zanimMeasure 30 θ ζ) 2 = 207050783 / 37629120 := by
    rw [dispersionIndex_def, hv.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.1]; norm_num
  have h2d : dispersionIndex (zanidmMeasure 30 α ζ) 2 = 119660140283 / 20056320960 := by
    rw [dispersionIndex_def, hv.2.2.2.2.2.2.2.2.2.2.2.1, ← hm.2.1 2, hm.2.2.2.2.2.2.1]; norm_num
  refine ⟨fun j ↦ ⟨?_, ?_⟩, h0z, ?_, h0d, ?_, h1z, ?_, h1d, ?_, h2z, ?_, h2d, ?_⟩
  · fin_cases j
    · change 1 < dispersionIndex (zanimMeasure 30 θ ζ) 0; rw [h0z]; norm_num
    · change 1 < dispersionIndex (zanimMeasure 30 θ ζ) 1; rw [h1z]; norm_num
    · change 1 < dispersionIndex (zanimMeasure 30 θ ζ) 2; rw [h2z]; norm_num
  · rw [heq]; exact dispersionIndex_zanimMeasure_simplexOfRates_lt_zanidmMeasure (by decide)
      (by decide) hα hζlt j
  · rw [h0z]; constructor <;> norm_num
  · rw [h0d]; constructor <;> norm_num
  · rw [h1z]; constructor <;> norm_num
  · rw [h1d]; constructor <;> norm_num
  · rw [h2z]; constructor <;> norm_num
  · rw [h2d]; constructor <;> norm_num

private lemma table1_zanim_p0_eval :
    let lam : Fin 3 → ℝ := ![1, 14, 5]
    have hlam : ∀ i : Fin 3, 0 < lam i := fun i ↦ by fin_cases i <;> dsimp [lam] <;> norm_num
    let θ : StdSimplex ℝ≥0 (Fin 3) := simplexOfRates lam hlam
    let ζ : Fin 3 → I := ![⟨1 / 20, by norm_num⟩, ⟨3 / 20, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    (zanimMeasure 30 θ ζ).real {y : Fin 3 → ℕ | y 0 = 0} =
      1 / 20 + 2907 / 4000 * (19 / 20 : ℝ) ^ 30 +
        513 / 4000 * (5 / 6 : ℝ) ^ 30 + 323 / 4000 * (14 / 15 : ℝ) ^ 30 ∧
    (zanimMeasure 30 θ ζ).real {y : Fin 3 → ℕ | y 1 = 0} =
      3 / 20 + 2907 / 4000 * (3 / 10 : ℝ) ^ 30 +
        153 / 4000 * (5 / 19 : ℝ) ^ 30 + 323 / 4000 * (1 / 15 : ℝ) ^ 30 ∧
    (zanimMeasure 30 θ ζ).real {y : Fin 3 → ℕ | y 2 = 0} =
      1 / 10 + 2907 / 4000 * (3 / 4 : ℝ) ^ 30 +
        153 / 4000 * (14 / 19 : ℝ) ^ 30 + 513 / 4000 * (1 / 6 : ℝ) ^ 30 := by
  intro lam hlam θ ζ
  have hθ := simplexOfRates_weights_pos lam hlam
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [measure_real_eval_eq_zero,
      zanimMeasure_marginal_real_singleton_of_eq_zero (by decide) (by decide) θ hθ ζ _]
    simp_rw [marginalZeroSubsets_fin3_eq,
      Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h),
      etaSubset_singleton_fin3, etaAllActive_def, reducedTheta_def, erase_eq_filter_ne,
      Finset.sum_filter]
    dsimp [θ, lam, ζ]
    simp only [simplexOfRates_weights_apply, Finset.sum_singleton, Fin.prod_univ_three,
      Fin.sum_univ_three, zetaReal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num

private lemma table1_zanidm_p0_eval :
    let α : Fin 3 → ℝ := ![2, 28, 10]
    let ζ : Fin 3 → I := ![⟨1 / 20, by norm_num⟩, ⟨3 / 20, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    (zanidmMeasure 30 α ζ).real {y : Fin 3 → ℕ | y 0 = 0} = 273566741 / 890192000 ∧
    (zanidmMeasure 30 α ζ).real {y : Fin 3 → ℕ | y 1 = 0} =
      333076668444600936479 / 2220511121877267296000 ∧
    (zanidmMeasure 30 α ζ).real {y : Fin 3 → ℕ | y 2 = 0} =
      12067958690585653 / 118998726538432000 := by
  intro α ζ
  have hα : ∀ i : Fin 3, 0 < α i := fun i ↦ by fin_cases i <;> dsimp [α] <;> norm_num
  have hp_simp (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      beta a (((30 : ℕ) : ℝ) + b) / beta a b =
        ∏ r ∈ Finset.range 30, (b + (r : ℝ)) / (a + b + (r : ℝ)) :=
    beta_add_nat_div_beta a b ha hb 30
  have hev (j : Fin 3) :
      (zanidmMeasure 30 α ζ).real {y : Fin 3 → ℕ | y j = 0} =
        zetaReal ζ j + etaAllActive (zetaReal ζ) *
            (∏ r ∈ Finset.range 30, (alphaOtherSum α j + (r : ℝ)) /
              (α j + alphaOtherSum α j + (r : ℝ))) +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
            (∏ r ∈ Finset.range 30, (alphaMarginalSubsetSum α j S + (r : ℝ)) /
              (α j + alphaMarginalSubsetSum α j S + (r : ℝ))) := by
    rw [measure_real_eval_eq_zero,
      zanidmMeasure_marginal_real_singleton_of_eq_zero (by decide) (by decide) hα ζ j,
      hp_simp (α j) (alphaOtherSum α j) (hα j) (alphaOtherSum_pos (by decide) hα j)]
    congr 1; refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [hp_simp (α j) (alphaMarginalSubsetSum α j S) (hα j) (alphaMarginalSubsetSum_pos hα hS)]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [hev _]
    simp_rw [marginalZeroSubsets_fin3_eq,
      Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h),
      etaSubset_singleton_fin3, etaAllActive_def, alphaOtherSum_def, alphaMarginalSubsetSum_def,
      erase_sdiff_singleton_eq_filter, erase_eq_filter_ne, Finset.sum_filter]
    dsimp [α, ζ]
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, zetaReal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num

/-- Table 1 Puig-Valero zero-inflation indices: exact
3-decimal rounding intervals ($0.341, 0.492$; $0.897, 0.897$; $0.749, 0.750$), strict positivity,
and Table 1 comparisons. -/
theorem table1_zanim_zanidm_zeroInflationIndex :
    let lam : Fin 3 → ℝ := ![1, 14, 5]
    have hlam : ∀ i : Fin 3, 0 < lam i := fun i ↦ by fin_cases i <;> dsimp [lam] <;> norm_num
    let θ : StdSimplex ℝ≥0 (Fin 3) := simplexOfRates lam hlam
    let α : Fin 3 → ℝ := ![2, 28, 10]
    let ζ : Fin 3 → I := ![⟨1 / 20, by norm_num⟩, ⟨3 / 20, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    zeroInflationIndex (zanimMeasure 30 θ ζ) 0 ∈ Ioo (3405 / 10000) (3415 / 10000) ∧
    zeroInflationIndex (zanidmMeasure 30 α ζ) 0 ∈ Ioo (4915 / 10000) (4925 / 10000) ∧
    zeroInflationIndex (zanimMeasure 30 θ ζ) 1 ∈ Ioo (8965 / 10000) (8975 / 10000) ∧
    zeroInflationIndex (zanidmMeasure 30 α ζ) 1 ∈ Ioo (8965 / 10000) (8975 / 10000) ∧
    zeroInflationIndex (zanimMeasure 30 θ ζ) 2 ∈ Ioo (7485 / 10000) (7495 / 10000) ∧
    zeroInflationIndex (zanidmMeasure 30 α ζ) 2 ∈ Ioo (7495 / 10000) (7505 / 10000) ∧
    (∀ j : Fin 3,
      0 < zeroInflationIndex (zanimMeasure 30 θ ζ) j ∧
        0 < zeroInflationIndex (zanidmMeasure 30 α ζ) j) ∧
    zeroInflationIndex (zanimMeasure 30 θ ζ) 0 < zeroInflationIndex (zanidmMeasure 30 α ζ) 0 ∧
    |zeroInflationIndex (zanimMeasure 30 θ ζ) 1 -
      zeroInflationIndex (zanidmMeasure 30 α ζ) 1| < 1 / 1000 ∧
    zeroInflationIndex (zanimMeasure 30 θ ζ) 2 < zeroInflationIndex (zanidmMeasure 30 α ζ) 2 := by
  intro lam hlam θ α ζ
  have hm := table1_zanim_zanidm_means
  have hpz := table1_zanim_p0_eval
  have hpd := table1_zanidm_p0_eval
  have hz_box {p m lo hi : ℝ} (hp : 0 < p) (hm0 : 0 < m)
      (hlo0 : (lo - 1) * m ≤ 0)
      (hlo_poly : 1 / p < (expPoly6 ((-((lo - 1) * m)) / 4)) ^ 4)
      (hhi0 : (hi - 1) * m ≤ 0) (hhi4 : -((hi - 1) * m) ≤ 4)
      (hhi_poly : (expPoly6 ((-((hi - 1) * m)) / 4) +
        ((-((hi - 1) * m)) / 4) ^ 6 * 7 / 4320) ^ 4 < 1 / p) :
      1 + Real.log p / m ∈ Ioo lo hi := by
    refine ⟨?_, ?_⟩
    · rw [← sub_lt_iff_lt_add', lt_div_iff₀ hm0]
      exact lt_log_of_lt_expPoly6 hp hlo0 hlo_poly
    · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hm0]
      exact log_lt_of_expUpper6_lt hp hhi0 hhi4 hhi_poly
  have hz0 : zeroInflationIndex (zanimMeasure 30 θ ζ) 0 ∈
      Ioo (3405 / 10000) (3415 / 10000) := by
    rw [zeroInflationIndex_def, hpz.1, hm.2.2.1]
    exact hz_box (by norm_num) (by norm_num) (by norm_num)
      (by dsimp [expPoly6]; norm_num) (by norm_num) (by norm_num) (by dsimp [expPoly6]; norm_num)
  have hd0 : zeroInflationIndex (zanidmMeasure 30 α ζ) 0 ∈
      Ioo (4915 / 10000) (4925 / 10000) := by
    rw [zeroInflationIndex_def, hpd.1, ← hm.2.1 0, hm.2.2.1]
    exact hz_box (by norm_num) (by norm_num) (by norm_num)
      (by dsimp [expPoly6]; norm_num) (by norm_num) (by norm_num) (by dsimp [expPoly6]; norm_num)
  have hz1 : zeroInflationIndex (zanimMeasure 30 θ ζ) 1 ∈
      Ioo (8965 / 10000) (8975 / 10000) := by
    rw [zeroInflationIndex_def, hpz.2.1, hm.2.2.2.2.1]
    exact hz_box (by norm_num) (by norm_num) (by norm_num)
      (by dsimp [expPoly6]; norm_num) (by norm_num) (by norm_num) (by dsimp [expPoly6]; norm_num)
  have hd1 : zeroInflationIndex (zanidmMeasure 30 α ζ) 1 ∈
      Ioo (8965 / 10000) (8975 / 10000) := by
    rw [zeroInflationIndex_def, hpd.2.1, ← hm.2.1 1, hm.2.2.2.2.1]
    exact hz_box (by norm_num) (by norm_num) (by norm_num)
      (by dsimp [expPoly6]; norm_num) (by norm_num) (by norm_num) (by dsimp [expPoly6]; norm_num)
  have hz2 : zeroInflationIndex (zanimMeasure 30 θ ζ) 2 ∈
      Ioo (7485 / 10000) (7495 / 10000) := by
    rw [zeroInflationIndex_def, hpz.2.2, hm.2.2.2.2.2.2.1]
    exact hz_box (by norm_num) (by norm_num) (by norm_num)
      (by dsimp [expPoly6]; norm_num) (by norm_num) (by norm_num) (by dsimp [expPoly6]; norm_num)
  have hd2 : zeroInflationIndex (zanidmMeasure 30 α ζ) 2 ∈
      Ioo (7495 / 10000) (7505 / 10000) := by
    rw [zeroInflationIndex_def, hpd.2.2, ← hm.2.1 2, hm.2.2.2.2.2.2.1]
    exact hz_box (by norm_num) (by norm_num) (by norm_num)
      (by dsimp [expPoly6]; norm_num) (by norm_num) (by norm_num) (by dsimp [expPoly6]; norm_num)
  refine ⟨hz0, hd0, hz1, hd1, hz2, hd2, fun j ↦ ?_, by linarith [hz0.2, hd0.1], ?_,
    by linarith [hz2.2, hd2.1]⟩
  · fin_cases j
    · change 0 < zeroInflationIndex (zanimMeasure 30 θ ζ) 0 ∧
        0 < zeroInflationIndex (zanidmMeasure 30 α ζ) 0
      exact ⟨by linarith [hz0.1], by linarith [hd0.1]⟩
    · change 0 < zeroInflationIndex (zanimMeasure 30 θ ζ) 1 ∧
        0 < zeroInflationIndex (zanidmMeasure 30 α ζ) 1
      exact ⟨by linarith [hz1.1], by linarith [hd1.1]⟩
    · change 0 < zeroInflationIndex (zanimMeasure 30 θ ζ) 2 ∧
        0 < zeroInflationIndex (zanidmMeasure 30 α ζ) 2
      exact ⟨by linarith [hz2.1], by linarith [hd2.1]⟩
  · exact abs_sub_lt_iff.mpr ⟨by linarith [hz1.2, hd1.1], by linarith [hd1.2, hz1.1]⟩

/-- Table 2 $\mathrm{ZANIM}$ pairwise covariances: exact
rational evaluations, 3-decimal bounds ($-16.416$, $2.143$, $-52.346$), and signs across all three
distinct category pairs. -/
theorem table2_zanim_covariances :
    let lam : Fin 3 → ℝ := ![1, 14, 5]
    have hlam : ∀ i : Fin 3, 0 < lam i := fun i ↦ by fin_cases i <;> dsimp [lam] <;> norm_num
    let θ : StdSimplex ℝ≥0 (Fin 3) := simplexOfRates lam hlam
    let ζ : Fin 3 → I := ![⟨1 / 20, by norm_num⟩, ⟨3 / 20, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 1 : ℝ); zanimMeasure 30 θ ζ] =
        -1575967949 / 96000000 ∧
      cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 1 : ℝ); zanimMeasure 30 θ ζ] ∈
        Ioo (-164165 / 10000) (-164155 / 10000) ∧
    cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 2 : ℝ); zanimMeasure 30 θ ζ] =
        5484843 / 2560000 ∧
      cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 2 : ℝ); zanimMeasure 30 θ ζ] ∈
        Ioo (21425 / 10000) (21435 / 10000) ∧
    cov[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ), fun y ↦ (y 2 : ℝ); zanimMeasure 30 θ ζ] =
        -24187978539 / 462080000 ∧
      cov[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ), fun y ↦ (y 2 : ℝ); zanimMeasure 30 θ ζ] ∈
        Ioo (-523465 / 10000) (-523455 / 10000) ∧
    cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 1 : ℝ); zanimMeasure 30 θ ζ] < 0 ∧
      0 < cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 2 : ℝ); zanimMeasure 30 θ ζ] ∧
      cov[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ), fun y ↦ (y 2 : ℝ); zanimMeasure 30 θ ζ] < 0 := by
  intro lam hlam θ ζ
  have hθ := simplexOfRates_weights_pos lam hlam
  have hm := table1_zanim_zanidm_means
  have hterm (j : Fin 3) :
      etaSingleActive (zetaReal ζ) j + etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) +
        ∑ k ∈ (Finset.univ : Finset (Fin 3)).erase j,
          etaSubset (zetaReal ζ) {k} * reducedTheta θ {k} j =
        if j = 0 then 18563 / 240000 else if j = 1 then 1405679 / 2280000 else 55701 / 182400 := by
    have hi := integral_eval_zanimMeasure (by decide) 30 θ hθ ζ j
    rw [marginalZeroSubsets_fin3_eq,
      Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)] at hi
    fin_cases j
    · change etaSingleActive (zetaReal ζ) 0 + etaAllActive (zetaReal ζ) * (θ.weights 0 : ℝ) +
          ∑ k ∈ Finset.univ.erase 0, etaSubset (zetaReal ζ) {k} * reducedTheta θ {k} 0 =
        18563 / 240000
      change ∫ y : Fin 3 → ℕ, (y 0 : ℝ) ∂zanimMeasure 30 θ ζ =
        (30 : ℝ) * (etaSingleActive (zetaReal ζ) 0 +
          etaAllActive (zetaReal ζ) * (θ.weights 0 : ℝ) +
          ∑ k ∈ Finset.univ.erase 0, etaSubset (zetaReal ζ) {k} * reducedTheta θ {k} 0) at hi
      rw [hm.2.2.1] at hi; linarith
    · change etaSingleActive (zetaReal ζ) 1 + etaAllActive (zetaReal ζ) * (θ.weights 1 : ℝ) +
          ∑ k ∈ Finset.univ.erase 1, etaSubset (zetaReal ζ) {k} * reducedTheta θ {k} 1 =
        1405679 / 2280000
      change ∫ y : Fin 3 → ℕ, (y 1 : ℝ) ∂zanimMeasure 30 θ ζ =
        (30 : ℝ) * (etaSingleActive (zetaReal ζ) 1 +
          etaAllActive (zetaReal ζ) * (θ.weights 1 : ℝ) +
          ∑ k ∈ Finset.univ.erase 1, etaSubset (zetaReal ζ) {k} * reducedTheta θ {k} 1) at hi
      rw [hm.2.2.2.2.1] at hi; linarith
    · change etaSingleActive (zetaReal ζ) 2 + etaAllActive (zetaReal ζ) * (θ.weights 2 : ℝ) +
          ∑ k ∈ Finset.univ.erase 2, etaSubset (zetaReal ζ) {k} * reducedTheta θ {k} 2 =
        55701 / 182400
      change ∫ y : Fin 3 → ℕ, (y 2 : ℝ) ∂zanimMeasure 30 θ ζ =
        (30 : ℝ) * (etaSingleActive (zetaReal ζ) 2 +
          etaAllActive (zetaReal ζ) * (θ.weights 2 : ℝ) +
          ∑ k ∈ Finset.univ.erase 2, etaSubset (zetaReal ζ) {k} * reducedTheta θ {k} 2) at hi
      rw [hm.2.2.2.2.2.2.1] at hi; linarith
  have hcov {j h m : Fin 3} (hjh : j ≠ h) (hjm : j ≠ m) (hhm : h ≠ m)
      (hcover : ∀ k : Fin 3, k = j ∨ k = h ∨ k = m) :
      cov[fun y : Fin 3 → ℕ ↦ (y j : ℝ), fun y ↦ (y h : ℝ); zanimMeasure 30 θ ζ] =
        (30 : ℝ) * 29 * (etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) * (θ.weights h : ℝ) +
            etaSubset (zetaReal ζ) {m} * reducedTheta θ {m} j * reducedTheta θ {m} h) -
          (30 : ℝ) ^ 2 * (etaSingleActive (zetaReal ζ) j +
            etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) +
            ∑ k ∈ (Finset.univ : Finset (Fin 3)).erase j,
              etaSubset (zetaReal ζ) {k} * reducedTheta θ {k} j) *
          (etaSingleActive (zetaReal ζ) h + etaAllActive (zetaReal ζ) * (θ.weights h : ℝ) +
            ∑ k ∈ (Finset.univ : Finset (Fin 3)).erase h,
              etaSubset (zetaReal ζ) {k} * reducedTheta θ {k} h) := by
    rw [covariance_eval_zanimMeasure_of_ne (by decide) 30 θ hθ ζ hjh,
      pairZeroSubsets_fin3_eq hjm hhm hcover, Finset.sum_singleton, marginalZeroSubsets_fin3_eq,
      marginalZeroSubsets_fin3_eq,
      Finset.sum_image (fun a _ b _ eq ↦ Finset.singleton_injective eq),
      Finset.sum_image (fun a _ b _ eq ↦ Finset.singleton_injective eq)]
    norm_num
  have hc01 : cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 1 : ℝ); zanimMeasure 30 θ ζ] =
      -1575967949 / 96000000 := by
    rw [hcov (m := 2) (by decide) (by decide) (by decide) (fun k ↦ by fin_cases k <;> decide),
      hterm 0, hterm 1, table1_etaAllActive_eq, table1_theta_weights_eq hlam,
      table1_theta_weights_eq hlam, table1_etaSubset_singleton_eq,
      table1_reducedTheta_singleton_eq hlam (by decide),
      table1_reducedTheta_singleton_eq hlam (by decide)]
    norm_num
  have hc02 : cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 2 : ℝ); zanimMeasure 30 θ ζ] =
      5484843 / 2560000 := by
    rw [hcov (m := 1) (by decide) (by decide) (by decide) (fun k ↦ by fin_cases k <;> decide),
      hterm 0, hterm 2, table1_etaAllActive_eq, table1_theta_weights_eq hlam,
      table1_theta_weights_eq hlam, table1_etaSubset_singleton_eq,
      table1_reducedTheta_singleton_eq hlam (by decide),
      table1_reducedTheta_singleton_eq hlam (by decide)]
    norm_num
  have hc12 : cov[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ), fun y ↦ (y 2 : ℝ); zanimMeasure 30 θ ζ] =
      -24187978539 / 462080000 := by
    rw [hcov (m := 0) (by decide) (by decide) (by decide) (fun k ↦ by fin_cases k <;> decide),
      hterm 1, hterm 2, table1_etaAllActive_eq, table1_theta_weights_eq hlam,
      table1_theta_weights_eq hlam, table1_etaSubset_singleton_eq,
      table1_reducedTheta_singleton_eq hlam (by decide),
      table1_reducedTheta_singleton_eq hlam (by decide)]
    norm_num
  refine ⟨hc01, ?_, hc02, ?_, hc12, ?_, ?_, ?_, ?_⟩
  · rw [hc01]; constructor <;> norm_num
  · rw [hc02]; constructor <;> norm_num
  · rw [hc12]; constructor <;> norm_num
  · rw [hc01]; norm_num
  · rw [hc02]; norm_num
  · rw [hc12]; norm_num

/-- Table 2 $\mathrm{ZANIDM}$ pairwise covariances: exact
rational evaluations, 3-decimal bounds ($-17.097$, $0.758$, $-55.210$), and signs across all three
distinct category pairs. -/
theorem table2_zanidm_covariances :
    let α : Fin 3 → ℝ := ![2, 28, 10]
    let ζ : Fin 3 → I := ![⟨1 / 20, by norm_num⟩, ⟨3 / 20, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 1 : ℝ); zanidmMeasure 30 α ζ] =
        -695372690793 / 40672000000 ∧
      cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 1 : ℝ); zanidmMeasure 30 α ζ] ∈
        Ioo (-170975 / 10000) (-170965 / 10000) ∧
    cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 2 : ℝ); zanidmMeasure 30 α ζ] =
        1033843959 / 1364480000 ∧
      cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 2 : ℝ); zanidmMeasure 30 α ζ] ∈
        Ioo (7575 / 10000) (7585 / 10000) ∧
    cov[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ), fun y ↦ (y 2 : ℝ); zanidmMeasure 30 α ζ] =
        -13597607054007 / 246288640000 ∧
      cov[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ), fun y ↦ (y 2 : ℝ); zanidmMeasure 30 α ζ] ∈
        Ioo (-552105 / 10000) (-552095 / 10000) ∧
    cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 1 : ℝ); zanidmMeasure 30 α ζ] < 0 ∧
      0 < cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 2 : ℝ); zanidmMeasure 30 α ζ] ∧
      cov[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ), fun y ↦ (y 2 : ℝ); zanidmMeasure 30 α ζ] < 0 := by
  intro α ζ
  have hα : ∀ i : Fin 3, 0 < α i := fun i ↦ by fin_cases i <;> dsimp [α] <;> norm_num
  have hc01 : cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 1 : ℝ); zanidmMeasure 30 α ζ] =
      -695372690793 / 40672000000 := by
    rw [covariance_eval_zanidmMeasure_of_ne (by decide) 30 hα ζ (by decide),
      pairZeroSubsets_fin3_eq (m := 2) (by decide) (by decide)
        (fun k ↦ by fin_cases k <;> decide), Finset.sum_singleton]
    simp_rw [marginalZeroSubsets_fin3_eq,
      Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h),
      etaSubset_singleton_fin3, etaSingleActive_def, etaAllActive_def, alphaSum_def,
      alphaMarginalSubsetSum_def, alphaPairSubsetSum_def, erase₂_sdiff_singleton_eq_filter,
      erase_sdiff_singleton_eq_filter, erase_eq_filter_ne, Finset.sum_filter, Finset.prod_filter]
    dsimp [α, ζ]
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, zetaReal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hc02 : cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 2 : ℝ); zanidmMeasure 30 α ζ] =
      1033843959 / 1364480000 := by
    rw [covariance_eval_zanidmMeasure_of_ne (by decide) 30 hα ζ (by decide),
      pairZeroSubsets_fin3_eq (m := 1) (by decide) (by decide)
        (fun k ↦ by fin_cases k <;> decide), Finset.sum_singleton]
    simp_rw [marginalZeroSubsets_fin3_eq,
      Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h),
      etaSubset_singleton_fin3, etaSingleActive_def, etaAllActive_def, alphaSum_def,
      alphaMarginalSubsetSum_def, alphaPairSubsetSum_def, erase₂_sdiff_singleton_eq_filter,
      erase_sdiff_singleton_eq_filter, erase_eq_filter_ne, Finset.sum_filter, Finset.prod_filter]
    dsimp [α, ζ]
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, zetaReal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hc12 : cov[fun y : Fin 3 → ℕ ↦ (y 1 : ℝ), fun y ↦ (y 2 : ℝ); zanidmMeasure 30 α ζ] =
      -13597607054007 / 246288640000 := by
    rw [covariance_eval_zanidmMeasure_of_ne (by decide) 30 hα ζ (by decide),
      pairZeroSubsets_fin3_eq (m := 0) (by decide) (by decide)
        (fun k ↦ by fin_cases k <;> decide), Finset.sum_singleton]
    simp_rw [marginalZeroSubsets_fin3_eq,
      Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h),
      etaSubset_singleton_fin3, etaSingleActive_def, etaAllActive_def, alphaSum_def,
      alphaMarginalSubsetSum_def, alphaPairSubsetSum_def, erase₂_sdiff_singleton_eq_filter,
      erase_sdiff_singleton_eq_filter, erase_eq_filter_ne, Finset.sum_filter, Finset.prod_filter]
    dsimp [α, ζ]
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, zetaReal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  refine ⟨hc01, ?_, hc02, ?_, hc12, ?_, ?_, ?_, ?_⟩
  · rw [hc01]; constructor <;> norm_num
  · rw [hc02]; constructor <;> norm_num
  · rw [hc12]; constructor <;> norm_num
  · rw [hc01]; norm_num
  · rw [hc02]; norm_num
  · rw [hc12]; norm_num

end Papers.arxiv_2501_13879
