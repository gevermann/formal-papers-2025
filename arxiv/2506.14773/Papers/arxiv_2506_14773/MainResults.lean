module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Colangelo, "Configurations in the
   Euclidean plane associated to a system of equations", arXiv:2506.14773,
   https://arxiv.org/abs/2506.14773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2506_14773.Configuration
public import Papers.arxiv_2506_14773.LinearRelations
public import Papers.arxiv_2506_14773.PlaneCurveBranches
public import Papers.arxiv_2506_14773.Examples
public import Papers.arxiv_2506_14773.CurveFiniteness

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Main Results, Branch Representations, and Non-Vacuity Witnesses

This module closes the remaining source-to-Lean correspondence and non-vacuity details for
Sections 1, 2, 5.1, and 6 of Francesco Colangelo, *"Configurations in the Euclidean plane
associated to a system of equations"* (`arXiv:2506.14773v1`):

1. **Section 1 Condition `(ii)`**: `Metric.sphere` characterization of `configCircle`
   (`mem_configCircle_iff_exists_pos_mem_sphere`) and `NoThreeCirclesCommonPoint`
   (`noThreeCirclesCommonPoint_iff_sphere`).
2. **Section 2 Plane Curve Branches**: vanishing of polynomial evaluations in the formal Laurent
   series expansion (`branchLaurentAlgHom_planeCurveEval_eq_zero_iff`) and primitive affine
   power-series branch representations (`IsPlaceCenteredAtAffine.exists_powerSeries_rep`).
3. **Section 5 Lemma 5.1 (`\label{lem071224}`)**: unconditional upper bound
   `ringKrullDim_systemVariety_le_one'` (including the empty-variety `⊥` case) and the literal
   `0 ∨ 1` Krull dimension disjunction `ringKrullDim_systemVariety_eq_zero_or_one`.
4. **Subsection 5.1 Lemma 5.3 (`\label{lemE071224}`)**: repaired affine branch-zero order
   characterization `ord_curveGamma_pos_iff_of_isPlaceCenteredAtAffine` and an explicit
   curve-component witness `secondExample_curveGamma_zero_witness` along `Y₀ = 0` on
   `secondExample` showing `curveGamma` can have a genuine zero at a solution branch.
5. **Main Theorem 1.1 (`\label{main}`) Standing-Hypothesis Witness**:
   `exists_valid_configuration_and_real_solution`, witnessing joint satisfiability of all
   standing geometric hypotheses together with a real solution of System (*).
-/

public section

namespace Papers.arxiv_2506_14773

/-! ### 1. Section 1: Sphere characterization of Condition `(ii)` -/

/-- A point `Q` belongs to `configCircle T kT` if and only if `0 < kT` and `Q` lies on the
Euclidean sphere centered at `T` with radius `1 / √kT`. -/
theorem mem_configCircle_iff_exists_pos_mem_sphere
    {T Q : EuclideanSpace ℝ (Fin 2)} {kT : ℝ} :
    Q ∈ configCircle T kT ↔ ∃ _ : 0 < kT, Q ∈ Metric.sphere T (1 / Real.sqrt kT) := by
  constructor
  · intro hQ
    have hk : 0 < kT := by
      by_contra! hle
      rw [configCircle_eq_empty_of_nonpos hle] at hQ
      exact hQ
    rw [configCircle_eq_sphere_of_pos hk] at hQ
    exact ⟨hk, hQ⟩
  · rintro ⟨hk, hQ⟩
    rw [configCircle_eq_sphere_of_pos hk]
    exact hQ

/-- Characterization of `NoThreeCirclesCommonPoint P k` in terms of `Metric.sphere` with positive
parameter witnesses `0 < k i`. -/
theorem noThreeCirclesCommonPoint_iff_sphere
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} :
    NoThreeCirclesCommonPoint P k ↔
      ∀ ⦃i₁ i₂ i₃ : Fin 4⦄, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        ∀ Q : EuclideanSpace ℝ (Fin 2),
          ¬ ((∃ _ : 0 < k i₁, Q ∈ Metric.sphere (P i₁) (1 / Real.sqrt (k i₁))) ∧
             (∃ _ : 0 < k i₂, Q ∈ Metric.sphere (P i₂) (1 / Real.sqrt (k i₂))) ∧
             (∃ _ : 0 < k i₃, Q ∈ Metric.sphere (P i₃) (1 / Real.sqrt (k i₃)))) := by
  constructor
  · intro h i₁ i₂ i₃ h₁₂ h₁₃ h₂₃ Q ⟨hQ₁, hQ₂, hQ₃⟩
    exact h.not_mem_three h₁₂ h₁₃ h₂₃
      (mem_configCircle_iff_exists_pos_mem_sphere.mpr hQ₁)
      (mem_configCircle_iff_exists_pos_mem_sphere.mpr hQ₂)
      (mem_configCircle_iff_exists_pos_mem_sphere.mpr hQ₃)
  · intro h i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
    rw [Set.eq_empty_iff_forall_notMem]
    rintro Q ⟨⟨hQ₁, hQ₂⟩, hQ₃⟩
    exact h h₁₂ h₁₃ h₂₃ Q
      ⟨mem_configCircle_iff_exists_pos_mem_sphere.mp hQ₁,
       mem_configCircle_iff_exists_pos_mem_sphere.mp hQ₂,
       mem_configCircle_iff_exists_pos_mem_sphere.mp hQ₃⟩

/-! ### 2. Section 2: Laurent vanishing and affine power-series branch representations -/

/-- A bivariate polynomial `M` vanishes in the formal Laurent series expansion at a branch `γ` of
`f = 0` if and only if `planeCurveEval f M = 0`. -/
theorem branchLaurentAlgHom_planeCurveEval_eq_zero_iff
    (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) {t : PlaneCurveFunctionField f}
    (ht : γ.ord t = 1) (M : MvPolynomial (Fin 2) ℂ) :
    branchLaurentAlgHom f γ ht (planeCurveEval f M) = 0 ↔ planeCurveEval f M = 0 :=
  map_eq_zero_iff (branchLaurentAlgHom f γ ht) (branchLaurentAlgHom_injective f γ ht)

/-- Every branch `γ` centered at an affine point `η ∈ ℂ²` with uniformizer `t` admits a
power-series representation `(η₀ + φ₀(τ), η₁ + φ₁(τ))` with `φ₀(0) = φ₁(0) = 0` and at least
one of `φ₀, φ₁` non-zero. -/
theorem IsPlaceCenteredAtAffine.exists_powerSeries_rep
    (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} {η : Fin 2 → ℂ}
    (hγ : IsPlaceCenteredAtAffine f γ η) {t : PlaneCurveFunctionField f}
    (ht : γ.ord t = 1) :
    ∃ φ₀ φ₁ : PowerSeries ℂ,
      φ₀.coeff 0 = 0 ∧ φ₁.coeff 0 = 0 ∧ (φ₀ ≠ 0 ∨ φ₁ ≠ 0) ∧
        branchLaurentAlgHom f γ ht (curveCoordY0 f) =
          algebraMap ℂ _ (η 0) + (φ₀ : LaurentSeries ℂ) ∧
        branchLaurentAlgHom f γ ht (curveCoordY1 f) =
          algebraMap ℂ _ (η 1) + (φ₁ : LaurentSeries ℂ) := by
  have hz₀_mem : curveCoordY0 f - algebraMap ℂ _ (η 0) ∈ γ.integers :=
    γ.mem_integers_iff.mpr hγ.1.le
  have hz₁_mem : curveCoordY1 f - algebraMap ℂ _ (η 1) ∈ γ.integers :=
    γ.mem_integers_iff.mpr hγ.2.le
  obtain ⟨φ₀, hφ₀⟩ :=
    (exists_powerSeries_eq_branchLaurentAlgHom_iff_mem_integers f γ ht _).mpr hz₀_mem
  obtain ⟨φ₁, hφ₁⟩ :=
    (exists_powerSeries_eq_branchLaurentAlgHom_iff_mem_integers f γ ht _).mpr hz₁_mem
  have hrep₀ : branchLaurentAlgHom f γ ht (curveCoordY0 f) =
      algebraMap ℂ (LaurentSeries ℂ) (η 0) + (φ₀ : LaurentSeries ℂ) := by
    rw [hφ₀, map_sub, AlgHom.commutes, add_sub_cancel]
  have hrep₁ : branchLaurentAlgHom f γ ht (curveCoordY1 f) =
      algebraMap ℂ (LaurentSeries ℂ) (η 1) + (φ₁ : LaurentSeries ℂ) := by
    rw [hφ₁, map_sub, AlgHom.commutes, add_sub_cancel]
  have hc₀ : φ₀.coeff 0 = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← TauCeti.LaurentSeries.valuation_coe_lt_one_iff, hφ₀, valuation_branchLaurentAlgHom]
    exact hγ.1
  have hc₁ : φ₁.coeff 0 = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← TauCeti.LaurentSeries.valuation_coe_lt_one_iff, hφ₁, valuation_branchLaurentAlgHom]
    exact hγ.2
  have hne : φ₀ ≠ 0 ∨ φ₁ ≠ 0 := by
    by_contra! hboth
    rcases hboth with ⟨rfl, rfl⟩
    have hy₀ : curveCoordY0 f = algebraMap ℂ (PlaneCurveFunctionField f) (η 0) := by
      apply branchLaurentAlgHom_injective f γ ht
      simpa using hrep₀
    have hy₁ : curveCoordY1 f = algebraMap ℂ (PlaneCurveFunctionField f) (η 1) := by
      apply branchLaurentAlgHom_injective f γ ht
      simpa using hrep₁
    rcases transcendental_curveCoordY0_or_Y1 f with ht₀ | ht₁
    · exact ht₀ (hy₀ ▸ isAlgebraic_algebraMap (η 0))
    · exact ht₁ (hy₁ ▸ isAlgebraic_algebraMap (η 1))
  exact ⟨φ₀, φ₁, hc₀, hc₁, hne, hrep₀, hrep₁⟩

/-! ### 3. Section 5 Lemma 5.1: Krull dimension of the system variety -/

/-- Lemma 5.1 (`\label{lem071224}`, unconditional upper bound): under `NoThreeCollinear P` and
non-zero `k`, the coordinate ring of `systemVariety P k` has Krull dimension at most `1` (including
when `systemVariety P k` is empty, where the quotient is subsingleton and `ringKrullDim = ⊥`). -/
theorem ringKrullDim_systemVariety_le_one'
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hk : ∀ i : Fin 4, k i ≠ 0) :
    ringKrullDim
      (MvPolynomial (Fin 4) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ (systemVariety P k)) ≤ 1 := by
  by_cases hV : (systemVariety P k).Nonempty
  · exact ringKrullDim_systemVariety_le_one hV hP hk
  · rw [Set.not_nonempty_iff_eq_empty] at hV
    have htop : MvPolynomial.vanishingIdeal ℂ (systemVariety P k) = ⊤ := by
      rw [hV, Ideal.eq_top_iff_one, MvPolynomial.mem_vanishingIdeal_iff]
      intro v hv
      exact hv.elim
    have : Subsingleton
        (MvPolynomial (Fin 4) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ (systemVariety P k)) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le

/-- Lemma 5.1 (`\label{lem071224}`, literal disjunction): when `systemVariety P k` is non-empty,
`NoThreeCollinear P`, and `∀ i, k i ≠ 0`, the Krull dimension of the coordinate ring of
`systemVariety P k` is either `0` or `1`. -/
theorem ringKrullDim_systemVariety_eq_zero_or_one
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hV : (systemVariety P k).Nonempty) (hP : NoThreeCollinear P)
    (hk : ∀ i : Fin 4, k i ≠ 0) :
    ringKrullDim
        (MvPolynomial (Fin 4) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ (systemVariety P k)) = 0 ∨
      ringKrullDim
        (MvPolynomial (Fin 4) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ (systemVariety P k)) = 1 := by
  set R := MvPolynomial (Fin 4) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ (systemVariety P k)
  obtain ⟨v₀, hv₀⟩ := hV
  have : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    have h1 : (1 : MvPolynomial (Fin 4) ℂ) ∈ MvPolynomial.vanishingIdeal ℂ (systemVariety P k) :=
      htop ▸ Submodule.mem_top
    simpa using MvPolynomial.mem_vanishingIdeal_iff.mp h1 v₀ hv₀
  have hnonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim R := ringKrullDim_nonneg_of_nontrivial
  have hle : ringKrullDim R ≤ 1 := ringKrullDim_systemVariety_le_one ⟨v₀, hv₀⟩ hP hk
  cases hd : ringKrullDim R using WithBot.recBotCoe with
  | bot =>
    rw [hd] at hnonneg
    exact absurd hnonneg (by decide)
  | coe d =>
    rw [hd, ← WithBot.coe_one, WithBot.coe_le_coe] at hle
    cases d with
    | top =>
      simp at hle
    | coe n =>
      have hn : n ≤ 1 := by exact_mod_cast hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

/-! ### 4. Subsection 5.1 Lemma 5.3: Branch-zero order and curve-component witness -/

/-- Repaired branch-zero order characterization for Lemma 5.3 (`\label{lemE071224}`): at an affine
place `γ` centered at `η` where `gammaDenomPoly2 T kT` does not vanish at `η` (and `curveGammaDenom`
is non-zero on `f = 0`), `0 < γ.ord (curveGamma f T kT)` holds if and only if
`curveGamma f T kT ≠ 0` and `(1 - k_T ‖T‖²) ‖η - T‖² + ‖T‖² = 0`. -/
theorem ord_curveGamma_pos_iff_of_isPlaceCenteredAtAffine
    (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {T : EuclideanSpace ℝ (Fin 2)} {kT : ℝ} (hden : curveGammaDenom f T kT ≠ 0)
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} {η : Fin 2 → ℂ}
    (hγ : IsPlaceCenteredAtAffine f γ η)
    (hη_den : MvPolynomial.eval η (gammaDenomPoly2 T kT) ≠ 0) :
    0 < γ.ord (curveGamma f T kT) ↔
      curveGamma f T kT ≠ 0 ∧
        MvPolynomial.eval η
          ((1 - MvPolynomial.C ((kT * ‖T‖ ^ 2 : ℝ) : ℂ)) * distSqPoly2 T +
            MvPolynomial.C ((‖T‖ ^ 2 : ℝ) : ℂ)) = 0 := by
  set P : MvPolynomial (Fin 2) ℂ :=
    (1 - MvPolynomial.C ((kT * ‖T‖ ^ 2 : ℝ) : ℂ)) * distSqPoly2 T +
      MvPolynomial.C ((‖T‖ ^ 2 : ℝ) : ℂ)
  have hP_eq : gammaNumerPoly2 T kT = P := by
    rw [gammaNumerPoly2_def, gammaDenomPoly2_def]
    simp only [P, map_mul, Complex.ofReal_mul]
    ring
  have hdiv : curveGamma f T kT = planeCurveEval f P / curveGammaDenom f T kT := by
    rw [curveGamma_eq_div f hden, hP_eq]
  have hord_den : γ.ord (curveGammaDenom f T kT) = 0 :=
    hγ.ord_planeCurveEval_eq_zero_of_eval_ne_zero f hη_den
  constructor
  · intro hpos
    have hgam_ne : curveGamma f T kT ≠ 0 := by
      rintro h0
      rw [h0, γ.ord_zero] at hpos
      exact lt_irrefl 0 hpos
    have hP_ne : planeCurveEval f P ≠ 0 := by
      intro hP0
      apply hgam_ne
      rw [hdiv, hP0, zero_div]
    refine ⟨hgam_ne, (hγ.ord_planeCurveEval_pos_iff f hP_ne).mp ?_⟩
    rwa [hdiv, γ.ord_div hP_ne hden, hord_den, sub_zero] at hpos
  · rintro ⟨hgam_ne, hηP⟩
    have hP_ne : planeCurveEval f P ≠ 0 := by
      intro hP0
      apply hgam_ne
      rw [hdiv, hP0, zero_div]
    rw [hdiv, γ.ord_div hP_ne hden, hord_den, sub_zero]
    exact (hγ.ord_planeCurveEval_pos_iff f hP_ne).mpr hηP

private lemma irreducible_X0 :
    Irreducible (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
  have hdeg : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ).totalDegree = 1 :=
    MvPolynomial.totalDegree_X 0
  rw [irreducible_iff]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hu0 := congr_arg (MvPolynomial.eval (0 : Fin 2 → ℂ))
      (Classical.choose_spec (isUnit_iff_exists_inv.mp hu))
    simp only [map_mul, map_one, MvPolynomial.eval_X, Pi.zero_apply, zero_mul] at hu0
    exact zero_ne_one hu0
  · have hne : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      MvPolynomial.X_ne_zero 0
    have ha : a ≠ 0 := fun h0 ↦ hne (by rw [hab, h0, zero_mul])
    have hb : b ≠ 0 := fun h0 ↦ hne (by rw [hab, h0, mul_zero])
    have hsum : a.totalDegree + b.totalDegree = 1 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain ha hb, ← hab, hdeg]
    rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with hda | hdb
    · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hda
      have hc : a.coeff 0 ≠ 0 := fun hc0 ↦ ha (by rw [hda, hc0, map_zero])
      rw [hda]
      exact Or.inl ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
    · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdb
      have hc : b.coeff 0 ≠ 0 := fun hc0 ↦ hb (by rw [hdb, hc0, map_zero])
      rw [hdb]
      exact Or.inr ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)

private lemma secondExample_vertical_sol_mem {r : ℝ} (hr : 0 < r) :
    let s : ℝ := (5 * r ^ 2 + 8) / (2 * r ^ 2 + 5)
    IsComplexSystemSolution secondExamplePoints secondExampleK
      ![0, (r : ℂ)] ![0, Complex.I * (Real.sqrt s : ℂ)] := by
  intro s
  have hden_pos : 0 < 2 * r ^ 2 + 5 := by positivity
  have hs_pos : 0 < s := by positivity
  have hy2 : (Complex.I * (Real.sqrt s : ℂ)) ^ 2 = -(s : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hs_pos.le]
    ring
  have hs1 : -(s : ℂ) + 1 ≠ 0 := by
    have hlt : 1 < s := (lt_div_iff₀ hden_pos).mpr (by nlinarith)
    have hne : -s + 1 ≠ 0 := by linarith
    exact_mod_cast hne
  have hs4 : -(s : ℂ) + 4 ≠ 0 := by
    have hlt : s < 4 := (div_lt_iff₀ hden_pos).mpr (by nlinarith)
    have hne : -s + 4 ≠ 0 := by linarith
    exact_mod_cast hne
  rw [isComplexSystemSolution_secondExample_vertical_iff]
  · rw [hy2]
    have hrel : 2 * r ^ 2 * (-s) + 5 * (r ^ 2 + (-s)) + 8 = 0 := by
      dsimp [s]
      field_simp [hden_pos.ne']
      ring
    exact_mod_cast hrel
  · exact_mod_cast (by positivity : r ^ 2 + 1 ≠ 0)
  · exact_mod_cast (by positivity : r ^ 2 + 4 ≠ 0)
  · rwa [hy2]
  · rwa [hy2]

private lemma infinite_secondExample_vertical_Y_on_X0 :
    {Y : Fin 2 → ℂ |
      MvPolynomial.eval Y (MvPolynomial.X (0 : Fin 2)) = 0 ∧
        ∃ X, IsComplexSystemSolution secondExamplePoints secondExampleK X Y}.Infinite := by
  let s : ℕ → ℝ := fun n ↦ (5 * ((n : ℝ) + 1) ^ 2 + 8) / (2 * ((n : ℝ) + 1) ^ 2 + 5)
  let Yfam : ℕ → Fin 2 → ℂ := fun n ↦ ![0, Complex.I * (Real.sqrt (s n) : ℂ)]
  have hinj : Function.Injective Yfam := by
    intro m n h
    have h1 : Complex.I * (Real.sqrt (s m) : ℂ) = Complex.I * (Real.sqrt (s n) : ℂ) :=
      congr_fun h 1
    have hsq : (Complex.I * (Real.sqrt (s m) : ℂ)) ^ 2 =
        (Complex.I * (Real.sqrt (s n) : ℂ)) ^ 2 := congr_arg (· ^ 2) h1
    have hsm_pos : 0 < s m := by positivity
    have hsn_pos : 0 < s n := by positivity
    have hsm_eq : (Complex.I * (Real.sqrt (s m) : ℂ)) ^ 2 = -(s m : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hsm_pos.le]; ring
    have hsn_eq : (Complex.I * (Real.sqrt (s n) : ℂ)) ^ 2 = -(s n : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hsn_pos.le]; ring
    rw [hsm_eq, hsn_eq, neg_inj, Complex.ofReal_inj] at hsq
    have hm_pos : 0 < 2 * ((m : ℝ) + 1) ^ 2 + 5 := by positivity
    have hn_pos : 0 < 2 * ((n : ℝ) + 1) ^ 2 + 5 := by positivity
    have hrm : ((m : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) ^ 2 := by
      have hcross : (5 * ((m : ℝ) + 1) ^ 2 + 8) * (2 * ((n : ℝ) + 1) ^ 2 + 5) =
          (5 * ((n : ℝ) + 1) ^ 2 + 8) * (2 * ((m : ℝ) + 1) ^ 2 + 5) :=
        (div_eq_div_iff hm_pos.ne' hn_pos.ne').mp hsq
      linarith
    have hrm' : (m : ℝ) + 1 = (n : ℝ) + 1 := by
      nlinarith [show (0 : ℝ) < (m : ℝ) + 1 by positivity,
        show (0 : ℝ) < (n : ℝ) + 1 by positivity]
    exact Nat.cast_injective (R := ℝ) (by linarith)
  refine Set.infinite_of_injective_forall_mem hinj fun n ↦ ⟨?_, ?_⟩
  · simp only [MvPolynomial.eval_X, Yfam, Matrix.cons_val_zero]
  · exact ⟨![0, (((n : ℝ) + 1 : ℝ) : ℂ)],
      secondExample_vertical_sol_mem (show (0 : ℝ) < (n : ℝ) + 1 by positivity)⟩

private lemma secondExample_sol_at_sqrt_eight_fifths :
    IsComplexSystemSolution secondExamplePoints secondExampleK
      ![0, 0] ![0, Complex.I * Real.sqrt (8 / 5)] := by
  have hy2 : (Complex.I * (Real.sqrt (8 / 5) : ℂ)) ^ 2 = -(8 / 5 : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  rw [isComplexSystemSolution_secondExample_vertical_iff]
  · rw [hy2]; norm_num
  · norm_num
  · norm_num
  · rw [hy2]; norm_num
  · rw [hy2]; norm_num

local instance instFactIrreducibleX0 :
    Fact (Irreducible (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)) :=
  ⟨irreducible_X0⟩

private lemma secondExample_curveGamma_ne_zero_on_X0
    (hden : curveGammaDenom (MvPolynomial.X (0 : Fin 2))
      (secondExamplePoints 0) (secondExampleK 0) ≠ 0) :
    curveGamma (MvPolynomial.X (0 : Fin 2))
      (secondExamplePoints 0) (secondExampleK 0) ≠ 0 := by
  set f : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
  set T := secondExamplePoints 0
  set kT := secondExampleK 0
  intro hgam0
  rw [curveGamma_eq_zero_iff f hden, planeCurveEval_eq_zero_iff_dvd irreducible_X0] at hgam0
  have hev0 := congr_arg (MvPolynomial.eval (0 : Fin 2 → ℂ)) hgam0.choose_spec
  have hT_norm : ‖T‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [T, secondExamplePoints_zero, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hdist0 : complexDistSq 0 (embedRealPlane T) = 1 := by
    rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply]
    simp only [T, secondExamplePoints_zero, Pi.zero_apply, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Pi.zero_apply, eval_distSqPoly2, zero_mul, hT_norm, hdist0] at hev0
  simp only [kT, secondExampleK_zero] at hev0
  norm_num at hev0

/-- Explicit curve-component witness for Subsection 5.1 Lemma 5.3 (`\label{lemE071224}`): on the
irreducible line `f = X₀` (which vanishes on the `Y`-projections of infinitely many vertical
solutions of `secondExample`), at `η = (0, i √(8/5))` (which extends to a complex solution via
`X = (0, 0)`), there is an affine place `γ` centered at `η` where
`curveGamma f (secondExamplePoints 0) (secondExampleK 0)` has strictly positive order. -/
theorem secondExample_curveGamma_zero_witness :
    let f : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
    let η : Fin 2 → ℂ := ![0, Complex.I * Real.sqrt (8 / 5)]
    {Y : Fin 2 → ℂ |
      MvPolynomial.eval Y f = 0 ∧
        ∃ X, IsComplexSystemSolution secondExamplePoints secondExampleK X Y}.Infinite ∧
      (∃ X : Fin 2 → ℂ, IsComplexSystemSolution secondExamplePoints secondExampleK X η) ∧
      ∃ γ : TauCeti.Place ℂ (PlaneCurveFunctionField f),
        IsPlaceCenteredAtAffine f γ η ∧
          0 < γ.ord (curveGamma f (secondExamplePoints 0) (secondExampleK 0)) := by
  intro f η
  have hfη : MvPolynomial.eval η f = 0 := by
    simp only [f, η, MvPolynomial.eval_X, Matrix.cons_val_zero]
  obtain ⟨γ, hγ⟩ := exists_place_isPlaceCenteredAtAffine f hfη
  refine ⟨infinite_secondExample_vertical_Y_on_X0,
    ⟨![0, 0], secondExample_sol_at_sqrt_eight_fifths⟩, γ, hγ, ?_⟩
  set T := secondExamplePoints 0
  set kT := secondExampleK 0
  have hden : curveGammaDenom f T kT ≠ 0 :=
    curveGammaDenom_ne_zero f ⟨![0, 0], η, hfη, secondExample_sol_at_sqrt_eight_fifths⟩ 0
  have hy2 : (Complex.I * (Real.sqrt (8 / 5) : ℂ)) ^ 2 = -(8 / 5 : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hdist_η : complexDistSq η (embedRealPlane T) = -(3 / 5 : ℂ) := by
    rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply]
    simp only [η, T, secondExamplePoints_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.toLp_apply]
    push_cast
    linear_combination hy2
  have hη_den : MvPolynomial.eval η (gammaDenomPoly2 T kT) ≠ 0 := by
    rw [eval_gammaDenomPoly2, hdist_η]
    simp only [kT, secondExampleK_zero]
    norm_num
  rw [ord_curveGamma_pos_iff_of_isPlaceCenteredAtAffine f hden hγ hη_den]
  refine ⟨secondExample_curveGamma_ne_zero_on_X0 hden, ?_⟩
  have hT_norm : ‖T‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [T, secondExamplePoints_zero, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_C, eval_distSqPoly2,
    hT_norm, hdist_η]
  simp only [kT, secondExampleK_zero]
  norm_num

/-! ### 5. Section 6 / Theorem 1.1: Joint standing-hypothesis non-vacuity witness -/

/-- Non-vacuity witness for Main Theorem 1.1 (`\label{main}`): the unit-square configuration
`firstExamplePoints` with `firstExampleK = 11 / 10` satisfies pairwise injectivity,
`NoThreeCollinear`, `NoThreeCirclesCommonPoint`, non-vanishing parameters `∀ i, k i ≠ 0`, and
admits the real solution `(firstExampleXStar, firstExampleYStar)` of System (*). -/
theorem exists_valid_configuration_and_real_solution :
    ∃ (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ)
      (X Y : EuclideanSpace ℝ (Fin 2)),
      Function.Injective P ∧ NoThreeCollinear P ∧ NoThreeCirclesCommonPoint P k ∧
        (∀ i : Fin 4, k i ≠ 0) ∧ IsRealSystemSolution P k X Y :=
  ⟨firstExamplePoints, firstExampleK, firstExampleXStar, firstExampleYStar,
    firstExample_injective, firstExample_noThreeCollinear, firstExample_noThreeCirclesCommonPoint,
    firstExample_k_ne_zero, isRealSystemSolution_firstExample_star⟩

end Papers.arxiv_2506_14773
