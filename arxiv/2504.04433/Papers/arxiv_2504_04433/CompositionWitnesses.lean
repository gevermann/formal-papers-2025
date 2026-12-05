module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motaz Mokatren, "On composition of
   muiltivariable formal power series", arXiv:2504.04433, https://arxiv.org/abs/2504.04433.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2504_04433.CompositionCriterion

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Partial-vs-Joint Composition Example, Non-Vacuity Witness, and Section 3 Counterexamples

This module formalizes the partial-versus-joint multivariate composition example (Remark 18), an
intended-domain joint non-vacuity witness for the binomial-series criterion on non-polynomial
two-variable series with unit inner components, and genuine-carrier counterexamples for the
compiled discrepancies in Theorem 19 of Motaz Mokatren, *On composition of muiltivariable formal
power series* (`arXiv:2504.04433v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04433.remark18Outer`, `Papers.arxiv_2504_04433.mul_remark18Outer`,
  `Papers.arxiv_2504_04433.hasFormalComp_remark18_left`,
  `Papers.arxiv_2504_04433.hasFormalComp_remark18_right`,
  `Papers.arxiv_2504_04433.not_hasFormalComp_remark18_both`:
  diagonal geometric series $(1 - X_0 X_1)^{-1}$ admitting both single-coordinate compositions
  with $1 - X_i$ while failing joint composition with $(1 - X_0, 1 - X_1)$.
- `Papers.arxiv_2504_04433.exists_nonpoly_unit_hasFormalComp`:
  intended-domain non-polynomial unit-inner witness satisfying `HasIndepLeadingExponents`,
  `HasBinomialSeries`, and `HasFormalComp` simultaneously over $\mathbb{R}$.
- `Papers.arxiv_2504_04433.errata_degree_ge_not_coord_ge`,
  `Papers.arxiv_2504_04433.errata_hasFormalComp_not_hasBinomialSeries`:
  genuine-carrier counterexamples for the total-degree vs. coordinatewise inequality and for the
  necessity direction of Theorem 19 without `HasIndepLeadingExponents`.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.04433v1`):

- **Section 3, Remark 18** (`main.tex`, lines 249–255): `remark18Outer`, `remark18Outer_def`,
  `coeff_remark18Outer`, `mul_remark18Outer`, `hasFormalComp_remark18_left`,
  `hasFormalComp_remark18_right`, `not_hasFormalComp_remark18_both`.
- **Section 3, Theorem 19 non-vacuity and errata witnesses** (`main.tex`, lines 257–349):
  `exists_nonpoly_unit_hasFormalComp`, `errata_degree_ge_not_coord_ge`,
  `errata_hasFormalComp_not_hasBinomialSeries`.

## Formalization Notes

- **Total-degree vs. coordinatewise inequality in Theorem 19 (`main.tex`, lines 260–263,
  `arXiv:2504.04433v1`)**:
  Line 263 asserts that $|\alpha| \ge |\beta|$ implies $\alpha_i \ge \beta_i$ for all $i$, which
  fails at $\alpha = (2, 0)$ and $\beta = (0, 1)$ (`errata_degree_ge_not_coord_ge`); lines
  293–327 sum over the rectangular region $\alpha \le \beta$ (`binomialPartialSum`).
- **Leading-exponent independence in the necessity direction of Theorem 19 (`main.tex`,
  lines 257–264 and 329–349, `arXiv:2504.04433v1`)**:
  Line 337 inducts one coordinate at a time via $d_{m_i l_i, m_i}(g_i) = \frac{1}{m_i!}
  g_i[l_i]^{m_i}$, overlooking cancellation when `degLexLe`-leading monomials of
  $g_i - b_\theta^i$ are multiplicatively dependent: for $g_1 = 1 + X_0$, $g_2 = (1 + X_0)^{-1}$,
  and $f = \sum_{m \ge 1} \frac{1}{m(m+1)} X_0^m X_1^m$, $f \circ (g_1, g_2) = 1$ converges while
  the $s = (1, 0)$ binomial partial sums diverge (`errata_hasFormalComp_not_hasBinomialSeries`).
-/

public section

namespace Papers.arxiv_2504_04433

open Filter MvPowerSeries

/-! ### 1. Partial composition vs. joint composition -/

section PartialVsJoint

private noncomputable def fin2Pair (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp] private lemma fin2Pair_zero (a b : ℕ) : fin2Pair a b 0 = a := by simp [fin2Pair]
@[simp] private lemma fin2Pair_one (a b : ℕ) : fin2Pair a b 1 = b := by simp [fin2Pair]

private lemma eq_fin2Pair (α : Fin 2 →₀ ℕ) : α = fin2Pair (α 0) (α 1) := by
  rw [Finsupp.ext_iff, Fin.forall_fin_two]; simp

private lemma fin2_eq_zero_iff {α : Fin 2 →₀ ℕ} : α = 0 ↔ α 0 = 0 ∧ α 1 = 0 := by
  rw [Finsupp.ext_iff, Fin.forall_fin_two]; simp

private lemma fin2Pair_le_iff {a₁ b₁ a₂ b₂ : ℕ} :
    fin2Pair a₁ b₁ ≤ fin2Pair a₂ b₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ := by
  rw [Finsupp.le_def, Fin.forall_fin_two]; simp

private lemma tendsto_fin2Diag_atTop : Tendsto (fun N : ℕ ↦ fin2Pair N N) atTop atTop :=
  tendsto_atTop_atTop.mpr fun β ↦ ⟨max (β 0) (β 1), fun N hN ↦ by
    rw [eq_fin2Pair β, fin2Pair_le_iff]
    exact ⟨(le_max_left _ _).trans hN, (le_max_right _ _).trans hN⟩⟩

private lemma sum_Iic_fin2_diag {M : Type*} [AddCommMonoid M] (β : Fin 2 →₀ ℕ) (F : ℕ → M) :
    (∑ α ∈ Finset.Iic β, if α 0 = α 1 then F (α 0) else 0) =
      ∑ m ∈ Finset.range (min (β 0) (β 1) + 1), F m := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun α _ ↦ α 0) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro α hα
    rw [Finset.mem_filter, Finset.mem_Iic] at hα
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min (hα.1 0) (hα.2 ▸ hα.1 1)))
  · intro α₁ h₁ α₂ h₂ heq
    rw [Finset.mem_filter] at h₁ h₂
    rw [eq_fin2Pair α₁, eq_fin2Pair α₂, ← h₁.2, ← h₂.2, heq]
  · intro m hm
    have hm' : m ≤ min (β 0) (β 1) := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    refine ⟨fin2Pair m m, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, by simp⟩, by simp⟩
    rw [eq_fin2Pair β, fin2Pair_le_iff]
    exact ⟨hm'.trans (min_le_left _ _), hm'.trans (min_le_right _ _)⟩

private lemma X_pow_eq_monomial {σ R : Type*} [CommSemiring R] (i : σ) (k : ℕ) :
    (X i : MvPowerSeries σ R) ^ k = monomial (Finsupp.single i k) 1 := by
  classical
  ext α; simp [coeff_X_pow, coeff_monomial]

private lemma coeff_X_pow_mul_eq_zero_of_lt {σ R : Type*} [CommSemiring R]
    {i : σ} {k : ℕ} {γ : σ →₀ ℕ} (h : γ i < k) (g : MvPowerSeries σ R) :
    coeff γ ((X i : MvPowerSeries σ R) ^ k * g) = 0 := by
  rw [X_pow_eq_monomial, coeff_monomial_mul, ite_eq_right_iff]
  exact fun hle ↦ absurd (hle i) (by simp [not_le.mpr h])

/-- The diagonal geometric formal power series $\sum_{m=0}^\infty X_0^m X_1^m$ in two variables,
representing $(1 - X_0 X_1)^{-1}$. -/
def remark18Outer (R : Type*) [CommRing R] : MvPowerSeries (Fin 2) R :=
  fun α ↦ if α 0 = α 1 then 1 else 0

/-- Definitional formula for `remark18Outer`. -/
theorem remark18Outer_def (R : Type*) [CommRing R] :
    remark18Outer R = fun α ↦ if α 0 = α 1 then 1 else 0 := by rfl

/-- Coefficient of `remark18Outer R` at a multi-index `α`. -/
@[simp, grind =]
theorem coeff_remark18Outer {R : Type*} [CommRing R] (α : Fin 2 →₀ ℕ) :
    coeff α (remark18Outer R) = if α 0 = α 1 then 1 else 0 := by rfl

/-- Multiplicative inverse identity $(1 - X_0 X_1) \cdot \sum_{m=0}^\infty X_0^m X_1^m = 1$. -/
theorem mul_remark18Outer (R : Type*) [CommRing R] :
    (1 - X 0 * X 1 : MvPowerSeries (Fin 2) R) * remark18Outer R = 1 := by
  ext α
  have hX0 : (X 0 : MvPowerSeries (Fin 2) R) = monomial (Finsupp.single 0 1) 1 := by
    simpa using X_pow_eq_monomial (R := R) (0 : Fin 2) 1
  have hX1 : (X 1 : MvPowerSeries (Fin 2) R) = monomial (Finsupp.single 1 1) 1 := by
    simpa using X_pow_eq_monomial (R := R) (1 : Fin 2) 1
  rw [sub_mul, one_mul, mul_assoc, map_sub, hX0, hX1, coeff_monomial_mul, one_mul]
  by_cases h0 : α 0 = 0
  · have hle0 : ¬ Finsupp.single (0 : Fin 2) 1 ≤ α := fun h ↦ by have := h 0; simp [h0] at this
    rw [ite_eq_right_iff.mpr fun h ↦ (hle0 h).elim, sub_zero]
    by_cases h1 : α 1 = 0
    · rw [fin2_eq_zero_iff.mpr ⟨h0, h1⟩]; simp
    · have hα_ne : α ≠ 0 := fun h ↦ h1 (by simp [h])
      simp [h0, Ne.symm h1, coeff_one, hα_ne]
  · have hle0 : Finsupp.single (0 : Fin 2) 1 ≤ α := Finsupp.single_le_iff.mpr (by omega)
    rw [ite_eq_left_iff.mpr fun h ↦ (h hle0).elim, coeff_monomial_mul, one_mul]
    have hα_ne : α ≠ 0 := fun h ↦ h0 (by simp [h])
    let δ : Fin 2 →₀ ℕ := α - Finsupp.single 0 1 - Finsupp.single 1 1
    by_cases h1 : α 1 = 0
    · have hle1 : ¬ Finsupp.single (1 : Fin 2) 1 ≤ α - Finsupp.single 0 1 := fun h ↦ by
        have := h 1; simp [h1] at this
      rw [ite_eq_right_iff.mpr fun h ↦ (hle1 h).elim, sub_zero]
      simp [h0, h1, coeff_one, hα_ne]
    · have hle1 : Finsupp.single (1 : Fin 2) 1 ≤ α - Finsupp.single 0 1 :=
        Finsupp.single_le_iff.mpr (by simp; omega)
      rw [ite_eq_left_iff.mpr fun h ↦ (h hle1).elim, coeff_remark18Outer, coeff_remark18Outer]
      have heq_sub : (δ 0 = δ 1) ↔ α 0 = α 1 := by simp [δ]; omega
      change (if α 0 = α 1 then (1 : R) else 0) - (if δ 0 = δ 1 then 1 else 0) = coeff α 1
      simp [heq_sub, coeff_one, hα_ne]

private lemma hasFormalComp_remark18_coord {R : Type*} [CommRing R] [TopologicalSpace R]
    (i : Fin 2) (G : Fin 2 → MvPowerSeries (Fin 2) R)
    (hmon : ∀ α : Fin 2 →₀ ℕ, ∃ g, fpsMonomial G α = X i ^ α i * g) :
    HasFormalComp (remark18Outer R) G := by
  rw [hasFormalComp_iff]
  intro γ
  let β₀ : Fin 2 →₀ ℕ := fin2Pair (γ i) (γ i)
  refine ⟨coeff γ (formalCompPartialSum (remark18Outer R) G β₀),
    tendsto_atTop_of_eventually_const (i₀ := β₀) fun β hβ ↦ ?_⟩
  rw [coeff_formalCompPartialSum, coeff_formalCompPartialSum]
  refine (Finset.sum_subset (Finset.Iic_subset_Iic.mpr hβ) fun α _ hα ↦ ?_).symm
  by_cases hdiag : α 0 = α 1
  · have hlt : γ i < α i := by
      by_contra! hle
      have hαi : α 0 ≤ γ i ∧ α 1 ≤ γ i := by
        fin_cases i <;> simp_all
      exact hα (Finset.mem_Iic.mpr ((eq_fin2Pair α).symm ▸ fin2Pair_le_iff.mpr hαi))
    rcases hmon α with ⟨g, hg⟩
    rw [hg, coeff_X_pow_mul_eq_zero_of_lt hlt, mul_zero]
  · simp [hdiag]

/-- Partial composition in the first variable: `remark18Outer R` admits formal composition with
`![1 - X 0, X 1]`. -/
theorem hasFormalComp_remark18_left {R : Type*} [CommRing R] [TopologicalSpace R] :
    HasFormalComp (remark18Outer R) (![1 - X 0, X 1] : Fin 2 → MvPowerSeries (Fin 2) R) :=
  hasFormalComp_remark18_coord 1 _ fun α ↦ ⟨(1 - X 0) ^ α 0, by
    rw [fpsMonomial_eq_prod, Fin.prod_univ_two, mul_comm]; rfl⟩

/-- Partial composition in the second variable: `remark18Outer R` admits formal composition with
`![X 0, 1 - X 1]`. -/
theorem hasFormalComp_remark18_right {R : Type*} [CommRing R] [TopologicalSpace R] :
    HasFormalComp (remark18Outer R) (![X 0, 1 - X 1] : Fin 2 → MvPowerSeries (Fin 2) R) :=
  hasFormalComp_remark18_coord 0 _ fun α ↦ ⟨(1 - X 1) ^ α 1, by
    rw [fpsMonomial_eq_prod, Fin.prod_univ_two]; rfl⟩

/-- Joint composition failure: over any nontrivial Hausdorff topological additive group ring `R`,
`remark18Outer R` does not admit formal composition with `![1 - X 0, 1 - X 1]`. -/
theorem not_hasFormalComp_remark18_both {R : Type*} [CommRing R] [Nontrivial R]
    [TopologicalSpace R] [IsTopologicalAddGroup R] [T2Space R] :
    ¬ HasFormalComp (remark18Outer R)
      (![1 - X 0, 1 - X 1] : Fin 2 → MvPowerSeries (Fin 2) R) := by
  intro hcomp
  let G : Fin 2 → MvPowerSeries (Fin 2) R := ![1 - X 0, 1 - X 1]
  rcases hasFormalComp_iff.mp hcomp 0 with ⟨c, hc⟩
  have hdiag_val : ∀ N : ℕ,
      coeff 0 (formalCompPartialSum (remark18Outer R) G (fin2Pair N N)) = (N + 1 : R) :=
    fun N ↦ by
      rw [coeff_formalCompPartialSum]
      have hconst : ∀ α : Fin 2 →₀ ℕ, coeff 0 (fpsMonomial G α) = 1 := fun α ↦ by
        rw [coeff_zero_eq_constantCoeff, fpsMonomial_eq_prod, Fin.prod_univ_two]; simp [G]
      simp_rw [hconst, mul_one, coeff_remark18Outer]
      rw [sum_Iic_fin2_diag (fin2Pair N N) (fun _ ↦ (1 : R))]; simp
  have ht : Tendsto (fun N : ℕ ↦ (N + 1 : R)) atTop (nhds c) :=
    (hc.comp tendsto_fin2Diag_atTop).congr fun N ↦ hdiag_val N
  have ht_shift : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) + 1 : R)) atTop (nhds c) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have ht_one : Tendsto (fun _ : ℕ ↦ (1 : R)) atTop (nhds 0) := by
    simpa only [sub_self] using (ht_shift.sub ht).congr fun N ↦ by push_cast; ring
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht_one)

end PartialVsJoint

/-! ### 2. Intended-domain non-vacuity witness and compiled errata counterexamples -/

section NonVacuityAndErrata

private lemma sum_Iic_fin2_mul {R : Type*} [CommSemiring R] (β : Fin 2 →₀ ℕ) (F₀ F₁ : ℕ → R) :
    (∑ α ∈ Finset.Iic β, F₀ (α 0) * F₁ (α 1)) =
      (∑ m₀ ∈ Finset.range (β 0 + 1), F₀ m₀) * (∑ m₁ ∈ Finset.range (β 1 + 1), F₁ m₁) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun α _ ↦ (α 0, α 1)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro α hα
    rw [Finset.mem_Iic] at hα
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hα 0)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hα 1))⟩
  · intro α₁ _ α₂ _ h
    rw [eq_fin2Pair α₁, eq_fin2Pair α₂, (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  · rintro ⟨m₀, m₁⟩ hm
    obtain ⟨hm₀, hm₁⟩ := Finset.mem_product.mp hm
    refine ⟨fin2Pair m₀ m₁, Finset.mem_Iic.mpr ?_, by simp⟩
    rw [eq_fin2Pair β, fin2Pair_le_iff]
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hm₀),
      Nat.le_of_lt_succ (Finset.mem_range.mp hm₁)⟩

/-- Intended-domain joint non-vacuity witness on $\mathbb{R}\llbracket X_0, X_1 \rrbracket$: a
genuinely non-polynomial outer series $f = \sum_\alpha (1/3)^{\alpha_0 + \alpha_1} X^\alpha$ and
unit inner tuple $G = (1 + X_0, 1 + X_1)$ simultaneously satisfying `HasIndepLeadingExponents G`,
`HasBinomialSeries f G`, and `HasFormalComp f G`. -/
theorem exists_nonpoly_unit_hasFormalComp :
    ∃ (f : MvPowerSeries (Fin 2) ℝ) (G : Fin 2 → MvPowerSeries (Fin 2) ℝ),
      (¬ ∃ p : MvPolynomial (Fin 2) ℝ, (p : MvPowerSeries (Fin 2) ℝ) = f) ∧
        (∀ i, IsUnit (G i)) ∧
        HasIndepLeadingExponents G ∧
        HasBinomialSeries f G ∧
        HasFormalComp f G := by
  let f : MvPowerSeries (Fin 2) ℝ := fun α ↦ ((1 : ℝ) / 3) ^ (α 0 + α 1)
  let G : Fin 2 → MvPowerSeries (Fin 2) ℝ := ![1 + X 0, 1 + X 1]
  have hf_coeff : ∀ α : Fin 2 →₀ ℕ, coeff α f = ((1 : ℝ) / 3) ^ (α 0 + α 1) := fun _ ↦ rfl
  have hnonpoly : ¬ ∃ p : MvPolynomial (Fin 2) ℝ, (p : MvPowerSeries (Fin 2) ℝ) = f := by
    rintro ⟨p, hp⟩
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 ((p.support.sup id) 0 + 1)
    have hnot : α ∉ p.support := fun hmem ↦ by
      have hle := Finset.le_sup (f := id) hmem 0; simp [α] at hle
    have hp0 : coeff α (p : MvPowerSeries (Fin 2) ℝ) = 0 := by
      rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hnot]
    exact pow_ne_zero (α 0 + α 1) (by norm_num : ((1 : ℝ) / 3) ≠ 0) (hf_coeff α ▸ hp ▸ hp0)
  have hunit : ∀ i : Fin 2, IsUnit (G i) := by
    rw [Fin.forall_fin_two]
    exact ⟨isUnit_fps_iff.mpr (by simp [G]), isUnit_fps_iff.mpr (by simp [G])⟩
  have hindep : HasIndepLeadingExponents G := by
    refine hasIndepLeadingExponents_of_coord_leading (fun _ ↦ 1) (fun _ ↦ le_rfl) ?_ ?_
    · rw [Fin.forall_fin_two]
      exact ⟨by simp [G, coeff_one], by simp [G, coeff_one]⟩
    · intro i α hα0 hαc
      fin_cases i
      · simp only [Fin.zero_eta, G, Matrix.cons_val_zero, map_add, coeff_one, hα0,
          ↓reduceIte, zero_add, coeff_X] at hαc
        have hαeq : α = Finsupp.single 0 1 := by by_contra hne; simp [hne] at hαc
        exact hαeq ▸ degLexLe_refl _
      · simp only [Fin.mk_one, G, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add,
          coeff_one, hα0, ↓reduceIte, zero_add, coeff_X] at hαc
        have hαeq : α = Finsupp.single 1 1 := by by_contra hne; simp [hne] at hαc
        exact hαeq ▸ degLexLe_refl _
  have h1d : ∀ k : ℕ, ∃ c : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (m.choose k : ℝ) * ((1 : ℝ) / 3) ^ m)
        atTop (nhds c) := fun k ↦ by
    have hgeom : Summable (fun n : ℕ ↦ ((n + k).choose k : ℝ) * ((1 : ℝ) / 3) ^ n) :=
      summable_choose_mul_geometric_of_norm_lt_one k (by norm_num)
    have hshift : Summable (fun n : ℕ ↦ ((n + k).choose k : ℝ) * ((1 : ℝ) / 3) ^ (n + k)) :=
      (hgeom.mul_left (((1 : ℝ) / 3) ^ k)).congr fun n ↦ by rw [pow_add]; ring
    have hsum := (_root_.summable_nat_add_iff
      (f := fun m : ℕ ↦ (m.choose k : ℝ) * ((1 : ℝ) / 3) ^ m) k).mp hshift
    exact ⟨_, hsum.hasSum.tendsto_sum_nat⟩
  have hbinom : HasBinomialSeries f G := by
    rw [hasBinomialSeries_iff]
    intro s
    rcases h1d (s 0) with ⟨c₀, hc₀⟩
    rcases h1d (s 1) with ⟨c₁, hc₁⟩
    have hproj : ∀ i : Fin 2, Tendsto (fun β : Fin 2 →₀ ℕ ↦ β i + 1) atTop atTop := fun i ↦
      tendsto_atTop_atTop.mpr fun N ↦
        ⟨Finsupp.single i N, fun β hβ ↦ by have := hβ i; simp at this; omega⟩
    refine ⟨c₀ * c₁, ((hc₀.comp (hproj 0)).mul (hc₁.comp (hproj 1))).congr fun β ↦ ?_⟩
    simp only [Function.comp_def, binomialPartialSum_def]
    rw [← sum_Iic_fin2_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fin.prod_univ_two, hf_coeff, pow_add]; simp [G]; ring
  exact ⟨f, G, hnonpoly, hunit, hindep, hbinom, hasFormalComp_of_hasBinomialSeries hbinom⟩

/-- Counterexample to the claim that $|\beta| \le |\alpha|$ implies $\beta \le \alpha$
coordinatewise on $\mathbb{N}_0^2$: $\alpha = (2, 0)$ and $\beta = (0, 1)$ satisfy
$|\beta| = 1 \le 2 = |\alpha|$ while $\beta \not\le \alpha$. -/
theorem errata_degree_ge_not_coord_ge :
    ∃ α β : Fin 2 →₀ ℕ, β.degree ≤ α.degree ∧ ¬ (β ≤ α) :=
  ⟨Finsupp.single 0 2, Finsupp.single 1 1, by simp, fun hle ↦ by have := hle 1; simp at this⟩

private noncomputable def errataG1 : MvPowerSeries (Fin 2) ℝ := 1 + X 0
private def errataG2 : MvPowerSeries (Fin 2) ℝ := fun α ↦ if α 1 = 0 then (-1 : ℝ) ^ α 0 else 0
private noncomputable def errataF : MvPowerSeries (Fin 2) ℝ :=
  fun α ↦ if α 0 = α 1 ∧ 1 ≤ α 0 then (1 : ℝ) / ((α 0 : ℝ) * (α 0 + 1)) else 0

private lemma errataG1_mul_errataG2 : errataG1 * errataG2 = 1 := by
  ext α
  have hX0 : (X 0 : MvPowerSeries (Fin 2) ℝ) = monomial (Finsupp.single 0 1) 1 := by
    simpa using X_pow_eq_monomial (R := ℝ) (0 : Fin 2) 1
  rw [errataG1, add_mul, one_mul, map_add, hX0, coeff_monomial_mul, one_mul]
  let δ : Fin 2 →₀ ℕ := α - Finsupp.single 0 1
  change (if α 1 = 0 then (-1 : ℝ) ^ α 0 else 0) +
      (if Finsupp.single 0 1 ≤ α then (if δ 1 = 0 then (-1 : ℝ) ^ (δ 0) else 0) else 0) =
    coeff α 1
  by_cases h1 : α 1 = 0
  · by_cases h0 : α 0 = 0
    · have hle : ¬ Finsupp.single (0 : Fin 2) 1 ≤ α := fun h ↦ by have := h 0; simp [h0] at this
      have hα0 : α = 0 := by rw [eq_fin2Pair α, h0, h1, Finsupp.ext_iff, Fin.forall_fin_two]; simp
      rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim, hα0]; simp
    · have hle : Finsupp.single (0 : Fin 2) 1 ≤ α := Finsupp.single_le_iff.mpr (by omega)
      have hα_ne : α ≠ 0 := fun h ↦ h0 (by simp [h])
      obtain ⟨k, hk⟩ : ∃ k : ℕ, α 0 = k + 1 := ⟨α 0 - 1, by omega⟩
      have hδ1 : δ 1 = 0 := by simp [δ, h1]
      have hδ0 : δ 0 = k := by simp [δ, hk]
      simp [h1, hle, hδ1, hδ0, hk, pow_succ, coeff_one, hα_ne]
  · have hα_ne : α ≠ 0 := fun h ↦ h1 (by simp [h])
    have hδ1 : δ 1 ≠ 0 := by simp [δ, h1]
    simp [h1, hδ1, coeff_one, hα_ne]

private lemma sum_telescope_Icc (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) * (m + 1))) = 1 - 1 / ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast
    have h1 : (M : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (M : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp; ring

/-- Genuine-carrier counterexample on $\mathbb{R}\llbracket X_0, X_1 \rrbracket$ to the necessity
direction of the binomial-series criterion without `HasIndepLeadingExponents`: $g_1 = 1 + X_0$ and
$g_2 = (1 + X_0)^{-1}$ are both non-constant with $g_1 g_2 = 1$, and
$f = \sum_{m \ge 1} \frac{1}{m(m+1)} X_0^m X_1^m$ satisfies `HasFormalComp f ![g₁, g₂]` and
`formalComp f ![g₁, g₂] = 1` while failing `HasBinomialSeries f ![g₁, g₂]`. -/
theorem errata_hasFormalComp_not_hasBinomialSeries :
    ∃ (f g₁ g₂ : MvPowerSeries (Fin 2) ℝ),
      g₁ * g₂ = 1 ∧
        IsNonconstantFps g₁ ∧
        IsNonconstantFps g₂ ∧
        HasFormalComp f ![g₁, g₂] ∧
        formalComp f ![g₁, g₂] = 1 ∧
        ¬ HasBinomialSeries f ![g₁, g₂] := by
  have hnc1 : IsNonconstantFps errataG1 :=
    isNonconstantFps_iff.mpr ⟨Finsupp.single 0 1, by simp, by simp [errataG1, coeff_one]⟩
  have hnc2 : IsNonconstantFps errataG2 :=
    isNonconstantFps_iff.mpr ⟨Finsupp.single 0 1, by simp, by
      change (if (Finsupp.single (0 : Fin 2) 1) 1 = 0 then
        (-1 : ℝ) ^ ((Finsupp.single (0 : Fin 2) 1) 0) else 0) ≠ 0; simp⟩
  have hpart : ∀ β : Fin 2 →₀ ℕ,
      formalCompPartialSum errataF ![errataG1, errataG2] β =
        C (1 - 1 / (((min (β 0) (β 1) : ℕ) : ℝ) + 1)) := fun β ↦ by
    rw [formalCompPartialSum_def]
    let termF : ℕ → MvPowerSeries (Fin 2) ℝ := fun m ↦
      if 1 ≤ m then C ((1 : ℝ) / ((m : ℝ) * (m + 1))) else 0
    have hterm : ∀ α : Fin 2 →₀ ℕ,
        C (coeff α errataF) * fpsMonomial ![errataG1, errataG2] α =
          if α 0 = α 1 then termF (α 0) else 0 := fun α ↦ by
      have hcf : coeff α errataF =
          if α 0 = α 1 ∧ 1 ≤ α 0 then (1 : ℝ) / ((α 0 : ℝ) * (α 0 + 1)) else 0 := rfl
      rw [hcf]
      by_cases hdiag : α 0 = α 1
      · by_cases hpos : 1 ≤ α 0
        · have hmon : fpsMonomial ![errataG1, errataG2] α = 1 := by
            rw [fpsMonomial_eq_prod, Fin.prod_univ_two]
            change errataG1 ^ α 0 * errataG2 ^ α 1 = 1
            rw [← hdiag, ← mul_pow, errataG1_mul_errataG2, one_pow]
          rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hdiag, hpos⟩).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hdiag).elim, hmon, mul_one]
          simp [termF, hpos]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hpos h.2).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hdiag).elim]
          simp [termF, hpos]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hdiag h.1).elim,
          ite_eq_right_iff.mpr fun h ↦ (hdiag h).elim, map_zero, zero_mul]
    simp_rw [hterm]
    rw [sum_Iic_fin2_diag β termF]
    have hsplit : Finset.range (min (β 0) (β 1) + 1) =
        insert 0 (Finset.Icc 1 (min (β 0) (β 1))) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), show termF 0 = 0 by simp [termF], zero_add]
    have hIcc : ∑ m ∈ Finset.Icc 1 (min (β 0) (β 1)), termF m =
        ∑ m ∈ Finset.Icc 1 (min (β 0) (β 1)), C ((1 : ℝ) / ((m : ℝ) * (m + 1))) :=
      Finset.sum_congr rfl fun m hm ↦ by simp [termF, (Finset.mem_Icc.mp hm).1]
    rw [hIcc, ← map_sum, sum_telescope_Icc]
  have ht_all : ∀ γ : Fin 2 →₀ ℕ,
      Tendsto (fun β : Fin 2 →₀ ℕ ↦
        coeff γ (formalCompPartialSum errataF ![errataG1, errataG2] β))
        atTop (nhds (coeff γ (1 : MvPowerSeries (Fin 2) ℝ))) := fun γ ↦ by
    simp_rw [hpart]
    by_cases hγ : γ = 0
    · subst hγ
      simp only [coeff_zero_C, coeff_zero_one]
      have hmin : Tendsto (fun β : Fin 2 →₀ ℕ ↦ min (β 0) (β 1) + 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N ↦
          ⟨fin2Pair N N, fun β hβ ↦ by have := hβ 0; have := hβ 1; simp at *; omega⟩
      have hdiv0 : Tendsto (fun β : Fin 2 →₀ ℕ ↦ (1 : ℝ) / (((min (β 0) (β 1) : ℕ) : ℝ) + 1))
          atTop (nhds 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hmin).congr fun β ↦ by simp
      simpa using tendsto_const_nhds.sub hdiv0
    · rw [coeff_one, ite_eq_right_iff.mpr fun h ↦ (hγ h).elim]
      simpa only [coeff_C_of_ne_zero hγ] using tendsto_const_nhds
  have hnot_binom : ¬ HasBinomialSeries errataF ![errataG1, errataG2] := by
    intro hb
    rcases hasBinomialSeries_iff.mp hb (Finsupp.single 0 1) with ⟨c, hc⟩
    let termH : ℕ → ℝ := fun m ↦ if 1 ≤ m then ((m + 1 : ℕ) : ℝ)⁻¹ else 0
    have hdiag_eq : ∀ N : ℕ,
        binomialPartialSum errataF ![errataG1, errataG2] (Finsupp.single 0 1) (fin2Pair N N) =
          ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ)⁻¹ := fun N ↦ by
      rw [binomialPartialSum_def]
      have hcc0 : constantCoeff errataG1 = 1 := by simp [errataG1]
      have hcc1 : constantCoeff errataG2 = 1 := by
        change (if (0 : Fin 2 →₀ ℕ) 1 = 0 then (-1 : ℝ) ^ ((0 : Fin 2 →₀ ℕ) 0) else 0) = 1; simp
      have hterm : ∀ α : Fin 2 →₀ ℕ,
          (∏ i : Fin 2, ((α i).choose ((Finsupp.single (0 : Fin 2) 1) i) : ℝ) *
            constantCoeff (![errataG1, errataG2] i) ^ (α i - (Finsupp.single 0 1) i)) *
              coeff α errataF = if α 0 = α 1 then termH (α 0) else 0 := fun α ↦ by
        rw [Fin.prod_univ_two]
        have hcf : coeff α errataF =
            if α 0 = α 1 ∧ 1 ≤ α 0 then (1 : ℝ) / ((α 0 : ℝ) * (α 0 + 1)) else 0 := rfl
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hcc0, hcc1, one_pow, mul_one, Finsupp.single_eq_same,
          show (Finsupp.single (0 : Fin 2) 1) 1 = 0 by simp, Nat.choose_one_right,
          Nat.choose_zero_right, Nat.cast_one, hcf]
        by_cases hdiag : α 0 = α 1
        · by_cases hpos : 1 ≤ α 0
          · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hdiag, hpos⟩).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hdiag).elim]
            simp only [termH, hpos, ↓reduceIte, Nat.cast_add, Nat.cast_one]
            have hne0 : (α 0 : ℝ) ≠ 0 := by positivity
            have hne1 : (α 0 : ℝ) + 1 ≠ 0 := by positivity
            field_simp
          · rw [ite_eq_right_iff.mpr fun h ↦ (hpos h.2).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hdiag).elim, mul_zero]
            simp [termH, hpos]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hdiag h.1).elim,
            ite_eq_right_iff.mpr fun h ↦ (hdiag h).elim, mul_zero]
      simp_rw [hterm]
      rw [sum_Iic_fin2_diag (fin2Pair N N) termH, fin2Pair_zero, fin2Pair_one, min_self]
      induction N with
      | zero => simp [termH]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        simp [termH, add_assoc]
        norm_num
    have ht_harm : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ)⁻¹)
        atTop (nhds c) :=
      (hc.comp tendsto_fin2Diag_atTop).congr fun N ↦ hdiag_eq N
    have hnot_sum : ¬ Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)⁻¹) := fun hs ↦
      Real.not_summable_natCast_inv ((_root_.summable_nat_add_iff 2).mp hs)
    have ht_top :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k : ℕ ↦ by positivity).mp hnot_sum
    rcases ((ht_harm.eventually (Iio_mem_nhds (lt_add_one c))).and
      (ht_top.eventually (mem_atTop (c + 1)))).exists with ⟨_, hlt, hge⟩
    linarith
  exact ⟨errataF, errataG1, errataG2, errataG1_mul_errataG2, hnc1, hnc2,
    hasFormalComp_iff.mpr fun γ ↦ ⟨coeff γ 1, ht_all γ⟩, formalComp_eq_of_tendsto ht_all,
    hnot_binom⟩

end NonVacuityAndErrata

end Papers.arxiv_2504_04433
