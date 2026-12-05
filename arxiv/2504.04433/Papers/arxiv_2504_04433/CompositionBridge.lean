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

public import Papers.arxiv_2504_04433.CompositionDefs

/-!
# Formal Composition Bridges and Binomial Partial-Sum Expansion

This module establishes the structural bridges for `formalComp` and `formalVecComp` (coordinate
identities, constants, evaluation at the zero vector, univariate identification, polynomial
evaluation via `MvPolynomial.aeval`, compatibility with `MvPowerSeries.subst` / `substComp`, and
the exact binomial partial-sum expansion) supporting Sections 3 and 4 of Motaz Mokatren,
*On composition of muiltivariable formal power series* (`arXiv:2504.04433v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2504_04433.formalComp_X_left`, `Papers.arxiv_2504_04433.formalComp_X_right`,
  `Papers.arxiv_2504_04433.formalComp_C`, `Papers.arxiv_2504_04433.formalComp_zero_right`:
  coordinate, constant, and zero-tuple composition laws.
- `Papers.arxiv_2504_04433.hasFormalComp_finOne_iff_hasUniFormalComp`,
  `Papers.arxiv_2504_04433.formalComp_finOne_eq_uniFormalComp`,
  `Papers.arxiv_2504_04433.formalComp_coe_mvPolynomial`,
  `Papers.arxiv_2504_04433.formalComp_eq_subst_of_hasSubst`,
  `Papers.arxiv_2504_04433.formalVecComp_eq_substComp_of_constantCoeff_zero`:
  compatibility with univariate formal composition, polynomial `aeval`, and algebraic substitution.
- `Papers.arxiv_2504_04433.binomialPartialSum`, `Papers.arxiv_2504_04433.HasBinomialSeries`,
  `Papers.arxiv_2504_04433.coeff_fpsMonomial_eq_sum_hatAlphaLe`,
  `Papers.arxiv_2504_04433.coeff_formalCompPartialSum_eq_sum_binomialPartialSum`:
  binomial partial sums $S_s(f, G, \beta)$ and exact expansion of rectangular partial-sum
  coefficients.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.04433v1`):

- **Section 2, identity convention $I = (x_1, \ldots, x_n)$ and Section 3, Definitions 16–17**
  (`main.tex`, lines 217, 235–248):
  `formalComp_X_left`, `formalVecComp_X_left`, `formalComp_X_right`, `formalVecComp_X_right`,
  `formalComp_C`, `formalComp_zero_right`, `errata_formalComp_zero_zero_ne_one`,
  `hasFormalComp_finOne_iff_hasUniFormalComp`, `formalComp_finOne_eq_uniFormalComp`,
  `formalComp_coe_mvPolynomial`, `formalComp_eq_subst_of_hasSubst`,
  `formalComp_eq_subst_of_constantCoeff_zero`, `formalVecComp_eq_substComp_of_constantCoeff_zero`.
- **Section 3, Binomial partial-sum expansion (`\label{comp}` and `\label{eq:lim2}`)** (`main.tex`,
  lines 260–263, 291–327):
  `binomialPartialSum`, `binomialPartialSum_def`, `HasBinomialSeries`, `hasBinomialSeries_def`,
  `hasBinomialSeries_iff`, `coeff_fpsMonomial_eq_sum_hatAlphaLe`,
  `coeff_formalCompPartialSum_eq_sum_binomialPartialSum`.

## Formalization Notes

- **Zero-vector composition formula (`main.tex`, lines 239–241, `arXiv:2504.04433v1`)**:
  Evaluating $\sum_\alpha a_\alpha G^\alpha$ at $G = \theta = (0, \ldots, 0)$ yields $a_\theta$
  (`formalComp_zero_right`), whereas line 241 writes $f \circ \theta = 1$ (for $f = 0$,
  $0 \circ \theta = 0 \neq 1$; see `errata_formalComp_zero_zero_ne_one` and
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2504_04433

open Filter MvPowerSeries

/-! ### 1. Coordinate, constant, zero, univariate, and polynomial bridges -/

section BasicBridges

variable {n : ℕ} {σ R : Type*} [CommSemiring R]

private lemma coeff_formalCompPartialSum_X (i : Fin n) (G : Fin n → MvPowerSeries σ R)
    {β : Fin n →₀ ℕ} (hβ : Finsupp.single i 1 ≤ β) (γ : σ →₀ ℕ) :
    coeff γ (formalCompPartialSum (X i) G β) = coeff γ (G i) := by
  rw [coeff_formalCompPartialSum, Finset.sum_eq_single (Finsupp.single i 1)]
  · simp
  · intro α _ hne
    simp [coeff_X, hne]
  · intro hmem
    exact (hmem (Finset.mem_Iic.mpr hβ)).elim

/-- Every coordinate variable $X_i$ admits formal composition with an arbitrary tuple $G$. -/
theorem hasFormalComp_X [TopologicalSpace R] (i : Fin n) (G : Fin n → MvPowerSeries σ R) :
    HasFormalComp (X i) G :=
  hasFormalComp_iff.mpr fun γ ↦
    ⟨coeff γ (G i), tendsto_atTop_of_eventually_const fun _ hβ ↦
      coeff_formalCompPartialSum_X i G hβ γ⟩

/-- Composing coordinate variable $X_i$ on the left with $G$ yields $G_i$. -/
@[simp]
theorem formalComp_X_left [TopologicalSpace R] [T2Space R]
    (i : Fin n) (G : Fin n → MvPowerSeries σ R) :
    formalComp (X i) G = G i :=
  formalComp_eq_of_tendsto fun γ ↦
    tendsto_atTop_of_eventually_const fun _ hβ ↦ coeff_formalCompPartialSum_X i G hβ γ

/-- Left identity law $I \circ G = G$ for the coordinate vector $I = (X_1, \ldots, X_n)$. -/
@[simp]
theorem formalVecComp_X_left [TopologicalSpace R] [T2Space R]
    (G : Fin n → MvPowerSeries σ R) :
    formalVecComp X G = G := by
  ext i γ
  simp

private lemma coeff_formalCompPartialSum_X_right (f : MvPowerSeries (Fin n) R)
    {γ β : Fin n →₀ ℕ} (hβ : γ ≤ β) :
    coeff γ (formalCompPartialSum f X β) = coeff γ f := by
  rw [coeff_formalCompPartialSum, Finset.sum_eq_single γ]
  · simp [fpsMonomial_X]
  · intro α _ hne
    simp [fpsMonomial_X, coeff_monomial, hne.symm]
  · intro hmem
    exact (hmem (Finset.mem_Iic.mpr hβ)).elim

/-- Every formal power series $f$ admits formal composition on the right with the identity
coordinate vector $X = (X_1, \ldots, X_n)$. -/
theorem hasFormalComp_X_right [TopologicalSpace R] (f : MvPowerSeries (Fin n) R) :
    HasFormalComp f X :=
  hasFormalComp_iff.mpr fun γ ↦
    ⟨coeff γ f, tendsto_atTop_of_eventually_const fun _ hβ ↦
      coeff_formalCompPartialSum_X_right f hβ⟩

/-- Right identity law $f \circ I = f$ for the coordinate vector $I = (X_1, \ldots, X_n)$. -/
@[simp]
theorem formalComp_X_right [TopologicalSpace R] [T2Space R] (f : MvPowerSeries (Fin n) R) :
    formalComp f X = f :=
  formalComp_eq_of_tendsto fun _ ↦
    tendsto_atTop_of_eventually_const fun _ hβ ↦ coeff_formalCompPartialSum_X_right f hβ

/-- Right identity law $F \circ I = F$ for vector formal composition. -/
@[simp]
theorem formalVecComp_X_right {ι : Type*} [TopologicalSpace R] [T2Space R]
    (F : ι → MvPowerSeries (Fin n) R) :
    formalVecComp F X = F := by
  ext i γ
  simp

/-- Every partial sum of a constant outer series `C r` equals `C r`. -/
@[simp]
theorem formalCompPartialSum_C (r : R) (G : Fin n → MvPowerSeries σ R) (β : Fin n →₀ ℕ) :
    formalCompPartialSum (C r) G β = C r := by
  rw [formalCompPartialSum_def, Finset.sum_eq_single 0]
  · simp
  · intro α _ hne
    simp [coeff_C, hne]
  · intro hmem
    exact (hmem (Finset.mem_Iic.mpr (fun _ ↦ Nat.zero_le _))).elim

/-- Every constant power series `C r` admits formal composition with any tuple `G`. -/
theorem hasFormalComp_C [TopologicalSpace R] (r : R) (G : Fin n → MvPowerSeries σ R) :
    HasFormalComp (C r) G :=
  hasFormalComp_iff.mpr fun γ ↦
    ⟨coeff γ (C r), by simpa using tendsto_const_nhds⟩

/-- Composing a constant power series `C r` on the left with `G` yields `C r`. -/
@[simp]
theorem formalComp_C [TopologicalSpace R] [T2Space R] (r : R)
    (G : Fin n → MvPowerSeries σ R) :
    formalComp (C r) G = C r :=
  formalComp_eq_of_tendsto fun _ ↦ by simp

/-- Every partial sum of $f \circ 0$ equals the constant series `C (constantCoeff f)`. -/
@[simp]
theorem formalCompPartialSum_zero_right (f : MvPowerSeries (Fin n) R) (β : Fin n →₀ ℕ) :
    formalCompPartialSum f (0 : Fin n → MvPowerSeries σ R) β = C (constantCoeff f) := by
  rw [formalCompPartialSum_def, Finset.sum_eq_single 0]
  · simp
  · intro α _ hne
    obtain ⟨i, hi⟩ : ∃ i : Fin n, α i ≠ 0 := by
      by_contra! hc
      exact hne (Finsupp.ext hc)
    have hpow : fpsMonomial (0 : Fin n → MvPowerSeries σ R) α = 0 := by
      rw [fpsMonomial_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])
    simp [hpow]
  · intro hmem
    exact (hmem (Finset.mem_Iic.mpr (fun _ ↦ Nat.zero_le _))).elim

/-- Every formal power series $f$ admits formal composition with the zero tuple $0$. -/
theorem hasFormalComp_zero [TopologicalSpace R] (f : MvPowerSeries (Fin n) R) :
    HasFormalComp f (0 : Fin n → MvPowerSeries σ R) :=
  hasFormalComp_iff.mpr fun γ ↦
    ⟨coeff γ (C (constantCoeff f)), by simpa using tendsto_const_nhds⟩

/-- Composing any formal power series $f$ with the zero tuple $0$ yields `C (constantCoeff f)`. -/
@[simp]
theorem formalComp_zero_right [TopologicalSpace R] [T2Space R] (f : MvPowerSeries (Fin n) R) :
    formalComp f (0 : Fin n → MvPowerSeries σ R) = C (constantCoeff f) :=
  formalComp_eq_of_tendsto fun _ ↦ by simp

/-- Discrepancy witness for the zero-vector convention $f \circ \theta = 1$: evaluating the
defining series $\sum_\alpha a_\alpha \theta^\alpha$ for $f = 0$ over any nontrivial Hausdorff
semiring yields $0 \neq 1$. -/
theorem errata_formalComp_zero_zero_ne_one [Nontrivial R] [TopologicalSpace R] [T2Space R] :
    formalComp (0 : MvPowerSeries (Fin 1) R) (0 : Fin 1 → MvPowerSeries (Fin 1) R) ≠ 1 := by
  simp

private lemma coeff_formalCompPartialSum_finOne (g : PowerSeries R) (f : MvPowerSeries σ R)
    (β : Fin 1 →₀ ℕ) (γ : σ →₀ ℕ) :
    coeff γ (formalCompPartialSum ((finOneAlgEquiv R).symm g) (fun _ : Fin 1 ↦ f) β) =
      ∑ m ∈ Finset.range (β 0 + 1), PowerSeries.coeff m g * coeff γ (f ^ m) := by
  rw [coeff_formalCompPartialSum]
  refine Finset.sum_bij (fun α _ ↦ α 0) ?_ ?_ ?_ ?_
  · intro α hα
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hα 0))
  · intro α₁ _ α₂ _ h0
    exact Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0
  · intro m hm
    refine ⟨Finsupp.single 0 m, Finset.mem_Iic.mpr fun i ↦ ?_, by simp⟩
    rw [Subsingleton.elim i 0]
    simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  · intro α _
    have hα : α = Finsupp.single 0 (α 0) :=
      Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0]; simp
    conv_lhs => rw [hα]
    simp

/-- Equivalence between univariate outer composition `HasUniFormalComp g f` and `Fin 1`
multivariate composition `HasFormalComp ((finOneAlgEquiv R).symm g) (fun _ ↦ f)`. -/
theorem hasFormalComp_finOne_iff_hasUniFormalComp [TopologicalSpace R]
    (g : PowerSeries R) (f : MvPowerSeries σ R) :
    HasFormalComp ((finOneAlgEquiv R).symm g) (fun _ : Fin 1 ↦ f) ↔ HasUniFormalComp g f := by
  rw [hasFormalComp_iff, hasUniFormalComp_iff]
  refine forall_congr' fun γ ↦ exists_congr fun c ↦ ?_
  simp_rw [coeff_formalCompPartialSum_finOne]
  constructor
  · intro ht
    have hmono : Tendsto (fun N : ℕ ↦ Finsupp.single (0 : Fin 1) N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun β ↦
        ⟨β 0, fun N hN i ↦ by rw [Subsingleton.elim i 0]; simpa using hN⟩
    simpa [Function.comp_def] using ht.comp hmono
  · intro ht
    have hproj : Tendsto (fun β : Fin 1 →₀ ℕ ↦ β 0) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨Finsupp.single 0 N, fun β hβ ↦ by simpa using hβ 0⟩
    exact ht.comp hproj

/-- Univariate `uniFormalComp g f` coincides with `Fin 1` multivariate
`formalComp ((finOneAlgEquiv R).symm g) (fun _ ↦ f)`. -/
theorem formalComp_finOne_eq_uniFormalComp [TopologicalSpace R]
    (g : PowerSeries R) (f : MvPowerSeries σ R) :
    formalComp ((finOneAlgEquiv R).symm g) (fun _ : Fin 1 ↦ f) = uniFormalComp g f := by
  ext γ
  have hmap : Filter.map (fun β : Fin 1 →₀ ℕ ↦ β 0) atTop = atTop := by
    ext s
    simp only [Filter.mem_map, Filter.mem_atTop_sets, Set.mem_preimage]
    constructor
    · rintro ⟨β₀, hβ₀⟩
      exact ⟨β₀ 0, fun m hm ↦ by
        simpa using hβ₀ (Finsupp.single 0 m) fun i ↦ by
          rw [Subsingleton.elim i 0]; simpa using hm⟩
    · rintro ⟨N, hN⟩
      exact ⟨Finsupp.single 0 N, fun β hβ ↦ hN (β 0) (by simpa using hβ 0)⟩
  rw [coeff_formalComp, coeff_uniFormalComp]
  simp_rw [coeff_formalCompPartialSum_finOne]
  change lim (Filter.map
    ((fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m g * coeff γ (f ^ m)) ∘
      fun β : Fin 1 →₀ ℕ ↦ β 0) atTop) = _
  rw [← Filter.map_map, hmap]
  rfl

/-- Once $\beta$ dominates every exponent in the support of a polynomial $p$, the partial sum
`formalCompPartialSum (p : MvPowerSeries (Fin n) R) G β` stabilizes to `MvPolynomial.aeval G p`. -/
theorem formalCompPartialSum_coe_mvPolynomial_of_le (p : MvPolynomial (Fin n) R)
    (G : Fin n → MvPowerSeries σ R) {β : Fin n →₀ ℕ} (hβ : p.support.sup id ≤ β) :
    formalCompPartialSum (p : MvPowerSeries (Fin n) R) G β = MvPolynomial.aeval G p := by
  rw [formalCompPartialSum_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have hsub : p.support ⊆ Finset.Iic β := fun α hα ↦
    Finset.mem_Iic.mpr ((Finset.le_sup (f := id) hα).trans hβ)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [fpsMonomial_eq_prod, MvPowerSeries.algebraMap_apply]
  · intro α _ hα
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hα, map_zero, zero_mul]

/-- Every polynomial coerced to `MvPowerSeries (Fin n) R` admits formal composition with any tuple
`G` in any topological coefficient semiring `R`. -/
theorem hasFormalComp_coe_mvPolynomial [TopologicalSpace R] (p : MvPolynomial (Fin n) R)
    (G : Fin n → MvPowerSeries σ R) :
    HasFormalComp (p : MvPowerSeries (Fin n) R) G := by
  rw [hasFormalComp_iff]
  exact fun γ ↦ ⟨coeff γ (MvPolynomial.aeval G p),
    tendsto_atTop_of_eventually_const (i₀ := p.support.sup id) fun _ hβ ↦ by
      rw [formalCompPartialSum_coe_mvPolynomial_of_le p G hβ]⟩

/-- In any Hausdorff coefficient semiring, `formalComp` of a coerced polynomial equals
`MvPolynomial.aeval G p`. -/
@[simp]
theorem formalComp_coe_mvPolynomial [TopologicalSpace R] [T2Space R]
    (p : MvPolynomial (Fin n) R) (G : Fin n → MvPowerSeries σ R) :
    formalComp (p : MvPowerSeries (Fin n) R) G = MvPolynomial.aeval G p :=
  formalComp_eq_of_tendsto fun _ ↦
    tendsto_atTop_of_eventually_const (i₀ := p.support.sup id) fun _ hβ ↦ by
      rw [formalCompPartialSum_coe_mvPolynomial_of_le p G hβ]

end BasicBridges

/-! ### 2. Compatibility with `MvPowerSeries.subst` and `MvPowerSeries.substComp` -/

section SubstBridge

variable {n : ℕ} {σ R : Type*} [CommRing R]

private lemma coeff_formalCompPartialSum_eq_subst_of_hasSubst
    {G : Fin n → MvPowerSeries σ R} (hG : HasSubst G) (f : MvPowerSeries (Fin n) R)
    (γ : σ →₀ ℕ) :
    ∃ β₀ : Fin n →₀ ℕ, ∀ β ≥ β₀,
      coeff γ (formalCompPartialSum f G β) = coeff γ (subst G f) := by
  have hfin := coeff_subst_finite hG f γ
  refine ⟨hfin.toFinset.sup id, fun β hβ ↦ ?_⟩
  rw [coeff_formalCompPartialSum, coeff_subst hG f γ, finsum_eq_sum _ hfin]
  have hsub : hfin.toFinset ⊆ Finset.Iic β := fun α hα ↦
    Finset.mem_Iic.mpr ((Finset.le_sup (f := id) hα).trans hβ)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [fpsMonomial_def, smul_eq_mul]
  · intro α _ hα
    have hz : coeff α f • coeff γ (α.prod fun s e ↦ G s ^ e) = 0 := by
      simpa [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hα
    simpa [fpsMonomial_def, smul_eq_mul] using hz

/-- Whenever `MvPowerSeries.HasSubst G` holds, `HasFormalComp f G` holds for every formal power
series `f` in every topology on `R`. -/
theorem hasFormalComp_of_hasSubst [TopologicalSpace R]
    {G : Fin n → MvPowerSeries σ R} (hG : HasSubst G) (f : MvPowerSeries (Fin n) R) :
    HasFormalComp f G := by
  rw [hasFormalComp_iff]
  intro γ
  rcases coeff_formalCompPartialSum_eq_subst_of_hasSubst hG f γ with ⟨β₀, hβ₀⟩
  exact ⟨coeff γ (subst G f), tendsto_atTop_of_eventually_const hβ₀⟩

/-- In any Hausdorff topology on `R`, `formalComp f G` agrees with algebraic substitution
`MvPowerSeries.subst G f` whenever `HasSubst G` holds. -/
theorem formalComp_eq_subst_of_hasSubst [TopologicalSpace R] [T2Space R]
    {G : Fin n → MvPowerSeries σ R} (hG : HasSubst G) (f : MvPowerSeries (Fin n) R) :
    formalComp f G = subst G f :=
  formalComp_eq_of_tendsto fun γ ↦ by
    rcases coeff_formalCompPartialSum_eq_subst_of_hasSubst hG f γ with ⟨β₀, hβ₀⟩
    exact tendsto_atTop_of_eventually_const hβ₀

/-- Every tuple `G` of nonunit power series (`∀ i, constantCoeff (G i) = 0`) satisfies
`HasFormalComp f G` for all `f` in any topology on `R`. -/
theorem hasFormalComp_of_constantCoeff_zero [TopologicalSpace R]
    {G : Fin n → MvPowerSeries σ R} (hG : ∀ i, constantCoeff (G i) = 0)
    (f : MvPowerSeries (Fin n) R) :
    HasFormalComp f G :=
  hasFormalComp_of_hasSubst (hasSubst_of_constantCoeff_zero hG) f

/-- In any Hausdorff topology on `R`, `formalComp f G = subst G f` whenever every component of `G`
has zero constant coefficient. -/
theorem formalComp_eq_subst_of_constantCoeff_zero [TopologicalSpace R] [T2Space R]
    {G : Fin n → MvPowerSeries σ R} (hG : ∀ i, constantCoeff (G i) = 0)
    (f : MvPowerSeries (Fin n) R) :
    formalComp f G = subst G f :=
  formalComp_eq_subst_of_hasSubst (hasSubst_of_constantCoeff_zero hG) f

/-- Every tuple `G` with zero constant coefficients satisfies `HasFormalVecComp F G` for any
family `F`. -/
theorem hasFormalVecComp_of_constantCoeff_zero {ι : Type*} [TopologicalSpace R]
    {G : Fin n → MvPowerSeries σ R} (hG : ∀ i, constantCoeff (G i) = 0)
    (F : ι → MvPowerSeries (Fin n) R) :
    HasFormalVecComp F G := by
  rw [hasFormalVecComp_iff]
  exact fun i ↦ hasFormalComp_of_constantCoeff_zero hG (F i)

/-- In any Hausdorff topology on `R`, `formalVecComp F G` coincides with algebraic vector
substitution `substComp F G` whenever every component of `G` has zero constant coefficient. -/
theorem formalVecComp_eq_substComp_of_constantCoeff_zero {ι : Type*}
    [TopologicalSpace R] [T2Space R]
    {G : Fin n → MvPowerSeries σ R} (hG : ∀ i, constantCoeff (G i) = 0)
    (F : ι → MvPowerSeries (Fin n) R) :
    formalVecComp F G = substComp F G := by
  ext i γ
  rw [formalVecComp_apply, substComp_apply, formalComp_eq_subst_of_constantCoeff_zero hG]

end SubstBridge

/-! ### 3. Binomial partial sums and exact partial-sum expansion -/

section BinomialExpansion

/-- Rectangular binomial partial sum
$\sum_{\alpha \le \beta} (\prod_i \binom{\alpha_i}{s_i} (b_\theta^i)^{\alpha_i - s_i}) a_\alpha$. -/
noncomputable def binomialPartialSum {n : ℕ} {σ R : Type*} [CommSemiring R]
    (f : MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R)
    (s β : Fin n →₀ ℕ) : R :=
  ∑ α ∈ Finset.Iic β,
    (∏ i : Fin n, ((α i).choose (s i) : R) * constantCoeff (G i) ^ (α i - s i)) * coeff α f

/-- Definitional formula for `binomialPartialSum`. -/
theorem binomialPartialSum_def {n : ℕ} {σ R : Type*} [CommSemiring R]
    (f : MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R)
    (s β : Fin n →₀ ℕ) :
    binomialPartialSum f G s β =
      ∑ α ∈ Finset.Iic β,
        (∏ i : Fin n, ((α i).choose (s i) : R) * constantCoeff (G i) ^ (α i - s i)) *
          coeff α f := by
  rfl

/-- Convergence predicate asserting that `binomialPartialSum f G s` converges along `Filter.atTop`
in `R` for every multi-index $s \in \mathbb{N}_0^n$. -/
def HasBinomialSeries {n : ℕ} {σ R : Type*} [CommSemiring R] [TopologicalSpace R]
    (f : MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R) : Prop :=
  ∀ s : Fin n →₀ ℕ, ∃ c : R, Tendsto (binomialPartialSum f G s) atTop (nhds c)

/-- Definitional expansion of `HasBinomialSeries`. -/
theorem hasBinomialSeries_def {n : ℕ} {σ R : Type*} [CommSemiring R] [TopologicalSpace R]
    (f : MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R) :
    HasBinomialSeries f G =
      (∀ s : Fin n →₀ ℕ, ∃ c : R, Tendsto (binomialPartialSum f G s) atTop (nhds c)) := by
  rfl

/-- Characterization of `HasBinomialSeries`. -/
@[grind =]
theorem hasBinomialSeries_iff {n : ℕ} {σ R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R} :
    HasBinomialSeries f G ↔
      ∀ s : Fin n →₀ ℕ, ∃ c : R, Tendsto (binomialPartialSum f G s) atTop (nhds c) := by
  rfl

private lemma le_order_fpsMonomial_of_constantCoeff_zero {n : ℕ} {σ R : Type*} [CommRing R]
    {G₀ : Fin n → MvPowerSeries σ R} (hG₀ : ∀ i, constantCoeff (G₀ i) = 0)
    (s : Fin n →₀ ℕ) :
    ((s.degree : ℕ) : ℕ∞) ≤ (fpsMonomial G₀ s).order := by
  have hpow : ∀ (i : Fin n) (m : ℕ), ((m : ℕ) : ℕ∞) ≤ (G₀ i ^ m).order := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      exact (add_le_add ih (one_le_order_iff_constCoeff_eq_zero.mpr (hG₀ i))).trans le_order_mul
  rw [fpsMonomial_eq_prod, degree_eq_sum]
  have hprod : ∀ u : Finset (Fin n),
      ((∑ i ∈ u, s i : ℕ) : ℕ∞) ≤ (∏ i ∈ u, G₀ i ^ s i).order := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Nat.cast_add]
      exact (add_le_add (hpow a (s a)) ih).trans le_order_mul
  exact hprod Finset.univ

/-- Binomial expansion of `coeff γ (fpsMonomial G α)` around the constant-free parts
$\tilde{g}_i = g_i - C(b_\theta^i)$, summed over `hatAlphaLe n γ.degree`. -/
theorem coeff_fpsMonomial_eq_sum_hatAlphaLe {n : ℕ} {σ R : Type*} [CommRing R]
    (G : Fin n → MvPowerSeries σ R) (α : Fin n →₀ ℕ) (γ : σ →₀ ℕ) :
    coeff γ (fpsMonomial G α) =
      ∑ s ∈ hatAlphaLe n γ.degree,
        (∏ i : Fin n, ((α i).choose (s i) : R) * constantCoeff (G i) ^ (α i - s i)) *
          coeff γ (fpsMonomial (fun i ↦ G i - C (constantCoeff (G i))) s) := by
  classical
  let G₀ : Fin n → MvPowerSeries σ R := fun i ↦ G i - C (constantCoeff (G i))
  have hG₀ : ∀ i, constantCoeff (G₀ i) = 0 := fun i ↦ by simp [G₀]
  have hpow : ∀ i : Fin n, G i ^ α i =
      ∑ m ∈ Finset.range (α i + 1),
        C (((α i).choose m : R) * constantCoeff (G i) ^ (α i - m)) * G₀ i ^ m := fun i ↦ by
    have hsplit : G i = G₀ i + C (constantCoeff (G i)) := by simp [G₀]
    conv_lhs => rw [hsplit]
    rw [add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← map_pow C, ← map_natCast C, map_mul C]
    ring
  have hprod_expand :
      fpsMonomial G α =
        ∑ s ∈ Finset.Iic α,
          C (∏ i : Fin n, ((α i).choose (s i) : R) * constantCoeff (G i) ^ (α i - s i)) *
            fpsMonomial G₀ s := by
    rw [fpsMonomial_eq_prod]
    simp_rw [hpow]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_bij (fun f _ ↦ Finsupp.equivFunOnFinite.symm f) ?_ ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_Iic]
      intro i
      have hi := Fintype.mem_piFinset.mp hf i
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    · intro f₁ _ f₂ _ heq
      exact Finsupp.equivFunOnFinite.symm.injective heq
    · intro s hs
      refine ⟨s, Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hs i)), ?_⟩
      ext i
      simp
    · intro f _
      simp [fpsMonomial_eq_prod, ← Finset.prod_mul_distrib, map_prod]
  rw [hprod_expand, map_sum]
  simp_rw [coeff_C_mul]
  let U : Finset (Fin n →₀ ℕ) := Finset.Iic α ∪ hatAlphaLe n γ.degree
  have h1 :
      ∑ s ∈ Finset.Iic α,
        (∏ i : Fin n, ((α i).choose (s i) : R) * constantCoeff (G i) ^ (α i - s i)) *
          coeff γ (fpsMonomial G₀ s) =
      ∑ s ∈ U,
        (∏ i : Fin n, ((α i).choose (s i) : R) * constantCoeff (G i) ^ (α i - s i)) *
          coeff γ (fpsMonomial G₀ s) := by
    refine Finset.sum_subset Finset.subset_union_left fun s _ hs ↦ ?_
    rw [Finset.mem_Iic] at hs
    obtain ⟨i, hi⟩ : ∃ i : Fin n, α i < s i := by
      by_contra! hle
      exact hs hle
    have hch : (α i).choose (s i) = 0 := Nat.choose_eq_zero_of_lt hi
    have hprod0 :
        ∏ j : Fin n, ((α j).choose (s j) : R) * constantCoeff (G j) ^ (α j - s j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hch])
    rw [hprod0, zero_mul]
  have h2 :
      ∑ s ∈ hatAlphaLe n γ.degree,
        (∏ i : Fin n, ((α i).choose (s i) : R) * constantCoeff (G i) ^ (α i - s i)) *
          coeff γ (fpsMonomial G₀ s) =
      ∑ s ∈ U,
        (∏ i : Fin n, ((α i).choose (s i) : R) * constantCoeff (G i) ^ (α i - s i)) *
          coeff γ (fpsMonomial G₀ s) := by
    refine Finset.sum_subset Finset.subset_union_right fun s _ hs ↦ ?_
    rw [mem_hatAlphaLe, not_le] at hs
    have hlt : ((γ.degree : ℕ) : ℕ∞) < (fpsMonomial G₀ s).order :=
      lt_of_lt_of_le (by exact_mod_cast hs) (le_order_fpsMonomial_of_constantCoeff_zero hG₀ s)
    rw [coeff_of_lt_order hlt, mul_zero]
  exact h1.trans h2.symm

/-- Exact finite expansion of `coeff γ (formalCompPartialSum f G β)` as a linear combination of
`binomialPartialSum f G s β` over `s ∈ hatAlphaLe n γ.degree`. -/
theorem coeff_formalCompPartialSum_eq_sum_binomialPartialSum {n : ℕ} {σ R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R)
    (β : Fin n →₀ ℕ) (γ : σ →₀ ℕ) :
    coeff γ (formalCompPartialSum f G β) =
      ∑ s ∈ hatAlphaLe n γ.degree,
        coeff γ (fpsMonomial (fun i ↦ G i - C (constantCoeff (G i))) s) *
          binomialPartialSum f G s β := by
  rw [coeff_formalCompPartialSum]
  have hterm : ∀ α ∈ Finset.Iic β,
      coeff α f * coeff γ (fpsMonomial G α) =
        ∑ s ∈ hatAlphaLe n γ.degree,
          coeff α f *
            ((∏ i : Fin n, ((α i).choose (s i) : R) * constantCoeff (G i) ^ (α i - s i)) *
              coeff γ (fpsMonomial (fun i ↦ G i - C (constantCoeff (G i))) s)) :=
    fun α _ ↦ by rw [coeff_fpsMonomial_eq_sum_hatAlphaLe G α γ, Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [binomialPartialSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

end BinomialExpansion

end Papers.arxiv_2504_04433
