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

public import Papers.arxiv_2504_04433.MultiIndex

/-!
# Basic Algebra, Homogeneous-Block Multinomial Expansion, and Formal Partial Derivatives

This module formalizes the univariate identification, Cauchy product, integral-domain and unit
criteria, homogeneous-block multinomial expansion, and formal partial derivative Leibniz rules
from Section 2 of Motaz Mokatren, *On composition of muiltivariable formal power series*
(`arXiv:2504.04433v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04433.finOneAlgEquiv`, `Papers.arxiv_2504_04433.coeff_mul_eq_sum_Iic`,
  `Papers.arxiv_2504_04433.isDomain_fps`, `Papers.arxiv_2504_04433.mul_eq_zero_iff_fps`,
  `Papers.arxiv_2504_04433.isUnit_fps_iff`, `Papers.arxiv_2504_04433.not_isUnit_fps_iff`,
  `Papers.arxiv_2504_04433.coeff_homogeneousComponent_hatAlpha`:
  univariate identification `MvPowerSeries (Fin 1) R ≃ₐ[R] PowerSeries R`, Cauchy product over
  `Finset.Iic α`, integral-domain property, unit/nonunit characterization, and $k$-th homogeneous
  blocks $f[k]$.
- `Papers.arxiv_2504_04433.blockMultinomialSolutions`,
  `Papers.arxiv_2504_04433.coeff_pow_eq_sum_blockMultinomialSolutions`,
  `Papers.arxiv_2504_04433.coeff_pow_eq_sum_factorial_div`:
  homogeneous-block multinomial expansion of $(f^m)_\alpha$.
- `Papers.arxiv_2504_04433.coeff_pderiv_fps`, `Papers.arxiv_2504_04433.iterPderiv`,
  `Papers.arxiv_2504_04433.pderiv_add_fps`, `Papers.arxiv_2504_04433.pderiv_mul_fps`,
  `Papers.arxiv_2504_04433.pderiv_pow_fps`, `Papers.arxiv_2504_04433.pderiv_finset_prod`,
  `Papers.arxiv_2504_04433.pderiv_fintype_prod`:
  formal partial derivatives $D_j(f)$, iterated derivatives $D_j^m(f)$, and sum, product, power,
  and finite-product Leibniz rules.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.04433v1`):

- **Section 2, Definitions 2, 5, Eq. (2), Remark 3, Theorem 6, Definitions 7–8** (`main.tex`,
  lines 158–192):
  `finOneAlgEquiv`, `finOneAlgEquiv_def`, `coeff_mul_eq_sum_Iic`, `isDomain_fps`,
  `mul_eq_zero_iff_fps`, `isUnit_fps_iff`, `not_isUnit_fps_iff`,
  `coeff_homogeneousComponent_hatAlpha`.
- **Section 2, Remark 9 and Eqs. `\label{eqn:powers}`–`\label{eqn:cndtns}`** (`main.tex`,
  lines 193–196):
  `blockMultinomialSolutions`, `blockMultinomialSolutions_def`, `mem_blockMultinomialSolutions`,
  `sum_mul_range_eq_of_mem_blockMultinomialSolutions`,
  `coeff_pow_eq_sum_blockMultinomialSolutions`, `coeff_pow_eq_sum_factorial_div`.
- **Section 2, Definition 10 and Theorems 11–12** (`main.tex`, lines 197–217):
  `coeff_pderiv_fps`, `iterPderiv`, `iterPderiv_def`, `iterPderiv_zero`, `iterPderiv_one`,
  `iterPderiv_succ`, `pderiv_add_fps`, `pderiv_mul_fps`, `pderiv_pow_fps`, `pderiv_finset_prod`,
  `pderiv_fintype_prod`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2504_04433

open MvPowerSeries

/-! ### 1. Univariate isomorphism, Cauchy product, integral domain, units, and blocks -/

section BasicAlgebra

/-- Canonical `R`-algebra isomorphism identifying formal power series in one indexed variable
`MvPowerSeries (Fin 1) R` with univariate `PowerSeries R`. -/
noncomputable def finOneAlgEquiv (R : Type*) [CommSemiring R] :
    MvPowerSeries (Fin 1) R ≃ₐ[R] PowerSeries R :=
  renameEquiv R (Equiv.ofUnique (Fin 1) Unit)

/-- Definitional formula for `finOneAlgEquiv`. -/
theorem finOneAlgEquiv_def (R : Type*) [CommSemiring R] :
    finOneAlgEquiv R = renameEquiv R (Equiv.ofUnique (Fin 1) Unit) := by
  rfl

/-- `finOneAlgEquiv` sends the unique coordinate variable `X 0` to `PowerSeries.X`. -/
@[simp, grind =]
theorem finOneAlgEquiv_X (R : Type*) [CommSemiring R] :
    finOneAlgEquiv R (X 0) = PowerSeries.X := by
  simp [finOneAlgEquiv, PowerSeries.X]

/-- `(finOneAlgEquiv R).symm` sends `PowerSeries.X` to `X 0`. -/
@[simp, grind =]
theorem finOneAlgEquiv_symm_X (R : Type*) [CommSemiring R] :
    (finOneAlgEquiv R).symm PowerSeries.X = X 0 := by
  have h0 : (Equiv.ofUnique (Fin 1) Unit).symm () = 0 := Subsingleton.elim _ _
  simp [finOneAlgEquiv, renameEquiv, PowerSeries.X, h0]

/-- `finOneAlgEquiv` preserves constant power series `C r`. -/
@[simp, grind =]
theorem finOneAlgEquiv_C {R : Type*} [CommSemiring R] (r : R) :
    finOneAlgEquiv R (C r) = PowerSeries.C r := by
  simp [finOneAlgEquiv, PowerSeries.C_apply]

/-- `(finOneAlgEquiv R).symm` preserves constant power series `C r`. -/
@[simp, grind =]
theorem finOneAlgEquiv_symm_C {R : Type*} [CommSemiring R] (r : R) :
    (finOneAlgEquiv R).symm (PowerSeries.C r) = C r := by
  simp [finOneAlgEquiv, renameEquiv, PowerSeries.C_apply]

/-- Coefficient transport along `finOneAlgEquiv`. -/
@[simp, grind =]
theorem coeff_finOneAlgEquiv {R : Type*} [CommSemiring R]
    (f : MvPowerSeries (Fin 1) R) (k : ℕ) :
    PowerSeries.coeff k (finOneAlgEquiv R f) = coeff (Finsupp.single 0 k) f := by
  let e : Fin 1 ≃ Unit := Equiv.ofUnique (Fin 1) Unit
  have he : Finsupp.embDomain e.toEmbedding (Finsupp.single (0 : Fin 1) k) =
      Finsupp.single () k := by simp
  rw [← PowerSeries.coeff_coeToMvPowerSeries, ← he, finOneAlgEquiv]
  exact coeff_embDomain_rename e.toEmbedding f (Finsupp.single 0 k)

/-- Coefficient transport along `(finOneAlgEquiv R).symm`. -/
@[simp, grind =]
theorem coeff_finOneAlgEquiv_symm {R : Type*} [CommSemiring R]
    (g : PowerSeries R) (α : Fin 1 →₀ ℕ) :
    coeff α ((finOneAlgEquiv R).symm g) = PowerSeries.coeff (α 0) g := by
  let e : Fin 1 ≃ Unit := Equiv.ofUnique (Fin 1) Unit
  have hα : α = Finsupp.embDomain e.symm.toEmbedding (Finsupp.single () (α 0)) :=
    Finsupp.ext fun i ↦ by
      rw [Subsingleton.elim i 0]
      simp [show e.symm () = 0 from Subsingleton.elim _ _]
  conv_lhs => rw [hα]
  change coeff _ (rename e.symm.toEmbedding g) = _
  rw [coeff_embDomain_rename e.symm.toEmbedding g (Finsupp.single () (α 0)),
    PowerSeries.coeff_coeToMvPowerSeries]

/-- Cauchy product formula for formal power series over $\mathbb{N}_0^n$ indexed by the order
interval `Finset.Iic α`. -/
theorem coeff_mul_eq_sum_Iic {n : ℕ} {R : Type*} [Semiring R]
    (f g : MvPowerSeries (Fin n) R) (α : Fin n →₀ ℕ) :
    coeff α (f * g) = ∑ β ∈ Finset.Iic α, coeff β f * coeff (α - β) g := by
  classical
  rw [coeff_mul]
  refine (Finset.sum_bij (fun β _ ↦ (β, α - β)) ?_ ?_ ?_ ?_).symm
  · intro β hβ
    exact Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le (Finset.mem_Iic.mp hβ))
  · intro β₁ _ β₂ _ h
    exact congrArg Prod.fst h
  · rintro ⟨β, γ⟩ hβγ
    rw [Finset.mem_antidiagonal] at hβγ
    exact ⟨β, Finset.mem_Iic.mpr (hβγ ▸ le_self_add), Prod.ext rfl (by simp [← hβγ])⟩
  · intro _ _
    rfl

/-- Multivariate formal power series in $n$ variables over an integral domain form an integral
domain under addition and multiplication. -/
theorem isDomain_fps (n : ℕ) (R : Type*) [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries (Fin n) R) :=
  NoZeroDivisors.to_isDomain _

/-- Over an integral domain, a product of $n$-variable formal power series vanishes if and only
if one of the factors vanishes. -/
theorem mul_eq_zero_iff_fps {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (f g : MvPowerSeries (Fin n) R) :
    f * g = 0 ↔ f = 0 ∨ g = 0 :=
  mul_eq_zero

/-- Over a field, a formal power series in $n$ variables is a multiplicative unit if and only if
its constant coefficient is nonzero. -/
theorem isUnit_fps_iff {n : ℕ} {𝔽 : Type*} [Field 𝔽] {f : MvPowerSeries (Fin n) 𝔽} :
    IsUnit f ↔ constantCoeff f ≠ 0 :=
  isUnit_iff_constantCoeff.trans isUnit_iff_ne_zero

/-- Over a field, a formal power series in $n$ variables is a nonunit if and only if its constant
coefficient vanishes. -/
theorem not_isUnit_fps_iff {n : ℕ} {𝔽 : Type*} [Field 𝔽] {f : MvPowerSeries (Fin n) 𝔽} :
    ¬ IsUnit f ↔ constantCoeff f = 0 := by
  rw [isUnit_fps_iff, not_ne_iff]

/-- The $k$-th homogeneous block `homogeneousComponent k f` retains `coeff α f` on `hatAlpha n k`
and vanishes outside `hatAlpha n k`. -/
theorem coeff_homogeneousComponent_hatAlpha {n : ℕ} {R : Type*} [Semiring R]
    (k : ℕ) (f : MvPowerSeries (Fin n) R) (α : Fin n →₀ ℕ) :
    coeff α (homogeneousComponent k f) = if α ∈ hatAlpha n k then coeff α f else 0 := by
  simp [coeff_homogeneousComponent]

end BasicAlgebra

/-! ### 2. Homogeneous-block multinomial formula for powers -/

section BlockMultinomial

/-- The finset of exponent tuples $v : \mathbb{N} \to \mathbb{N}$ supported on $\{0, \ldots, k\}$
satisfying $\sum_{j=0}^k v_j = m$ and $\sum_{j=1}^k j v_j = k$. -/
def blockMultinomialSolutions (m k : ℕ) : Finset (ℕ → ℕ) :=
  (Finset.piAntidiag (Finset.range (k + 1)) m).filter (fun v ↦ ∑ j ∈ Finset.Icc 1 k, j * v j = k)

/-- Definitional formula for `blockMultinomialSolutions`. -/
theorem blockMultinomialSolutions_def (m k : ℕ) :
    blockMultinomialSolutions m k =
      (Finset.piAntidiag (Finset.range (k + 1)) m).filter
        (fun v ↦ ∑ j ∈ Finset.Icc 1 k, j * v j = k) := by
  rfl

/-- Membership characterization for `blockMultinomialSolutions m k`. -/
@[simp, grind =]
theorem mem_blockMultinomialSolutions {m k : ℕ} {v : ℕ → ℕ} :
    v ∈ blockMultinomialSolutions m k ↔
      (∑ j ∈ Finset.range (k + 1), v j = m ∧ ∀ j, v j ≠ 0 → j < k + 1) ∧
        ∑ j ∈ Finset.Icc 1 k, j * v j = k := by
  simp [blockMultinomialSolutions]

/-- Weighted sum identity $\sum_{j=0}^k j v_j = k$ for every tuple
$v \in \mathrm{blockMultinomialSolutions}(m, k)$. -/
theorem sum_mul_range_eq_of_mem_blockMultinomialSolutions {m k : ℕ} {v : ℕ → ℕ}
    (hv : v ∈ blockMultinomialSolutions m k) :
    ∑ j ∈ Finset.range (k + 1), j * v j = k := by
  have hIcc : ∑ j ∈ Finset.Icc 1 k, j * v j = k := (mem_blockMultinomialSolutions.mp hv).2
  have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), zero_mul, zero_add, hIcc]

private lemma coeff_pow_congr_of_degree_le {σ R : Type*} [Semiring R]
    {f g : MvPowerSeries σ R} {k : ℕ}
    (hfg : ∀ β : σ →₀ ℕ, β.degree ≤ k → coeff β f = coeff β g) :
    ∀ (m : ℕ) {β : σ →₀ ℕ}, β.degree ≤ k → coeff β (f ^ m) = coeff β (g ^ m)
  | 0, _, _ => by simp
  | m + 1, β, hβ => by
    classical
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have hd : p.1.degree + p.2.degree ≤ k := by simpa [← hp, map_add] using hβ
    rw [coeff_pow_congr_of_degree_le hfg m (le_trans (Nat.le_add_right _ _) hd),
      hfg p.2 (le_trans (Nat.le_add_left _ _) hd)]

private lemma isHomogeneous_one {σ R : Type*} [Semiring R] :
    (1 : MvPowerSeries σ R).IsHomogeneous 0 := by
  classical
  intro d hd
  have hd0 : d = 0 := by
    by_contra hne
    exact hd (by simp [coeff_one, hne])
  rw [hd0, map_zero]

private lemma isHomogeneous_pow {σ R : Type*} [Semiring R]
    {f : MvPowerSeries σ R} {j : ℕ} (hf : f.IsHomogeneous j) :
    ∀ r : ℕ, (f ^ r).IsHomogeneous (j * r)
  | 0 => isHomogeneous_one
  | r + 1 => by
    rw [pow_succ, Nat.mul_succ]
    exact IsHomogeneous.mul (isHomogeneous_pow hf r) hf

private lemma isHomogeneous_finset_prod {σ ι R : Type*} [CommSemiring R]
    (s : Finset ι) (h : ι → MvPowerSeries σ R) (deg : ι → ℕ)
    (hh : ∀ i ∈ s, (h i).IsHomogeneous (deg i)) :
    (∏ i ∈ s, h i).IsHomogeneous (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isHomogeneous_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact IsHomogeneous.mul (hh a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hh i (Finset.mem_insert_of_mem hi))

/-- Multinomial expansion of `coeff α (f ^ m)` in terms of homogeneous blocks `f[0], ..., f[k]`
for $k = |\alpha|$, summed over `blockMultinomialSolutions m α.degree`. -/
theorem coeff_pow_eq_sum_blockMultinomialSolutions {σ R : Type*} [CommSemiring R]
    (f : MvPowerSeries σ R) (m : ℕ) (α : σ →₀ ℕ) :
    coeff α (f ^ m) =
      ∑ v ∈ blockMultinomialSolutions m α.degree,
        (Nat.multinomial (Finset.range (α.degree + 1)) v : R) *
          coeff α (∏ j ∈ Finset.range (α.degree + 1), homogeneousComponent j f ^ v j) := by
  set k := α.degree
  let g : MvPowerSeries σ R := ∑ j ∈ Finset.range (k + 1), homogeneousComponent j f
  have hfg : ∀ β : σ →₀ ℕ, β.degree ≤ k → coeff β f = coeff β g := fun β hβ ↦ by
    simp only [g, map_sum, coeff_homogeneousComponent]
    rw [Finset.sum_eq_single β.degree]
    · simp
    · intro j _ hj
      exact ite_eq_right_iff.mpr fun h ↦ (hj h.symm).elim
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hβ))).elim
  rw [coeff_pow_congr_of_degree_le hfg m le_rfl]
  simp only [g]
  rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum, blockMultinomialSolutions, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcast :
      coeff α ((Nat.multinomial (Finset.range (k + 1)) v : MvPowerSeries σ R) *
        ∏ j ∈ Finset.range (k + 1), homogeneousComponent j f ^ v j) =
      (Nat.multinomial (Finset.range (k + 1)) v : R) *
        coeff α (∏ j ∈ Finset.range (k + 1), homogeneousComponent j f ^ v j) := by
    rw [← map_natCast C, coeff_C_mul]
  rw [hcast]
  split_ifs with hsum
  · rfl
  · have hhom : (∏ j ∈ Finset.range (k + 1), homogeneousComponent j f ^ v j).IsHomogeneous
        (∑ j ∈ Finset.range (k + 1), j * v j) :=
      isHomogeneous_finset_prod _ _ _ fun j _ ↦
        isHomogeneous_pow (isHomogeneous_homogeneousComponent f j) (v j)
    have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hdeg_ne : α.degree ≠ ∑ j ∈ Finset.range (k + 1), j * v j := by
      rw [hsplit, Finset.sum_insert (by simp), zero_mul, zero_add]
      exact Ne.symm hsum
    rw [hhom.coeff_eq_zero hdeg_ne, mul_zero]

/-- Explicit factorial-quotient form of the homogeneous-block multinomial expansion of
`coeff α (f ^ m)` over a characteristic-zero field. -/
theorem coeff_pow_eq_sum_factorial_div {σ 𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    (f : MvPowerSeries σ 𝔽) (m : ℕ) (α : σ →₀ ℕ) :
    coeff α (f ^ m) =
      ∑ v ∈ blockMultinomialSolutions m α.degree,
        ((m.factorial : 𝔽) /
          ∏ j ∈ Finset.range (α.degree + 1), ((v j).factorial : 𝔽)) *
          coeff α (∏ j ∈ Finset.range (α.degree + 1), homogeneousComponent j f ^ v j) := by
  rw [coeff_pow_eq_sum_blockMultinomialSolutions]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  congr 1
  have hsum : ∑ j ∈ Finset.range (α.degree + 1), v j = m :=
    (mem_blockMultinomialSolutions.mp hv).1.1
  have hspec :
      ((∏ j ∈ Finset.range (α.degree + 1), ((v j).factorial : 𝔽)) *
        (Nat.multinomial (Finset.range (α.degree + 1)) v : 𝔽)) = (m.factorial : 𝔽) := by
    exact_mod_cast (hsum ▸ Nat.multinomial_spec (Finset.range (α.degree + 1)) v)
  have hprod_ne : (∏ j ∈ Finset.range (α.degree + 1), ((v j).factorial : 𝔽)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (v j))
  rw [eq_div_iff hprod_ne, mul_comm]
  exact hspec

end BlockMultinomial

/-! ### 3. Iterated formal partial derivatives and finite-product Leibniz rules -/

section Derivatives

variable {σ R : Type*} [CommSemiring R]

/-- Coefficient formula $(D_j f)_\alpha = (\alpha_j + 1) a_{\alpha + e_j}$ for the formal partial
derivative with respect to variable $j$. -/
theorem coeff_pderiv_fps {n : ℕ} (j : Fin n) (f : MvPowerSeries (Fin n) R) (α : Fin n →₀ ℕ) :
    coeff α (pderiv j f) = (α j + 1 : R) * coeff (α + Finsupp.single j 1) f := by
  rw [coeff_pderiv, mul_comm]

/-- The $m$-th iterated formal partial derivative $D_j^m(f)$ with respect to variable $j$. -/
noncomputable def iterPderiv (j : σ) (m : ℕ) (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  (pderiv j)^[m] f

/-- Definitional formula for `iterPderiv`. -/
theorem iterPderiv_def (j : σ) (m : ℕ) (f : MvPowerSeries σ R) :
    iterPderiv j m f = (pderiv j)^[m] f := by
  rfl

/-- Zero-fold iterated partial derivative is the identity. -/
@[simp, grind =]
theorem iterPderiv_zero (j : σ) (f : MvPowerSeries σ R) :
    iterPderiv j 0 f = f := by
  rfl

/-- One-fold iterated partial derivative is `pderiv j`. -/
@[simp, grind =]
theorem iterPderiv_one (j : σ) (f : MvPowerSeries σ R) :
    iterPderiv j 1 f = pderiv j f := by
  rfl

/-- Successor step $D_j^{m+1}(f) = D_j(D_j^m(f))$ for iterated partial derivatives. -/
theorem iterPderiv_succ (j : σ) (m : ℕ) (f : MvPowerSeries σ R) :
    iterPderiv j (m + 1) f = pderiv j (iterPderiv j m f) := by
  rw [iterPderiv_def, Function.iterate_succ_apply', iterPderiv_def]

/-- Additivity $D_j(f + g) = D_j(f) + D_j(g)$ for formal power series in $n$ variables. -/
theorem pderiv_add_fps {n : ℕ} (j : Fin n) (f g : MvPowerSeries (Fin n) R) :
    pderiv j (f + g) = pderiv j f + pderiv j g :=
  map_add (pderiv j) f g

/-- Product rule $D_j(fg) = D_j(f)g + f D_j(g)$ for formal power series in $n$ variables. -/
theorem pderiv_mul_fps {n : ℕ} (j : Fin n) (f g : MvPowerSeries (Fin n) R) :
    pderiv j (f * g) = pderiv j f * g + f * pderiv j g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g (pderiv j f), add_comm]

/-- Power rule $D_j(f^m) = m f^{m-1} D_j(f)$ for formal power series in $n$ variables. -/
theorem pderiv_pow_fps {n : ℕ} (j : Fin n) (f : MvPowerSeries (Fin n) R) (m : ℕ) :
    pderiv j (f ^ m) = m * f ^ (m - 1) * pderiv j f :=
  pderiv_pow f m

/-- Finite-product Leibniz rule
$D_j(\prod_{i \in s} f_i) = \sum_{i \in s} D_j(f_i) \prod_{l \in s \setminus \{i\}} f_l$. -/
theorem pderiv_finset_prod {ι : Type*} [DecidableEq ι] (j : σ) (s : Finset ι)
    (f : ι → MvPowerSeries σ R) :
    pderiv j (∏ i ∈ s, f i) = ∑ i ∈ s, pderiv j (f i) * ∏ l ∈ s.erase i, f l := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.mul_sum, Finset.sum_insert ha, Finset.erase_insert ha,
      mul_comm (∏ i ∈ s, f i) (pderiv j (f a)), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := (ne_of_mem_of_not_mem hi ha).symm
    have ha' : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert ha']
    ring

/-- Finite-product Leibniz rule over a `Fintype` index set:
$D_j(\prod_i f_i) = \sum_i D_j(f_i) \prod_{l \neq i} f_l$. -/
theorem pderiv_fintype_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (j : σ)
    (f : ι → MvPowerSeries σ R) :
    pderiv j (∏ i, f i) = ∑ i, pderiv j (f i) * ∏ l ∈ Finset.univ.erase i, f l :=
  pderiv_finset_prod j Finset.univ f

end Derivatives

end Papers.arxiv_2504_04433
