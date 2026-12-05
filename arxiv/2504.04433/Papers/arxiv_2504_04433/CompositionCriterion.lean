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

public import Mathlib.Topology.Algebra.Ring.Basic
public import Papers.arxiv_2504_04433.CompositionBridge

/-!
# Necessary and Sufficient Criterion for Multivariate Formal Composition

This module formalizes the homogeneous-block combinatorial polynomials $m_{k,u}(g)$ and
$d_{k,s}(g)$, the unconditional sufficiency and sharp repaired necessity of the binomial-series
convergence criterion for multivariate formal power series composition, and the univariate-outer
specialization in Section 3 of Motaz Mokatren, *On composition of muiltivariable formal power
series* (`arXiv:2504.04433v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04433.homogPartExponents`, `Papers.arxiv_2504_04433.homogBlockMonomial`,
  `Papers.arxiv_2504_04433.homogBlockSum`,
  `Papers.arxiv_2504_04433.factorial_smul_homogBlockSum_eq_homogeneousComponent`,
  `Papers.arxiv_2504_04433.homogBlockSum_eq_zero_of_lt_mul_leading`,
  `Papers.arxiv_2504_04433.homogBlockSum_mul_leading`:
  homogeneous-block exponent sets $W_{k,s}$, monomials $m_{k,u}(g)$, sums $d_{k,s}(g)$, and
  leading-block power evaluation.
- `Papers.arxiv_2504_04433.binomialPartialSum_eq_sum_Icc`,
  `Papers.arxiv_2504_04433.hasFormalComp_of_hasBinomialSeries`,
  `Papers.arxiv_2504_04433.coeff_formalComp_of_hasBinomialSeries`:
  rectangular interval form `Finset.Icc s β` of binomial partial sums, unconditional sufficiency of
  binomial-series convergence, and explicit composite-coefficient formula.
- `Papers.arxiv_2504_04433.IsNonconstantFps`,
  `Papers.arxiv_2504_04433.HasIndepLeadingExponents`,
  `Papers.arxiv_2504_04433.hasIndepLeadingExponents_finOne`,
  `Papers.arxiv_2504_04433.hasIndepLeadingExponents_of_coord_leading`,
  `Papers.arxiv_2504_04433.hasFormalComp_iff_hasBinomialSeries`,
  `Papers.arxiv_2504_04433.hasUniFormalComp_iff_hasBinomialSeries`:
  non-constant inner series, $\mathbb{N}_0$-independent `degLexLe`-leading exponents, and the
  necessary and sufficient binomial-series criterion for multivariate and univariate-outer formal
  composition.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.04433v1`):

- **Section 3, Remark 14** (`main.tex`, lines 226–228): `hasUniFormalComp_iff_hasBinomialSeries`.
- **Section 3, Theorem 19 and homogeneous-block expansion** (`main.tex`,
  lines 257–349): `homogPartExponents`, `homogBlockMonomial`, `homogBlockSum`,
  `factorial_smul_homogBlockSum_eq_homogeneousComponent`,
  `homogBlockSum_eq_zero_of_lt_mul_leading`, `homogBlockSum_mul_leading`,
  `binomialPartialSum_eq_sum_Icc`, `hasFormalComp_of_hasBinomialSeries`,
  `coeff_formalComp_of_hasBinomialSeries`, `IsNonconstantFps`, `HasIndepLeadingExponents`,
  `hasIndepLeadingExponents_finOne`, `hasIndepLeadingExponents_of_coord_leading`,
  `hasFormalComp_iff_hasBinomialSeries`.

## Formalization Notes

See `Papers.arxiv_2504_04433.CompositionWitnesses` and `README.md#formalization-notes` for
the compiled counterexamples (`errata_degree_ge_not_coord_ge` and
`errata_hasFormalComp_not_hasBinomialSeries`) motivating `binomialPartialSum` and
`HasIndepLeadingExponents`.
-/

public section

namespace Papers.arxiv_2504_04433

open Filter MvPowerSeries

/-! ### 1. Homogeneous-block combinatorial polynomials $m_{k,u}(g)$ and $d_{k,s}(g)$ -/

section HomogBlocks

/-- The finset of exponent functions $u : \mathbb{N} \to \mathbb{N}$ supported on $[1, k]$
satisfying $\sum_{j=1}^k u_j = s$ and $\sum_{j=1}^k j u_j = k$. -/
def homogPartExponents (k s : ℕ) : Finset (ℕ → ℕ) :=
  (Finset.piAntidiag (Finset.Icc 1 k) s).filter (fun u ↦ ∑ j ∈ Finset.Icc 1 k, j * u j = k)

/-- Definitional formula for `homogPartExponents`. -/
theorem homogPartExponents_def (k s : ℕ) :
    homogPartExponents k s =
      (Finset.piAntidiag (Finset.Icc 1 k) s).filter
        (fun u ↦ ∑ j ∈ Finset.Icc 1 k, j * u j = k) := by rfl

/-- Membership characterization for `homogPartExponents k s`. -/
@[simp, grind =]
theorem mem_homogPartExponents {k s : ℕ} {u : ℕ → ℕ} :
    u ∈ homogPartExponents k s ↔
      (∑ j ∈ Finset.Icc 1 k, u j = s ∧ ∀ j, u j ≠ 0 → 1 ≤ j ∧ j ≤ k) ∧
        ∑ j ∈ Finset.Icc 1 k, j * u j = k := by
  simp [homogPartExponents]

/-- Homogeneous-block monomial
$m_{k,u}(g) = (\prod_{j=1}^k (u_j)!)^{-1} \prod_{j=1}^k g[j]^{u_j}$ over a field. -/
noncomputable def homogBlockMonomial {σ 𝔽 : Type*} [Field 𝔽]
    (k : ℕ) (u : ℕ → ℕ) (g : MvPowerSeries σ 𝔽) : MvPowerSeries σ 𝔽 :=
  (∏ j ∈ Finset.Icc 1 k, ((u j).factorial : 𝔽))⁻¹ •
    ∏ j ∈ Finset.Icc 1 k, homogeneousComponent j g ^ u j

/-- Definitional formula for `homogBlockMonomial`. -/
theorem homogBlockMonomial_def {σ 𝔽 : Type*} [Field 𝔽]
    (k : ℕ) (u : ℕ → ℕ) (g : MvPowerSeries σ 𝔽) :
    homogBlockMonomial k u g =
      (∏ j ∈ Finset.Icc 1 k, ((u j).factorial : 𝔽))⁻¹ •
        ∏ j ∈ Finset.Icc 1 k, homogeneousComponent j g ^ u j := by rfl

/-- Homogeneous-block sum $d_{k,s}(g) = \sum_{u \in W_{k,s}} m_{k,u}(g)$ over a field. -/
noncomputable def homogBlockSum {σ 𝔽 : Type*} [Field 𝔽]
    (k s : ℕ) (g : MvPowerSeries σ 𝔽) : MvPowerSeries σ 𝔽 :=
  ∑ u ∈ homogPartExponents k s, homogBlockMonomial k u g

/-- Definitional formula for `homogBlockSum`. -/
theorem homogBlockSum_def {σ 𝔽 : Type*} [Field 𝔽]
    (k s : ℕ) (g : MvPowerSeries σ 𝔽) :
    homogBlockSum k s g = ∑ u ∈ homogPartExponents k s, homogBlockMonomial k u g := by rfl

private lemma isHomogeneous_one' {σ R : Type*} [Semiring R] :
    (1 : MvPowerSeries σ R).IsHomogeneous 0 := by
  classical
  intro d hd
  have hd0 : d = 0 := by by_contra hne; exact hd (by simp [coeff_one, hne])
  rw [hd0, map_zero]

private lemma isHomogeneous_pow' {σ R : Type*} [Semiring R]
    {f : MvPowerSeries σ R} {j : ℕ} (hf : f.IsHomogeneous j) :
    ∀ r : ℕ, (f ^ r).IsHomogeneous (j * r)
  | 0 => isHomogeneous_one'
  | r + 1 => by rw [pow_succ, Nat.mul_succ]; exact IsHomogeneous.mul (isHomogeneous_pow' hf r) hf

private lemma isHomogeneous_finset_prod' {σ ι R : Type*} [CommSemiring R]
    (s : Finset ι) (h : ι → MvPowerSeries σ R) (deg : ι → ℕ)
    (hh : ∀ i ∈ s, (h i).IsHomogeneous (deg i)) :
    (∏ i ∈ s, h i).IsHomogeneous (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isHomogeneous_one'
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact IsHomogeneous.mul (hh a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hh i (Finset.mem_insert_of_mem hi))

/-- Algebraic identification $s! \cdot d_{k,s}(g) = ((g - C(g_\theta))^s)[k]$ between
`homogBlockSum` and the $k$-th homogeneous component of the $s$-th power of the constant-free
part of $g$. -/
theorem factorial_smul_homogBlockSum_eq_homogeneousComponent {σ 𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    (k s : ℕ) (g : MvPowerSeries σ 𝔽) :
    (s.factorial : 𝔽) • homogBlockSum k s g =
      homogeneousComponent k ((g - C (constantCoeff g)) ^ s) := by
  let g₀ : MvPowerSeries σ 𝔽 := g - C (constantCoeff g)
  have hg₀_zero : homogeneousComponent 0 g₀ = 0 := by
    ext β
    rw [coeff_homogeneousComponent, map_zero]
    split_ifs with hdeg
    · rw [(Finsupp.degree_eq_zero_iff β).mp hdeg]; simp [g₀]
    · rfl
  have hg₀_pos : ∀ j : ℕ, 1 ≤ j → homogeneousComponent j g₀ = homogeneousComponent j g :=
    fun j hj ↦ by
      ext β
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
      split_ifs with hdeg
      · have hβ : β ≠ 0 := fun h ↦ by simp [h] at hdeg; omega
        rw [map_sub, coeff_C_of_ne_zero hβ, sub_zero]
      · rfl
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  ext α
  by_cases hdeg : α.degree = k
  · rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h ↦ (h hdeg).elim]
    have hpow := coeff_pow_eq_sum_factorial_div g₀ s α
    rw [hdeg] at hpow
    rw [hpow, homogBlockSum, map_smul, smul_eq_mul, map_sum, Finset.mul_sum]
    have hsub : homogPartExponents k s ⊆ blockMultinomialSolutions s k := fun u hu ↦ by
      rw [mem_homogPartExponents] at hu
      have hu0 : u 0 = 0 := by by_contra hne; exact absurd (hu.1.2 0 hne).1 (by omega)
      rw [mem_blockMultinomialSolutions, hrange, Finset.sum_insert (by simp)]
      refine ⟨⟨by omega, fun j hj ↦ ?_⟩, hu.2⟩
      have := hu.1.2 j hj; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' := mem_homogPartExponents.mp hu
      have hu0 : u 0 = 0 := by by_contra hne; exact absurd (hu'.1.2 0 hne).1 (by omega)
      rw [homogBlockMonomial, map_smul, smul_eq_mul, hrange,
        Finset.prod_insert (by simp), Finset.prod_insert (by simp), hu0,
        Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, one_mul, div_eq_mul_inv, mul_assoc]
      congr 2
      exact congrArg (coeff α) (Finset.prod_congr rfl fun j hj ↦
        by rw [hg₀_pos j (Finset.mem_Icc.mp hj).1])
    · intro v hv hnot
      rw [mem_blockMultinomialSolutions] at hv
      have hv0 : v 0 ≠ 0 := fun hv0_eq ↦ hnot <| mem_homogPartExponents.mpr ⟨⟨by
        rw [hrange, Finset.sum_insert (by simp), hv0_eq, zero_add] at hv; exact hv.1.1,
        fun j hj ↦ by
          have := hv.1.2 j hj; have : j ≠ 0 := fun h ↦ hj (h ▸ hv0_eq); omega⟩, hv.2⟩
      have hprod0 : ∏ j ∈ Finset.range (k + 1), homogeneousComponent j g₀ ^ v j = 0 := by
        rw [hrange, Finset.prod_insert (by simp), hg₀_zero, zero_pow hv0, zero_mul]
      rw [hprod0, map_zero, mul_zero]
  · rw [coeff_homogeneousComponent, ite_eq_right_iff.mpr fun h ↦ (hdeg h).elim,
      homogBlockSum, map_smul, smul_eq_mul, map_sum]
    suffices ∑ u ∈ homogPartExponents k s, coeff α (homogBlockMonomial k u g) = 0 by
      rw [this, mul_zero]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hsum : ∑ j ∈ Finset.Icc 1 k, j * u j = k := (mem_homogPartExponents.mp hu).2
    have hhom : (∏ j ∈ Finset.Icc 1 k, homogeneousComponent j g ^ u j).IsHomogeneous
        (∑ j ∈ Finset.Icc 1 k, j * u j) :=
      isHomogeneous_finset_prod' (Finset.Icc 1 k)
        (fun j ↦ homogeneousComponent j g ^ u j) (fun j ↦ j * u j) fun j _ ↦
          isHomogeneous_pow' (isHomogeneous_homogeneousComponent g j) (u j)
    rw [homogBlockMonomial, map_smul, smul_eq_mul,
      hhom.coeff_eq_zero (ne_of_ne_of_eq hdeg hsum.symm), mul_zero]

private lemma coeff_sub_const_eq_zero_of_lt {σ R : Type*} [Ring R] {g : MvPowerSeries σ R}
    {ℓ : ℕ} (hvan : ∀ j, 1 ≤ j → j < ℓ → homogeneousComponent j g = 0)
    (β : σ →₀ ℕ) (hβ : β.degree < ℓ) :
    coeff β (g - C (constantCoeff g)) = 0 := by
  by_cases h0 : β = 0
  · subst h0; simp
  · have hdeg_pos : 1 ≤ β.degree := by
      have : β.degree ≠ 0 := fun h ↦ h0 ((Finsupp.degree_eq_zero_iff β).mp h)
      omega
    have hc0 : coeff β g = 0 := by
      have := congrArg (coeff β) (hvan β.degree hdeg_pos hβ)
      simpa [coeff_homogeneousComponent] using this
    rw [map_sub, hc0, coeff_C_of_ne_zero h0, sub_zero]

private lemma coeff_pow_eq_zero_of_degree_lt {σ R : Type*} [CommRing R]
    {g₀ : MvPowerSeries σ R} {ℓ : ℕ}
    (hg₀ : ∀ β : σ →₀ ℕ, β.degree < ℓ → coeff β g₀ = 0) :
    ∀ (m : ℕ) {α : σ →₀ ℕ}, α.degree < m * ℓ → coeff α (g₀ ^ m) = 0
  | 0, _, hα => by omega
  | m + 1, α, hα => by
    classical
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have hd : p.1.degree + p.2.degree < m * ℓ + ℓ := by
      simpa [← hp, map_add, Nat.succ_mul] using hα
    by_cases h1 : p.1.degree < m * ℓ
    · rw [coeff_pow_eq_zero_of_degree_lt hg₀ m h1, zero_mul]
    · rw [hg₀ p.2 (by omega), mul_zero]

/-- Vanishing of `homogBlockSum k s g` below the leading weighted degree $s \ell$ when all
positive homogeneous components of degree strictly less than $\ell$ vanish. -/
theorem homogBlockSum_eq_zero_of_lt_mul_leading {σ 𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    {k s ℓ : ℕ} {g : MvPowerSeries σ 𝔽}
    (hvan : ∀ j, 1 ≤ j → j < ℓ → homogeneousComponent j g = 0) (hlt : k < s * ℓ) :
    homogBlockSum k s g = 0 := by
  have hfact : (s.factorial : 𝔽) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  rw [← inv_smul_smul₀ hfact (homogBlockSum k s g),
    factorial_smul_homogBlockSum_eq_homogeneousComponent]
  suffices homogeneousComponent k ((g - C (constantCoeff g)) ^ s) = 0 by rw [this, smul_zero]
  ext α
  rw [coeff_homogeneousComponent, map_zero]
  split_ifs with hdeg
  · exact coeff_pow_eq_zero_of_degree_lt (coeff_sub_const_eq_zero_of_lt hvan) s (hdeg ▸ hlt)
  · rfl

/-- Leading homogeneous-block evaluation: if $1 \le \ell$ and every positive homogeneous block of
$g$ below $\ell$ vanishes, then $d_{m \ell, m}(g) = (m!)^{-1} g[\ell]^m$ for all
$m \in \mathbb{N}$. -/
theorem homogBlockSum_mul_leading {σ 𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    {ℓ m : ℕ} {g : MvPowerSeries σ 𝔽} (hℓ : 1 ≤ ℓ)
    (hvan : ∀ j, 1 ≤ j → j < ℓ → homogeneousComponent j g = 0) :
    homogBlockSum (m * ℓ) m g = ((m.factorial : 𝔽)⁻¹) • (homogeneousComponent ℓ g ^ m) := by
  let g₀ : MvPowerSeries σ 𝔽 := g - C (constantCoeff g)
  have hg₀ : ∀ β : σ →₀ ℕ, β.degree < ℓ → coeff β g₀ = 0 := coeff_sub_const_eq_zero_of_lt hvan
  have hfact : (m.factorial : 𝔽) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← inv_smul_smul₀ hfact (homogBlockSum (m * ℓ) m g),
    factorial_smul_homogBlockSum_eq_homogeneousComponent]
  clear hfact
  congr 1
  induction m with
  | zero =>
    classical
    ext α
    rw [Nat.zero_mul, pow_zero, pow_zero, coeff_homogeneousComponent]
    split_ifs with hdeg
    · rw [(Finsupp.degree_eq_zero_iff α).mp hdeg]
    · exact (coeff_one (n := α) (R := 𝔽)).trans
        (ite_eq_right_iff.mpr fun h0 ↦ (hdeg (by simp [h0])).elim) |>.symm
  | succ r ih =>
    classical
    ext α
    have hhom_r : (homogeneousComponent ℓ g ^ (r + 1)).IsHomogeneous ((r + 1) * ℓ) := by
      rw [Nat.mul_comm]
      exact isHomogeneous_pow' (isHomogeneous_homogeneousComponent g ℓ) (r + 1)
    rw [coeff_homogeneousComponent]
    split_ifs with hdeg
    · rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      have hd : p.1.degree + p.2.degree = r * ℓ + ℓ := by
        simpa [← hp, map_add, Nat.succ_mul] using hdeg
      by_cases h1 : p.1.degree < r * ℓ
      · have hhom1 : (homogeneousComponent ℓ g ^ r).IsHomogeneous (r * ℓ) := by
          rw [Nat.mul_comm]
          exact isHomogeneous_pow' (isHomogeneous_homogeneousComponent g ℓ) r
        rw [coeff_pow_eq_zero_of_degree_lt hg₀ r h1,
          hhom1.coeff_eq_zero (ne_of_lt h1), zero_mul, zero_mul]
      · by_cases h2 : p.2.degree < ℓ
        · rw [hg₀ p.2 h2, coeff_homogeneousComponent,
            ite_eq_right_iff.mpr (by omega), mul_zero, mul_zero]
        · have hd1 : p.1.degree = r * ℓ := by omega
          have hd2 : p.2.degree = ℓ := by omega
          have hp2_ne : p.2 ≠ 0 := fun h0 ↦ by simp [h0] at hd2; omega
          have hc1 : coeff p.1 (g₀ ^ r) = coeff p.1 (homogeneousComponent ℓ g ^ r) := by
            rw [← ih, coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h ↦ (h hd1).elim]
          have hc2 : coeff p.2 g₀ = coeff p.2 (homogeneousComponent ℓ g) := by
            rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h ↦ (h hd2).elim]
            simp [g₀, map_sub, coeff_C_of_ne_zero hp2_ne]
          rw [hc1, hc2]
    · exact (hhom_r.coeff_eq_zero hdeg).symm

end HomogBlocks

/-! ### 2. Unconditional sufficiency of binomial-series convergence -/

section Sufficiency

/-- Rectangular interval form of `binomialPartialSum f G s β`: restricting `α ∈ Finset.Iic β` to
`α ∈ Finset.Icc s β` (where $s_i \le \alpha_i$ for every coordinate $i$) leaves the sum unchanged
because $\binom{\alpha_i}{s_i} = 0$ whenever $\alpha_i < s_i$. -/
theorem binomialPartialSum_eq_sum_Icc {n : ℕ} {σ R : Type*} [CommSemiring R]
    (f : MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R)
    (s β : Fin n →₀ ℕ) :
    binomialPartialSum f G s β =
      ∑ α ∈ Finset.Icc s β,
        (∏ i : Fin n, ((α i).choose (s i) : R) * constantCoeff (G i) ^ (α i - s i)) *
          coeff α f := by
  rw [binomialPartialSum_def]
  refine (Finset.sum_subset (fun α hα ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hα).2) ?_).symm
  intro α hα hnot
  have hlt : ∃ i : Fin n, α i < s i := by
    by_contra! hle
    exact hnot (Finset.mem_Icc.mpr ⟨hle, Finset.mem_Iic.mp hα⟩)
  rcases hlt with ⟨i, hi⟩
  have hprod0 :
      ∏ j : Fin n, ((α j).choose (s j) : R) * constantCoeff (G j) ^ (α j - s j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])
  rw [hprod0, zero_mul]

private lemma tendsto_sum_finset {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {c : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Unconditional sufficiency: over any topological commutative ring `R`, convergence of all
binomial partial sums `HasBinomialSeries f G` implies `HasFormalComp f G`. -/
theorem hasFormalComp_of_hasBinomialSeries {n : ℕ} {σ R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R]
    {f : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (hb : HasBinomialSeries f G) :
    HasFormalComp f G := by
  classical
  rw [hasBinomialSeries_iff] at hb
  choose c hc using hb
  rw [hasFormalComp_iff]
  intro γ
  refine ⟨∑ s ∈ hatAlphaLe n γ.degree,
    coeff γ (fpsMonomial (fun i ↦ G i - C (constantCoeff (G i))) s) * c s, ?_⟩
  have hsum := tendsto_sum_finset (hatAlphaLe n γ.degree) fun s _ ↦
    (hc s).const_mul (coeff γ (fpsMonomial (fun i ↦ G i - C (constantCoeff (G i))) s))
  exact hsum.congr fun β ↦ (coeff_formalCompPartialSum_eq_sum_binomialPartialSum f G β γ).symm

/-- Explicit composite-coefficient formula in a Hausdorff topological commutative ring when
`HasBinomialSeries f G` holds. -/
theorem coeff_formalComp_of_hasBinomialSeries {n : ℕ} {σ R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {f : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (hb : HasBinomialSeries f G) (γ : σ →₀ ℕ) :
    coeff γ (formalComp f G) =
      ∑ s ∈ hatAlphaLe n γ.degree,
        coeff γ (fpsMonomial (fun i ↦ G i - C (constantCoeff (G i))) s) *
          limUnder atTop (binomialPartialSum f G s) := by
  rw [hasBinomialSeries_iff] at hb
  have ht_s : ∀ s : Fin n →₀ ℕ,
      Tendsto (binomialPartialSum f G s)
        atTop (nhds (limUnder atTop (binomialPartialSum f G s))) :=
    fun s ↦ by rcases hb s with ⟨cs, hcs⟩; rwa [hcs.limUnder_eq]
  have hsum := (tendsto_sum_finset (hatAlphaLe n γ.degree) fun s _ ↦
    (ht_s s).const_mul (coeff γ (fpsMonomial (fun i ↦ G i - C (constantCoeff (G i))) s))).congr
      fun β ↦ (coeff_formalCompPartialSum_eq_sum_binomialPartialSum f G β γ).symm
  rw [coeff_formalComp, hsum.limUnder_eq]

end Sufficiency

/-! ### 3. Repaired necessity and univariate-outer specialization -/

section Necessity

/-- Predicate asserting that a formal power series $g$ is not a constant series $C(g_\theta)$. -/
def IsNonconstantFps {σ R : Type*} [Semiring R] (g : MvPowerSeries σ R) : Prop :=
  g ≠ C (constantCoeff g)

/-- Definitional expansion of `IsNonconstantFps`. -/
theorem isNonconstantFps_def {σ R : Type*} [Semiring R] (g : MvPowerSeries σ R) :
    IsNonconstantFps g = (g ≠ C (constantCoeff g)) := by rfl

/-- `IsNonconstantFps g` holds if and only if $g$ has a nonzero coefficient at some nonzero
multi-index. -/
@[simp, grind =]
theorem isNonconstantFps_iff {σ R : Type*} [Semiring R] {g : MvPowerSeries σ R} :
    IsNonconstantFps g ↔ ∃ α ≠ 0, coeff α g ≠ 0 := by
  rw [IsNonconstantFps, ne_eq, MvPowerSeries.ext_iff, not_forall]
  constructor
  · rintro ⟨α, hα⟩
    have hα0 : α ≠ 0 := fun h0 ↦ by subst h0; exact hα (by simp)
    exact ⟨α, hα0, fun hc ↦ hα (hc.trans (coeff_C_of_ne_zero hα0 _).symm)⟩
  · rintro ⟨α, hα0, hα⟩
    exact ⟨α, fun hc ↦ hα (hc.trans (coeff_C_of_ne_zero hα0 _))⟩

private lemma coeff_sub_constantCoeff_ne_zero_iff {σ R : Type*} [Ring R]
    {g : MvPowerSeries σ R} {α : σ →₀ ℕ} :
    coeff α (g - C (constantCoeff g)) ≠ 0 ↔ α ≠ 0 ∧ coeff α g ≠ 0 := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [map_sub, coeff_C_of_ne_zero hα, sub_zero]
    exact ⟨fun h ↦ ⟨hα, h⟩, fun h ↦ h.2⟩

/-- Leading-exponent independence condition on an $n$-tuple $G$ of formal power series in $m$
variables: every component $G_i$ is non-constant, and the `degLexLe`-least nonzero exponents
$\mu_i$ of $G_i - C((G_i)_\theta)$ have an injective $\mathbb{N}_0$-linear combination map
$s \mapsto \sum_{i=1}^n s_i \mu_i$. -/
def HasIndepLeadingExponents {n m : ℕ} {R : Type*} [CommRing R]
    (G : Fin n → MvPowerSeries (Fin m) R) : Prop :=
  (∀ i, IsNonconstantFps (G i)) ∧
    ∃ μ : Fin n → (Fin m →₀ ℕ),
      (∀ i, coeff (μ i) (G i - C (constantCoeff (G i))) ≠ 0 ∧
        ∀ α, coeff α (G i - C (constantCoeff (G i))) ≠ 0 → degLexLe (μ i) α) ∧
      Function.Injective (fun s : Fin n →₀ ℕ ↦ ∑ i : Fin n, s i • μ i)

/-- Definitional expansion of `HasIndepLeadingExponents`. -/
theorem hasIndepLeadingExponents_def {n m : ℕ} {R : Type*} [CommRing R]
    (G : Fin n → MvPowerSeries (Fin m) R) :
    HasIndepLeadingExponents G =
      ((∀ i, IsNonconstantFps (G i)) ∧
        ∃ μ : Fin n → (Fin m →₀ ℕ),
          (∀ i, coeff (μ i) (G i - C (constantCoeff (G i))) ≠ 0 ∧
            ∀ α, coeff α (G i - C (constantCoeff (G i))) ≠ 0 → degLexLe (μ i) α) ∧
          Function.Injective (fun s : Fin n →₀ ℕ ↦ ∑ i : Fin n, s i • μ i)) := by rfl

/-- Characterization of `HasIndepLeadingExponents`. -/
@[grind =]
theorem hasIndepLeadingExponents_iff {n m : ℕ} {R : Type*} [CommRing R]
    {G : Fin n → MvPowerSeries (Fin m) R} :
    HasIndepLeadingExponents G ↔
      (∀ i, IsNonconstantFps (G i)) ∧
        ∃ μ : Fin n → (Fin m →₀ ℕ),
          (∀ i, coeff (μ i) (G i - C (constantCoeff (G i))) ≠ 0 ∧
            ∀ α, coeff α (G i - C (constantCoeff (G i))) ≠ 0 → degLexLe (μ i) α) ∧
          Function.Injective (fun s : Fin n →₀ ℕ ↦ ∑ i : Fin n, s i • μ i) := by rfl

/-- Automatic satisfaction of `HasIndepLeadingExponents` for a single non-constant inner power
series ($n = 1$). -/
theorem hasIndepLeadingExponents_finOne {m : ℕ} {R : Type*} [CommRing R]
    {G : Fin 1 → MvPowerSeries (Fin m) R} (hG : IsNonconstantFps (G 0)) :
    HasIndepLeadingExponents G := by
  rcases isNonconstantFps_iff.mp hG with ⟨α₀, hα₀_ne, hα₀⟩
  have hex : ∃ α, coeff α (G 0 - C (constantCoeff (G 0))) ≠ 0 :=
    ⟨α₀, coeff_sub_constantCoeff_ne_zero_iff.mpr ⟨hα₀_ne, hα₀⟩⟩
  rcases exists_degLex_min hex with ⟨μ₀, hμ₀_ne, hμ₀_min⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin m, μ₀ j ≠ 0 := by
    by_contra! hc
    exact (coeff_sub_constantCoeff_ne_zero_iff.mp hμ₀_ne).1 (Finsupp.ext hc)
  refine ⟨fun i ↦ by rw [Subsingleton.elim i 0]; exact hG, fun _ ↦ μ₀,
    fun i ↦ by rw [Subsingleton.elim i 0]; exact ⟨hμ₀_ne, hμ₀_min⟩, fun s₁ s₂ heq ↦ ?_⟩
  have hcoord : (s₁ 0 • μ₀) j = (s₂ 0 • μ₀) j := by
    simpa [Fin.sum_univ_one] using congrArg (fun ν : Fin m →₀ ℕ ↦ ν j) heq
  simp only [Finsupp.smul_apply, smul_eq_mul] at hcoord
  have hs0 : s₁ 0 = s₂ 0 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hj) hcoord
  exact Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0, hs0]

/-- Coordinate-leading instantiation of `HasIndepLeadingExponents`: if each $G_i$ has
`degLexLe`-minimal positive-degree term $X_i^{\ell_i}$ with $\ell_i \ge 1$, then
`HasIndepLeadingExponents G` holds. -/
theorem hasIndepLeadingExponents_of_coord_leading {n : ℕ} {R : Type*} [CommRing R]
    {G : Fin n → MvPowerSeries (Fin n) R} (ℓ : Fin n → ℕ) (hℓ : ∀ i, 1 ≤ ℓ i)
    (hlead : ∀ i, coeff (Finsupp.single i (ℓ i)) (G i) ≠ 0)
    (hmin : ∀ i α, α ≠ 0 → coeff α (G i) ≠ 0 → degLexLe (Finsupp.single i (ℓ i)) α) :
    HasIndepLeadingExponents G := by
  have hsingle_ne : ∀ i : Fin n, (Finsupp.single i (ℓ i) : Fin n →₀ ℕ) ≠ 0 := fun i h0 ↦ by
    have h1 := hℓ i
    have h2 := congrArg (fun ν : Fin n →₀ ℕ ↦ ν i) h0
    simp at h2; omega
  refine ⟨fun i ↦ isNonconstantFps_iff.mpr ⟨Finsupp.single i (ℓ i), hsingle_ne i, hlead i⟩,
    fun i ↦ Finsupp.single i (ℓ i), fun i ↦ ⟨?_, fun α hα ↦ ?_⟩, fun s₁ s₂ heq ↦ ?_⟩
  · exact coeff_sub_constantCoeff_ne_zero_iff.mpr ⟨hsingle_ne i, hlead i⟩
  · obtain ⟨hα0, hαc⟩ := coeff_sub_constantCoeff_ne_zero_iff.mp hα
    exact hmin i α hα0 hαc
  · refine Finsupp.ext fun j ↦ ?_
    have hcoord := congrArg (Finsupp.lapply (R := ℕ) j) heq
    simp only [map_sum, Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hcoord
    exact Nat.eq_of_mul_eq_mul_right (hℓ j) hcoord

/-- Sharp necessary and sufficient criterion for multivariate formal composition over a
topological field: under `HasIndepLeadingExponents G`, `HasFormalComp f G` holds if and only if
`HasBinomialSeries f G` holds. -/
theorem hasFormalComp_iff_hasBinomialSeries {n m : ℕ} {𝔽 : Type*} [Field 𝔽]
    [TopologicalSpace 𝔽] [IsTopologicalRing 𝔽]
    {f : MvPowerSeries (Fin n) 𝔽} {G : Fin n → MvPowerSeries (Fin m) 𝔽}
    (hG : HasIndepLeadingExponents G) :
    HasFormalComp f G ↔ HasBinomialSeries f G := by
  refine ⟨fun hcomp ↦ ?_, hasFormalComp_of_hasBinomialSeries⟩
  classical
  rcases hG with ⟨_, μ, hμ, hinj⟩
  let G₀ : Fin n → MvPowerSeries (Fin m) 𝔽 := fun i ↦ G i - C (constantCoeff (G i))
  let Φ : (Fin n →₀ ℕ) → (Fin m →₀ ℕ) := fun s ↦ ∑ i : Fin n, s i • μ i
  have hμ_deg : ∀ i : Fin n, 1 ≤ (μ i).degree := fun i ↦ by
    have hnz : μ i ≠ 0 := (coeff_sub_constantCoeff_ne_zero_iff.mp (hμ i).1).1
    have hdeg_ne : (μ i).degree ≠ 0 := fun h ↦ hnz ((Finsupp.degree_eq_zero_iff (μ i)).mp h)
    omega
  rw [hasBinomialSeries_iff]
  intro k
  induction k using (InvImage.wf Φ wellFounded_degLexLt).induction with
  | h k ih =>
    have hk_deg : k.degree ≤ (Φ k).degree := by
      rw [degree_eq_sum]
      have hΦ_deg : (Φ k).degree = ∑ i : Fin n, k i * (μ i).degree := by
        simp [Φ, map_sum, map_nsmul, smul_eq_mul]
      rw [hΦ_deg]
      exact Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_right (Nat.zero_le _) (hμ_deg i)
    have hk_mem : k ∈ hatAlphaLe n (Φ k).degree := mem_hatAlphaLe.mpr hk_deg
    let S : Finset (Fin n →₀ ℕ) :=
      (hatAlphaLe n (Φ k).degree).filter fun s ↦ degLexLt (Φ s) (Φ k)
    have hL_ne : coeff (Φ k) (fpsMonomial G₀ k) ≠ 0 := by
      rw [fpsMonomial_eq_prod,
        coeff_sum_nsmul_prod_pow_of_degLexLe Finset.univ (fun i _ ↦ (hμ i).2) k]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hμ i).1
    have hdecomp : ∀ β : Fin n →₀ ℕ,
        coeff (Φ k) (formalCompPartialSum f G β) =
          coeff (Φ k) (fpsMonomial G₀ k) * binomialPartialSum f G k β +
            ∑ s ∈ S, coeff (Φ k) (fpsMonomial G₀ s) * binomialPartialSum f G s β := fun β ↦ by
      rw [coeff_formalCompPartialSum_eq_sum_binomialPartialSum, ← Finset.add_sum_erase _ _ hk_mem]
      congr 1
      have hsub : S ⊆ (hatAlphaLe n (Φ k).degree).erase k := fun s hs ↦ by
        obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_erase.mpr ⟨fun hsk ↦ degLexLt_irrefl _ (hsk ▸ hlt), hmem⟩
      refine (Finset.sum_subset hsub fun s hs hnot ↦ ?_).symm
      obtain ⟨hsk, hmem⟩ := Finset.mem_erase.mp hs
      rcases degLexLt_trichotomy (Φ k) (Φ s) with hgt | heq | hlt
      · have hz : coeff (Φ k) (fpsMonomial G₀ s) = 0 := by
          rw [fpsMonomial_eq_prod]
          exact coeff_eq_zero_of_degLexLt_sum_nsmul Finset.univ (fun i _ ↦ (hμ i).2) s hgt
        rw [hz, zero_mul]
      · exact (hsk (hinj heq.symm)).elim
      · exact (hnot (Finset.mem_filter.mpr ⟨hmem, hlt⟩)).elim
    have hex_s : ∀ s : Fin n →₀ ℕ, ∃ c : 𝔽,
        s ∈ S → Tendsto (binomialPartialSum f G s) atTop (nhds c) := fun s ↦ by
      by_cases hs : s ∈ S
      · rcases ih s (Finset.mem_filter.mp hs).2 with ⟨c, hc⟩
        exact ⟨c, fun _ ↦ hc⟩
      · exact ⟨0, fun h ↦ (hs h).elim⟩
    choose cs hcs using hex_s
    have hR : Tendsto
        (fun β : Fin n →₀ ℕ ↦
          ∑ s ∈ S, coeff (Φ k) (fpsMonomial G₀ s) * binomialPartialSum f G s β)
        atTop (nhds (∑ s ∈ S, coeff (Φ k) (fpsMonomial G₀ s) * cs s)) :=
      tendsto_sum_finset S fun s hs ↦ (hcs s hs).const_mul _
    rcases hasFormalComp_iff.mp hcomp (Φ k) with ⟨ak, hak⟩
    have hprod_t : Tendsto
        (fun β : Fin n →₀ ℕ ↦ coeff (Φ k) (fpsMonomial G₀ k) * binomialPartialSum f G k β)
        atTop (nhds (ak - ∑ s ∈ S, coeff (Φ k) (fpsMonomial G₀ s) * cs s)) :=
      (hak.sub hR).congr fun β ↦ by rw [hdecomp β, add_sub_cancel_right]
    exact ⟨(coeff (Φ k) (fpsMonomial G₀ k))⁻¹ *
      (ak - ∑ s ∈ S, coeff (Φ k) (fpsMonomial G₀ s) * cs s),
      (hprod_t.const_mul _).congr fun β ↦ inv_mul_cancel_left₀ hL_ne _⟩

/-- Necessary and sufficient binomial-series criterion for univariate-outer formal composition
$g \circ f$ over a topological field when the inner multivariate series $f$ is non-constant. -/
theorem hasUniFormalComp_iff_hasBinomialSeries
    {m : ℕ} {𝔽 : Type*} [Field 𝔽] [TopologicalSpace 𝔽] [IsTopologicalRing 𝔽]
    {g : PowerSeries 𝔽} {f : MvPowerSeries (Fin m) 𝔽} (hf : IsNonconstantFps f) :
    HasUniFormalComp g f ↔
      ∀ s : ℕ, ∃ c : 𝔽,
        Tendsto
          (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
            (k.choose s : 𝔽) * PowerSeries.coeff k g * constantCoeff f ^ (k - s))
          atTop (nhds c) := by
  rw [← hasFormalComp_finOne_iff_hasUniFormalComp,
    hasFormalComp_iff_hasBinomialSeries (hasIndepLeadingExponents_finOne hf),
    hasBinomialSeries_iff]
  have hsum_eq : ∀ (s : ℕ) (β : Fin 1 →₀ ℕ),
      binomialPartialSum ((finOneAlgEquiv 𝔽).symm g) (fun _ : Fin 1 ↦ f)
          (Finsupp.single 0 s) β =
        ∑ k ∈ Finset.range (β 0 + 1),
          (k.choose s : 𝔽) * PowerSeries.coeff k g * constantCoeff f ^ (k - s) := fun s β ↦ by
    rw [binomialPartialSum_def]
    refine Finset.sum_bij (fun α _ ↦ α 0) ?_ ?_ ?_ ?_
    · exact fun α hα ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hα 0))
    · exact fun α₁ _ α₂ _ h0 ↦ Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0
    · intro k hk
      refine ⟨Finsupp.single 0 k, Finset.mem_Iic.mpr fun i ↦ ?_, by simp⟩
      rw [Subsingleton.elim i 0]; simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    · intro α _; simp; ring
  have hmono : Tendsto (fun N : ℕ ↦ Finsupp.single (0 : Fin 1) N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun β ↦
      ⟨β 0, fun N hN i ↦ by rw [Subsingleton.elim i 0]; simpa using hN⟩
  have hproj : Tendsto (fun β : Fin 1 →₀ ℕ ↦ β 0) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨Finsupp.single 0 N, fun β hβ ↦ by simpa using hβ 0⟩
  constructor
  · intro hb s
    rcases hb (Finsupp.single 0 s) with ⟨c, hc⟩
    exact ⟨c, (hc.comp hmono).congr fun N ↦ by simp [hsum_eq]⟩
  · intro hb s'
    have hs' : s' = Finsupp.single 0 (s' 0) :=
      Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0]; simp
    rw [hs']
    rcases hb (s' 0) with ⟨c, hc⟩
    exact ⟨c, (hc.comp hproj).congr fun β ↦ (hsum_eq (s' 0) β).symm⟩

end Necessity

end Papers.arxiv_2504_04433
