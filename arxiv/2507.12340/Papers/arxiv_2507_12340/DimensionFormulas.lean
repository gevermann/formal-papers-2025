module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erick Ross, "Dimension sequences of modular
   forms", arXiv:2507.12340 (v1), https://arxiv.org/abs/2507.12340, DOI:
   https://doi.org/10.1007/s40993-025-00659-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.DimensionTrace.AtkinLehnerLi
public import PaperLib.NumberTheory.ModularForms.DimensionTrace.ShimuraTraceFormulas

/-!
# Cusp-Form, Newspace, and Sign-Pattern Dimension Formulas

Formalizes Section 2 of Erick Ross, *Dimension sequences of modular forms* (`arXiv:2507.12340v1`,
`main.tex`, lines 205–296): explicit full-space and newspace
dimension formulas (Formula 2.1, Formula 2.2), sign-pattern trace
convolutions (Formula 2.3), $12$-periodicity of Atkin–Lehner traces
(Lemma 2.4), `FiniteDimensional ℂ` guards for `Module.finrank` under standard
Lean axioms, and the counterexample and Möbius-square repair of the prose Dirichlet convolution
identity preceding Formula 2.2.

## Main declarations

- **Finite-dimensionality guards and index positivity**:
  `Papers.arxiv_2507_12340.finiteDimensional_cuspForm_gamma0`,
  `Papers.arxiv_2507_12340.finiteDimensional_cuspFormsNewGamma0`,
  `Papers.arxiv_2507_12340.finiteDimensional_cuspFormsSignPattern`,
  `Papers.arxiv_2507_12340.finiteDimensional_cuspFormsNewSignPattern`,
  `Papers.arxiv_2507_12340.gamma0Psi_pos`, `Papers.arxiv_2507_12340.gamma0PsiNew_pos`.
- **Full-space and newspace dimension formulas (Formula 2.1,
  Formula 2.2)**:
  `Papers.arxiv_2507_12340.finrank_cuspForm_gamma0_rat_eq_shimuraCuspDimRat`,
  `Papers.arxiv_2507_12340.finrank_cuspForm_gamma0_eq_formula`,
  `Papers.arxiv_2507_12340.cuspDimNat`,
  `Papers.arxiv_2507_12340.finrank_cuspForm_gamma0_eq_cuspDimNat`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_eq_martinNewCuspDimRat`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_eq_formula`,
  `Papers.arxiv_2507_12340.newCuspDimNat`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_eq_newCuspDimNat`.
- **Prose convolution disproof and Möbius-square repair**:
  `Papers.arxiv_2507_12340.rossLiteralBeta`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_ne_sum_rossLiteralBeta`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_eq_sum_moebius_sq_of_pos`.
- **Sign-pattern trace convolutions (Formula 2.3) and Atkin–Lehner
  $12$-periodicity (Lemma 2.4)**:
  `Papers.arxiv_2507_12340.fastAtkinLehnerNewTraceRat`,
  `Papers.arxiv_2507_12340.trace_normalizedAtkinLehnerNewEnd_eq_fast`,
  `Papers.arxiv_2507_12340.fastAtkinLehnerNewTraceRat_add_twelve`,
  `Papers.arxiv_2507_12340.trace_normalizedAtkinLehnerOperatorCusp_add_twelve_of_squarefree`,
  `Papers.arxiv_2507_12340.trace_normalizedAtkinLehnerNewEnd_add_twelve`,
  `Papers.arxiv_2507_12340.fastSignPatternDimRat`,
  `Papers.arxiv_2507_12340.fastSignPatternDimNat`,
  `Papers.arxiv_2507_12340.fastNewSignPatternDimRat`,
  `Papers.arxiv_2507_12340.fastNewSignPatternDimNat`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_eq_fastSignPatternDimRat`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_eq_fastSignPatternDimNat`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsNewSignPattern_eq_fastNewSignPatternDimRat`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsNewSignPattern_eq_fastNewSignPatternDimNat`.

## Source correspondence

- Formula 2.1 (`arXiv:2507.12340v1`, lines 209–238):
  `Papers.arxiv_2507_12340.finrank_cuspForm_gamma0_eq_formula`,
  `Papers.arxiv_2507_12340.finrank_cuspForm_gamma0_rat_eq_shimuraCuspDimRat`,
  `Papers.arxiv_2507_12340.finrank_cuspForm_gamma0_eq_cuspDimNat`.
- Prose newspace convolution (lines 241–244): `Papers.arxiv_2507_12340.rossLiteralBeta`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_ne_sum_rossLiteralBeta`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_eq_sum_moebius_sq_of_pos`.
- Formula 2.2 (lines 246–278):
  `Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_eq_formula`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_eq_martinNewCuspDimRat`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_eq_newCuspDimNat`.
- Formula 2.3 (lines 282–288):
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_eq_fastSignPatternDimRat`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsNewSignPattern_eq_fastNewSignPatternDimRat`.
- Lemma 2.4 (lines 292–294):
  `Papers.arxiv_2507_12340.trace_normalizedAtkinLehnerOperatorCusp_add_twelve_of_squarefree`,
  `Papers.arxiv_2507_12340.trace_normalizedAtkinLehnerNewEnd_add_twelve`,
  `Papers.arxiv_2507_12340.fastAtkinLehnerNewTraceRat_add_twelve`.

## Formalization Notes

In `main.tex` (`arXiv:2507.12340v1`, lines 241–244), the prose
paragraph preceding Formula 2.2 defines the multiplicative function $\beta$ with
$\beta(p) = 2$ and $\beta(p^2) = -1$ (and $\beta(p^r) = 0$ for $r \ge 3$) and states
$\dim S_{2k}^{\mathrm{new}}(N) = \sum_{M \mid N} \beta(N / M) \dim S_{2k}(M)$. Relative to the
Dirichlet inverse $\mu * \mu$ of $d = \zeta * \zeta$ (which satisfies $(\mu * \mu)(p) = -2$ and
$(\mu * \mu)(p^2) = 1$), the signs at primes and prime squares are inverted: at $(N, k) = (2, 6)$
(weight $12$), $\dim S_{12}(1) = 1$ and $\dim S_{12}^{\mathrm{new}}(2) \le \dim S_{12}(2)$, whereas
the literal $\beta$-sum evaluates to $2 \dim S_{12}(1) + \dim S_{12}(2) = \dim S_{12}(2) + 2$. We
formalize the literal function as `Papers.arxiv_2507_12340.rossLiteralBeta`, disprove the literal
identity under standard Lean axioms in
`Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_ne_sum_rossLiteralBeta`, and prove the
repaired $\mu * \mu$ convolution under standard Lean axioms in
`Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_eq_sum_moebius_sq_of_pos`. Displayed
Formula 2.2 itself is unaffected because its invariants $\psi', \nu'_\infty, \nu'_2,
\nu'_3, \mu$ were derived from $(\mu * \mu)$.
-/

public section

namespace Papers.arxiv_2507_12340

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm PaperLib.ModularForm
  UpperHalfPlane
open scoped ArithmeticFunction.Moebius MatrixGroups ModularForm TauCeti.ExactDivisor

/-! ### 1. Finite-dimensionality guards and index positivity -/

section FiniteDimensionalAndPositivity

/-- For every level $N \ge 1$ and weight $k \in \mathbb{Z}$, $S_k(\Gamma_0(N))$ is
finite-dimensional over $\mathbb{C}$, guarding `Module.finrank` against totalized zero fallback. -/
theorem finiteDimensional_cuspForm_gamma0 {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    FiniteDimensional ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) := by
  have : NeZero N := ⟨by omega⟩
  let _ : ∀ M : N.divisors, Finite (DivisorNewform M k) := fun M ↦ finite_divisorNewform M k
  exact Module.Finite.of_basis (atkinLehnerLiBasis N k)

/-- For every level $N \ge 1$ and weight $k \in \mathbb{Z}$, $S_k^{\mathrm{new}}(\Gamma_0(N))$ is
finite-dimensional over $\mathbb{C}$. -/
theorem finiteDimensional_cuspFormsNewGamma0 {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    FiniteDimensional ℂ (cuspFormsNewGamma0 N k) := by
  have := finiteDimensional_cuspForm_gamma0 hN k; infer_instance

/-- For squarefree level $N$, sign pattern $\sigma$, and weight $k \in \mathbb{Z}$,
$S_k^\sigma(\Gamma_0(N))$ is finite-dimensional over $\mathbb{C}$. -/
theorem finiteDimensional_cuspFormsSignPattern {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) (k : ℤ) :
    FiniteDimensional ℂ (cuspFormsSignPattern hsq σ k) := by
  have := finiteDimensional_cuspForm_gamma0 (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero) k
  infer_instance

/-- For squarefree level $N$, sign pattern $\sigma$, and weight $k \in \mathbb{Z}$,
$S_k^{\mathrm{new}, \sigma}(\Gamma_0(N))$ is finite-dimensional over $\mathbb{C}$. -/
theorem finiteDimensional_cuspFormsNewSignPattern {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) (k : ℤ) :
    FiniteDimensional ℂ (cuspFormsNewSignPattern hsq σ k) := by
  have := finiteDimensional_cuspForm_gamma0 (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero) k
  infer_instance

/-- For every level $N \ge 1$, the Dedekind index $\psi(N)$ satisfies $1 \le \psi(N)$. -/
theorem gamma0Psi_pos {N : ℕ} (hN : 1 ≤ N) : 1 ≤ gamma0Psi N := by
  rw [gamma0Psi_def, ite_eq_right (by omega)]
  refine Finset.one_le_prod fun p hp ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  exact Nat.mul_pos (by omega) (Nat.pow_pos hp_prime.pos)

/-- For every level $N \ge 1$, the newspace index $\psi'(N)$ satisfies $1 \le \psi'(N)$. -/
theorem gamma0PsiNew_pos {N : ℕ} (hN : 1 ≤ N) : 1 ≤ gamma0PsiNew N := by
  rw [gamma0PsiNew_def, ite_eq_right (by omega)]
  refine Finset.one_le_prod fun p hp ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hpsq : p + 2 ≤ p ^ 2 := by nlinarith
  dsimp only
  split_ifs with hr1 hr2
  · omega
  · omega
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos hp_prime.pos)

private lemma eq_num_toNat_of_natCast_eq {n : ℕ} {q : ℚ} (h : (n : ℚ) = q) :
    n = q.num.toNat := by
  rw [← h, Rat.num_natCast, Int.toNat_natCast]

end FiniteDimensionalAndPositivity

/-! ### 2. Full-space dimension formula (Formula 2.1) -/

section FullSpaceFormula

/-- Rational dimension identity for $S_{2k}(\Gamma_0(N))$ ($N, k \ge 1$) via
`PaperLib.ModularForm.shimuraCuspDimRat`. -/
theorem finrank_cuspForm_gamma0_rat_eq_shimuraCuspDimRat {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ((Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) : ℕ) : ℚ) =
      shimuraCuspDimRat N k := by
  have : NeZero N := ⟨by omega⟩
  exact finrank_cuspForm_gamma0_eq_shimuraCuspDimRat N k hk

/-- Explicit full-space cusp-form dimension formula (Formula 2.1): for $N, k \ge 1$,
$\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N)) = \frac{2k - 1}{12}\psi(N) - \frac{1}{2}\nu_\infty(N)
+ c_2(k)\nu_2(N) + c_3(k)\nu_3(N) + \delta_{k, 1}$. -/
theorem finrank_cuspForm_gamma0_eq_formula {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ((Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) : ℕ) : ℚ) =
      ((2 * (k : ℚ) - 1) / 12) * (gamma0Psi N : ℚ) - (1 / 2 : ℚ) * (gamma0CuspCount N : ℚ) +
        cuspDimCoeff2 k * (gamma0Elliptic2Count N : ℚ) +
        cuspDimCoeff3 k * (gamma0Elliptic3Count N : ℚ) +
        if k = 1 then 1 else 0 :=
  (finrank_cuspForm_gamma0_rat_eq_shimuraCuspDimRat hN hk).trans (shimuraCuspDimRat_def N k)

/-- Kernel-computable natural-number evaluator for $\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))$. -/
@[expose] def cuspDimNat (N k : ℕ) : ℕ := (shimuraCuspDimRat N k).num.toNat

/-- Defining equation for `cuspDimNat`. -/
theorem cuspDimNat_def (N k : ℕ) : cuspDimNat N k = (shimuraCuspDimRat N k).num.toNat := rfl

/-- Identification of $\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))$ ($N, k \ge 1$) with `cuspDimNat N k`.
-/
theorem finrank_cuspForm_gamma0_eq_cuspDimNat {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) = cuspDimNat N k :=
  eq_num_toNat_of_natCast_eq (finrank_cuspForm_gamma0_rat_eq_shimuraCuspDimRat hN hk)

/-- Casting `cuspDimNat N k` ($N, k \ge 1$) to $\mathbb{Q}$ recovers `shimuraCuspDimRat N k`. -/
theorem cuspDimNat_cast_rat {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    (cuspDimNat N k : ℚ) = shimuraCuspDimRat N k := by
  rw [← finrank_cuspForm_gamma0_eq_cuspDimNat hN hk,
    finrank_cuspForm_gamma0_rat_eq_shimuraCuspDimRat hN hk]

end FullSpaceFormula

/-! ### 3. Prose convolution disproof and sharp Möbius-square repair -/

section ProseConvolutionErratum

/-- The literal multiplicative function $\beta$ in the prose preceding Formula 2.2:
$\beta(0) = 0$, $\beta(1) = 1$, $\beta(p) = 2$, $\beta(p^2) = -1$, and $\beta(p^r) = 0$ for
$r \ge 3$ on prime powers. -/
@[expose] def rossLiteralBeta (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors,
    let r := n.factorization p
    if r = 1 then 2 else if r = 2 then -1 else 0

/-- Defining equation for `rossLiteralBeta`. -/
theorem rossLiteralBeta_def (n : ℕ) : rossLiteralBeta n =
    if n = 0 then 0 else ∏ p ∈ n.primeFactors,
      let r := n.factorization p
      if r = 1 then 2 else if r = 2 then -1 else 0 := rfl

@[simp, grind =] theorem rossLiteralBeta_zero : rossLiteralBeta 0 = 0 := rfl

@[simp, grind =] theorem rossLiteralBeta_one : rossLiteralBeta 1 = 1 := by
  simp [rossLiteralBeta_def]

/-- Prime-power evaluation of `rossLiteralBeta` for $p$ prime and $r \ge 1$. -/
theorem rossLiteralBeta_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    rossLiteralBeta (p ^ r) = if r = 1 then 2 else if r = 2 then -1 else 0 := by
  rw [rossLiteralBeta_def, ite_eq_right (pow_ne_zero r hp.ne_zero),
    Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

@[simp] theorem rossLiteralBeta_prime {p : ℕ} (hp : p.Prime) : rossLiteralBeta p = 2 := by
  simpa using rossLiteralBeta_prime_pow hp le_rfl

@[simp] theorem rossLiteralBeta_prime_sq {p : ℕ} (hp : p.Prime) :
    rossLiteralBeta (p ^ 2) = -1 := by
  simpa using rossLiteralBeta_prime_pow hp (by decide : 1 ≤ 2)

@[simp] theorem rossLiteralBeta_prime_pow_of_three_le {p r : ℕ} (hp : p.Prime) (hr : 3 ≤ r) :
    rossLiteralBeta (p ^ r) = 0 := by
  rw [rossLiteralBeta_prime_pow hp (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Multiplicativity of `rossLiteralBeta` on coprime natural numbers. -/
theorem rossLiteralBeta_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    rossLiteralBeta (a * b) = rossLiteralBeta a * rossLiteralBeta b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  simp only [rossLiteralBeta_def, mul_ne_zero ha hb, ha, hb, ↓reduceIte]
  rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]
  congr 1 <;> refine Finset.prod_congr rfl fun p hp ↦ ?_
  · have h0 : b.factorization p = 0 := Finsupp.notMem_support_iff.mp <|
      Nat.support_factorization b ▸ Finset.disjoint_left.mp hab.disjoint_primeFactors hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, h0, add_zero]
  · have h0 : a.factorization p = 0 := Finsupp.notMem_support_iff.mp <|
      Nat.support_factorization a ▸ Finset.disjoint_right.mp hab.disjoint_primeFactors hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, h0, zero_add]

/-- Disproof under standard Lean axioms of the literal $\beta$-convolution formula at
$(N, k) = (2, 6)$ (weight $12$): $\dim_{\mathbb{C}} S_{12}^{\mathrm{new}}(\Gamma_0(2)) \le
\dim_{\mathbb{C}} S_{12}(\Gamma_0(2))$, whereas $\sum_{M \mid 2} \beta(2 / M)
\dim_{\mathbb{C}} S_{12}(\Gamma_0(M)) = \dim_{\mathbb{C}} S_{12}(\Gamma_0(2)) + 2$. -/
theorem finrank_cuspFormsNewGamma0_ne_sum_rossLiteralBeta :
    (Module.finrank ℂ (cuspFormsNewGamma0 2 (2 * (6 : ℤ))) : ℤ) ≠
      ∑ M ∈ (2 : ℕ).divisors,
        rossLiteralBeta (2 / M) *
          (Module.finrank ℂ (CuspForm ((Gamma0 M).map (mapGL ℝ)) (2 * (6 : ℤ))) : ℤ) := by
  have : FiniteDimensional ℂ (CuspForm ((Gamma0 2).map (mapGL ℝ)) (2 * (6 : ℤ))) :=
    finiteDimensional_cuspForm_gamma0 (by decide) (2 * (6 : ℤ))
  have hle : Module.finrank ℂ (cuspFormsNewGamma0 2 (2 * (6 : ℤ))) ≤
      Module.finrank ℂ (CuspForm ((Gamma0 2).map (mapGL ℝ)) (2 * (6 : ℤ))) :=
    Submodule.finrank_le (cuspFormsNewGamma0 2 (2 * (6 : ℤ)))
  have hdim1_rat := finrank_cuspForm_gamma0_one (k := 6) (by decide)
  have hshim1 : shimuraCuspDimRat 1 6 = 1 := by
    rw [shimuraCuspDimRat_def, gamma0Psi_one, gamma0CuspCount_one, gamma0Elliptic2Count_one,
      gamma0Elliptic3Count_one, cuspDimCoeff2_def, cuspDimCoeff3_def]
    norm_num
  rw [hshim1] at hdim1_rat
  have hdim1 : Module.finrank ℂ (CuspForm ((Gamma0 1).map (mapGL ℝ)) (2 * (6 : ℤ))) = 1 := by
    exact_mod_cast hdim1_rat
  rw [show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    show (2 : ℕ) / 1 = 2 by rfl, show (2 : ℕ) / 2 = 1 by rfl,
    rossLiteralBeta_prime Nat.prime_two, rossLiteralBeta_one, hdim1]
  omega

/-- Repaired Dirichlet convolution under standard Lean axioms expressing
$\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))$ ($N \ge 1$) via $\mu * \mu$ (with
$(\mu * \mu)(p) = -2$, $(\mu * \mu)(p^2) = 1$, and $(\mu * \mu)(p^r) = 0$ for $r \ge 3$). -/
theorem finrank_cuspFormsNewGamma0_eq_sum_moebius_sq_of_pos {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) : ℤ) =
      ∑ M ∈ N.divisors,
        (ArithmeticFunction.moebius * ArithmeticFunction.moebius) (N / M) *
          (Module.finrank ℂ (CuspForm ((Gamma0 M).map (mapGL ℝ)) (2 * (k : ℤ))) : ℤ) := by
  have : NeZero N := ⟨by omega⟩
  exact finrank_cuspFormsNewGamma0_eq_sum_moebius_sq N (2 * (k : ℤ))

end ProseConvolutionErratum

/-! ### 4. Newspace dimension formula (Formula 2.2) -/

section NewSpaceFormula

/-- Rational dimension identity for $S_{2k}^{\mathrm{new}}(\Gamma_0(N))$ ($N, k \ge 1$) via
`PaperLib.ModularForm.martinNewCuspDimRat`. -/
theorem finrank_cuspFormsNewGamma0_eq_martinNewCuspDimRat {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ((Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) : ℕ) : ℚ) =
      martinNewCuspDimRat N k := by
  have : NeZero N := ⟨by omega⟩
  rw [finrank_cuspFormsNewGamma0_rat_eq_sum_moebius_sq N (2 * (k : ℤ)),
    martinNewCuspDimRat_eq_sum_moebius_sq hN k]
  exact Finset.sum_congr rfl fun M hM ↦ by
    rw [finrank_cuspForm_gamma0_rat_eq_shimuraCuspDimRat (Nat.pos_of_mem_divisors hM) hk]

/-- Explicit newspace cusp-form dimension formula (Formula 2.2): for $N, k \ge 1$,
$\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N)) = \frac{2k - 1}{12}\psi'(N)
- \frac{1}{2}\nu'_\infty(N) + c_2(k)\nu'_2(N) + c_3(k)\nu'_3(N) + \delta_{k, 1}\mu(N)$. -/
theorem finrank_cuspFormsNewGamma0_eq_formula {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ((Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) : ℕ) : ℚ) =
      ((2 * (k : ℚ) - 1) / 12) * (gamma0PsiNew N : ℚ) -
        (1 / 2 : ℚ) * (gamma0CuspNew N : ℚ) +
        cuspDimCoeff2 k * (gamma0Elliptic2New N : ℚ) +
        cuspDimCoeff3 k * (gamma0Elliptic3New N : ℚ) +
        if k = 1 then (ArithmeticFunction.moebius N : ℚ) else 0 := by
  rw [finrank_cuspFormsNewGamma0_eq_martinNewCuspDimRat hN hk, martinNewCuspDimRat_def,
    gamma0Mobius_eq_moebius]

/-- Kernel-computable natural-number evaluator for
$\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))$. -/
@[expose] def newCuspDimNat (N k : ℕ) : ℕ := (martinNewCuspDimRat N k).num.toNat

/-- Defining equation for `newCuspDimNat`. -/
theorem newCuspDimNat_def (N k : ℕ) : newCuspDimNat N k = (martinNewCuspDimRat N k).num.toNat :=
  rfl

/-- Identification of $\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))$ ($N, k \ge 1$) with
`newCuspDimNat N k`. -/
theorem finrank_cuspFormsNewGamma0_eq_newCuspDimNat {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) = newCuspDimNat N k :=
  eq_num_toNat_of_natCast_eq (finrank_cuspFormsNewGamma0_eq_martinNewCuspDimRat hN hk)

/-- Casting `newCuspDimNat N k` ($N, k \ge 1$) to $\mathbb{Q}$ recovers
`martinNewCuspDimRat N k`. -/
theorem newCuspDimNat_cast_rat {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    (newCuspDimNat N k : ℚ) = martinNewCuspDimRat N k := by
  rw [← finrank_cuspFormsNewGamma0_eq_newCuspDimNat hN hk,
    finrank_cuspFormsNewGamma0_eq_martinNewCuspDimRat hN hk]

end NewSpaceFormula

/-! ### 5. Sign-pattern trace convolutions and Atkin–Lehner $12$-periodicity -/

section SignPatternTracesAndPeriodicity

/-- Computable rational evaluator for the newspace Atkin–Lehner trace
$\mathrm{Tr}_{S_{2k}^{\mathrm{new}}(\Gamma_0(N))}(\mathcal{W}_d)$ at squarefree level $N$. -/
@[expose] def fastAtkinLehnerNewTraceRat (N d k : ℕ) : ℚ :=
  ∑ M ∈ N.divisors.filter (d ∣ ·),
    ((-2 : ℚ) ^ (N / M).primeFactors.card) *
      (if d = 1 then shimuraCuspDimRat M k else fastAtkinLehnerCuspTraceRat M d k)

/-- Defining equation for `fastAtkinLehnerNewTraceRat`. -/
theorem fastAtkinLehnerNewTraceRat_def (N d k : ℕ) :
    fastAtkinLehnerNewTraceRat N d k =
      ∑ M ∈ N.divisors.filter (d ∣ ·),
        ((-2 : ℚ) ^ (N / M).primeFactors.card) *
          (if d = 1 then shimuraCuspDimRat M k else fastAtkinLehnerCuspTraceRat M d k) := rfl

/-- Identification of $\mathrm{Tr}_{S_{2k}^{\mathrm{new}}(\Gamma_0(N))}(\mathcal{W}_d)$ ($N$
squarefree, $d \parallel N$, $k \ge 1$) with `fastAtkinLehnerNewTraceRat N d k`. -/
theorem trace_normalizedAtkinLehnerNewEnd_eq_fast {N d : ℕ} (hsq : Squarefree N)
    (hd : d ∥ N) {k : ℕ} (hk : 1 ≤ k) :
    LinearMap.trace ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ)))
        (normalizedAtkinLehnerNewEnd hd (2 * (k : ℤ))) =
      (fastAtkinLehnerNewTraceRat N d k : ℂ) := by
  rw [trace_normalizedAtkinLehnerNewEnd_eq_sum_full hsq hd (2 * (k : ℤ)),
    fastAtkinLehnerNewTraceRat_def, Rat.cast_sum,
    ← Finset.sum_attach (N.divisors.filter (d ∣ ·))]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  obtain ⟨hMdiv, _⟩ := Finset.mem_filter.mp M.2
  have hM1 : 1 ≤ M.1 := Nat.pos_of_mem_divisors hMdiv
  have : NeZero M.1 := ⟨by omega⟩
  have hsqM : Squarefree M.1 := hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hMdiv)
  rw [Rat.cast_mul]; congr 1
  · push_cast; rfl
  · rcases eq_or_ne d 1 with rfl | hd1
    · rw [ite_eq_left rfl, trace_normalizedAtkinLehnerOperatorCusp_one,
        ← finrank_cuspForm_gamma0_rat_eq_shimuraCuspDimRat hM1 hk, Rat.cast_natCast]
    · rw [ite_eq_right hd1]; exact trace_normalizedAtkinLehnerOperatorCusp_eq_fast hsqM _ hd1 hk

/-- $12$-periodicity under standard Lean axioms of `fastAtkinLehnerNewTraceRat N d k` for $d \neq 1$
and $k \ge 2$. -/
theorem fastAtkinLehnerNewTraceRat_add_twelve {N d : ℕ} (hd1 : d ≠ 1) {k : ℕ} (hk : 2 ≤ k) :
    fastAtkinLehnerNewTraceRat N d (k + 12) = fastAtkinLehnerNewTraceRat N d k := by
  rw [fastAtkinLehnerNewTraceRat_def, fastAtkinLehnerNewTraceRat_def]
  exact Finset.sum_congr rfl fun M _ ↦ by
    rw [ite_eq_right hd1, ite_eq_right hd1, fastAtkinLehnerCuspTraceRat_add_twelve hk]

/-- Full-space Atkin–Lehner trace $12$-periodicity (Lemma 2.4): for squarefree
$N$, $d \parallel N$ with $d \neq 1$, and $k \ge 2$,
$\mathrm{Tr}_{S_{2(k + 12)}(\Gamma_0(N))}(\mathcal{W}_d) =
\mathrm{Tr}_{S_{2k}(\Gamma_0(N))}(\mathcal{W}_d)$. -/
theorem trace_normalizedAtkinLehnerOperatorCusp_add_twelve_of_squarefree
    {N d : ℕ} (hsq : Squarefree N) (hd : d ∥ N) (hd1 : d ≠ 1) {k : ℕ} (hk : 2 ≤ k) :
    LinearMap.trace ℂ
        (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * ((k + 12 : ℕ) : ℤ)))
        (hd.normalizedAtkinLehnerOperatorCusp (2 * ((k + 12 : ℕ) : ℤ))) =
      LinearMap.trace ℂ
        (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ)))
        (hd.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ))) := by
  have : NeZero N := ⟨hsq.ne_zero⟩
  exact trace_normalizedAtkinLehnerOperatorCusp_add_twelve hsq hd hd1 hk

/-- Newspace Atkin–Lehner trace $12$-periodicity (Lemma 2.4): for squarefree
$N$, $d \parallel N$ with $d \neq 1$, and $k \ge 2$,
$\mathrm{Tr}_{S_{2(k + 12)}^{\mathrm{new}}(\Gamma_0(N))}(\mathcal{W}_d) =
\mathrm{Tr}_{S_{2k}^{\mathrm{new}}(\Gamma_0(N))}(\mathcal{W}_d)$. -/
theorem trace_normalizedAtkinLehnerNewEnd_add_twelve
    {N d : ℕ} (hsq : Squarefree N) (hd : d ∥ N) (hd1 : d ≠ 1) {k : ℕ} (hk : 2 ≤ k) :
    LinearMap.trace ℂ (cuspFormsNewGamma0 N (2 * ((k + 12 : ℕ) : ℤ)))
        (normalizedAtkinLehnerNewEnd hd (2 * ((k + 12 : ℕ) : ℤ))) =
      LinearMap.trace ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ)))
        (normalizedAtkinLehnerNewEnd hd (2 * (k : ℤ))) := by
  rw [trace_normalizedAtkinLehnerNewEnd_eq_fast hsq hd (by omega),
    trace_normalizedAtkinLehnerNewEnd_eq_fast hsq hd (by omega),
    fastAtkinLehnerNewTraceRat_add_twelve hd1 hk]

/-- Computable rational evaluator for $\dim_{\mathbb{C}} S_{2k}^\sigma(\Gamma_0(N))$ at squarefree
level $N$. -/
@[expose] def fastSignPatternDimRat (N : ℕ) (σ : ℕ → ℤ) (k : ℕ) : ℚ :=
  ((2 : ℚ) ^ N.primeFactors.card)⁻¹ *
    (shimuraCuspDimRat N k +
      ∑ d ∈ N.divisors.erase 1, (σ d : ℚ) * fastAtkinLehnerCuspTraceRat N d k)

/-- Defining equation for `fastSignPatternDimRat`. -/
theorem fastSignPatternDimRat_def (N : ℕ) (σ : ℕ → ℤ) (k : ℕ) :
    fastSignPatternDimRat N σ k =
      ((2 : ℚ) ^ N.primeFactors.card)⁻¹ *
        (shimuraCuspDimRat N k +
          ∑ d ∈ N.divisors.erase 1, (σ d : ℚ) * fastAtkinLehnerCuspTraceRat N d k) := rfl

/-- Kernel-computable natural-number evaluator for
$\dim_{\mathbb{C}} S_{2k}^\sigma(\Gamma_0(N))$. -/
@[expose] def fastSignPatternDimNat (N : ℕ) (σ : ℕ → ℤ) (k : ℕ) : ℕ :=
  (fastSignPatternDimRat N σ k).num.toNat

/-- Defining equation for `fastSignPatternDimNat`. -/
theorem fastSignPatternDimNat_def (N : ℕ) (σ : ℕ → ℤ) (k : ℕ) :
    fastSignPatternDimNat N σ k = (fastSignPatternDimRat N σ k).num.toNat := rfl

/-- Computable rational evaluator for $\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}, \sigma}(\Gamma_0(N))$
at squarefree level $N$. -/
@[expose] def fastNewSignPatternDimRat (N : ℕ) (σ : ℕ → ℤ) (k : ℕ) : ℚ :=
  ((2 : ℚ) ^ N.primeFactors.card)⁻¹ *
    (martinNewCuspDimRat N k +
      ∑ d ∈ N.divisors.erase 1, (σ d : ℚ) * fastAtkinLehnerNewTraceRat N d k)

/-- Defining equation for `fastNewSignPatternDimRat`. -/
theorem fastNewSignPatternDimRat_def (N : ℕ) (σ : ℕ → ℤ) (k : ℕ) :
    fastNewSignPatternDimRat N σ k =
      ((2 : ℚ) ^ N.primeFactors.card)⁻¹ *
        (martinNewCuspDimRat N k +
          ∑ d ∈ N.divisors.erase 1, (σ d : ℚ) * fastAtkinLehnerNewTraceRat N d k) := rfl

/-- Kernel-computable natural-number evaluator for
$\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}, \sigma}(\Gamma_0(N))$. -/
@[expose] def fastNewSignPatternDimNat (N : ℕ) (σ : ℕ → ℤ) (k : ℕ) : ℕ :=
  (fastNewSignPatternDimRat N σ k).num.toNat

/-- Defining equation for `fastNewSignPatternDimNat`. -/
theorem fastNewSignPatternDimNat_def (N : ℕ) (σ : ℕ → ℤ) (k : ℕ) :
    fastNewSignPatternDimNat N σ k = (fastNewSignPatternDimRat N σ k).num.toNat := rfl

private lemma signPattern_eq_prod_of_primeFactors {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) {g : ℕ → ℤ} (hg : ∀ p ∈ N.primeFactors, σ p = g p) :
    ∀ d ∈ N.divisors.erase 1, σ d = ∏ p ∈ d.primeFactors, g p := fun d hd ↦ by
  have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
  rw [σ.map_eq_prod_primeFactors hsq hd_dvd]
  exact Finset.prod_congr rfl fun p hp ↦ hg p (Nat.primeFactors_mono hd_dvd hsq.ne_zero hp)

/-- Rewrites `fastSignPatternDimNat N σ k` into a concrete prime-factor product. -/
theorem fastSignPatternDimNat_eq_of_primeFactors {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) {g : ℕ → ℤ} (hg : ∀ p ∈ N.primeFactors, σ p = g p) (k : ℕ) :
    fastSignPatternDimNat N σ k =
      fastSignPatternDimNat N (fun d ↦ ∏ p ∈ d.primeFactors, g p) k := by
  rw [fastSignPatternDimNat_def, fastSignPatternDimNat_def,
    fastSignPatternDimRat_def, fastSignPatternDimRat_def]
  congr 4
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [signPattern_eq_prod_of_primeFactors hsq σ hg d hd]

/-- Rewrites `fastNewSignPatternDimNat N σ k` into a concrete prime-factor product. -/
theorem fastNewSignPatternDimNat_eq_of_primeFactors {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) {g : ℕ → ℤ} (hg : ∀ p ∈ N.primeFactors, σ p = g p) (k : ℕ) :
    fastNewSignPatternDimNat N σ k =
      fastNewSignPatternDimNat N (fun d ↦ ∏ p ∈ d.primeFactors, g p) k := by
  rw [fastNewSignPatternDimNat_def, fastNewSignPatternDimNat_def,
    fastNewSignPatternDimRat_def, fastNewSignPatternDimRat_def]
  congr 4
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [signPattern_eq_prod_of_primeFactors hsq σ hg d hd]

/-- Computable rational sign-pattern dimension formula (Formula 2.3):
for squarefree $N$, sign pattern $\sigma$, and $k \ge 1$,
$\dim_{\mathbb{C}} S_{2k}^\sigma(\Gamma_0(N)) = \mathrm{fastSignPatternDimRat}(N, \sigma, k)$. -/
theorem finrank_cuspFormsSignPattern_eq_fastSignPatternDimRat {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) {k : ℕ} (hk : 1 ≤ k) :
    ((Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) : ℕ) : ℚ) =
      fastSignPatternDimRat N σ k := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hsq.ne_zero
  have : NeZero N := ⟨hsq.ne_zero⟩
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_natCast, finrank_cuspFormsSignPattern_eq_sum_trace hsq σ (2 * (k : ℤ))]
  have hterm : ∀ d ∈ N.divisors.attach,
      (σ d.1 : ℂ) *
        LinearMap.trace ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ)))
          ((isExactDivisor_of_dvd_of_squarefree hsq
              (Nat.dvd_of_mem_divisors d.2)).normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ))) =
      if d.1 = 1 then (shimuraCuspDimRat N k : ℂ)
      else (σ d.1 : ℂ) * (fastAtkinLehnerCuspTraceRat N d.1 k : ℂ) := fun d _ ↦ by
    rcases eq_or_ne d.1 1 with hd1 | hd1
    · rw [ite_eq_left hd1]
      have hex1 : 1 ∥ N := TauCeti.Nat.isExactDivisor_one
      have hcongr : (isExactDivisor_of_dvd_of_squarefree hsq
          (Nat.dvd_of_mem_divisors d.2)).normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ)) =
          hex1.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ)) :=
        LinearMap.ext fun f ↦
          TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperatorCusp_congr _ hex1 hd1 _ f
      rw [hcongr, hd1, σ.map_one, Int.cast_one, one_mul,
        trace_normalizedAtkinLehnerOperatorCusp_one N hex1 (2 * (k : ℤ)),
        ← finrank_cuspForm_gamma0_rat_eq_shimuraCuspDimRat hN1 hk, Rat.cast_natCast]
    · rw [ite_eq_right hd1, trace_normalizedAtkinLehnerOperatorCusp_eq_fast hsq _ hd1 hk]
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_attach N.divisors (fun d ↦
      if d = 1 then (shimuraCuspDimRat N k : ℂ)
      else (σ d : ℂ) * (fastAtkinLehnerCuspTraceRat N d k : ℂ)),
    ← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨one_dvd N, hsq.ne_zero⟩),
    ite_eq_left rfl,
    Finset.sum_congr rfl fun d hd ↦ ite_eq_right (Finset.ne_of_mem_erase hd),
    fastSignPatternDimRat_def]
  push_cast; rfl

/-- Identification of $\dim_{\mathbb{C}} S_{2k}^\sigma(\Gamma_0(N))$ ($N$ squarefree, $k \ge 1$)
with `fastSignPatternDimNat N σ k`. -/
theorem finrank_cuspFormsSignPattern_eq_fastSignPatternDimNat {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) =
      fastSignPatternDimNat N σ k :=
  eq_num_toNat_of_natCast_eq (finrank_cuspFormsSignPattern_eq_fastSignPatternDimRat hsq σ hk)

/-- Computable rational newspace sign-pattern dimension formula
(Formula 2.3): for squarefree $N$, sign pattern $\sigma$, and $k \ge 1$,
$\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}, \sigma}(\Gamma_0(N)) =
\mathrm{fastNewSignPatternDimRat}(N, \sigma, k)$. -/
theorem finrank_cuspFormsNewSignPattern_eq_fastNewSignPatternDimRat {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) {k : ℕ} (hk : 1 ≤ k) :
    ((Module.finrank ℂ (cuspFormsNewSignPattern hsq σ (2 * (k : ℤ))) : ℕ) : ℚ) =
      fastNewSignPatternDimRat N σ k := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hsq.ne_zero
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_natCast, finrank_cuspFormsNewSignPattern_eq_sum_trace hsq σ (2 * (k : ℤ))]
  have hterm : ∀ d ∈ N.divisors.attach,
      (σ d.1 : ℂ) *
        LinearMap.trace ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ)))
          (normalizedAtkinLehnerNewEnd
            (isExactDivisor_of_dvd_of_squarefree hsq (Nat.dvd_of_mem_divisors d.2))
            (2 * (k : ℤ))) =
      if d.1 = 1 then (martinNewCuspDimRat N k : ℂ)
      else (σ d.1 : ℂ) * (fastAtkinLehnerNewTraceRat N d.1 k : ℂ) := fun d _ ↦ by
    rcases eq_or_ne d.1 1 with hd1 | hd1
    · rw [ite_eq_left hd1]
      have hex1 : 1 ∥ N := TauCeti.Nat.isExactDivisor_one
      have hcongr : normalizedAtkinLehnerNewEnd
          (isExactDivisor_of_dvd_of_squarefree hsq (Nat.dvd_of_mem_divisors d.2))
          (2 * (k : ℤ)) = normalizedAtkinLehnerNewEnd hex1 (2 * (k : ℤ)) :=
        LinearMap.ext fun f ↦ Subtype.ext <| by
          rw [coe_normalizedAtkinLehnerNewEnd_apply, coe_normalizedAtkinLehnerNewEnd_apply]
          exact TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperatorCusp_congr _ hex1 hd1 _ f.1
      rw [hcongr, hd1, σ.map_one, Int.cast_one, one_mul,
        trace_normalizedAtkinLehnerNewEnd_one N hex1 (2 * (k : ℤ)),
        ← finrank_cuspFormsNewGamma0_eq_martinNewCuspDimRat hN1 hk, Rat.cast_natCast]
    · rw [ite_eq_right hd1, trace_normalizedAtkinLehnerNewEnd_eq_fast hsq _ hk]
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_attach N.divisors (fun d ↦
      if d = 1 then (martinNewCuspDimRat N k : ℂ)
      else (σ d : ℂ) * (fastAtkinLehnerNewTraceRat N d k : ℂ)),
    ← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨one_dvd N, hsq.ne_zero⟩),
    ite_eq_left rfl,
    Finset.sum_congr rfl fun d hd ↦ ite_eq_right (Finset.ne_of_mem_erase hd),
    fastNewSignPatternDimRat_def]
  push_cast; rfl

/-- Identification of $\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}, \sigma}(\Gamma_0(N))$ ($N$
squarefree, $k \ge 1$) with `fastNewSignPatternDimNat N σ k`. -/
theorem finrank_cuspFormsNewSignPattern_eq_fastNewSignPatternDimNat {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsNewSignPattern hsq σ (2 * (k : ℤ))) =
      fastNewSignPatternDimNat N σ k :=
  eq_num_toNat_of_natCast_eq (finrank_cuspFormsNewSignPattern_eq_fastNewSignPatternDimRat hsq σ hk)

end SignPatternTracesAndPeriodicity

end Papers.arxiv_2507_12340
