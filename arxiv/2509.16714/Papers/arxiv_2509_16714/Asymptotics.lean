module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Maarten V. de Hoop, Youjun
   Deng, Ching-Lung Lin, Gen Nakamura, "Clustered Eigenvalue Problem for Glassy State Relaxation
   and Its Inverse Problem", arXiv:2509.16714, https://arxiv.org/abs/2509.16714v1, DOI:
   https://doi.org/10.1137/25m1767315. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16714.CharacteristicRoots
public import Papers.arxiv_2509_16714.InverseProblem

import Mathlib.Topology.Algebra.Polynomial

/-!
# Asymptotic Stability, Convergence Rates, and Benchmarks for Characteristic Roots

Asymptotic spectral theory, quantitative convergence rates, adjacent-mode spacing bounds,
asymptotic bare-set inverse uniqueness, and benchmark parameter families for the mode-$k$
characteristic polynomial $P_N^k$ and reduced spectral matrix $A_{N+2}^k$ of the one-dimensional
viscoacoustic extended Burgers model (EBM) as $k \to \infty$ (`arXiv:2509.16714v1`,
`Loreti_problem_submitted_version.tex`).

## Main declarations

* `ebmCharImagPart`: canonical nonnegative imaginary part $\sqrt{c^k - (p^k)^2}$ of
  `ebmCharResidualQuad`, with real-root simplicity, complex quadratic factorization, and
  `ebmEigenvalueCluster` decomposition when $(p^k)^2 < c^k$.
* `ebmCharRealRoot_le_ebmLimitRoot`, `ebmCharRealRoot_lt_ebmLimitRoot_iff`,
  `ebmCharRealRoot_zero_lt_zero_iff`, `ebmCharRealRoot_zero_eq_zero_iff`,
  `ebmCharRealRoot_zero_pos_iff`: all-$k$ bound $a_j^k \le a_j$, characterization
  $a_j^k < a_j \iff a_j \neq 0$, and top-root sign trichotomy relative to `pronyZeroModulus`.
* `tendsto_ebmCharRealRoot`, `tendsto_ebmCharRealPart`,
  `exists_ebm_asymptotic_threshold`, `exists_ebm_convergence_rates`,
  `ebm_adjacent_mode_bounds`, `exists_ebm_adjacent_mode_bounds`: asymptotic separation, strip
  localization, $k \to \infty$ limits, $O(k^{-2})$ / $O((2k - 1)^{-1})$ convergence rates, and
  adjacent-mode spacing bounds.
* `ebm_errata_lem5_2_strict_lt_false_at_critical_modulus`,
  `ebm_errata_lem5_3_neg_imag_sign`: counterexamples for $a_1^k = a_1 = 0$ at $D = h$
  and negative imaginary-part sign in $p^k \pm i q^k$.
* `exists_ebmEigenvalueSet_asymptotic_unique`, `ebmBenchmarkRate`,
  `ebmBenchmarkCoupling`, `ebm_benchmark_trichotomy_of_modulus_one`,
  `ebm_benchmark_trichotomy`, `ebm_benchmark_asymptotics_of_modulus_one`,
  `ebm_benchmark_five_of_modulus_one`, `ebm_benchmark_nine_of_modulus_one`,
  `ebm_benchmark_five`, `ebm_benchmark_nine`,
  `ebm_benchmark_eigenvalueSet_unique`: asymptotic bare-set uniqueness and general $h = 1$
  benchmark theorems for $r_i = 5(i + 1)$, $N \in \{5, 9\}$, $D \in \{1 / 2, 1, 5\}$ (Section 6
  fixes $h = 1$, $r_i = 5i$, $N \in \{5, 9\}$ without prescribing $b_i$, while
  `ebmBenchmarkCoupling` $b_i = r_i / N$ is a canonical uniform-weight realization).

## Source correspondence

* Negative-discriminant factorization and asymptotic localization (`\label{lem5.1}`,
  `\eqref{limit_real_roots}`, `\eqref{n5.1}`): `ebmCharImagPart`,
  `roots_ebmCharResidualQuad_eq_zero_of_sq_lt`,
  `nodup_roots_ebmCharPoly_of_sq_lt`, `card_roots_ebmCharPoly_of_sq_lt`,
  `eval_ebmCharPoly_eq_zero_iff_of_sq_lt`,
  `map_ebmCharResidualQuad_eq_of_sq_le`, `ebmEigenvalueCluster_eq_of_sq_le`,
  `nodup_ebmEigenvalueCluster_of_sq_lt`, `tendsto_ebmCharRealRoot`,
  `exists_ebm_asymptotic_threshold`.
* Monotonicity, convergence rates, and adjacent spacing (`\label{lem5.2}`, `\eqref{n5.12}`,
  `\eqref{n5.17}`, `\eqref{dist_ev}`):
  `ebmCharRealRoot_le_ebmLimitRoot`, `ebmCharRealRoot_lt_ebmLimitRoot_iff`,
  `tendsto_ebmCharRealPart`, `exists_ebm_convergence_rates`,
  `ebm_adjacent_mode_bounds`, `exists_ebm_adjacent_mode_bounds`.
* Bare-set inverse uniqueness and benchmarks:
  `exists_ebmEigenvalueSet_asymptotic_unique`, `ebmBenchmarkRate`,
  `ebmBenchmarkCoupling`, `pronyZeroModulus_ebmBenchmark`,
  `sum_ebmBenchmarkCoupling`, `ebm_benchmark_trichotomy_of_modulus_one`,
  `ebm_benchmark_trichotomy`, `ebm_benchmark_asymptotics_of_modulus_one`,
  `ebm_benchmark_five_of_modulus_one`, `ebm_benchmark_nine_of_modulus_one`,
  `ebm_benchmark_five`, `ebm_benchmark_nine`,
  `ebm_benchmark_eigenvalueSet_unique`.

## Formalization Notes

* `\label{lem5.1}` (line 498): for $N = 1$, $B_-^D = \emptyset$ while conjugate roots lie on
  $\mathrm{Re}\,z = (-r_1 - a_1^k) / 2 \in \overline{B_-^D}$ (`ebmClosedRootStrip`).
* `\label{lem5.2}` (`\eqref{n5.12}`, line 602): $a_j^k < a_j$ fails at $j = 1$ when $D = h$, where
  $a_1^k = 0 = a_1$ for all $k \ge 1$
  (`ebm_errata_lem5_2_strict_lt_false_at_critical_modulus`).
* `\label{lem5.3}` (`\eqref{n5.17}`, line 648): $|q^k - (2k - 1)\sqrt{D}| \le M_3(2k - 1)^{-1}$
  requires $q^k \ge 0$ or $|q^k|$ (`ebm_errata_lem5_3_neg_imag_sign`).
* Numerical benchmark prose (`\label{exm_1}`--`\label{exm_3}`, lines 832, 894): the real-part limit
  is $-\sum_j b_j / (2D)$, not $+\sum_j b_j / (2D)$ (`tendsto_ebmCharRealPart`).
-/

public section

namespace Papers.arxiv_2509_16714
section
open Polynomial
/-! ### Canonical imaginary part and negative-discriminant root structure -/

/-- Nonnegative imaginary-part parameter $q^k = \sqrt{c^k - (p^k)^2}$ of `ebmCharResidualQuad`. -/
noncomputable def ebmCharImagPart (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (ebmCharQuadConst D r b k - (ebmCharRealPart D r b k) ^ 2)
theorem ebmCharImagPart_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) : ebmCharImagPart D r b k =
    Real.sqrt (ebmCharQuadConst D r b k - (ebmCharRealPart D r b k) ^ 2) := by rfl
/-- `ebmCharImagPart D r b k` is nonnegative for all parameters and mode indices. -/
theorem ebmCharImagPart_nonneg (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    0 ≤ ebmCharImagPart D r b k := Real.sqrt_nonneg _
@[simp, grind =] theorem ebmCharImagPart_pos_iff (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    0 < ebmCharImagPart D r b k ↔ (ebmCharRealPart D r b k) ^ 2 < ebmCharQuadConst D r b k := by
  rw [ebmCharImagPart_def, Real.sqrt_pos, sub_pos]
/-- When `(ebmCharRealPart D r b k) ^ 2 ≤ ebmCharQuadConst D r b k`, squaring `ebmCharImagPart`
recovers `ebmCharQuadConst D r b k - (ebmCharRealPart D r b k) ^ 2`. -/
theorem sq_ebmCharImagPart {D : ℝ} {N : ℕ} {r b : Fin N → ℝ} {k : ℕ}
    (hΔ : (ebmCharRealPart D r b k) ^ 2 ≤ ebmCharQuadConst D r b k) :
    (ebmCharImagPart D r b k) ^ 2 = ebmCharQuadConst D r b k - (ebmCharRealPart D r b k) ^ 2 := by
  rw [ebmCharImagPart_def, Real.sq_sqrt (sub_nonneg.mpr hΔ)]

section NegativeDiscriminant
variable (D : ℝ) {N : ℕ} {r b : Fin N → ℝ} {k : ℕ}
/-- When `(ebmCharRealPart D r b k) ^ 2 < ebmCharQuadConst D r b k`, `ebmCharResidualQuad` is
strictly positive on `ℝ`. -/
theorem eval_ebmCharResidualQuad_pos_of_sq_lt (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (hΔ : (ebmCharRealPart D r b k) ^ 2 < ebmCharQuadConst D r b k) (x : ℝ) :
    0 < (ebmCharResidualQuad D r b k).eval x := by
  rw [ebmCharResidualQuad_eq D hk hr hb]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  nlinarith [sq_nonneg (x - ebmCharRealPart D r b k)]
/-- In the negative-discriminant regime, `ebmCharResidualQuad D r b k` has no real roots. -/
theorem roots_ebmCharResidualQuad_eq_zero_of_sq_lt (hk : 1 ≤ k) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) (hΔ : (ebmCharRealPart D r b k) ^ 2 < ebmCharQuadConst D r b k) :
    (ebmCharResidualQuad D r b k).roots = 0 :=
  Multiset.eq_zero_of_forall_notMem fun x hx ↦
    (eval_ebmCharResidualQuad_pos_of_sq_lt D hk hr hb hΔ x).ne'
      ((mem_roots (monic_ebmCharResidualQuad D hk hr hb).ne_zero).mp hx)
private lemma roots_ebmCharPoly_eq_of_sq_lt (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (hΔ : (ebmCharRealPart D r b k) ^ 2 < ebmCharQuadConst D r b k) :
    (ebmCharPoly D r b k).roots = Finset.univ.val.map (ebmCharRealRoot D r b k) := by
  have hc := inv_ne_zero (pow_ne_zero 2 (ebmModeFreq_ne_zero hk))
  have hQ := monic_prod_of_monic Finset.univ (fun j : Fin N ↦ X - C (ebmCharRealRoot D r b k j))
    fun _ _ ↦ monic_X_sub_C _
  rw [ebmCharPoly_eq_C_mul_prod_mul_ebmCharResidualQuad D hk hr hb, roots_C_mul _ hc,
    roots_mul (mul_ne_zero hQ.ne_zero (monic_ebmCharResidualQuad D hk hr hb).ne_zero),
    roots_ebmCharResidualQuad_eq_zero_of_sq_lt D hk hr hb hΔ, add_zero, roots_prod _ _ hQ.ne_zero]
  simp_rw [roots_X_sub_C]; exact Multiset.bind_singleton _ _
/-- In the negative-discriminant regime, all real roots of `ebmCharPoly D r b k` are simple. -/
theorem nodup_roots_ebmCharPoly_of_sq_lt (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (hΔ : (ebmCharRealPart D r b k) ^ 2 < ebmCharQuadConst D r b k) :
    (ebmCharPoly D r b k).roots.Nodup := by
  rw [roots_ebmCharPoly_eq_of_sq_lt D hk hr hb hΔ]
  exact Finset.univ.nodup.map (ebmCharRealRoot_strictAnti D hk hr hb).injective
/-- In the negative-discriminant regime, `ebmCharPoly D r b k` has `N` real roots. -/
theorem card_roots_ebmCharPoly_of_sq_lt (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (hΔ : (ebmCharRealPart D r b k) ^ 2 < ebmCharQuadConst D r b k) :
    (ebmCharPoly D r b k).roots.card = N := by
  rw [roots_ebmCharPoly_eq_of_sq_lt D hk hr hb hΔ]; simp
/-- In the negative-discriminant regime, `ebmCharRealRoot` exhausts all real roots of `ebmCharPoly`.
-/
theorem eval_ebmCharPoly_eq_zero_iff_of_sq_lt (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (hΔ : (ebmCharRealPart D r b k) ^ 2 < ebmCharQuadConst D r b k) (x : ℝ) :
    (ebmCharPoly D r b k).eval x = 0 ↔ ∃ j : Fin N, x = ebmCharRealRoot D r b k j := by
  rw [← IsRoot.def, ← mem_roots (ebmCharPoly_ne_zero D r b hk),
    roots_ebmCharPoly_eq_of_sq_lt D hk hr hb hΔ, Multiset.mem_map]
  simp only [Finset.mem_univ_val, true_and]
  exact ⟨fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩, fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩⟩
/-- When `(ebmCharRealPart D r b k) ^ 2 ≤ ebmCharQuadConst D r b k`, the complexified residual
quadratic factors into `(X - (p^k + i q^k))(X - (p^k - i q^k))`. -/
theorem map_ebmCharResidualQuad_eq_of_sq_le (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (hΔ : (ebmCharRealPart D r b k) ^ 2 ≤ ebmCharQuadConst D r b k) :
    (ebmCharResidualQuad D r b k).map (algebraMap ℝ ℂ) =
      (X - C ((ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I)) *
        (X - C ((ebmCharRealPart D r b k : ℂ) - (ebmCharImagPart D r b k : ℂ) * Complex.I)) := by
  rw [ebmCharResidualQuad_eq D hk hr hb]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
  set p := ebmCharRealPart D r b k; set q := ebmCharImagPart D r b k
  set z₁ : ℂ := (p : ℂ) + (q : ℂ) * Complex.I; set z₂ : ℂ := (p : ℂ) - (q : ℂ) * Complex.I
  have hz_sum : z₁ + z₂ = ((2 * p : ℝ) : ℂ) := by simp [z₁, z₂]; ring
  have hz_prod : z₁ * z₂ = (ebmCharQuadConst D r b k : ℂ) := by
    have hsq : (q : ℂ) ^ 2 = (ebmCharQuadConst D r b k : ℂ) - (p : ℂ) ^ 2 := by
      exact_mod_cast sq_ebmCharImagPart hΔ
    dsimp only [z₁, z₂]; linear_combination -(q : ℂ) ^ 2 * Complex.I_sq + hsq
  change X ^ 2 - C ((2 * p : ℝ) : ℂ) * X + C (ebmCharQuadConst D r b k : ℂ) =
    (X - C z₁) * (X - C z₂)
  rw [← hz_sum, ← hz_prod]; simp only [C_add, C_mul]; ring
private lemma roots_map_ebmCharResidualQuad_eq_of_sq_le (hk : 1 ≤ k) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) (hΔ : (ebmCharRealPart D r b k) ^ 2 ≤ ebmCharQuadConst D r b k) :
    ((ebmCharResidualQuad D r b k).map (algebraMap ℝ ℂ)).roots =
      {(ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I,
        (ebmCharRealPart D r b k : ℂ) - (ebmCharImagPart D r b k : ℂ) * Complex.I} := by
  rw [map_ebmCharResidualQuad_eq_of_sq_le D hk hr hb hΔ,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C, Multiset.singleton_add, Multiset.insert_eq_cons]
end NegativeDiscriminant
end
section
open Matrix
section NegativeDiscriminantCluster
variable (D : ℝ) {N : ℕ} {r b : Fin N → ℝ} {k : ℕ}
/-- When `(ebmCharRealPart D r b k) ^ 2 ≤ ebmCharQuadConst D r b k`, `ebmEigenvalueCluster D r b k`
decomposes into the `N` canonical real roots together with `p^k ± i q^k`. -/
theorem ebmEigenvalueCluster_eq_of_sq_le (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (hΔ : (ebmCharRealPart D r b k) ^ 2 ≤ ebmCharQuadConst D r b k) :
    ebmEigenvalueCluster D r b k =
      Finset.univ.val.map (fun j ↦ (ebmCharRealRoot D r b k j : ℂ)) +
        {(ebmCharRealPart D r b k : ℂ) +
            (ebmCharImagPart D r b k : ℂ) * Complex.I,
          (ebmCharRealPart D r b k : ℂ) -
            (ebmCharImagPart D r b k : ℂ) * Complex.I} := by
  have hc : (((ebmModeFreq k : ℂ) ^ 2)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ebmModeFreq_ne_zero hk)))
  have hfac := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (ebmCharPoly_eq_C_mul_prod_mul_ebmCharResidualQuad D hk hr hb)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X, Complex.coe_algebraMap] at hfac
  have hQ_mon := Polynomial.monic_prod_of_monic Finset.univ
    (fun j : Fin N ↦ Polynomial.X - Polynomial.C (ebmCharRealRoot D r b k j : ℂ))
    fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hR_ne := Polynomial.map_ne_zero (R := ℝ) (S := ℂ) (f := algebraMap ℝ ℂ)
    (monic_ebmCharResidualQuad D hk hr hb).ne_zero
  rw [ebmEigenvalueCluster_eq_roots_map_ebmCharPoly D r b hk, hfac]; push_cast
  rw [Polynomial.roots_C_mul _ hc, Polynomial.roots_mul (mul_ne_zero hQ_mon.ne_zero hR_ne),
    roots_map_ebmCharResidualQuad_eq_of_sq_le D hk hr hb hΔ,
    Polynomial.roots_prod _ _ hQ_mon.ne_zero]
  congr 1; simp_rw [Polynomial.roots_X_sub_C]; exact Multiset.bind_singleton _ _
/-- In the strict negative-discriminant regime, all `N + 2` eigenvalues in `ebmEigenvalueCluster`
are simple. -/
theorem nodup_ebmEigenvalueCluster_of_sq_lt (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (hΔ : (ebmCharRealPart D r b k) ^ 2 < ebmCharQuadConst D r b k) :
    (ebmEigenvalueCluster D r b k).Nodup := by
  rw [ebmEigenvalueCluster_eq_of_sq_le D hk hr hb hΔ.le]
  have hq := (ebmCharImagPart_pos_iff D r b k).mpr hΔ
  set z₁ : ℂ := (ebmCharRealPart D r b k : ℂ) +
    (ebmCharImagPart D r b k : ℂ) * Complex.I
  set z₂ : ℂ := (ebmCharRealPart D r b k : ℂ) -
    (ebmCharImagPart D r b k : ℂ) * Complex.I
  have him₁ : z₁.im = ebmCharImagPart D r b k := by simp [z₁]
  have him₂ : z₂.im = -ebmCharImagPart D r b k := by simp [z₂]
  have hnd₁ := Finset.univ.nodup.map (Complex.ofReal_injective.comp
    (ebmCharRealRoot_strictAnti D hk hr hb).injective)
  have hnd₂ : ({z₁, z₂} : Multiset ℂ).Nodup := by
    rw [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton]
    exact ⟨fun heq ↦ by have := congrArg Complex.im heq; linarith, Multiset.nodup_singleton _⟩
  refine Multiset.nodup_add.mpr ⟨hnd₁, hnd₂, Multiset.disjoint_left.mpr fun hw₁ hw₂ ↦ ?_⟩
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hw₁
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw₂
  rcases hw₂ with heq | heq <;>
    { have := congrArg Complex.im heq; simp [him₁, him₂] at this; linarith }
end NegativeDiscriminantCluster
end
section
open Polynomial
/-! ### All-$k$ monotonicity, equality characterization, and top-root sign trichotomy -/

private lemma le_headD_of_pairwise_ge {l : List ℝ} (hpw : l.Pairwise (· ≥ ·)) {x : ℝ}
    (hx : x ∈ l) (d : ℝ) : x ≤ l.headD d := by
  cases l with
  | nil => cases hx
  | cons hd tl => exact (List.mem_cons.mp hx).elim le_of_eq ((List.pairwise_cons.mp hpw).1 x)
private lemma le_ebmCharRealRoot_of_eval_eq_zero (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) {k : ℕ}
    (hk : 1 ≤ k) {j : Fin N} {x : ℝ} (hx : (ebmCharPoly D r b k).eval x = 0) (hgt : -r j < x)
    (hlt : ∀ ⦃i : Fin N⦄, i < j → x < -r i) : x ≤ ebmCharRealRoot D r b k j := by
  by_cases hj0 : (j : ℕ) = 0
  · rw [show j = ⟨0, j.pos⟩ from Fin.ext hj0]
    exact le_ebmCharRealRoot_zero_of_eval_eq_zero D j.pos r b hk hx
  · set j' : Fin N := ⟨(j : ℕ) - 1, by omega⟩
    have hmem_filt : x ∈ (ebmCharPoly D r b k).sortedRootsDesc.filter
        (fun y ↦ decide (-r j < y ∧ y < -r j')) :=
      List.mem_filter.mpr ⟨mem_sortedRootsDesc.mpr
        ((mem_roots (ebmCharPoly_ne_zero D r b hk)).mpr hx),
        decide_eq_true ⟨hgt, hlt (by simp [j', Fin.lt_def]; omega)⟩⟩
    rw [ebmCharRealRoot_def, ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
    exact le_headD_of_pairwise_ge ((pairwise_ge_sortedRootsDesc _).filter _) hmem_filt 0

section Monotonicity
variable {D : ℝ} {N : ℕ} {r b : Fin N → ℝ} {k : ℕ}
private lemma mul_add_rate_pos_of_interlace (hD : 0 < D) (hk : 1 ≤ k) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) (j i : Fin N) :
    0 < (ebmLimitRoot D r b j + r i) * (ebmCharRealRoot D r b k j + r i) := by
  rcases lt_or_ge i j with hij | hji
  · exact mul_pos_of_neg_of_neg (by linarith [ebmLimitRoot_lt_neg_rate hD hr hb hij])
      (by linarith [ebmCharRealRoot_lt_neg_rate D hk hr hb hij])
  · have hri := hr.monotone hji; exact mul_pos (by linarith [neg_rate_lt_ebmLimitRoot hD hr hb j])
      (by linarith [neg_rate_lt_ebmCharRealRoot D hk hr hb j])
/-- For `D > 0`, `k ≥ 1`, `StrictMono r`, and `b_i > 0`, `ebmCharRealRoot ≤ ebmLimitRoot`. -/
theorem ebmCharRealRoot_le_ebmLimitRoot (hD : 0 < D) (hk : 1 ≤ k) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) (j : Fin N) : ebmCharRealRoot D r b k j ≤ ebmLimitRoot D r b j := by
  by_contra hlt; push Not at hlt
  have hsum_lt : (∑ i : Fin N, b i / (ebmCharRealRoot D r b k j + r i)) <
      ∑ i : Fin N, b i / (ebmLimitRoot D r b j + r i) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨j, Finset.mem_univ j⟩ fun i _ ↦ ?_
    have hden := mul_add_rate_pos_of_interlace hD hk hr hb j i
    have h1 := left_ne_zero_of_mul hden.ne'; have h2 := right_ne_zero_of_mul hden.ne'
    have hsub : b i / (ebmLimitRoot D r b j + r i) - b i / (ebmCharRealRoot D r b k j + r i) =
        b i * (ebmCharRealRoot D r b k j - ebmLimitRoot D r b j) /
          ((ebmLimitRoot D r b j + r i) * (ebmCharRealRoot D r b k j + r i)) := by field_simp; ring
    linarith [div_pos (mul_pos (hb i) (sub_pos.mpr hlt)) hden]
  rw [sum_div_ebmCharRealRoot_add_eq D hk hr hb j,
    sum_div_ebmLimitRoot_add_eq hD hr hb j] at hsum_lt
  linarith [div_nonneg (sq_nonneg (ebmCharRealRoot D r b k j)) (sq_nonneg (ebmModeFreq k))]
/-- Under `D > 0`, `k ≥ 1`, `StrictMono r`, and `b_i > 0`, `a_j^k = a_j` iff `a_j = 0`. -/
theorem ebmCharRealRoot_eq_ebmLimitRoot_iff (hD : 0 < D) (hk : 1 ≤ k) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) (j : Fin N) :
    ebmCharRealRoot D r b k j = ebmLimitRoot D r b j ↔ ebmLimitRoot D r b j = 0 := by
  refine ⟨fun heq ↦ ?_, fun h0 ↦ ?_⟩
  · have hsec := sum_div_ebmCharRealRoot_add_eq D hk hr hb j
    rw [heq, sum_div_ebmLimitRoot_add_eq hD hr hb j] at hsec
    have hdiv0 : (ebmLimitRoot D r b j) ^ 2 / (ebmModeFreq k) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv0).resolve_right
      (pow_ne_zero 2 (ebmModeFreq_ne_zero hk)))
  · have hev0 : (ebmCharPoly D r b k).eval 0 = 0 := by
      have hlim0 := h0 ▸ eval_ebmLimitPoly_ebmLimitRoot hD hr hb j
      rw [ebmCharPoly_eq_ebmLimitPoly_add]; simp [hlim0]
    have hge := le_ebmCharRealRoot_of_eval_eq_zero D r b hk hev0
      (h0 ▸ neg_rate_lt_ebmLimitRoot hD hr hb j)
      (fun i hij ↦ h0 ▸ ebmLimitRoot_lt_neg_rate hD hr hb hij)
    linarith [h0 ▸ ebmCharRealRoot_le_ebmLimitRoot hD hk hr hb j]
/-- Sharp strict-monotonicity characterization: `a_j^k < a_j` iff `a_j ≠ 0`. -/
theorem ebmCharRealRoot_lt_ebmLimitRoot_iff (hD : 0 < D) (hk : 1 ≤ k) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) (j : Fin N) :
    ebmCharRealRoot D r b k j < ebmLimitRoot D r b j ↔ ebmLimitRoot D r b j ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (ebmCharRealRoot_le_ebmLimitRoot hD hk hr hb j),
    ne_eq, ebmCharRealRoot_eq_ebmLimitRoot_iff hD hk hr hb j]
/-- Under positive rates `r_i > 0`, `a_j^k < a_j` holds for all `j : Fin N` with `0 < (j : ℕ)`. -/
theorem ebmCharRealRoot_lt_ebmLimitRoot_of_pos_index (hD : 0 < D) (hk : 1 ≤ k) (hr : StrictMono r)
    (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) {j : Fin N} (hj : 0 < (j : ℕ)) :
    ebmCharRealRoot D r b k j < ebmLimitRoot D r b j := by
  rw [ebmCharRealRoot_lt_ebmLimitRoot_iff hD hk hr hb j]
  linarith [ebmLimitRoot_lt_neg_rate hD hr hb (show (⟨0, j.pos⟩ : Fin N) < j from hj),
    hr_pos ⟨0, j.pos⟩]
/-- Under positive rates `r_i > 0`, `a_1^k < a_1` iff `D ≠ pronyZeroModulus r b`. -/
theorem ebmCharRealRoot_zero_lt_ebmLimitRoot_zero_iff (hN : 1 ≤ N) (hD : 0 < D) (hk : 1 ≤ k)
    (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    ebmCharRealRoot D r b k ⟨0, hN⟩ < ebmLimitRoot D r b ⟨0, hN⟩ ↔
      D ≠ pronyZeroModulus r b := by
  rw [ebmCharRealRoot_lt_ebmLimitRoot_iff hD hk hr hb ⟨0, hN⟩, ne_eq,
    ebmLimitRoot_zero_eq_zero_iff hN hD hr hr_pos hb]
/-- Under positive rates `r_i > 0`, `a_1^k = 0` iff `D = pronyZeroModulus r b`. -/
theorem ebmCharRealRoot_zero_eq_zero_iff (hN : 1 ≤ N) (hD : 0 < D) (hk : 1 ≤ k)
    (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    ebmCharRealRoot D r b k ⟨0, hN⟩ = 0 ↔ D = pronyZeroModulus r b := by
  refine ⟨fun h0 ↦ (eval_ebmCharPoly_zero_eq_zero_iff D hr_pos b k).mp
    (h0 ▸ eval_ebmCharPoly_ebmCharRealRoot D hk hr hb ⟨0, hN⟩), fun hDeq ↦ ?_⟩
  have hlim0 := (ebmLimitRoot_zero_eq_zero_iff hN hD hr hr_pos hb).mpr hDeq
  exact ((ebmCharRealRoot_eq_ebmLimitRoot_iff hD hk hr hb ⟨0, hN⟩).mpr hlim0).trans hlim0
/-- Under positive rates `r_i > 0`, `a_1^k < 0` iff `pronyZeroModulus r b < D`. -/
theorem ebmCharRealRoot_zero_lt_zero_iff (hN : 1 ≤ N) (hD : 0 < D) (hk : 1 ≤ k)
    (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    ebmCharRealRoot D r b k ⟨0, hN⟩ < 0 ↔ pronyZeroModulus r b < D := by
  refine ⟨fun hneg ↦ ?_, fun hgt ↦ (ebmCharRealRoot_le_ebmLimitRoot hD hk hr hb ⟨0, hN⟩).trans_lt
    ((ebmLimitRoot_zero_lt_zero_iff hN hD hr hr_pos hb).mpr hgt)⟩
  by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with hDeq | hDlt
  · exact hneg.ne ((ebmCharRealRoot_zero_eq_zero_iff hN hD hk hr hr_pos hb).mpr hDeq)
  · have hx0 : ∀ i, (0 : ℝ) + r i ≠ 0 := fun i ↦ by rw [zero_add]; exact (hr_pos i).ne'
    have hP0_neg : (ebmCharPoly D r b k).eval 0 < 0 := by
      rw [← eval_pronyLinearProd_mul_ebmCharSecularFun D r b k hx0, eval_pronyLinearProd,
        ebmCharSecularFun_zero]
      exact mul_neg_of_pos_of_neg
        (Finset.prod_pos fun i _ ↦ by rw [zero_add]; exact hr_pos i) (sub_neg.mpr hDlt)
    set a₀ := ebmLimitRoot D r b ⟨0, hN⟩
    have ha₀_pos : 0 < a₀ := (ebmLimitRoot_zero_pos_iff hN hD hr hr_pos hb).mpr hDlt
    have hPa₀_pos : 0 < (ebmCharPoly D r b k).eval a₀ := by
      rw [ebmCharPoly_eq_ebmLimitPoly_add, eval_add, eval_ebmLimitPoly_ebmLimitRoot hD hr hb,
        zero_add, eval_mul, eval_C, eval_mul, eval_pow, eval_X, eval_pronyLinearProd]
      exact mul_pos (inv_pos.mpr (sq_pos_of_pos (ebmModeFreq_pos hk)))
        (mul_pos (sq_pos_of_pos ha₀_pos) (Finset.prod_pos fun i _ ↦ add_pos ha₀_pos (hr_pos i)))
    obtain ⟨x, ⟨hx_pos, _⟩, hfx⟩ := intermediate_value_Ioo ha₀_pos.le
      (f := fun y ↦ (ebmCharPoly D r b k).eval y) (ebmCharPoly D r b k).continuous.continuousOn
      ⟨hP0_neg, hPa₀_pos⟩
    linarith [le_ebmCharRealRoot_zero_of_eval_eq_zero D hN r b hk hfx]
/-- Under positive rates `r_i > 0`, `0 < a_1^k` iff `D < pronyZeroModulus r b`. -/
theorem ebmCharRealRoot_zero_pos_iff (hN : 1 ≤ N) (hD : 0 < D) (hk : 1 ≤ k)
    (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    0 < ebmCharRealRoot D r b k ⟨0, hN⟩ ↔ D < pronyZeroModulus r b := by
  have hlt := ebmCharRealRoot_zero_lt_zero_iff hN hD hk hr hr_pos hb
  have heq := ebmCharRealRoot_zero_eq_zero_iff hN hD hk hr hr_pos hb
  refine ⟨fun hpos ↦ (lt_trichotomy D (pronyZeroModulus r b)).elim id fun h ↦
      h.elim (fun h ↦ by linarith [heq.mpr h]) (fun h ↦ by linarith [hlt.mpr h]),
    fun h ↦ (lt_trichotomy (ebmCharRealRoot D r b k ⟨0, hN⟩) 0).elim
      (fun h' ↦ by linarith [hlt.mp h']) fun h' ↦ h'.elim (fun h' ↦ by linarith [heq.mp h']) id⟩
end Monotonicity

/-- Source-errata counterexample at critical modulus (`N = 1`, `D = 1`, `r = (1)`, `b = (1)`):
all positivity and strict-monotonicity assumptions hold, yet `ebmCharRealRoot 1 ![1] ![1] k 0 = 0 =
ebmLimitRoot 1 ![1] ![1] 0` for all `k ≥ 1`, refuting `a_1^k < a_1` even asymptotically. -/
theorem ebm_errata_lem5_2_strict_lt_false_at_critical_modulus :
    (0 : ℝ) < 1 ∧ StrictMono (![1] : Fin 1 → ℝ) ∧
      (∀ i, 0 < (![1] : Fin 1 → ℝ) i) ∧ (∀ i, 0 < (![1] : Fin 1 → ℝ) i) ∧
      pronyZeroModulus ![1] ![1] = 1 ∧
      (∀ k ≥ 1, ebmCharRealRoot 1 ![1] ![1] k 0 = 0 ∧ ebmLimitRoot 1 ![1] ![1] 0 = 0) ∧
      (∀ k ≥ 1, ebmCharRealRoot 1 ![1] ![1] k 0 = ebmLimitRoot 1 ![1] ![1] 0) ∧
      ¬ ∃ k₀ : ℕ, ∀ k ≥ k₀, ebmCharRealRoot 1 ![1] ![1] k 0 < ebmLimitRoot 1 ![1] ![1] 0 := by
  have hD : (0 : ℝ) < 1 := zero_lt_one
  have hr : StrictMono (![1] : Fin 1 → ℝ) := fun _ _ hij ↦ by omega
  have hr_pos : ∀ i : Fin 1, 0 < (![1] : Fin 1 → ℝ) i := fun i ↦ by fin_cases i; norm_num
  have hmod : pronyZeroModulus ![1] ![1] = 1 := by
    rw [pronyZeroModulus_def, Fin.sum_univ_one]; norm_num
  have hlim0 : ebmLimitRoot 1 ![1] ![1] 0 = 0 :=
    (ebmLimitRoot_zero_eq_zero_iff (le_refl 1) hD hr hr_pos hr_pos).mpr hmod.symm
  have hchar0 : ∀ k ≥ 1, ebmCharRealRoot 1 ![1] ![1] k 0 = 0 := fun k hk ↦
    (ebmCharRealRoot_zero_eq_zero_iff (le_refl 1) hD hk hr hr_pos hr_pos).mpr hmod.symm
  refine ⟨hD, hr, hr_pos, hr_pos, hmod, fun k hk ↦ ⟨hchar0 k hk, hlim0⟩,
    fun k hk ↦ (hchar0 k hk).trans hlim0.symm, fun ⟨k₀, hk₀⟩ ↦ ?_⟩
  have hlt := hk₀ (max k₀ 1) (le_max_left _ _)
  rw [hchar0 (max k₀ 1) (le_max_right _ _), hlim0] at hlt; exact lt_irrefl 0 hlt

/-! ### Uniform Vieta bounds, convergence rates, limits, and adjacent-mode spacing -/

section ConvergenceAndLimits
variable {D : ℝ} {N : ℕ} {r b : Fin N → ℝ}
private lemma cast_le_ebmModeFreq {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) ≤ ebmModeFreq k := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; rw [ebmModeFreq_def]; linarith
private lemma abs_ebmCharRealRoot_le (hD : 0 < D) {k : ℕ} (hk : 1 ≤ k) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) (j : Fin N) :
    |ebmCharRealRoot D r b k j| ≤ |r j| + |ebmLimitRoot D r b j| :=
  abs_le.mpr ⟨by linarith [le_abs_self (r j), abs_nonneg (ebmLimitRoot D r b j),
      neg_rate_lt_ebmCharRealRoot D hk hr hb j],
    by linarith [abs_nonneg (r j), le_abs_self (ebmLimitRoot D r b j),
      ebmCharRealRoot_le_ebmLimitRoot hD hk hr hb j]⟩
private noncomputable def ebmRealRootSepBound (D : ℝ) (r b : Fin N → ℝ) (j : Fin N) : ℝ :=
  D * ∏ m ∈ Finset.univ.erase j,
    if m < j then ebmLimitRoot D r b m - ebmLimitRoot D r b j else -r j - ebmLimitRoot D r b m
private lemma ebmRealRootSepBound_pos (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (j : Fin N) : 0 < ebmRealRootSepBound D r b j := by
  refine mul_pos hD (Finset.prod_pos fun m hm ↦ ?_); split_ifs with hlt
  · exact sub_pos.mpr (ebmLimitRoot_strictAnti hD hr hb hlt)
  · linarith [ebmLimitRoot_lt_neg_rate hD hr hb
      (lt_of_le_of_ne (le_of_not_gt hlt) (Finset.mem_erase.mp hm).1.symm)]
private lemma ebmRealRootSepBound_le_prod (hD : 0 < D) {k : ℕ} (hk : 1 ≤ k) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) (j : Fin N) : ebmRealRootSepBound D r b j ≤
      D * ∏ m ∈ Finset.univ.erase j, |ebmCharRealRoot D r b k j - ebmLimitRoot D r b m| := by
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun m hm ↦ ?_) fun m hm ↦ ?_) hD.le
  · split_ifs with hlt
    · exact (sub_pos.mpr (ebmLimitRoot_strictAnti hD hr hb hlt)).le
    · linarith [ebmLimitRoot_lt_neg_rate hD hr hb
        (lt_of_le_of_ne (le_of_not_gt hlt) (Finset.mem_erase.mp hm).1.symm)]
  · split_ifs with hlt
    · linarith [ebmCharRealRoot_le_ebmLimitRoot hD hk hr hb j,
        neg_le_abs (ebmCharRealRoot D r b k j - ebmLimitRoot D r b m)]
    · linarith [neg_rate_lt_ebmCharRealRoot D hk hr hb j,
        le_abs_self (ebmCharRealRoot D r b k j - ebmLimitRoot D r b m)]
private noncomputable def ebmRealRootRateConst (D : ℝ) (r b : Fin N → ℝ) : ℝ :=
  1 + ∑ j : Fin N, (((|r j| + |ebmLimitRoot D r b j|) ^ 2 *
    ∏ m : Fin N, (|r j| + |ebmLimitRoot D r b j| + |r m|)) / ebmRealRootSepBound D r b j)
private lemma ebmRealRootRateConst_pos (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    0 < ebmRealRootRateConst D r b := by
  have hsum : 0 ≤ ∑ j : Fin N, (((|r j| + |ebmLimitRoot D r b j|) ^ 2 *
      ∏ m : Fin N, (|r j| + |ebmLimitRoot D r b j| + |r m|)) / ebmRealRootSepBound D r b j) :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_nonneg (sq_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ by positivity)) (ebmRealRootSepBound_pos hD hr hb j).le
  unfold ebmRealRootRateConst; linarith
private lemma ebmLimitRoot_sub_ebmCharRealRoot_le (hD : 0 < D) {k : ℕ} (hk : 1 ≤ k)
    (hr : StrictMono r) (hb : ∀ i, 0 < b i) (j : Fin N) :
    ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ≤
      ebmRealRootRateConst D r b / (k : ℝ) ^ 2 := by
  set x := ebmCharRealRoot D r b k j; have hev := eval_ebmCharPoly_ebmCharRealRoot D hk hr hb j
  rw [ebmCharPoly_eq_ebmLimitPoly_add, ebmLimitPoly_eq_C_mul_prod hD hr hb] at hev
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_prod, eval_sub,
    eval_pronyLinearProd] at hev
  rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ x - ebmLimitRoot D r b m)
    (Finset.mem_univ j)] at hev
  have habs_eq := congrArg abs (show (ebmLimitRoot D r b j - x) *
      (D * ∏ m ∈ Finset.univ.erase j, (x - ebmLimitRoot D r b m)) =
      ((ebmModeFreq k) ^ 2)⁻¹ * (x ^ 2 * ∏ m : Fin N, (x + r m)) by linarith)
  have hnonneg := sub_nonneg.mpr (ebmCharRealRoot_le_ebmLimitRoot hD hk hr hb j)
  have hω_pos : 0 < (ebmModeFreq k) ^ 2 := sq_pos_of_pos (ebmModeFreq_pos hk)
  rw [abs_mul, abs_of_nonneg hnonneg, abs_mul, abs_of_pos hD, Finset.abs_prod,
    abs_mul, abs_of_pos (inv_pos.mpr hω_pos), abs_mul, abs_sq, Finset.abs_prod] at habs_eq
  set B := |r j| + |ebmLimitRoot D r b j|; have hx_abs := abs_ebmCharRealRoot_le hD hk hr hb j
  have hnum_le : x ^ 2 * (∏ m : Fin N, |x + r m|) ≤ B ^ 2 * ∏ m : Fin N, (B + |r m|) :=
    mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2)
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦
        (abs_add_le x (r m)).trans (add_le_add_left hx_abs _))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (sq_nonneg B)
  have hsep_pos := ebmRealRootSepBound_pos hD hr hb j
  have hstep1 := (mul_le_mul_of_nonneg_left (ebmRealRootSepBound_le_prod hD hk hr hb j)
    hnonneg).trans (habs_eq.le.trans (mul_le_mul_of_nonneg_left hnum_le (inv_pos.mpr hω_pos).le))
  have hstep2 : ebmLimitRoot D r b j - x ≤
      ((B ^ 2 * ∏ m : Fin N, (B + |r m|)) / ebmRealRootSepBound D r b j) /
        (ebmModeFreq k) ^ 2 := by
    rw [le_div_iff₀ hω_pos, le_div_iff₀ hsep_pos]
    have hmul := mul_le_mul_of_nonneg_left hstep1 hω_pos.le
    have hcan : (ebmModeFreq k) ^ 2 *
        (((ebmModeFreq k) ^ 2)⁻¹ * (B ^ 2 * ∏ m : Fin N, (B + |r m|))) =
        B ^ 2 * ∏ m : Fin N, (B + |r m|) := by rw [← mul_assoc, mul_inv_cancel₀ hω_pos.ne', one_mul]
    nlinarith
  have hterm_le : (B ^ 2 * ∏ m : Fin N, (B + |r m|)) / ebmRealRootSepBound D r b j ≤
      ebmRealRootRateConst D r b := by
    unfold ebmRealRootRateConst
    linarith [Finset.single_le_sum
      (f := fun i : Fin N ↦ (((|r i| + |ebmLimitRoot D r b i|) ^ 2 *
        ∏ m : Fin N, (|r i| + |ebmLimitRoot D r b i| + |r m|)) / ebmRealRootSepBound D r b i))
      (fun i _ ↦ div_nonneg (mul_nonneg (sq_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ by positivity)) (ebmRealRootSepBound_pos hD hr hb i).le)
      (Finset.mem_univ j)]
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  exact hstep2.trans ((div_le_div_of_nonneg_right hterm_le hω_pos.le).trans
    (div_le_div_of_nonneg_left (ebmRealRootRateConst_pos hD hr hb).le (sq_pos_of_pos hk_pos)
      (pow_le_pow_left₀ hk_pos.le (cast_le_ebmModeFreq hk) 2)))
private lemma ebmCharRealPart_add_sum_div_eq (hD : 0 < D) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) (k : ℕ) : ebmCharRealPart D r b k + (∑ j, b j) / (2 * D) =
      (∑ j, (ebmLimitRoot D r b j - ebmCharRealRoot D r b k j)) / 2 := by
  have hvieta := mul_sum_ebmLimitRoot hD hr hb
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hvieta
  have hsum_b : ∑ j, b j = D * ((∑ j, r j) + ∑ j, ebmLimitRoot D r b j) := by linarith
  rw [ebmCharRealPart_def, hsum_b, Finset.sum_sub_distrib]
  have hD_ne : D ≠ 0 := hD.ne'; field_simp; ring
private noncomputable def ebmDiscDeviationBound (D : ℝ) (r b : Fin N → ℝ) : ℝ :=
  let A := ∑ j : Fin N, (|r j| + |ebmLimitRoot D r b j|)
  1 + (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), |r p.1 * r p.2|) + 3 * A ^ 2 +
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      (|r p.1| + |ebmLimitRoot D r b p.1|) * (|r p.2| + |ebmLimitRoot D r b p.2|)
private lemma abs_disc_sub_mul_ebmModeFreq_sq_le (hD : 0 < D) {k : ℕ} (hk : 1 ≤ k)
    (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    |(ebmCharQuadConst D r b k - (ebmCharRealPart D r b k) ^ 2) -
        D * (ebmModeFreq k) ^ 2| ≤ ebmDiscDeviationBound D r b := by
  set S := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  set A := ∑ j : Fin N, (|r j| + |ebmLimitRoot D r b j|)
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hvieta := ebmCharQuadConst_add_vieta_eq D hk hr hb
  have hrew : (ebmCharQuadConst D r b k - (ebmCharRealPart D r b k) ^ 2) -
      D * (ebmModeFreq k) ^ 2 = (∑ p ∈ S, r p.1 * r p.2) - (ebmCharRealPart D r b k) ^ 2 -
        2 * ebmCharRealPart D r b k * (∑ j, ebmCharRealRoot D r b k j) -
        ∑ p ∈ S, ebmCharRealRoot D r b k p.1 * ebmCharRealRoot D r b k p.2 := by linarith
  have hsum_a : |∑ j, ebmCharRealRoot D r b k j| ≤ A := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ abs_ebmCharRealRoot_le hD hk hr hb j)
  have hsum_r : |∑ j, r j| ≤ A := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_right (abs_nonneg _))
  have hp_abs : |ebmCharRealPart D r b k| ≤ A := by
    rw [ebmCharRealPart_def, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_add_le (∑ j, r j) (∑ j, ebmCharRealRoot D r b k j)]
  have hp_sq : |(ebmCharRealPart D r b k) ^ 2| ≤ A ^ 2 := by
    rw [abs_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp_abs 2
  have h2pa : |2 * ebmCharRealPart D r b k * (∑ j, ebmCharRealRoot D r b k j)| ≤ 2 * A ^ 2 := by
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, mul_assoc]
    linarith [mul_le_mul hp_abs hsum_a (abs_nonneg _) hA_nonneg]
  have hpair_a : |∑ p ∈ S, ebmCharRealRoot D r b k p.1 * ebmCharRealRoot D r b k p.2| ≤
      ∑ p ∈ S, (|r p.1| + |ebmLimitRoot D r b p.1|) * (|r p.2| + |ebmLimitRoot D r b p.2|) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
      rw [abs_mul]; exact mul_le_mul (abs_ebmCharRealRoot_le hD hk hr hb p.1)
        (abs_ebmCharRealRoot_le hD hk hr hb p.2) (abs_nonneg _) (by positivity))
  rw [hrew]; unfold ebmDiscDeviationBound; dsimp only
  linarith [Finset.abs_sum_le_sum_abs (fun p : Fin N × Fin N ↦ r p.1 * r p.2) S,
    abs_sub ((∑ p ∈ S, r p.1 * r p.2) - (ebmCharRealPart D r b k) ^ 2 -
      2 * ebmCharRealPart D r b k * (∑ j, ebmCharRealRoot D r b k j))
      (∑ p ∈ S, ebmCharRealRoot D r b k p.1 * ebmCharRealRoot D r b k p.2),
    abs_sub ((∑ p ∈ S, r p.1 * r p.2) - (ebmCharRealPart D r b k) ^ 2)
      (2 * ebmCharRealPart D r b k * (∑ j, ebmCharRealRoot D r b k j)),
    abs_sub (∑ p ∈ S, r p.1 * r p.2) ((ebmCharRealPart D r b k) ^ 2)]

/-- For `D > 0`, `StrictMono r`, and `b_i > 0`, there exists `k₀ ≥ 1` above which
`(ebmCharRealPart D r b k) ^ 2 < ebmCharQuadConst D r b k` holds for every `k ≥ k₀`. -/
theorem exists_sq_ebmCharRealPart_lt_ebmCharQuadConst (hD : 0 < D) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, (ebmCharRealPart D r b k) ^ 2 < ebmCharQuadConst D r b k := by
  let C₀ := ebmDiscDeviationBound D r b; let k₀ : ℕ := Nat.ceil (C₀ / D) + 2
  refine ⟨k₀, by omega, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hceil : C₀ / D < (k₀ : ℝ) := by have := Nat.le_ceil (C₀ / D); push_cast [k₀]; linarith
  have hk_ge := (Nat.cast_le.mpr hk).trans (cast_le_ebmModeFreq hk1)
  have hω_ge1 := ebmModeFreq_ge_one hk1
  have hω_le_sq : ebmModeFreq k ≤ (ebmModeFreq k) ^ 2 := by nlinarith
  linarith [(abs_le.mp (abs_disc_sub_mul_ebmModeFreq_sq_le hD hk1 hr hb)).1,
    (div_lt_iff₀ hD).mp (hceil.trans_le (hk_ge.trans hω_le_sq))]
/-- Quantitative convergence rates for the real characteristic roots, residual real part, and
canonical (or arbitrary conjugate-pair) imaginary part for `D > 0`, `StrictMono r`, and `b_i > 0`.
-/
theorem exists_ebm_convergence_rates (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    ∃ (k₀ : ℕ) (M₁ M₂ M₃ : ℝ), 1 ≤ k₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧ ∀ k ≥ k₀,
      (∀ j : Fin N, 0 ≤ ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ∧
        ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ≤ M₁ / (k : ℝ) ^ 2) ∧
      |ebmCharRealPart D r b k + (∑ j, b j) / (2 * D)| ≤ M₂ / (k : ℝ) ^ 2 ∧
      |ebmCharImagPart D r b k - ebmModeFreq k * Real.sqrt D| ≤
        M₃ * (ebmModeFreq k)⁻¹ ∧
      (∀ p q : ℝ, ((ebmCharResidualQuad D r b k).map (algebraMap ℝ ℂ)).roots =
          {(p : ℂ) + (q : ℂ) * Complex.I, (p : ℂ) - (q : ℂ) * Complex.I} →
        p = ebmCharRealPart D r b k ∧
          |p + (∑ j, b j) / (2 * D)| ≤ M₂ / (k : ℝ) ^ 2 ∧
          |(|q| - ebmModeFreq k * Real.sqrt D)| ≤ M₃ * (ebmModeFreq k)⁻¹ ∧
          (0 ≤ q → |q - ebmModeFreq k * Real.sqrt D| ≤ M₃ * (ebmModeFreq k)⁻¹)) := by
  obtain ⟨k₀, hk₀_ge, hk₀⟩ := exists_sq_ebmCharRealPart_lt_ebmCharQuadConst hD hr hb
  let M₁ : ℝ := ebmRealRootRateConst D r b; let M₂ : ℝ := ((N : ℝ) + 1) * M₁
  let C₀ : ℝ := ebmDiscDeviationBound D r b + 1; let M₃ : ℝ := C₀ / Real.sqrt D
  have hM₁ := ebmRealRootRateConst_pos hD hr hb
  have hM₂ : 0 < M₂ := mul_pos (by positivity) hM₁
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]; linarith [(abs_nonneg _).trans (abs_disc_sub_mul_ebmModeFreq_sq_le hD le_rfl hr hb)]
  have hM₃ : 0 < M₃ := div_pos hC₀_pos (Real.sqrt_pos.mpr hD)
  refine ⟨k₀, M₁, M₂, M₃, hk₀_ge, hM₁, hM₂, hM₃, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀_ge.trans hk; have hΔ := hk₀ k hk
  have hreal : ∀ j : Fin N, 0 ≤ ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ∧
      ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ≤ M₁ / (k : ℝ) ^ 2 := fun j ↦
    ⟨sub_nonneg.mpr (ebmCharRealRoot_le_ebmLimitRoot hD hk1 hr hb j),
      ebmLimitRoot_sub_ebmCharRealRoot_le hD hk1 hr hb j⟩
  have hre : |ebmCharRealPart D r b k + (∑ j, b j) / (2 * D)| ≤ M₂ / (k : ℝ) ^ 2 := by
    rw [ebmCharRealPart_add_sum_div_eq hD hr hb k]
    have hS0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (hreal j).1
    have hS1 : (∑ j, (ebmLimitRoot D r b j - ebmCharRealRoot D r b k j)) ≤
        (N : ℝ) * (M₁ / (k : ℝ) ^ 2) := (Finset.sum_le_sum fun j _ ↦ (hreal j).2).trans (by simp)
    have hdiv2 : (∑ j, (ebmLimitRoot D r b j - ebmCharRealRoot D r b k j)) / 2 ≤
        ((N : ℝ) + 1) * (M₁ / (k : ℝ) ^ 2) := by linarith [div_nonneg hM₁.le (sq_nonneg (k : ℝ))]
    rw [abs_of_nonneg (div_nonneg hS0 (by norm_num))]; simpa only [M₂, mul_div_assoc] using hdiv2
  have him : |ebmCharImagPart D r b k - ebmModeFreq k * Real.sqrt D| ≤
      M₃ * (ebmModeFreq k)⁻¹ := by
    set q := ebmCharImagPart D r b k; set ω := ebmModeFreq k
    have hω_pos := ebmModeFreq_pos hk1; have hsqrt_pos := Real.sqrt_pos.mpr hD
    have hsum_pos : 0 < q + ω * Real.sqrt D :=
      by linarith [ebmCharImagPart_nonneg D r b k, mul_pos hω_pos hsqrt_pos]
    have habs_prod : |q - ω * Real.sqrt D| * (q + ω * Real.sqrt D) ≤ C₀ := by
      rw [← abs_of_pos hsum_pos, ← abs_mul, show (q - ω * Real.sqrt D) * (q + ω * Real.sqrt D) =
        (ebmCharQuadConst D r b k - (ebmCharRealPart D r b k) ^ 2) - D * ω ^ 2 by
          calc (q - ω * Real.sqrt D) * (q + ω * Real.sqrt D) =
              q ^ 2 - (Real.sqrt D) ^ 2 * ω ^ 2 := by ring
            _ = _ := by rw [sq_ebmCharImagPart hΔ.le, Real.sq_sqrt hD.le]]
      dsimp [C₀]; linarith [abs_disc_sub_mul_ebmModeFreq_sq_le hD hk1 hr hb]
    rw [show M₃ * ω⁻¹ = C₀ / (ω * Real.sqrt D) by dsimp [M₃]; field_simp,
      le_div_iff₀ (mul_pos hω_pos hsqrt_pos)]
    exact (mul_le_mul_of_nonneg_left
      (by linarith [ebmCharImagPart_nonneg D r b k]) (abs_nonneg _)).trans habs_prod
  refine ⟨hreal, hre, him, fun p q hroots ↦ ?_⟩
  rw [roots_map_ebmCharResidualQuad_eq_of_sq_le D hk1 hr hb hΔ.le] at hroots
  have hmem : ((p : ℂ) + (q : ℂ) * Complex.I) ∈
      ({(ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I,
        (ebmCharRealPart D r b k : ℂ) - (ebmCharImagPart D r b k : ℂ) * Complex.I} :
        Multiset ℂ) := by rw [hroots]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  have hp_eq : p = ebmCharRealPart D r b k := hmem.elim
    (fun heq ↦ by simpa using congrArg Complex.re heq)
    (fun heq ↦ by simpa using congrArg Complex.re heq)
  have habs_q : |q| = ebmCharImagPart D r b k := hmem.elim
    (fun heq ↦ by rw [show q = ebmCharImagPart D r b k by simpa using congrArg Complex.im heq,
      abs_of_nonneg (ebmCharImagPart_nonneg D r b k)])
    (fun heq ↦ by rw [show q = -ebmCharImagPart D r b k by simpa using congrArg Complex.im heq,
      abs_neg, abs_of_nonneg (ebmCharImagPart_nonneg D r b k)])
  rw [habs_q]
  exact ⟨hp_eq, hp_eq ▸ hre, him, fun hq_nonneg ↦ by rwa [← abs_of_nonneg hq_nonneg, habs_q]⟩
private lemma tendsto_of_eventually_abs_sub_le_inv {f : ℕ → ℝ} {L M : ℝ} {k₀ : ℕ}
    (hbnd : ∀ k ≥ k₀, |f k - L| ≤ M / (k : ℝ)) : Filter.Tendsto f Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨max k₀ (Nat.ceil (M / ε) + 2), fun k hk ↦ ?_⟩
  have hk_k₀ := (le_max_left k₀ _).trans hk; have hk_ceil := (le_max_right k₀ _).trans hk
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt : M / ε < (k : ℝ) := by
    have hcast : (Nat.ceil (M / ε) + 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ceil
    linarith [Nat.le_ceil (M / ε)]
  rw [Real.dist_eq]
  exact (hbnd k hk_k₀).trans_lt ((div_lt_iff₀ hk_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hgt]))
/-- Each canonical mode-`k` real root converges to `ebmLimitRoot D r b j` as `k → ∞`. -/
theorem tendsto_ebmCharRealRoot (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) (j : Fin N) :
    Filter.Tendsto (fun k : ℕ ↦ ebmCharRealRoot D r b k j)
      Filter.atTop (nhds (ebmLimitRoot D r b j)) := by
  obtain ⟨k₀, M₁, _, _, hk₀, hM₁, _, _, h⟩ := exists_ebm_convergence_rates hD hr hb
  refine tendsto_of_eventually_abs_sub_le_inv (M := M₁) (k₀ := k₀) fun k hk ↦ ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (hk₀.trans hk)
  rw [abs_sub_comm, abs_of_nonneg ((h k hk).1 j).1]
  exact ((h k hk).1 j).2.trans
    (div_le_div_of_nonneg_left hM₁.le (by linarith) (by nlinarith : (k : ℝ) ≤ (k : ℝ) ^ 2))
/-- The residual real-part parameter `ebmCharRealPart D r b k` converges to
`-(∑ j, b j) / (2 * D)` as `k → ∞`. -/
theorem tendsto_ebmCharRealPart (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    Filter.Tendsto (fun k : ℕ ↦ ebmCharRealPart D r b k)
      Filter.atTop (nhds (-(∑ j, b j) / (2 * D))) := by
  obtain ⟨k₀, _, M₂, _, hk₀, _, hM₂, _, h⟩ := exists_ebm_convergence_rates hD hr hb
  refine tendsto_of_eventually_abs_sub_le_inv (M := M₂) (k₀ := k₀) fun k hk ↦ ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (hk₀.trans hk)
  rw [show ebmCharRealPart D r b k - (-(∑ j, b j) / (2 * D)) =
    ebmCharRealPart D r b k + (∑ j, b j) / (2 * D) by ring]
  exact (h k hk).2.1.trans
    (div_le_div_of_nonneg_left hM₂.le (by linarith) (by nlinarith : (k : ℝ) ≤ (k : ℝ) ^ 2))
/-- Asymptotic root-separation and localization threshold: for `N ≥ 1`, `D > 0`, `StrictMono r`,
and `b_i > 0`, there exists `k₀ ≥ 1` such that for all `k ≥ k₀`, `ebmCharPoly D r b k` has `N`
simple real roots in `(-r_N, a_1^k]` and two simple complex conjugate roots `p^k ± i q^k` in
`ebmClosedRootStrip` (and in `ebmRootStrip` whenever `2 ≤ N`). -/
theorem exists_ebm_asymptotic_threshold (hN : 1 ≤ N) (hD : 0 < D) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀,
      (ebmCharPoly D r b k).roots.Nodup ∧ (ebmCharPoly D r b k).roots.card = N ∧
      0 < ebmCharImagPart D r b k ∧ (ebmEigenvalueCluster D r b k).Nodup ∧
      ebmEigenvalueCluster D r b k =
        Finset.univ.val.map (fun j ↦ (ebmCharRealRoot D r b k j : ℂ)) +
          {(ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I,
            (ebmCharRealPart D r b k : ℂ) - (ebmCharImagPart D r b k : ℂ) * Complex.I} ∧
      ((ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
        ebmClosedRootStrip hN r (ebmCharRealRoot D r b k ⟨0, hN⟩) ∧
      ((ebmCharRealPart D r b k : ℂ) - (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
        ebmClosedRootStrip hN r (ebmCharRealRoot D r b k ⟨0, hN⟩) ∧
      (2 ≤ N →
        ((ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
          ebmRootStrip hN r (ebmCharRealRoot D r b k ⟨0, hN⟩) ∧
        ((ebmCharRealPart D r b k : ℂ) - (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
          ebmRootStrip hN r (ebmCharRealRoot D r b k ⟨0, hN⟩)) := by
  obtain ⟨k₀, hk₀_ge, hk₀⟩ := exists_sq_ebmCharRealPart_lt_ebmCharQuadConst hD hr hb
  refine ⟨k₀, hk₀_ge, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀_ge.trans hk; have hΔ := hk₀ k hk
  have hIcc := ebmCharRealPart_mem_Icc D hN hk1 hr hb
  refine ⟨nodup_roots_ebmCharPoly_of_sq_lt D hk1 hr hb hΔ,
    card_roots_ebmCharPoly_of_sq_lt D hk1 hr hb hΔ, (ebmCharImagPart_pos_iff D r b k).mpr hΔ,
    nodup_ebmEigenvalueCluster_of_sq_lt D hk1 hr hb hΔ,
    ebmEigenvalueCluster_eq_of_sq_le D hk1 hr hb hΔ.le,
    by rw [mem_ebmClosedRootStrip_iff]; simpa using hIcc,
    by rw [mem_ebmClosedRootStrip_iff]; simpa using hIcc, fun hN₂ ↦ ?_⟩
  have hIoo := ebmCharRealPart_mem_Ioo D hN₂ hk1 hr hb
  exact ⟨by rw [mem_ebmRootStrip_iff]; simpa using hIoo,
    by rw [mem_ebmRootStrip_iff]; simpa using hIoo⟩
/-- Adjacent-mode eigenvalue spacing estimates: from asymptotic convergence rate bounds valid for
all `m ≥ k₀` (`k₀ ≥ 1`), the mode-`(k + 1)` and mode-`k` real roots, real parts, and imaginary
parts satisfy explicit `O(k⁻²)` and `2 √D + O((2k - 1)⁻¹)` spacing bounds for every `k ≥ k₀`. -/
theorem ebm_adjacent_mode_bounds (D : ℝ) (r b : Fin N → ℝ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {M₁ M₂ M₃ : ℝ}
    (hreal : ∀ m ≥ k₀, ∀ j : Fin N, 0 ≤ ebmLimitRoot D r b j - ebmCharRealRoot D r b m j ∧
      ebmLimitRoot D r b j - ebmCharRealRoot D r b m j ≤ M₁ / (m : ℝ) ^ 2)
    (hre : ∀ m ≥ k₀, |ebmCharRealPart D r b m + (∑ j, b j) / (2 * D)| ≤ M₂ / (m : ℝ) ^ 2)
    (him : ∀ m ≥ k₀, |ebmCharImagPart D r b m - ebmModeFreq m * Real.sqrt D| ≤
      M₃ * (ebmModeFreq m)⁻¹) {k : ℕ} (hk : k₀ ≤ k) :
    (∀ j : Fin N, |ebmCharRealRoot D r b (k + 1) j - ebmCharRealRoot D r b k j| ≤
      2 * (M₁ / (k : ℝ) ^ 2)) ∧
    |ebmCharRealPart D r b (k + 1) - ebmCharRealPart D r b k| ≤ 2 * (M₂ / (k : ℝ) ^ 2) ∧
    |ebmCharImagPart D r b (k + 1) - ebmCharImagPart D r b k| ≤
      2 * (M₃ / ebmModeFreq k) + 2 * Real.sqrt D := by
  have hk1 : 1 ≤ k := hk₀.trans hk; have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_sq_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
  have hk_succ : k₀ ≤ k + 1 := hk.trans (Nat.le_succ k)
  have hk_sq_le := pow_le_pow_left₀ hk_pos.le (Nat.cast_le.mpr (Nat.le_succ k)) 2
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · have h₁ := hreal k hk j; have h₂ := hreal (k + 1) hk_succ j
    have hM₁0 : 0 ≤ M₁ := by have := (le_div_iff₀ hk_sq_pos).mp (h₁.1.trans h₁.2); linarith
    have hdiv_le := div_le_div_of_nonneg_left hM₁0 hk_sq_pos hk_sq_le
    rw [abs_le]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · have h₁ := hre k hk; have h₂ := hre (k + 1) hk_succ
    have hM₂0 : 0 ≤ M₂ := by have := (le_div_iff₀ hk_sq_pos).mp ((abs_nonneg _).trans h₁); linarith
    have hdiv_le := div_le_div_of_nonneg_left hM₂0 hk_sq_pos hk_sq_le
    rw [show ebmCharRealPart D r b (k + 1) - ebmCharRealPart D r b k =
      (ebmCharRealPart D r b (k + 1) + (∑ j, b j) / (2 * D)) -
        (ebmCharRealPart D r b k + (∑ j, b j) / (2 * D)) by ring]
    linarith [abs_sub (ebmCharRealPart D r b (k + 1) + (∑ j, b j) / (2 * D))
      (ebmCharRealPart D r b k + (∑ j, b j) / (2 * D))]
  · have h₁ := him k hk; have h₂ := him (k + 1) hk_succ
    have hω_pos : 0 < ebmModeFreq k := ebmModeFreq_pos hk1
    have hM₃0 : 0 ≤ M₃ := by
      have h0 : 0 ≤ M₃ / ebmModeFreq k := by rw [div_eq_mul_inv]; exact (abs_nonneg _).trans h₁
      have := (le_div_iff₀ hω_pos).mp h0; linarith
    have hdiv_le : M₃ * (ebmModeFreq (k + 1))⁻¹ ≤ M₃ / ebmModeFreq k := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hM₃0 hω_pos (ebmModeFreq_strictMono k.lt_succ_self).le
    have hω_diff : ebmModeFreq (k + 1) - ebmModeFreq k = 2 := by
      rw [ebmModeFreq_def, ebmModeFreq_def]; push_cast; ring
    rw [show ebmCharImagPart D r b (k + 1) - ebmCharImagPart D r b k =
        ((ebmCharImagPart D r b (k + 1) - ebmModeFreq (k + 1) * Real.sqrt D) -
          (ebmCharImagPart D r b k - ebmModeFreq k * Real.sqrt D)) + 2 * Real.sqrt D by
      linear_combination Real.sqrt D * hω_diff]
    have habs_sqrt := abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg D))
    rw [div_eq_mul_inv] at hdiv_le ⊢
    linarith [abs_add_le ((ebmCharImagPart D r b (k + 1) - ebmModeFreq (k + 1) * Real.sqrt D) -
      (ebmCharImagPart D r b k - ebmModeFreq k * Real.sqrt D)) (2 * Real.sqrt D),
      abs_sub (ebmCharImagPart D r b (k + 1) - ebmModeFreq (k + 1) * Real.sqrt D)
        (ebmCharImagPart D r b k - ebmModeFreq k * Real.sqrt D)]

/-- Unconditional adjacent-mode eigenvalue spacing estimates: for `D > 0`, `StrictMono r`, and
`b_i > 0`, there exist `k₀ ≥ 1` and `M₁, M₂, M₃ > 0` simultaneously satisfying the mode-`k`
convergence bounds and the adjacent-mode spacing bounds `|a_j^{k+1} - a_j^k| ≤ 2 (M₁ / k²)`,
`|p^{k+1} - p^k| ≤ 2 (M₂ / k²)`, and `|q^{k+1} - q^k| ≤ 2 (M₃ / (2k - 1)) + 2 √D` for all `k ≥ k₀`.
-/
theorem exists_ebm_adjacent_mode_bounds (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    ∃ (k₀ : ℕ) (M₁ M₂ M₃ : ℝ), 1 ≤ k₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧ ∀ k ≥ k₀,
      (∀ j : Fin N, 0 ≤ ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ∧
        ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ≤ M₁ / (k : ℝ) ^ 2) ∧
      |ebmCharRealPart D r b k + (∑ j, b j) / (2 * D)| ≤ M₂ / (k : ℝ) ^ 2 ∧
      |ebmCharImagPart D r b k - ebmModeFreq k * Real.sqrt D| ≤
        M₃ * (ebmModeFreq k)⁻¹ ∧
      (∀ j : Fin N, |ebmCharRealRoot D r b (k + 1) j - ebmCharRealRoot D r b k j| ≤
        2 * (M₁ / (k : ℝ) ^ 2)) ∧
      |ebmCharRealPart D r b (k + 1) - ebmCharRealPart D r b k| ≤ 2 * (M₂ / (k : ℝ) ^ 2) ∧
      |ebmCharImagPart D r b (k + 1) - ebmCharImagPart D r b k| ≤
        2 * (M₃ / ebmModeFreq k) + 2 * Real.sqrt D := by
  obtain ⟨k₀, M₁, M₂, M₃, hk₀, hM₁, hM₂, hM₃, hrate⟩ := exists_ebm_convergence_rates hD hr hb
  refine ⟨k₀, M₁, M₂, M₃, hk₀, hM₁, hM₂, hM₃, fun k hk ↦ ?_⟩
  have hcur := hrate k hk
  have hadj := ebm_adjacent_mode_bounds D r b hk₀
    (fun m hm ↦ (hrate m hm).1) (fun m hm ↦ (hrate m hm).2.1) (fun m hm ↦ (hrate m hm).2.2.1) hk
  exact ⟨hcur.1, hcur.2.1, hcur.2.2.1, hadj.1, hadj.2.1, hadj.2.2⟩
end ConvergenceAndLimits

/-- Source-errata counterexample for the imaginary-part sign convention (`N = 1`, `D = 1`,
`r = (1)`, `b = (1)`): choosing `p k := ebmCharRealPart 1 ![1] ![1] k` and
`q k := -ebmCharImagPart 1 ![1] ![1] k` yields distinct non-real conjugate roots `p k ± i q k` of
`ebmCharPoly 1 ![1] ![1] k` for large `k`, yet `|q k - (2k - 1) √1|` cannot be bounded by
`M₃ (2k - 1)⁻¹`. -/
theorem ebm_errata_lem5_3_neg_imag_sign :
    let p : ℕ → ℝ := fun k ↦ ebmCharRealPart 1 ![1] ![1] k
    let q : ℕ → ℝ := fun k ↦ -ebmCharImagPart 1 ![1] ![1] k
    (0 : ℝ) < 1 ∧ StrictMono (![1] : Fin 1 → ℝ) ∧
      (∀ i, 0 < (![1] : Fin 1 → ℝ) i) ∧ (∀ i, 0 < (![1] : Fin 1 → ℝ) i) ∧
      (∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁,
        ((p k : ℂ) + (q k : ℂ) * Complex.I).im ≠ 0 ∧
        (p k : ℂ) + (q k : ℂ) * Complex.I ≠ (p k : ℂ) - (q k : ℂ) * Complex.I ∧
        aeval ((p k : ℂ) + (q k : ℂ) * Complex.I) (ebmCharPoly 1 ![1] ![1] k) = 0 ∧
        aeval ((p k : ℂ) - (q k : ℂ) * Complex.I) (ebmCharPoly 1 ![1] ![1] k) = 0) ∧
      ¬ ∃ (k₀ : ℕ) (M₃ : ℝ), ∀ k ≥ k₀,
        |q k - ebmModeFreq k * Real.sqrt 1| ≤ M₃ * (ebmModeFreq k)⁻¹ := by
  dsimp only; have hD : (0 : ℝ) < 1 := zero_lt_one
  have hr : StrictMono (![1] : Fin 1 → ℝ) := fun _ _ hij ↦ by omega
  have hr_pos : ∀ i : Fin 1, 0 < (![1] : Fin 1 → ℝ) i := fun i ↦ by fin_cases i; norm_num
  obtain ⟨k₁, hk₁_ge, hk₁⟩ := exists_sq_ebmCharRealPart_lt_ebmCharQuadConst hD hr hr_pos
  refine ⟨hD, hr, hr_pos, hr_pos, ⟨k₁, hk₁_ge, fun k hk ↦ ?_⟩, fun ⟨k₀, M₃, hM₃⟩ ↦ ?_⟩
  · have hk_ge1 : 1 ≤ k := hk₁_ge.trans hk; have hΔ := hk₁ k hk
    have hq_pos := (ebmCharImagPart_pos_iff 1 ![1] ![1] k).mpr hΔ
    have hclus := ebmEigenvalueCluster_eq_of_sq_le 1 hk_ge1 hr hr_pos hΔ.le
    have hmem : ∀ z ∈ ({(ebmCharRealPart 1 ![1] ![1] k : ℂ) +
          (ebmCharImagPart 1 ![1] ![1] k : ℂ) * Complex.I,
        (ebmCharRealPart 1 ![1] ![1] k : ℂ) -
          (ebmCharImagPart 1 ![1] ![1] k : ℂ) * Complex.I} : Multiset ℂ),
        aeval z (ebmCharPoly 1 ![1] ![1] k) = 0 := fun z hz ↦
      (mem_ebmEigenvalueCluster_iff_aeval_eq_zero 1 ![1] ![1] hk_ge1 z).mp
        (by rw [hclus]; exact Multiset.mem_add.mpr (Or.inr hz))
    exact ⟨by simp; linarith, fun heq ↦ by have := congrArg Complex.im heq; simp at this; linarith,
      hmem _ (by push_cast; rw [show (ebmCharRealPart 1 ![1] ![1] k : ℂ) +
        -(ebmCharImagPart 1 ![1] ![1] k : ℂ) * Complex.I = (ebmCharRealPart 1 ![1] ![1] k : ℂ) -
        (ebmCharImagPart 1 ![1] ![1] k : ℂ) * Complex.I by ring]; simp),
      hmem _ (by push_cast; rw [show (ebmCharRealPart 1 ![1] ![1] k : ℂ) -
        -(ebmCharImagPart 1 ![1] ![1] k : ℂ) * Complex.I = (ebmCharRealPart 1 ![1] ![1] k : ℂ) +
        (ebmCharImagPart 1 ![1] ![1] k : ℂ) * Complex.I by ring]; simp)⟩
  · let k : ℕ := max k₀ (Nat.ceil (max M₃ 0) + 2); have hk1 : 1 ≤ k := by omega
    have hbnd := hM₃ k (le_max_left _ _); rw [Real.sqrt_one, mul_one] at hbnd
    have hω_pos := ebmModeFreq_pos hk1; have hω_ge1 := ebmModeFreq_ge_one hk1
    have habs_ge : ebmModeFreq k ≤ |-ebmCharImagPart 1 ![1] ![1] k - ebmModeFreq k| := by
      linarith [ebmCharImagPart_nonneg 1 ![1] ![1] k,
        neg_le_abs (-ebmCharImagPart 1 ![1] ![1] k - ebmModeFreq k)]
    have hsq_le : (ebmModeFreq k) ^ 2 ≤ M₃ := by
      have hle : ebmModeFreq k ≤ M₃ / ebmModeFreq k := by
        rw [div_eq_mul_inv]; exact habs_ge.trans hbnd
      have := (le_div_iff₀ hω_pos).mp hle; nlinarith
    have hcast : (Nat.ceil (max M₃ 0) + 2 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_max_right k₀ (Nat.ceil (max M₃ 0) + 2)
    have : M₃ < ebmModeFreq k :=
      (le_max_left M₃ 0).trans_lt (by linarith [Nat.le_ceil (max M₃ 0), cast_le_ebmModeFreq hk1])
    nlinarith
end
section
open Matrix
/-! ### Asymptotic bare-set two-cluster inverse uniqueness -/

/-- Asymptotic bare-set inverse uniqueness across arbitrary memory orders `N₁, N₂`: for any two
physically valid EBM systems, there exists `k₀ ≥ 1` above which equality of `ebmEigenvalueSet` at
any two distinct modes `k₁, k₂ ≥ k₀` uniquely determines `N₁ = N₂`, `D₁ = D₂`, `r`, `b`,
`pronyZeroModulus`, and `pronySeries`. -/
theorem exists_ebmEigenvalueSet_asymptotic_unique {D₁ D₂ : ℝ} {N₁ N₂ : ℕ}
    {r₁ b₁ : Fin N₁ → ℝ} {r₂ b₂ : Fin N₂ → ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hr₁ : StrictMono r₁) (hr₂ : StrictMono r₂) (hb₁ : ∀ i, 0 < b₁ i) (hb₂ : ∀ i, 0 < b₂ i) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ ⦃k₁ k₂ : ℕ⦄, k₀ ≤ k₁ → k₀ ≤ k₂ → k₁ ≠ k₂ →
      ebmEigenvalueSet D₁ r₁ b₁ k₁ = ebmEigenvalueSet D₂ r₂ b₂ k₁ →
      ebmEigenvalueSet D₁ r₁ b₁ k₂ = ebmEigenvalueSet D₂ r₂ b₂ k₂ →
      ∃ hN : N₁ = N₂, D₁ = D₂ ∧ (∀ i : Fin N₁, r₁ i = r₂ (Fin.cast hN i)) ∧
        (∀ i : Fin N₁, b₁ i = b₂ (Fin.cast hN i)) ∧
        pronyZeroModulus r₁ b₁ = pronyZeroModulus r₂ b₂ ∧
        pronySeries (fun i ↦ b₁ i / r₁ i) r₁ =
          pronySeries (fun i ↦ b₂ i / r₂ i) r₂ := by
  obtain ⟨k₀₁, hk₀₁_ge, hk₀₁⟩ :=
    exists_sq_ebmCharRealPart_lt_ebmCharQuadConst hD₁ hr₁ hb₁
  obtain ⟨k₀₂, _, hk₀₂⟩ := exists_sq_ebmCharRealPart_lt_ebmCharQuadConst hD₂ hr₂ hb₂
  refine ⟨max k₀₁ k₀₂, hk₀₁_ge.trans (le_max_left _ _), fun k₁ k₂ hk₁ hk₂ hne hE₁ hE₂ ↦ ?_⟩
  have hk₁_1 := (hk₀₁_ge.trans (le_max_left _ _)).trans hk₁
  have hk₂_1 := (hk₀₁_ge.trans (le_max_left _ _)).trans hk₂
  exact ebmEigenvalueSet_two_modes_unique hr₁ hr₂ (fun i ↦ (hb₁ i).ne') (fun i ↦ (hb₂ i).ne')
    hk₁_1 hk₂_1 hne
    (nodup_ebmEigenvalueCluster_of_sq_lt D₁ hk₁_1 hr₁ hb₁ (hk₀₁ k₁ ((le_max_left _ _).trans hk₁)))
    (nodup_ebmEigenvalueCluster_of_sq_lt D₂ hk₁_1 hr₂ hb₂ (hk₀₂ k₁ ((le_max_right _ _).trans hk₁)))
    (nodup_ebmEigenvalueCluster_of_sq_lt D₁ hk₂_1 hr₁ hb₁ (hk₀₁ k₂ ((le_max_left _ _).trans hk₂)))
    (nodup_ebmEigenvalueCluster_of_sq_lt D₂ hk₂_1 hr₂ hb₂ (hk₀₂ k₂ ((le_max_right _ _).trans hk₂)))
    hE₁ hE₂
end
section
open Real
/-! ### Benchmark parameter families $r_i = 5(i + 1)$ and $b_i = r_i / N$ -/
/-- Benchmark relaxation rate vector $r_i = 5(i + 1)$ for $i \in \mathrm{Fin}\,N$. -/
def ebmBenchmarkRate {N : ℕ} (i : Fin N) : ℝ := 5 * ((i : ℕ) + 1)
theorem ebmBenchmarkRate_def {N : ℕ} (i : Fin N) : ebmBenchmarkRate i = 5 * ((i : ℕ) + 1) := by rfl
@[simp, grind =] theorem ebmBenchmarkRate_zero {N : ℕ} (hN : 1 ≤ N) :
    ebmBenchmarkRate (⟨0, hN⟩ : Fin N) = 5 := by simp [ebmBenchmarkRate_def]
/-- Every benchmark relaxation rate $r_i = 5(i + 1)$ is strictly positive. -/
theorem ebmBenchmarkRate_pos {N : ℕ} (i : Fin N) : 0 < ebmBenchmarkRate i := by
  rw [ebmBenchmarkRate_def]; positivity
/-- The benchmark relaxation rate vector `ebmBenchmarkRate` is strictly increasing. -/
theorem ebmBenchmarkRate_strictMono {N : ℕ} : StrictMono (ebmBenchmarkRate (N := N)) :=
  fun i j hij ↦ by
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    rw [ebmBenchmarkRate_def, ebmBenchmarkRate_def]; linarith
/-- Benchmark coupling weight vector $b_i = r_i / N = 5(i + 1) / N$ normalizing $h$ to $1$. -/
noncomputable def ebmBenchmarkCoupling {N : ℕ} (i : Fin N) : ℝ := ebmBenchmarkRate i / (N : ℝ)
theorem ebmBenchmarkCoupling_def {N : ℕ} (i : Fin N) :
    ebmBenchmarkCoupling i = ebmBenchmarkRate i / (N : ℝ) := by rfl
/-- Every benchmark coupling weight $b_i = 5(i + 1) / N$ is strictly positive. -/
theorem ebmBenchmarkCoupling_pos {N : ℕ} (i : Fin N) : 0 < ebmBenchmarkCoupling i := by
  rw [ebmBenchmarkCoupling_def]; exact div_pos (ebmBenchmarkRate_pos i) (Nat.cast_pos.mpr i.pos)
/-- The benchmark coupling weight vector `ebmBenchmarkCoupling` is strictly increasing. -/
theorem ebmBenchmarkCoupling_strictMono {N : ℕ} : StrictMono (ebmBenchmarkCoupling (N := N)) :=
  fun i j hij ↦ by
    rw [ebmBenchmarkCoupling_def, ebmBenchmarkCoupling_def]
    exact div_lt_div_of_pos_right (ebmBenchmarkRate_strictMono hij) (Nat.cast_pos.mpr j.pos)
/-- For `N ≥ 1`, the zero-time Prony relaxation modulus of the benchmark family equals `1`. -/
@[simp, grind =] theorem pronyZeroModulus_ebmBenchmark {N : ℕ} (hN : 1 ≤ N) :
    pronyZeroModulus (ebmBenchmarkRate (N := N)) (ebmBenchmarkCoupling (N := N)) = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pronyZeroModulus_def, Finset.sum_congr rfl fun i _ ↦ show
    ebmBenchmarkCoupling i / ebmBenchmarkRate i = (N : ℝ)⁻¹ by
      rw [ebmBenchmarkCoupling_def, div_right_comm, div_self (ebmBenchmarkRate_pos i).ne', one_div]]
  simp [mul_inv_cancel₀ hN_ne]
/-- For `N ≥ 1`, the sum of the benchmark coupling weights equals `5 * (N + 1) / 2`. -/
theorem sum_ebmBenchmarkCoupling {N : ℕ} (hN : 1 ≤ N) :
    (∑ i : Fin N, ebmBenchmarkCoupling i) = 5 * ((N : ℝ) + 1) / 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrange : ∀ m : ℕ, (∑ i ∈ Finset.range m, (2 * i + 2)) = m * (m + 1) := fun m ↦ by
    induction m with | zero => simp | succ d ih => rw [Finset.sum_range_succ, ih]; ring
  have hcast : ((∑ i : Fin N, (2 * i.val + 2) : ℕ) : ℝ) = ((N * (N + 1) : ℕ) : ℝ) :=
    congrArg Nat.cast ((Fin.sum_univ_eq_sum_range (fun m ↦ 2 * m + 2) N).trans (hrange N))
  push_cast at hcast
  have hlin : 2 * (∑ i : Fin N, (((i : ℕ) : ℝ) + 1)) = ∑ i : Fin N, (2 * ((i : ℕ) : ℝ) + 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_real : (∑ i : Fin N, (((i : ℕ) : ℝ) + 1)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by linarith
  have hfac : (∑ i : Fin N, ebmBenchmarkCoupling i) =
      (5 / (N : ℝ)) * ∑ i : Fin N, (((i : ℕ) : ℝ) + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ebmBenchmarkCoupling_def, ebmBenchmarkRate_def]; ring
  rw [hfac, hsum_real]; field_simp
end
section
open Polynomial
/-- Sign trichotomy and strict vs critical monotonicity for the benchmark relaxation rates
$r_i = 5(i + 1)$ and arbitrary positive coupling weights $b_i > 0$ normalized to $h = 1$ across
`D = 1 / 2`, `D = 1`, and `D = 5` for any `N ≥ 1`. -/
theorem ebm_benchmark_trichotomy_of_modulus_one {N : ℕ} (hN : 1 ≤ N) {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hmod : pronyZeroModulus (ebmBenchmarkRate (N := N)) b = 1) :
    let r := ebmBenchmarkRate (N := N)
    (0 < ebmLimitRoot (1 / 2) r b ⟨0, hN⟩ ∧ ∀ k ≥ 1, 0 < ebmCharRealRoot (1 / 2) r b k ⟨0, hN⟩ ∧
      ebmCharRealRoot (1 / 2) r b k ⟨0, hN⟩ < ebmLimitRoot (1 / 2) r b ⟨0, hN⟩) ∧
    (ebmLimitRoot 1 r b ⟨0, hN⟩ = 0 ∧ ∀ k ≥ 1, ebmCharRealRoot 1 r b k ⟨0, hN⟩ = 0 ∧
      ∀ j : Fin N, 0 < (j : ℕ) →
        ebmCharRealRoot 1 r b k j < ebmLimitRoot 1 r b j ∧ ebmLimitRoot 1 r b j < 0) ∧
    ((∀ j : Fin N, ebmLimitRoot 5 r b j < 0) ∧ ∀ k ≥ 1, ∀ j : Fin N,
      ebmCharRealRoot 5 r b k j < ebmLimitRoot 5 r b j ∧ ebmCharRealRoot 5 r b k j < 0) := by
  dsimp only; set r := ebmBenchmarkRate (N := N)
  have hr : StrictMono r := ebmBenchmarkRate_strictMono
  have hr_pos : ∀ i, 0 < r i := ebmBenchmarkRate_pos
  refine ⟨?_, ?_, ?_⟩
  · have hD : (0 : ℝ) < 1 / 2 := by norm_num
    have hlt : (1 / 2 : ℝ) < pronyZeroModulus r b := by rw [hmod]; norm_num
    exact ⟨(ebmLimitRoot_zero_pos_iff hN hD hr hr_pos hb).mpr hlt, fun k hk ↦
      ⟨(ebmCharRealRoot_zero_pos_iff hN hD hk hr hr_pos hb).mpr hlt,
        (ebmCharRealRoot_zero_lt_ebmLimitRoot_zero_iff hN hD hk hr hr_pos hb).mpr hlt.ne⟩⟩
  · have hD : (0 : ℝ) < 1 := zero_lt_one
    refine ⟨(ebmLimitRoot_zero_eq_zero_iff hN hD hr hr_pos hb).mpr hmod.symm, fun k hk ↦
      ⟨(ebmCharRealRoot_zero_eq_zero_iff hN hD hk hr hr_pos hb).mpr hmod.symm,
        fun j hj ↦ ⟨ebmCharRealRoot_lt_ebmLimitRoot_of_pos_index hD hk hr hr_pos hb hj,
          by linarith [ebmLimitRoot_lt_neg_rate hD hr hb (show (⟨0, hN⟩ : Fin N) < j from hj),
            hr_pos ⟨0, hN⟩]⟩⟩⟩
  · have hD : (0 : ℝ) < 5 := by norm_num
    have h0_neg := (ebmLimitRoot_zero_lt_zero_iff hN hD hr hr_pos hb).mpr
      (by rw [hmod]; norm_num)
    have hall : ∀ j : Fin N, ebmLimitRoot 5 r b j < 0 := fun j ↦
      ((ebmLimitRoot_strictAnti hD hr hb).antitone (Nat.zero_le j.val)).trans_lt h0_neg
    exact ⟨hall, fun k hk j ↦
      let hlt := (ebmCharRealRoot_lt_ebmLimitRoot_iff hD hk hr hb j).mpr (hall j).ne
      ⟨hlt, hlt.trans (hall j)⟩⟩
/-- Sign trichotomy and strict vs critical monotonicity for the benchmark family across `D = 1 / 2`,
`D = 1`, and `D = 5` for any `N ≥ 1`. -/
theorem ebm_benchmark_trichotomy {N : ℕ} (hN : 1 ≤ N) :
    let r := ebmBenchmarkRate (N := N); let b := ebmBenchmarkCoupling (N := N)
    (0 < ebmLimitRoot (1 / 2) r b ⟨0, hN⟩ ∧ ∀ k ≥ 1, 0 < ebmCharRealRoot (1 / 2) r b k ⟨0, hN⟩ ∧
      ebmCharRealRoot (1 / 2) r b k ⟨0, hN⟩ < ebmLimitRoot (1 / 2) r b ⟨0, hN⟩) ∧
    (ebmLimitRoot 1 r b ⟨0, hN⟩ = 0 ∧ ∀ k ≥ 1, ebmCharRealRoot 1 r b k ⟨0, hN⟩ = 0 ∧
      ∀ j : Fin N, 0 < (j : ℕ) →
        ebmCharRealRoot 1 r b k j < ebmLimitRoot 1 r b j ∧ ebmLimitRoot 1 r b j < 0) ∧
    ((∀ j : Fin N, ebmLimitRoot 5 r b j < 0) ∧ ∀ k ≥ 1, ∀ j : Fin N,
      ebmCharRealRoot 5 r b k j < ebmLimitRoot 5 r b j ∧ ebmCharRealRoot 5 r b k j < 0) :=
  ebm_benchmark_trichotomy_of_modulus_one hN ebmBenchmarkCoupling_pos
    (pronyZeroModulus_ebmBenchmark hN)
/-- Asymptotic limits, open-strip localization, and quantitative convergence rates for the
benchmark relaxation rates $r_i = 5(i + 1)$ and arbitrary positive coupling weights $b_i > 0$ at
any $N \ge 2$ and $D \in \{1 / 2, 1, 5\}$. -/
theorem ebm_benchmark_asymptotics_of_modulus_one {N : ℕ} (hN : 1 ≤ N) (hN₂ : 2 ≤ N)
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) {D : ℝ} (hD_mem : D ∈ ({1 / 2, 1, 5} : Set ℝ)) :
    let r := ebmBenchmarkRate (N := N)
    (∀ j : Fin N, Filter.Tendsto (fun k : ℕ ↦ ebmCharRealRoot D r b k j)
      Filter.atTop (nhds (ebmLimitRoot D r b j))) ∧
      Filter.Tendsto (fun k : ℕ ↦ ebmCharRealPart D r b k)
        Filter.atTop (nhds (-(∑ j : Fin N, b j) / (2 * D))) ∧
      ∃ (k₀ : ℕ) (M₁ M₂ M₃ : ℝ), 1 ≤ k₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧ ∀ k ≥ k₀,
        (ebmCharPoly D r b k).roots.card = N ∧ (ebmEigenvalueCluster D r b k).Nodup ∧
        ((ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
          ebmRootStrip hN r (ebmCharRealRoot D r b k ⟨0, hN⟩) ∧
        ((ebmCharRealPart D r b k : ℂ) - (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
          ebmRootStrip hN r (ebmCharRealRoot D r b k ⟨0, hN⟩) ∧
        (∀ j : Fin N, 0 ≤ ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ∧
          ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ≤ M₁ / (k : ℝ) ^ 2) ∧
        |ebmCharRealPart D r b k + (∑ j : Fin N, b j) / (2 * D)| ≤ M₂ / (k : ℝ) ^ 2 ∧
        |ebmCharImagPart D r b k - ebmModeFreq k * Real.sqrt D| ≤
          M₃ * (ebmModeFreq k)⁻¹ := by
  dsimp only; set r := ebmBenchmarkRate (N := N)
  have hr : StrictMono r := ebmBenchmarkRate_strictMono
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD_mem
  have hD : 0 < D := by rcases hD_mem with rfl | rfl | rfl <;> norm_num
  obtain ⟨k₁, hk₁_ge, hk₁⟩ := exists_ebm_asymptotic_threshold hN hD hr hb
  obtain ⟨k₂, M₁, M₂, M₃, _, hM₁, hM₂, hM₃, hrate⟩ := exists_ebm_convergence_rates hD hr hb
  refine ⟨tendsto_ebmCharRealRoot hD hr hb, tendsto_ebmCharRealPart hD hr hb,
    max k₁ k₂, M₁, M₂, M₃, hk₁_ge.trans (le_max_left _ _), hM₁, hM₂, hM₃, fun k hk ↦ ?_⟩
  have hasym := hk₁ k ((le_max_left _ _).trans hk)
  have hr_k := hrate k ((le_max_right _ _).trans hk)
  have hstrip := hasym.2.2.2.2.2.2.2 hN₂
  exact ⟨hasym.2.1, hasym.2.2.2.1, hstrip.1, hstrip.2, hr_k.1, hr_k.2.1, hr_k.2.2.1⟩
/-- General $h = 1$ benchmark package for $N = 5$ with $r_i = 5(i + 1)$ and arbitrary positive
coupling weights $b_i > 0$: combines the sign trichotomy at $D = 1 / 2, 1, 5$ with asymptotic
limits, open-strip localization, and convergence rates for every $D \in \{1 / 2, 1, 5\}$. -/
theorem ebm_benchmark_five_of_modulus_one {b : Fin 5 → ℝ} (hb : ∀ i, 0 < b i)
    (hmod : pronyZeroModulus (ebmBenchmarkRate (N := 5)) b = 1) :
    let r := ebmBenchmarkRate (N := 5)
    ((0 < ebmLimitRoot (1 / 2) r b 0 ∧ ∀ k ≥ 1, 0 < ebmCharRealRoot (1 / 2) r b k 0 ∧
        ebmCharRealRoot (1 / 2) r b k 0 < ebmLimitRoot (1 / 2) r b 0) ∧
      (ebmLimitRoot 1 r b 0 = 0 ∧ ∀ k ≥ 1, ebmCharRealRoot 1 r b k 0 = 0 ∧
        ∀ j : Fin 5, 0 < (j : ℕ) →
          ebmCharRealRoot 1 r b k j < ebmLimitRoot 1 r b j ∧ ebmLimitRoot 1 r b j < 0) ∧
      ((∀ j : Fin 5, ebmLimitRoot 5 r b j < 0) ∧ ∀ k ≥ 1, ∀ j : Fin 5,
        ebmCharRealRoot 5 r b k j < ebmLimitRoot 5 r b j ∧ ebmCharRealRoot 5 r b k j < 0)) ∧
    (∀ D ∈ ({1 / 2, 1, 5} : Set ℝ),
      (∀ j : Fin 5, Filter.Tendsto (fun k : ℕ ↦ ebmCharRealRoot D r b k j)
        Filter.atTop (nhds (ebmLimitRoot D r b j))) ∧
      Filter.Tendsto (fun k : ℕ ↦ ebmCharRealPart D r b k)
        Filter.atTop (nhds (-(∑ j : Fin 5, b j) / (2 * D))) ∧
      ∃ (k₀ : ℕ) (M₁ M₂ M₃ : ℝ), 1 ≤ k₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧ ∀ k ≥ k₀,
        (ebmCharPoly D r b k).roots.card = 5 ∧ (ebmEigenvalueCluster D r b k).Nodup ∧
        ((ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
          ebmRootStrip (by decide) r (ebmCharRealRoot D r b k 0) ∧
        ((ebmCharRealPart D r b k : ℂ) - (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
          ebmRootStrip (by decide) r (ebmCharRealRoot D r b k 0) ∧
        (∀ j : Fin 5, 0 ≤ ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ∧
          ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ≤ M₁ / (k : ℝ) ^ 2) ∧
        |ebmCharRealPart D r b k + (∑ j : Fin 5, b j) / (2 * D)| ≤ M₂ / (k : ℝ) ^ 2 ∧
        |ebmCharImagPart D r b k - ebmModeFreq k * Real.sqrt D| ≤
          M₃ * (ebmModeFreq k)⁻¹) :=
  ⟨ebm_benchmark_trichotomy_of_modulus_one (by decide) hb hmod,
    fun _ hD ↦ ebm_benchmark_asymptotics_of_modulus_one (by decide) (by decide) hb hD⟩
/-- General $h = 1$ benchmark package for $N = 9$ with $r_i = 5(i + 1)$ and arbitrary positive
coupling weights $b_i > 0$: combines the sign trichotomy at $D = 1 / 2, 1, 5$ with asymptotic
limits, open-strip localization, and convergence rates for every $D \in \{1 / 2, 1, 5\}$. -/
theorem ebm_benchmark_nine_of_modulus_one {b : Fin 9 → ℝ} (hb : ∀ i, 0 < b i)
    (hmod : pronyZeroModulus (ebmBenchmarkRate (N := 9)) b = 1) :
    let r := ebmBenchmarkRate (N := 9)
    ((0 < ebmLimitRoot (1 / 2) r b 0 ∧ ∀ k ≥ 1, 0 < ebmCharRealRoot (1 / 2) r b k 0 ∧
        ebmCharRealRoot (1 / 2) r b k 0 < ebmLimitRoot (1 / 2) r b 0) ∧
      (ebmLimitRoot 1 r b 0 = 0 ∧ ∀ k ≥ 1, ebmCharRealRoot 1 r b k 0 = 0 ∧
        ∀ j : Fin 9, 0 < (j : ℕ) →
          ebmCharRealRoot 1 r b k j < ebmLimitRoot 1 r b j ∧ ebmLimitRoot 1 r b j < 0) ∧
      ((∀ j : Fin 9, ebmLimitRoot 5 r b j < 0) ∧ ∀ k ≥ 1, ∀ j : Fin 9,
        ebmCharRealRoot 5 r b k j < ebmLimitRoot 5 r b j ∧ ebmCharRealRoot 5 r b k j < 0)) ∧
    (∀ D ∈ ({1 / 2, 1, 5} : Set ℝ),
      (∀ j : Fin 9, Filter.Tendsto (fun k : ℕ ↦ ebmCharRealRoot D r b k j)
        Filter.atTop (nhds (ebmLimitRoot D r b j))) ∧
      Filter.Tendsto (fun k : ℕ ↦ ebmCharRealPart D r b k)
        Filter.atTop (nhds (-(∑ j : Fin 9, b j) / (2 * D))) ∧
      ∃ (k₀ : ℕ) (M₁ M₂ M₃ : ℝ), 1 ≤ k₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧ ∀ k ≥ k₀,
        (ebmCharPoly D r b k).roots.card = 9 ∧ (ebmEigenvalueCluster D r b k).Nodup ∧
        ((ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
          ebmRootStrip (by decide) r (ebmCharRealRoot D r b k 0) ∧
        ((ebmCharRealPart D r b k : ℂ) - (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
          ebmRootStrip (by decide) r (ebmCharRealRoot D r b k 0) ∧
        (∀ j : Fin 9, 0 ≤ ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ∧
          ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ≤ M₁ / (k : ℝ) ^ 2) ∧
        |ebmCharRealPart D r b k + (∑ j : Fin 9, b j) / (2 * D)| ≤ M₂ / (k : ℝ) ^ 2 ∧
        |ebmCharImagPart D r b k - ebmModeFreq k * Real.sqrt D| ≤
          M₃ * (ebmModeFreq k)⁻¹) :=
  ⟨ebm_benchmark_trichotomy_of_modulus_one (by decide) hb hmod,
    fun _ hD ↦ ebm_benchmark_asymptotics_of_modulus_one (by decide) (by decide) hb hD⟩
private lemma ebm_benchmark_core {N : ℕ} (hN : 1 ≤ N) (hN₂ : 2 ≤ N) {D L : ℝ}
    (hD : 0 < D) (hL : 5 * ((N : ℝ) + 1) / (4 * D) = L) :
    let r := ebmBenchmarkRate (N := N); let b := ebmBenchmarkCoupling (N := N)
    (∀ j : Fin N, Filter.Tendsto (fun k : ℕ ↦ ebmCharRealRoot D r b k j)
      Filter.atTop (nhds (ebmLimitRoot D r b j))) ∧
      Filter.Tendsto (fun k : ℕ ↦ ebmCharRealPart D r b k) Filter.atTop (nhds (-L)) ∧
      ∃ (k₀ : ℕ) (M₁ M₂ M₃ : ℝ), 1 ≤ k₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧ ∀ k ≥ k₀,
        (ebmCharPoly D r b k).roots.card = N ∧ (ebmEigenvalueCluster D r b k).Nodup ∧
        ((ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
          ebmRootStrip hN r (ebmCharRealRoot D r b k ⟨0, hN⟩) ∧
        (∀ j : Fin N, 0 ≤ ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ∧
          ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ≤ M₁ / (k : ℝ) ^ 2) ∧
        |ebmCharRealPart D r b k + L| ≤ M₂ / (k : ℝ) ^ 2 ∧
        |ebmCharImagPart D r b k - ebmModeFreq k * Real.sqrt D| ≤
          M₃ * (ebmModeFreq k)⁻¹ := by
  dsimp only; set r := ebmBenchmarkRate (N := N); set b := ebmBenchmarkCoupling (N := N)
  have hr := ebmBenchmarkRate_strictMono (N := N)
  have hb_pos : ∀ i : Fin N, 0 < b i := ebmBenchmarkCoupling_pos
  have hsum_b : (∑ j : Fin N, b j) / (2 * D) = L := by
    rw [sum_ebmBenchmarkCoupling hN, ← hL]; ring
  have hlim_re : -(∑ j : Fin N, b j) / (2 * D) = -L := by rw [neg_div, hsum_b]
  obtain ⟨k₁, hk₁_ge, hk₁⟩ := exists_ebm_asymptotic_threshold hN hD hr hb_pos
  obtain ⟨k₂, M₁, M₂, M₃, _, hM₁, hM₂, hM₃, hrate⟩ := exists_ebm_convergence_rates hD hr hb_pos
  refine ⟨tendsto_ebmCharRealRoot hD hr hb_pos, hlim_re ▸ tendsto_ebmCharRealPart hD hr hb_pos,
    max k₁ k₂, M₁, M₂, M₃, hk₁_ge.trans (le_max_left _ _), hM₁, hM₂, hM₃, fun k hk ↦ ?_⟩
  have hasym := hk₁ k ((le_max_left _ _).trans hk)
  have hr_k := hrate k ((le_max_right _ _).trans hk)
  exact ⟨hasym.2.1, hasym.2.2.2.1, (hasym.2.2.2.2.2.2.2 hN₂).1, hr_k.1, hsum_b ▸ hr_k.2.1,
    hr_k.2.2.1⟩
/-- Asymptotic limits, strip localization, and convergence rates for `N = 5` at `D ∈ {1/2, 1, 5}`.
-/
theorem ebm_benchmark_five {D : ℝ} (hD_mem : D ∈ ({1 / 2, 1, 5} : Set ℝ)) :
    let r := ebmBenchmarkRate (N := 5); let b := ebmBenchmarkCoupling (N := 5)
    (∀ j : Fin 5, Filter.Tendsto (fun k : ℕ ↦ ebmCharRealRoot D r b k j)
      Filter.atTop (nhds (ebmLimitRoot D r b j))) ∧
      Filter.Tendsto (fun k : ℕ ↦ ebmCharRealPart D r b k) Filter.atTop (nhds (-(15 / (2 * D)))) ∧
      ∃ (k₀ : ℕ) (M₁ M₂ M₃ : ℝ), 1 ≤ k₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧ ∀ k ≥ k₀,
        (ebmCharPoly D r b k).roots.card = 5 ∧ (ebmEigenvalueCluster D r b k).Nodup ∧
        ((ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
          ebmRootStrip (by decide) r (ebmCharRealRoot D r b k 0) ∧
        (∀ j : Fin 5, 0 ≤ ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ∧
          ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ≤ M₁ / (k : ℝ) ^ 2) ∧
        |ebmCharRealPart D r b k + 15 / (2 * D)| ≤ M₂ / (k : ℝ) ^ 2 ∧
        |ebmCharImagPart D r b k - ebmModeFreq k * Real.sqrt D| ≤
          M₃ * (ebmModeFreq k)⁻¹ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD_mem
  exact ebm_benchmark_core (by decide) (by decide)
    (by rcases hD_mem with rfl | rfl | rfl <;> norm_num) (by push_cast; ring)
/-- Asymptotic limits, strip localization, and convergence rates for `N = 9` at `D ∈ {1/2, 1, 5}`.
-/
theorem ebm_benchmark_nine {D : ℝ} (hD_mem : D ∈ ({1 / 2, 1, 5} : Set ℝ)) :
    let r := ebmBenchmarkRate (N := 9); let b := ebmBenchmarkCoupling (N := 9)
    (∀ j : Fin 9, Filter.Tendsto (fun k : ℕ ↦ ebmCharRealRoot D r b k j)
      Filter.atTop (nhds (ebmLimitRoot D r b j))) ∧
      Filter.Tendsto (fun k : ℕ ↦ ebmCharRealPart D r b k) Filter.atTop (nhds (-(25 / (2 * D)))) ∧
      ∃ (k₀ : ℕ) (M₁ M₂ M₃ : ℝ), 1 ≤ k₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧ ∀ k ≥ k₀,
        (ebmCharPoly D r b k).roots.card = 9 ∧ (ebmEigenvalueCluster D r b k).Nodup ∧
        ((ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
          ebmRootStrip (by decide) r (ebmCharRealRoot D r b k 0) ∧
        (∀ j : Fin 9, 0 ≤ ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ∧
          ebmLimitRoot D r b j - ebmCharRealRoot D r b k j ≤ M₁ / (k : ℝ) ^ 2) ∧
        |ebmCharRealPart D r b k + 25 / (2 * D)| ≤ M₂ / (k : ℝ) ^ 2 ∧
        |ebmCharImagPart D r b k - ebmModeFreq k * Real.sqrt D| ≤
          M₃ * (ebmModeFreq k)⁻¹ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD_mem
  exact ebm_benchmark_core (by decide) (by decide)
    (by rcases hD_mem with rfl | rfl | rfl <;> norm_num) (by push_cast; ring)
end
section
open Matrix
/-- Two-mode bare-spectrum uniqueness across benchmark families: for `D₁, D₂ > 0`, equality of
`ebmEigenvalueSet` at `k₁ ≠ k₂ ≥ k₀` forces `N₁ = N₂` and `D₁ = D₂`. -/
theorem ebm_benchmark_eigenvalueSet_unique {D₁ D₂ : ℝ} {N₁ N₂ : ℕ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ ⦃k₁ k₂ : ℕ⦄, k₀ ≤ k₁ → k₀ ≤ k₂ → k₁ ≠ k₂ →
      ebmEigenvalueSet D₁ (ebmBenchmarkRate (N := N₁))
          (ebmBenchmarkCoupling (N := N₁)) k₁ =
        ebmEigenvalueSet D₂ (ebmBenchmarkRate (N := N₂))
          (ebmBenchmarkCoupling (N := N₂)) k₁ →
      ebmEigenvalueSet D₁ (ebmBenchmarkRate (N := N₁))
          (ebmBenchmarkCoupling (N := N₁)) k₂ =
        ebmEigenvalueSet D₂ (ebmBenchmarkRate (N := N₂))
          (ebmBenchmarkCoupling (N := N₂)) k₂ → N₁ = N₂ ∧ D₁ = D₂ := by
  obtain ⟨k₀, hk₀, huniq⟩ := exists_ebmEigenvalueSet_asymptotic_unique hD₁ hD₂
    ebmBenchmarkRate_strictMono ebmBenchmarkRate_strictMono
    ebmBenchmarkCoupling_pos ebmBenchmarkCoupling_pos
  exact ⟨k₀, hk₀, fun _ _ hk₁ hk₂ hne hE₁ hE₂ ↦
    let ⟨hN, hD, _⟩ := huniq hk₁ hk₂ hne hE₁ hE₂; ⟨hN, hD⟩⟩
end
end Papers.arxiv_2509_16714

end
