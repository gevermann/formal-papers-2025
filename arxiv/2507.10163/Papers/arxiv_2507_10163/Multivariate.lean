module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Crăciun, "Linear Independence of Powers for Polynomials", arXiv:2507.10163v1,
https://arxiv.org/abs/2507.10163. Original paper copyright (c) 2025 Alexandru Crăciun, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2507_10163.Projection

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Papers.arxiv_2507_10163.Univariate
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Multivariate Linear Independence of Polynomial Powers (`arXiv:2507.10163v1`, §1 & §2.2)

Formalization of the main multivariate theorem, the Kileel--Trager--Bruna homogeneous power-bound
conjecture and proposition, scalar-extension invariance, and multivariate-to-univariate line
reductions for Alexandru Crăciun, *Linear Independence of Powers for Polynomials*
(`main.tex`, `arXiv:2507.10163v1`). All results in this module are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_10163.linearIndependent_mvPolynomial_map_algebraMap_iff`: extending
  scalars along any faithful domain algebra `R → S` (in particular any field extension `F → K`
  such as `K = AlgebraicClosure F`) preserves and reflects linear independence of multivariate
  polynomials.
* `Papers.arxiv_2507_10163.ne_zero_of_pairwise_linearIndependent`,
  `Papers.arxiv_2507_10163.one_le_of_pairwise_linearIndependent`: when `2 ≤ k`, pairwise
  `F`-linear independence of `p : Fin k → MvPolynomial (Fin d) F` automatically forces every `p i`
  to be nonzero and the number of variables to satisfy `1 ≤ d`.
* `Papers.arxiv_2507_10163.exists_aeval_C_add_C_mul_X_pairwise_linearIndependent`: over any
  infinite field `F`, restricting a finite pairwise `F`-linearly independent family
  `p : Fin k → MvPolynomial σ F` to a suitable affine line `t ↦ a + t • v` produces pairwise
  `F`-linearly independent univariate polynomials in `Polynomial F`.
* `Papers.arxiv_2507_10163.linearIndependent_pow_of_pairwise_linearIndependent_fractionRing`:
  multivariate power linear independence via `Papers.arxiv_2507_10163.specializeTail` under the
  repaired function-field independence hypothesis of
  `Papers.arxiv_2507_10163.exists_eval_tail_pairwise_linearIndependent`.
* `Papers.arxiv_2507_10163.linearIndependent_pow`: for `2 ≤ k`, any pairwise `F`-linearly
  independent family `p : Fin k → MvPolynomial σ F` over a characteristic-zero field `F`, and any
  exponent `max (k * (k - 1).choose 2) 2 < r`, the `r`-th powers `fun i ↦ (p i) ^ r` are
  `F`-linearly independent.
* `Papers.arxiv_2507_10163.exists_exponent_bound_homogeneous_real_uniform`,
  `Papers.arxiv_2507_10163.exists_exponent_bound_homogeneous_real_uniform_of_two_le`,
  `Papers.arxiv_2507_10163.exists_exponent_bound_homogeneous_real`: unconditional resolution of
  the degree-uniform exponent bound for homogeneous real polynomials (with and without explicit
  nonzero hypotheses when `2 ≤ k`, together with its degree-dependent predecessor).
* `Papers.arxiv_2507_10163.pythagoreanTriple`,
  `Papers.arxiv_2507_10163.not_linearIndependent_pythagoreanTriple_sq`,
  `Papers.arxiv_2507_10163.linearIndependent_pythagoreanTriple_pow`,
  `Papers.arxiv_2507_10163.exists_not_linearIndependent_pow_charP`: non-degenerate multivariate
  witnesses demonstrating joint hypothesis satisfiability, exponent sharpness at `r = 2` for
  `k = 3`, and failure in every prime characteristic `p` at arbitrarily large exponents
  `r = p ^ m`.

## Source correspondence

* `main.tex`, `arXiv:2507.10163v1`:
  * Proposition 1 (lines 100–107):
    `Papers.arxiv_2507_10163.exists_exponent_bound_homogeneous_real`.
  * Conjecture 2 (lines 117–121, proved unconditionally via Theorem 3):
    `Papers.arxiv_2507_10163.exists_exponent_bound_homogeneous_real_uniform`,
    `Papers.arxiv_2507_10163.exists_exponent_bound_homogeneous_real_uniform_of_two_le`.
  * Theorem 3 (lines 129–135):
    `Papers.arxiv_2507_10163.linearIndependent_pow` (together with
    `Papers.arxiv_2507_10163.ne_zero_of_pairwise_linearIndependent` and
    `Papers.arxiv_2507_10163.one_le_of_pairwise_linearIndependent`).
  * Section 2 scalar-extension remark (lines 158–161):
    `Papers.arxiv_2507_10163.linearIndependent_mvPolynomial_map_algebraMap_iff`.
  * Section 2.2 reduction to `d = 1` (lines 250–370):
    `Papers.arxiv_2507_10163.exists_aeval_C_add_C_mul_X_pairwise_linearIndependent`,
    `Papers.arxiv_2507_10163.linearIndependent_pow_of_pairwise_linearIndependent_fractionRing`.
  * See `README.md#formalization-notes` for discussion of the Section 2.2 specialization step.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_10163

open MvPolynomial

section ScalarExtensionAndPairwise

private lemma linearIndependent_finset_iff_coeff_on_support {A σ : Type*} [CommRing A]
    {ι : Type*} {s : Finset ι} {q : s → MvPolynomial σ A} {U : Finset (σ →₀ ℕ)}
    (hU : ∀ (i : s) (m : σ →₀ ℕ), m ∉ U → (q i).coeff m = 0) :
    LinearIndependent A q ↔
      LinearIndependent A (fun (i : s) (m : U) ↦ (q i).coeff m.1) := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  refine ⟨fun h g hg ↦ h g ?_, fun h g hg ↦ h g ?_⟩
  · ext m
    by_cases hm : m ∈ U
    · have hm0 := congrFun hg ⟨m, hm⟩
      simpa [coeff_sum, coeff_smul] using hm0
    · simp only [coeff_sum, coeff_smul, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hU i m hm, smul_zero]
  · funext m
    have hm0 := congrArg (fun f : MvPolynomial σ A ↦ f.coeff m.1) hg
    simpa [coeff_sum, coeff_smul] using hm0

/-- Extending coefficients along a faithful algebra map into an integral domain `S` (in
particular, along any field extension `F → K` such as `K = AlgebraicClosure F`) preserves and
reflects linear independence of multivariate polynomials. -/
theorem linearIndependent_mvPolynomial_map_algebraMap_iff {R S ι σ : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [FaithfulSMul R S] [IsDomain S] {p : ι → MvPolynomial σ R} :
    LinearIndependent S (fun i ↦ map (algebraMap R S) (p i)) ↔ LinearIndependent R p := by
  rw [linearIndependent_iff_finset_linearIndependent,
    linearIndependent_iff_finset_linearIndependent]
  refine forall_congr' fun s ↦ ?_
  classical
  let U : Finset (σ →₀ ℕ) := s.biUnion fun i ↦ (p i).support
  have hU_R : ∀ (i : s) (m : σ →₀ ℕ), m ∉ U → (p i.1).coeff m = 0 := by
    intro i m hm
    by_contra hne
    exact hm (Finset.mem_biUnion.mpr ⟨i.1, i.2, mem_support_iff.mpr hne⟩)
  have hU_S : ∀ (i : s) (m : σ →₀ ℕ),
      m ∉ U → (map (algebraMap R S) (p i.1)).coeff m = 0 := by
    intro i m hm
    rw [coeff_map, hU_R i m hm, map_zero]
  change LinearIndependent S (fun i : s ↦ map (algebraMap R S) (p i.1)) ↔
    LinearIndependent R (fun i : s ↦ p i.1)
  rw [linearIndependent_finset_iff_coeff_on_support hU_S,
    linearIndependent_finset_iff_coeff_on_support hU_R]
  have hcomp : (fun (i : s) (m : U) ↦ (map (algebraMap R S) (p i.1)).coeff m.1) =
      fun i : s ↦ algebraMap R S ∘ fun m : U ↦ (p i.1).coeff m.1 := by
    ext i m
    exact coeff_map (algebraMap R S) (p i.1) m.1
  rw [hcomp, linearIndependent_algebraMap_comp_iff]

/-- In a family of `2 ≤ k` pairwise `F`-linearly independent multivariate polynomials over a field
`F`, every member is nonzero. -/
theorem ne_zero_of_pairwise_linearIndependent {F σ : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k)
    {p : Fin k → MvPolynomial σ F}
    (hp_ind : ∀ ⦃i j : Fin k⦄, i ≠ j → LinearIndependent F ![p i, p j]) (i : Fin k) :
    p i ≠ 0 := by
  let j : Fin k := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    dsimp only [j]
    split_ifs with h
    · intro heq
      have hval := congrArg Fin.val heq
      rw [h] at hval
      simp at hval
    · exact h
  exact (hp_ind hij).ne_zero 0

/-- If `MvPolynomial (Fin d) F` contains `2 ≤ k` pairwise `F`-linearly independent polynomials
over a field `F`, then the number of variables satisfies `1 ≤ d`. -/
theorem one_le_of_pairwise_linearIndependent {F : Type*} [Field F] {d k : ℕ} (hk : 2 ≤ k)
    {p : Fin k → MvPolynomial (Fin d) F}
    (hp_ind : ∀ ⦃i j : Fin k⦄, i ≠ j → LinearIndependent F ![p i, p j]) :
    1 ≤ d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro heq
    have hv := congrArg Fin.val heq
    simp [i₀, i₁] at hv
  have hli := hp_ind hne
  have hp1_ne : p i₁ ≠ 0 := hli.ne_zero 1
  have hp0_eq : p i₀ = C (constantCoeff (p i₀)) := eq_C_of_isEmpty (p i₀)
  have hp1_eq : p i₁ = C (constantCoeff (p i₁)) := eq_C_of_isEmpty (p i₁)
  let a : F := constantCoeff (p i₀)
  let b : F := constantCoeff (p i₁)
  have hb : b ≠ 0 := fun h0 ↦ hp1_ne (by rw [hp1_eq, show constantCoeff (p i₁) = b from rfl, h0,
    map_zero])
  have hrel : ∑ l : Fin 2, (![b, -a] l) • (![p i₀, p i₁] l) = 0 := by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change b • p i₀ + (-a) • p i₁ = 0
    rw [hp0_eq, hp1_eq, smul_eq_C_mul, smul_eq_C_mul, ← map_mul C, ← map_mul C, ← map_add C]
    change C (b * a + -a * b) = 0
    rw [show b * a + -a * b = 0 by ring, map_zero]
  have hb0 := Fintype.linearIndependent_iff.mp hli ![b, -a] hrel 0
  simp only [Matrix.cons_val_zero] at hb0
  exact hb hb0

end ScalarExtensionAndPairwise

section AffineLineReduction

private lemma linearIndependent_swap_pair {F M : Type*} [CommRing F] [AddCommMonoid M]
    [Module F M] {u v : M} (h : LinearIndependent F ![u, v]) : LinearIndependent F ![v, u] := by
  have heq : (![v, u] : Fin 2 → M) = ![u, v] ∘ Equiv.swap 0 1 := by
    ext i
    fin_cases i <;> rfl
  rw [heq]
  exact h.comp _ (Equiv.swap (0 : Fin 2) 1).injective

private lemma linearIndependent_pair_of_linear_det_ne_zero {F M : Type*} [Field F]
    [AddCommGroup M] [Module F M] (ℓ₀ ℓ₁ : M →ₗ[F] F) {u v : M}
    (hdet : ℓ₀ u * ℓ₁ v - ℓ₁ u * ℓ₀ v ≠ 0) :
    LinearIndependent F ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have h0 : c 0 * ℓ₀ u + c 1 * ℓ₀ v = 0 := by
    simpa [map_add, map_smul, smul_eq_mul] using congrArg ℓ₀ hc
  have h1 : c 0 * ℓ₁ u + c 1 * ℓ₁ v = 0 := by
    simpa [map_add, map_smul, smul_eq_mul] using congrArg ℓ₁ hc
  have hc0 : c 0 * (ℓ₀ u * ℓ₁ v - ℓ₁ u * ℓ₀ v) = 0 := by
    linear_combination ℓ₁ v * h0 - ℓ₀ v * h1
  have hc1 : c 1 * (ℓ₀ u * ℓ₁ v - ℓ₁ u * ℓ₀ v) = 0 := by
    linear_combination ℓ₀ u * h1 - ℓ₁ u * h0
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_right hdet
  · exact (mul_eq_zero.mp hc1).resolve_right hdet

private lemma rename_det_ne_zero_of_linearIndependent {F σ : Type*} [Field F] [Infinite F]
    {p₀ p₁ : MvPolynomial σ F} (hli : LinearIndependent F ![p₀, p₁]) :
    rename Sum.inl p₀ * rename Sum.inr p₁ - rename Sum.inr p₀ * rename Sum.inl p₁ ≠
      (0 : MvPolynomial (σ ⊕ σ) F) := by
  have hp₀ : p₀ ≠ 0 := hli.ne_zero 0
  have hex : ∃ x₀ : σ → F, eval x₀ p₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp₀ (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
  obtain ⟨x₀, hx₀⟩ := hex
  intro hzero
  have hdep_eval : ∀ y : σ → F, eval y ((-eval x₀ p₁) • p₀ + eval x₀ p₀ • p₁) = 0 := by
    intro y
    have hy := congrArg (eval (Sum.elim x₀ y)) hzero
    simp only [map_sub, map_mul, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr,
      map_zero] at hy
    simp only [map_add, smul_eq_C_mul, map_mul, eval_C, map_neg]
    linear_combination hy
  have hdep : (-eval x₀ p₁) • p₀ + eval x₀ p₀ • p₁ = 0 :=
    MvPolynomial.funext fun y ↦ by rw [hdep_eval y, map_zero]
  have hrel : ∑ l : Fin 2, (![-eval x₀ p₁, eval x₀ p₀] l) • (![p₀, p₁] l) = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hdep
  have h0 := Fintype.linearIndependent_iff.mp hli ![-eval x₀ p₁, eval x₀ p₀] hrel 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0
  exact hx₀ h0

/-- Over an infinite field `F`, for any finite family `p : Fin k → MvPolynomial σ F` of pairwise
`F`-linearly independent multivariate polynomials, there exist a base point `a : σ → F` and a
direction `v : σ → F` such that restricting every `p i` along the affine line `t ↦ a + t • v`
yields pairwise `F`-linearly independent univariate polynomials in `Polynomial F`. -/
theorem exists_aeval_C_add_C_mul_X_pairwise_linearIndependent {F σ : Type*} [Field F]
    [Infinite F] {k : ℕ} {p : Fin k → MvPolynomial σ F}
    (hp_ind : ∀ ⦃i j : Fin k⦄, i ≠ j → LinearIndependent F ![p i, p j]) :
    ∃ a v : σ → F, ∀ ⦃i j : Fin k⦄, i ≠ j →
      LinearIndependent F
        ![aeval (fun s ↦ Polynomial.C (a s) + Polynomial.C (v s) * Polynomial.X) (p i),
          aeval (fun s ↦ Polynomial.C (a s) + Polynomial.C (v s) * Polynomial.X) (p j)] := by
  let Δ : Fin k → Fin k → MvPolynomial (σ ⊕ σ) F := fun i j ↦
    rename Sum.inl (p i) * rename Sum.inr (p j) - rename Sum.inr (p i) * rename Sum.inl (p j)
  let P : MvPolynomial (σ ⊕ σ) F :=
    ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (i < ·), Δ i j
  have hP_ne : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    exact rename_det_ne_zero_of_linearIndependent (hp_ind hij)
  have hex : ∃ z : σ ⊕ σ → F, eval z P ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hP_ne (MvPolynomial.funext fun z ↦ by rw [hall z, map_zero])
  obtain ⟨z, hz⟩ := hex
  let x : σ → F := z ∘ Sum.inl
  let y : σ → F := z ∘ Sum.inr
  have hz_eq : Sum.elim x y = z := by
    funext s
    cases s <;> rfl
  have hdet_lt : ∀ i j : Fin k, i < j →
      eval x (p i) * eval y (p j) - eval y (p i) * eval x (p j) ≠ 0 := by
    intro i j hij h0
    have hprod_ne : (∏ a : Fin k, ∏ b ∈ Finset.univ.filter (a < ·), eval z (Δ a b)) ≠ 0 := by
      simpa only [P, map_prod] using hz
    have hrow_ne := Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)
    have hij_ne := Finset.prod_ne_zero_iff.mp hrow_ne j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
    apply hij_ne
    rw [← hz_eq]
    simpa only [Δ, map_sub, map_mul, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr] using h0
  refine ⟨x, y - x, ?_⟩
  let φ : MvPolynomial σ F →ₐ[F] Polynomial F :=
    aeval (fun s ↦ Polynomial.C (x s) + Polynomial.C ((y - x) s) * Polynomial.X)
  have hpair_lt : ∀ a b : Fin k, a < b → LinearIndependent F ![φ (p a), φ (p b)] := by
    intro a b hab
    refine linearIndependent_pair_of_linear_det_ne_zero
      (Polynomial.aeval (0 : F)).toLinearMap (Polynomial.aeval (1 : F)).toLinearMap ?_
    have hx_pt : x + (0 : F) • (y - x) = x := by simp
    have hy_pt : x + (1 : F) • (y - x) = y := by simp
    simpa only [AlgHom.toLinearMap_apply, Polynomial.coe_aeval_eq_eval, φ,
      eval_aeval_C_add_C_mul_X, hx_pt, hy_pt] using hdet_lt a b hab
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hpair_lt i j hlt
  · exact linearIndependent_swap_pair (hpair_lt j i hgt)

/-- For `2 ≤ k` multivariate polynomials `p : Fin k → MvPolynomial (Fin (n + 1)) F` over a
characteristic-zero field `F` that each have positive degree in `X 0` and are pairwise linearly
independent over `FractionRing (MvPolynomial (Fin n) F)`, the `r`-th powers `fun i ↦ (p i) ^ r`
are `F`-linearly independent for every `r > max (k * (k - 1).choose 2) 2`, proved via trailing
coordinate specialization `specializeTail` and `exists_eval_tail_pairwise_linearIndependent`. -/
theorem linearIndependent_pow_of_pairwise_linearIndependent_fractionRing {F : Type*}
    [Field F] [CharZero F] {n k : ℕ} (hk : 2 ≤ k)
    {p : Fin k → MvPolynomial (Fin (n + 1)) F}
    (hp_deg : ∀ i, 0 < (p i).degreeOf 0)
    (hp_ind : ∀ ⦃i j : Fin k⦄, i ≠ j →
      LinearIndependent (FractionRing (MvPolynomial (Fin n) F))
        ![(finSuccEquiv F n (p i)).map (algebraMap _ (FractionRing (MvPolynomial (Fin n) F))),
          (finSuccEquiv F n (p j)).map (algebraMap _ (FractionRing (MvPolynomial (Fin n) F)))])
    {r : ℕ} (hr : max (k * (k - 1).choose 2) 2 < r) :
    LinearIndependent F (fun i ↦ (p i) ^ r) := by
  obtain ⟨α, _, hα_ind, _⟩ := exists_eval_tail_pairwise_linearIndependent hp_deg hp_ind
  have huni : LinearIndependent F (fun i ↦ (specializeTail α (p i)) ^ r) :=
    univariate_linearIndependent_pow hk hα_ind hr
  rw [Fintype.linearIndependent_iff] at huni ⊢
  intro c hc
  apply huni c
  have hspec := congrArg (specializeTail α) hc
  rw [specializeTail_sum, specializeTail_zero] at hspec
  simpa only [specializeTail_smul, specializeTail_pow] using hspec

end AffineLineReduction

section MainTheorem

/-- Let `2 ≤ k` and let `p : Fin k → MvPolynomial σ F` be pairwise `F`-linearly independent
multivariate polynomials over a field `F` of characteristic zero. For every `r : ℕ` satisfying
`max (k * (k - 1).choose 2) 2 < r`, the `r`-th powers `fun i ↦ (p i) ^ r` are linearly
independent over `F`. -/
theorem linearIndependent_pow {F σ : Type*} [Field F] [CharZero F] {k : ℕ} (hk : 2 ≤ k)
    {p : Fin k → MvPolynomial σ F}
    (hp_ind : ∀ ⦃i j : Fin k⦄, i ≠ j → LinearIndependent F ![p i, p j])
    {r : ℕ} (hr : max (k * (k - 1).choose 2) 2 < r) :
    LinearIndependent F (fun i ↦ (p i) ^ r) := by
  obtain ⟨a, v, hav⟩ := exists_aeval_C_add_C_mul_X_pairwise_linearIndependent hp_ind
  let φ : MvPolynomial σ F →ₐ[F] Polynomial F :=
    aeval (fun s ↦ Polynomial.C (a s) + Polynomial.C (v s) * Polynomial.X)
  have huni : LinearIndependent F (fun i ↦ (φ (p i)) ^ r) :=
    univariate_linearIndependent_pow hk hav hr
  rw [Fintype.linearIndependent_iff] at huni ⊢
  intro c hc
  apply huni c
  calc ∑ i : Fin k, c i • (φ (p i)) ^ r
      = ∑ i : Fin k, φ (c i • (p i) ^ r) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [AlgHom.map_smul_of_tower, map_pow]
    _ = φ (∑ i : Fin k, c i • (p i) ^ r) := (map_sum φ _ _).symm
    _ = 0 := by rw [hc, map_zero]

/-- For any variable count `d` and family size `k`, there exists a degree-independent threshold
`r₀ : ℕ` (namely `max (k * (k - 1).choose 2) 2`, depending only on `k`) such that for every
homogeneity degree `s : ℕ` and every `k`-tuple `p : Fin k → MvPolynomial (Fin d) ℝ` of nonzero,
homogeneous degree-`s`, pairwise `ℝ`-linearly independent polynomials, the `r`-th powers
`fun i ↦ (p i) ^ r` are `ℝ`-linearly independent whenever `r₀ < r`. -/
theorem exists_exponent_bound_homogeneous_real_uniform (d k : ℕ) :
    ∃ r₀ : ℕ, ∀ (s : ℕ) (p : Fin k → MvPolynomial (Fin d) ℝ),
      (∀ i, p i ≠ 0) →
      (∀ i, (p i).IsHomogeneous s) →
      (∀ ⦃i j : Fin k⦄, i ≠ j → LinearIndependent ℝ ![p i, p j]) →
      ∀ ⦃r : ℕ⦄, r₀ < r → LinearIndependent ℝ (fun i ↦ (p i) ^ r) := by
  refine ⟨max (k * (k - 1).choose 2) 2, fun _ p hp_ne _ hp_ind r hr ↦ ?_⟩
  rcases k with _ | _ | k'
  · exact linearIndependent_empty_type
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    rw [Fin.sum_univ_one] at hc
    exact (smul_eq_zero.mp hc).resolve_right (pow_ne_zero r (hp_ne 0))
  · exact linearIndependent_pow (by omega) hp_ind hr

/-- For any variable count `d` and any `2 ≤ k`, there exists a degree-independent threshold
`r₀ : ℕ` (namely `max (k * (k - 1).choose 2) 2`) such that for every homogeneity degree `s : ℕ`
and every pairwise `ℝ`-linearly independent family `p : Fin k → MvPolynomial (Fin d) ℝ` of
degree-`s` homogeneous polynomials, the `r`-th powers `fun i ↦ (p i) ^ r` are `ℝ`-linearly
independent whenever `r₀ < r`. -/
theorem exists_exponent_bound_homogeneous_real_uniform_of_two_le (d : ℕ) {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ r₀ : ℕ, ∀ (s : ℕ) (p : Fin k → MvPolynomial (Fin d) ℝ),
      (∀ i, (p i).IsHomogeneous s) →
      (∀ ⦃i j : Fin k⦄, i ≠ j → LinearIndependent ℝ ![p i, p j]) →
      ∀ ⦃r : ℕ⦄, r₀ < r → LinearIndependent ℝ (fun i ↦ (p i) ^ r) :=
  ⟨max (k * (k - 1).choose 2) 2, fun _ _ _ hp_ind _ hr ↦ linearIndependent_pow hk hp_ind hr⟩

/-- For any variable count `d`, family size `k`, and homogeneity degree `s`, there exists a
threshold `r₀ : ℕ` such that for every `k`-tuple `p : Fin k → MvPolynomial (Fin d) ℝ` of nonzero,
homogeneous degree-`s`, pairwise `ℝ`-linearly independent polynomials, the `r`-th powers
`fun i ↦ (p i) ^ r` are `ℝ`-linearly independent whenever `r₀ < r`. -/
theorem exists_exponent_bound_homogeneous_real (d k s : ℕ) :
    ∃ r₀ : ℕ, ∀ (p : Fin k → MvPolynomial (Fin d) ℝ),
      (∀ i, p i ≠ 0) →
      (∀ i, (p i).IsHomogeneous s) →
      (∀ ⦃i j : Fin k⦄, i ≠ j → LinearIndependent ℝ ![p i, p j]) →
      ∀ ⦃r : ℕ⦄, r₀ < r → LinearIndependent ℝ (fun i ↦ (p i) ^ r) := by
  obtain ⟨r₀, hr₀⟩ := exists_exponent_bound_homogeneous_real_uniform d k
  exact ⟨r₀, hr₀ s⟩

end MainTheorem

section SharpnessAndWitnesses

/-- The homogeneous quadratic Pythagorean triple `![X 0 ^ 2 - X 1 ^ 2, 2 * X 0 * X 1,
X 0 ^ 2 + X 1 ^ 2]` in `MvPolynomial (Fin 2) R`. -/
def pythagoreanTriple (R : Type*) [CommRing R] : Fin 3 → MvPolynomial (Fin 2) R :=
  ![X 0 ^ 2 - X 1 ^ 2, 2 * X 0 * X 1, X 0 ^ 2 + X 1 ^ 2]

/-- Defining equation for `pythagoreanTriple`. -/
theorem pythagoreanTriple_def (R : Type*) [CommRing R] :
    pythagoreanTriple R = ![X 0 ^ 2 - X 1 ^ 2, 2 * X 0 * X 1, X 0 ^ 2 + X 1 ^ 2] := by
  rfl

@[simp, grind =]
theorem pythagoreanTriple_zero (R : Type*) [CommRing R] :
    pythagoreanTriple R 0 = X 0 ^ 2 - X 1 ^ 2 := by
  rfl

@[simp, grind =]
theorem pythagoreanTriple_one (R : Type*) [CommRing R] :
    pythagoreanTriple R 1 = 2 * X 0 * X 1 := by
  rfl

@[simp, grind =]
theorem pythagoreanTriple_two (R : Type*) [CommRing R] :
    pythagoreanTriple R 2 = X 0 ^ 2 + X 1 ^ 2 := by
  rfl

/-- Every entry of `pythagoreanTriple R` is homogeneous of degree `2`. -/
theorem isHomogeneous_pythagoreanTriple (R : Type*) [CommRing R] (i : Fin 3) :
    (pythagoreanTriple R i).IsHomogeneous 2 := by
  have hX0 : (X 0 : MvPolynomial (Fin 2) R).IsHomogeneous 1 := isHomogeneous_X R 0
  have hX1 : (X 1 : MvPolynomial (Fin 2) R).IsHomogeneous 1 := isHomogeneous_X R 1
  have hX0_sq : (X 0 ^ 2 : MvPolynomial (Fin 2) R).IsHomogeneous 2 := by
    simpa using hX0.pow 2
  have hX1_sq : (X 1 ^ 2 : MvPolynomial (Fin 2) R).IsHomogeneous 2 := by
    simpa using hX1.pow 2
  have hmul : (X 0 * X 1 : MvPolynomial (Fin 2) R).IsHomogeneous 2 := by
    simpa using hX0.mul hX1
  fin_cases i
  · change (pythagoreanTriple R 0).IsHomogeneous 2
    rw [pythagoreanTriple_zero]
    exact hX0_sq.sub hX1_sq
  · change (pythagoreanTriple R 1).IsHomogeneous 2
    rw [pythagoreanTriple_one, show (2 : MvPolynomial (Fin 2) R) * X 0 * X 1 =
      X 0 * X 1 + X 0 * X 1 by ring]
    exact hmul.add hmul
  · change (pythagoreanTriple R 2).IsHomogeneous 2
    rw [pythagoreanTriple_two]
    exact hX0_sq.add hX1_sq

private lemma pairwise_linearIndependent_fin_three {F M : Type*} [CommRing F] [AddCommMonoid M]
    [Module F M] {p : Fin 3 → M} (h01 : LinearIndependent F ![p 0, p 1])
    (h02 : LinearIndependent F ![p 0, p 2]) (h12 : LinearIndependent F ![p 1, p 2])
    ⦃i j : Fin 3⦄ (hij : i ≠ j) : LinearIndependent F ![p i, p j] := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · exact h02
  · exact linearIndependent_swap_pair h01
  · exact absurd rfl hij
  · exact h12
  · exact linearIndependent_swap_pair h02
  · exact linearIndependent_swap_pair h12
  · exact absurd rfl hij

/-- Over any field `F` of characteristic zero, the three polynomials in `pythagoreanTriple F`
are pairwise `F`-linearly independent. -/
theorem pairwise_linearIndependent_pythagoreanTriple (F : Type*) [Field F] [CharZero F]
    ⦃i j : Fin 3⦄ (hij : i ≠ j) :
    LinearIndependent F ![pythagoreanTriple F i, pythagoreanTriple F j] := by
  let ev10 : MvPolynomial (Fin 2) F →ₗ[F] F := (aeval (![(1 : F), 0])).toLinearMap
  let ev01 : MvPolynomial (Fin 2) F →ₗ[F] F := (aeval (![(0 : F), 1])).toLinearMap
  let ev11 : MvPolynomial (Fin 2) F →ₗ[F] F := (aeval (![(1 : F), 1])).toLinearMap
  have h01 : LinearIndependent F ![pythagoreanTriple F 0, pythagoreanTriple F 1] := by
    refine linearIndependent_pair_of_linear_det_ne_zero ev10 ev11 ?_
    simp only [ev10, ev11, AlgHom.toLinearMap_apply, pythagoreanTriple_zero,
      pythagoreanTriple_one, map_sub, map_mul, map_pow, map_ofNat, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have h02 : LinearIndependent F ![pythagoreanTriple F 0, pythagoreanTriple F 2] := by
    refine linearIndependent_pair_of_linear_det_ne_zero ev10 ev01 ?_
    simp only [ev10, ev01, AlgHom.toLinearMap_apply, pythagoreanTriple_zero,
      pythagoreanTriple_two, map_sub, map_add, map_pow, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have h12 : LinearIndependent F ![pythagoreanTriple F 1, pythagoreanTriple F 2] := by
    refine linearIndependent_pair_of_linear_det_ne_zero ev10 ev11 ?_
    simp only [ev10, ev11, AlgHom.toLinearMap_apply, pythagoreanTriple_one, pythagoreanTriple_two,
      map_add, map_mul, map_pow, map_ofNat, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact pairwise_linearIndependent_fin_three h01 h02 h12 hij

/-- Over any field `F`, the squares `(pythagoreanTriple F i) ^ 2` satisfy the Pythagorean relation
`p₀ ^ 2 + p₁ ^ 2 - p₂ ^ 2 = 0` and are therefore linearly dependent over `F`, showing that the
exponent lower bound `2` cannot be relaxed at `k = 3`. -/
theorem not_linearIndependent_pythagoreanTriple_sq (F : Type*) [Field F] :
    ¬ LinearIndependent F (fun i ↦ (pythagoreanTriple F i) ^ 2) := by
  intro hli
  have hrel : ∑ i : Fin 3, (![(1 : F), 1, -1] i) • (pythagoreanTriple F i) ^ 2 = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pythagoreanTriple_zero, pythagoreanTriple_one, pythagoreanTriple_two, one_smul, neg_smul]
    ring
  have h0 := Fintype.linearIndependent_iff.mp hli ![(1 : F), 1, -1] hrel 0
  simp at h0

/-- Over any characteristic-zero field `F`, the `r`-th powers `(pythagoreanTriple F i) ^ r` are
`F`-linearly independent for every `3 < r`, providing a non-degenerate homogeneous bivariate
witness inhabiting all hypotheses of `linearIndependent_pow` and
`exists_exponent_bound_homogeneous_real`. -/
theorem linearIndependent_pythagoreanTriple_pow (F : Type*) [Field F] [CharZero F] {r : ℕ}
    (hr : 3 < r) :
    LinearIndependent F (fun i ↦ (pythagoreanTriple F i) ^ r) :=
  linearIndependent_pow (by decide : 2 ≤ 3) (pairwise_linearIndependent_pythagoreanTriple F)
    (by
      have hmax : max (3 * (3 - 1).choose 2) 2 = 3 := by decide
      omega)

/-- Over `ZMod p` for every prime `p`, the pairwise linearly independent homogeneous linear forms
`![X 0, X 1, X 0 + X 1]` in `MvPolynomial (Fin 2) (ZMod p)` have linearly dependent `p ^ m`-th
powers for every `m : ℕ` (in particular at `r = p ^ 2 > max (3 * (3 - 1).choose 2) 2`), showing
that the characteristic-zero hypothesis in `linearIndependent_pow` cannot be dropped in any prime
characteristic. -/
theorem exists_not_linearIndependent_pow_charP (p : ℕ) [Fact p.Prime] :
    ∃ q : Fin 3 → MvPolynomial (Fin 2) (ZMod p),
      (∀ i, q i ≠ 0) ∧
      (∀ i, (q i).IsHomogeneous 1) ∧
      (∀ ⦃i j : Fin 3⦄, i ≠ j → LinearIndependent (ZMod p) ![q i, q j]) ∧
      (∀ m : ℕ, ¬ LinearIndependent (ZMod p) (fun i ↦ (q i) ^ (p ^ m))) ∧
      (∃ r : ℕ, max (3 * (3 - 1).choose 2) 2 < r ∧
        ¬ LinearIndependent (ZMod p) (fun i ↦ (q i) ^ r)) := by
  have : CharP (MvPolynomial (Fin 2) (ZMod p)) p :=
    charP_of_injective_ringHom (C_injective (Fin 2) (ZMod p)) p
  let q : Fin 3 → MvPolynomial (Fin 2) (ZMod p) := ![X 0, X 1, X 0 + X 1]
  let ev10 : MvPolynomial (Fin 2) (ZMod p) →ₗ[ZMod p] ZMod p :=
    (aeval (![(1 : ZMod p), 0])).toLinearMap
  let ev01 : MvPolynomial (Fin 2) (ZMod p) →ₗ[ZMod p] ZMod p :=
    (aeval (![(0 : ZMod p), 1])).toLinearMap
  have h01 : LinearIndependent (ZMod p) ![q 0, q 1] := by
    refine linearIndependent_pair_of_linear_det_ne_zero ev10 ev01 ?_
    simp [ev10, ev01, q]
  have h02 : LinearIndependent (ZMod p) ![q 0, q 2] := by
    refine linearIndependent_pair_of_linear_det_ne_zero ev10 ev01 ?_
    simp [ev10, ev01, q]
  have h12 : LinearIndependent (ZMod p) ![q 1, q 2] := by
    refine linearIndependent_pair_of_linear_det_ne_zero ev10 ev01 ?_
    simp [ev10, ev01, q]
  have hp_ind : ∀ ⦃i j : Fin 3⦄, i ≠ j → LinearIndependent (ZMod p) ![q i, q j] :=
    pairwise_linearIndependent_fin_three h01 h02 h12
  have hdep : ∀ m : ℕ, ¬ LinearIndependent (ZMod p) (fun i ↦ (q i) ^ (p ^ m)) := by
    intro m hli
    have hfrob : (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ (p ^ m) =
        (X 0) ^ (p ^ m) + (X 1) ^ (p ^ m) :=
      add_pow_char_pow (X 0) (X 1) p m
    have hrel : ∑ i : Fin 3, (![(1 : ZMod p), 1, -1] i) • (q i) ^ (p ^ m) = 0 := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        q, one_smul, neg_smul, hfrob]
      ring
    have h0 := Fintype.linearIndependent_iff.mp hli ![(1 : ZMod p), 1, -1] hrel 0
    simp at h0
  refine ⟨q, ne_zero_of_pairwise_linearIndependent (by decide : 2 ≤ 3) hp_ind, ?_, hp_ind, hdep,
    p ^ 2, ?_, hdep 2⟩
  · intro i
    fin_cases i
    · exact isHomogeneous_X (ZMod p) 0
    · exact isHomogeneous_X (ZMod p) 1
    · exact (isHomogeneous_X (ZMod p) 0).add (isHomogeneous_X (ZMod p) 1)
  · have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hmax : max (3 * (3 - 1).choose 2) 2 = 3 := by decide
    have hsq : 4 ≤ p ^ 2 := by nlinarith
    omega

end SharpnessAndWitnesses

end Papers.arxiv_2507_10163
