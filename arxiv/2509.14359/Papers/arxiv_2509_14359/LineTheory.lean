module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hakop Hakopian, Anush Khachatryan, "On the extension of a class of Hermite multivariate
interpolation problems", arXiv:2509.14359, https://arxiv.org/abs/2509.14359. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_14359.Curves
public import Papers.arxiv_2509_14359.Lifting

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Collinearity Reduction and Necessary Curve Bounds for Hermite Interpolation

This module proves the bivariate line-reduction results from the end of Section 1.1 and the
necessary algebraic-curve multiplicity bounds from Section 1.2 of Hakopian and Khachatryan
(*On the extension of a class of Hermite multivariate interpolation problems*, `arXiv:2509.14359`):

1. Univariate order-of-vanishing bound
   (`Papers.arxiv_2509_14359.eq_zero_of_orderAt_finOne_sum_gt`),
   `Proposition \ref{prop:line}` (`Papers.arxiv_2509_14359.vanish_eq_mul_of_collinear_sum_eq`),
   and `Corollary \ref{cor:line+}` (`Papers.arxiv_2509_14359.isNSolvable_iff_sub_lineDelta`):
   factoring out a line containing $n + 1$ points with multiplicity and preserving $n$-solvability
   under $\mathcal{N} \mapsto \mathcal{N} - \Delta^\alpha_\mathcal{X}$.
2. `Proposition \ref{fn1n2}` (`Papers.arxiv_2509_14359.curveBound`,
   `Papers.arxiv_2509_14359.curveCount_le_curveBound_two`,
   `Papers.arxiv_2509_14359.planeCurveCount_le_curveBound`), `Corollary \ref{nes2}`
   (`Papers.arxiv_2509_14359.satisfiesLineCond_of_isNSolvable`,
   `Papers.arxiv_2509_14359.satisfiesConicCond_of_isNSolvable`,
   `Papers.arxiv_2509_14359.satisfiesLineCond_and_conicCond_of_isNSolvable`), and
   `Corollary \ref{cor:n1n2}` (`Papers.arxiv_2509_14359.regular_scheme_bounds`): necessary curve
   bounds $f^\#_{\mathcal{N},\mathcal{X}} \le d(n, m)$, the $l/(n+1)$- and $c/(2n+1)$-conditions,
   and multiplicity bounds for regular schemes.

## Main declarations

* `Papers.arxiv_2509_14359.eq_zero_of_orderAt_finOne_sum_gt`: univariate Hermite vanishing bound.
* `Papers.arxiv_2509_14359.vanish_eq_mul_of_collinear_sum_eq`: `Proposition \ref{prop:line}`.
* `Papers.arxiv_2509_14359.isNSolvable_iff_sub_lineDelta`: `Corollary \ref{cor:line+}`.
* `Papers.arxiv_2509_14359.curveBound`, `Papers.arxiv_2509_14359.curveCount_le_curveBound_two`,
  `Papers.arxiv_2509_14359.planeCurveCount_le_curveBound`: `Proposition \ref{fn1n2}`.
* `Papers.arxiv_2509_14359.satisfiesLineCond_of_isNSolvable`,
  `Papers.arxiv_2509_14359.satisfiesConicCond_of_isNSolvable`,
  `Papers.arxiv_2509_14359.satisfiesLineCond_and_conicCond_of_isNSolvable`:
  `Corollary \ref{nes2}`.
* `Papers.arxiv_2509_14359.regular_scheme_bounds`: `Corollary \ref{cor:n1n2}`.

## Source correspondence

* `2n+2_journal.2.tex`:
  * `\label{prop:line}` — `Papers.arxiv_2509_14359.vanish_eq_mul_of_collinear_sum_eq`
  * `\label{cor:line+}` — `Papers.arxiv_2509_14359.isNSolvable_iff_sub_lineDelta`
  * `\label{fn1n2}` — `Papers.arxiv_2509_14359.curveBound`,
    `Papers.arxiv_2509_14359.curveCount_le_curveBound_two`,
    `Papers.arxiv_2509_14359.planeCurveCount_le_curveBound`
  * `\label{nes2}` — `Papers.arxiv_2509_14359.satisfiesLineCond_of_isNSolvable`,
    `Papers.arxiv_2509_14359.satisfiesConicCond_of_isNSolvable`,
    `Papers.arxiv_2509_14359.satisfiesLineCond_and_conicCond_of_isNSolvable`
  * `\label{cor:n1n2}` — `Papers.arxiv_2509_14359.regular_scheme_bounds`

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_14359

open MvPolynomial

section LineReduction

private lemma sum_subtype_eq_sum_ite {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] (f : ι → ℕ) :
    (∑ i : {i : ι // p i}, f i.1) = ∑ i : ι, if p i then f i else 0 := by
  rw [← Finset.sum_filter (p := p), ← Finset.sum_coe_sort (Finset.univ.filter p)]
  exact Fintype.sum_equiv
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

private lemma eval_finOne_C_iff {K : Type*} [Field K] (a : K) (h : MvPolynomial (Fin 1) K) :
    eval (fun _ ↦ a) h = 0 ↔ coordSubst (0 : Fin 1) a h = 0 := by
  constructor
  · intro ha
    obtain ⟨c, hc⟩ := C_surjective (Fin 0) (coordSubst (0 : Fin 1) a h)
    have h0 : c = 0 := by
      have hev := congrArg (eval Fin.elim0) hc
      rw [eval_coordSubst, eval_C] at hev
      have hfun : Fin.insertNth (0 : Fin 1) a Fin.elim0 = fun _ ↦ a := by
        ext i; fin_cases i; simp
      rw [hfun, ha] at hev
      exact hev
    rw [← hc, h0, C_0]
  · intro h0
    have hev := congrArg (eval Fin.elim0) h0
    simp only [eval_coordSubst, map_zero] at hev
    have hfun : Fin.insertNth (0 : Fin 1) a Fin.elim0 = fun _ ↦ a := by
      ext i; fin_cases i; simp
    rwa [hfun] at hev

private lemma totalDegree_X_sub_C {σ K : Type*} [Field K] (i : σ) (a : K) :
    (X i - C a : MvPolynomial σ K).totalDegree = 1 := by
  classical
  refine le_antisymm ((totalDegree_sub _ _).trans (by simp [totalDegree_X])) ?_
  have hcf : (X i - C a : MvPolynomial σ K).coeff (Finsupp.single i 1) = 1 := by
    rw [coeff_sub, coeff_X, coeff_C]
    simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm]
  have hmem : Finsupp.single i 1 ∈ (X i - C a : MvPolynomial σ K).support :=
    mem_support_iff.mpr (by rw [hcf]; exact one_ne_zero)
  simpa using le_totalDegree hmem

private lemma prod_X_sub_C_pow_dvd_finOne {ι K : Type*} [Field K]
    (s : Finset ι) (t : ι → K) (ht : Set.InjOn t s) (m : ι → ℕ)
    (g : MvPolynomial (Fin 1) K)
    (hord : ∀ i ∈ s, (m i : ℕ∞) ≤ g.orderAt (fun _ ↦ t i)) :
    (∏ i ∈ s, (X (0 : Fin 1) - C (t i)) ^ (m i)) ∣ g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hts : Set.InjOn t s := ht.mono (Finset.subset_insert a s)
    have hords : ∀ i ∈ s, (m i : ℕ∞) ≤ g.orderAt (fun _ ↦ t i) :=
      fun i hi ↦ hord i (Finset.mem_insert_of_mem hi)
    have hP : (∏ i ∈ s, (X (0 : Fin 1) - C (t i)) ^ (m i)) ∣ g := ih hts hords
    set P : MvPolynomial (Fin 1) K := ∏ i ∈ s, (X (0 : Fin 1) - C (t i)) ^ (m i)
    have hstep : ∀ r ≤ m a, P * (X (0 : Fin 1) - C (t a)) ^ r ∣ g := by
      intro r
      induction r with
      | zero => intro _; simpa using hP
      | succ r ihr =>
        intro hr
        obtain ⟨h, hh⟩ := ihr (Nat.le_of_succ_le hr)
        let pt : Fin 1 → K := fun _ ↦ t a
        have hP_ne : eval pt P ≠ 0 := by
          dsimp only [P]
          rw [map_prod]
          refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
          rw [map_pow]
          refine pow_ne_zero _ ?_
          simp only [map_sub, eval_X, eval_C, pt]
          exact sub_ne_zero.mpr (fun hta ↦
            ha ((ht (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) hta.symm) ▸ hi))
        have hP_ord : P.orderAt pt = 0 := orderAt_eq_zero_iff.mpr hP_ne
        have hX_ord : ((X (0 : Fin 1) - C (t a)) ^ r).orderAt pt = (r : ℕ∞) := by
          rw [orderAt_pow, orderAt_X_sub_C pt 0, nsmul_eq_mul, mul_one]
        have hg_ord : g.orderAt pt = (r : ℕ∞) + h.orderAt pt := by
          rw [hh, orderAt_mul, orderAt_mul, hP_ord, hX_ord, zero_add]
        have hh_ev : eval pt h = 0 := by
          by_contra hne
          have hh0 : h.orderAt pt = 0 := orderAt_eq_zero_iff.mpr hne
          have hma : ((r + 1 : ℕ) : ℕ∞) ≤ g.orderAt pt :=
            le_trans (Nat.cast_le.mpr hr) (hord a (Finset.mem_insert_self a s))
          rw [hg_ord, hh0, add_zero] at hma
          exact absurd (Nat.cast_le.mp hma) (by omega)
        have hcs : coordSubst (0 : Fin 1) (t a) h = 0 := (eval_finOne_C_iff (t a) h).mp hh_ev
        obtain ⟨h', hh'⟩ := (coordSubst_eq_zero_iff_X_sub_C_dvd (0 : Fin 1) (t a) h).mp hcs
        refine ⟨h', ?_⟩
        rw [hh, hh', pow_succ]
        ring
    rw [Finset.prod_insert ha, mul_comm]
    exact hstep (m a) le_rfl

/-- Univariate Hermite vanishing bound: if `g ∈ K[X₀]` has `totalDegree < ∑ i, m i` and vanishes
to order at least `m i` at distinct points `t i`, then `g = 0`. -/
theorem eq_zero_of_orderAt_finOne_sum_gt {ι K : Type*} [Fintype ι] [Field K]
    (t : ι → K) (ht : Function.Injective t) (m : ι → ℕ) (g : MvPolynomial (Fin 1) K)
    (hord : ∀ i, (m i : ℕ∞) ≤ g.orderAt (fun _ ↦ t i)) (hdeg : g.totalDegree < ∑ i, m i) :
    g = 0 := by
  let P : MvPolynomial (Fin 1) K := ∏ i : ι, (X (0 : Fin 1) - C (t i)) ^ (m i)
  have hdvd : P ∣ g :=
    prod_X_sub_C_pow_dvd_finOne Finset.univ t ht.injOn m g (fun i _ ↦ hord i)
  by_contra hg0
  obtain ⟨h, hh⟩ := hdvd
  have hP0 : P ≠ 0 := by
    dsimp only [P]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ ?_
    intro h0
    have hdeg0 := congrArg totalDegree h0
    rw [totalDegree_X_sub_C, totalDegree_zero] at hdeg0
    exact one_ne_zero hdeg0
  have hh0 : h ≠ 0 := fun hzero ↦ hg0 (by rw [hh, hzero, mul_zero])
  have hPdeg : P.totalDegree = ∑ i, m i := by
    have hprod_deg : ∀ (s : Finset ι),
        (∏ i ∈ s, (X (0 : Fin 1) - C (t i)) ^ (m i)).totalDegree = ∑ i ∈ s, m i := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hfa : (X (0 : Fin 1) - C (t a)) ^ (m a) ≠ 0 := pow_ne_zero _ (fun h0 ↦ by
          have hdeg0 := congrArg totalDegree h0
          rw [totalDegree_X_sub_C, totalDegree_zero] at hdeg0
          exact one_ne_zero hdeg0)
        have hfs : (∏ i ∈ s, (X (0 : Fin 1) - C (t i)) ^ (m i)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (fun h0 ↦ by
            have hdeg0 := congrArg totalDegree h0
            rw [totalDegree_X_sub_C, totalDegree_zero] at hdeg0
            exact one_ne_zero hdeg0)
        rw [Finset.prod_insert ha, Finset.sum_insert ha, totalDegree_mul_of_isDomain hfa hfs, ih]
        have hpow_deg : ((X (0 : Fin 1) - C (t a)) ^ (m a)).totalDegree = m a := by
          induction m a with
          | zero => simp
          | succ d ihd =>
            have hne1 : (X (0 : Fin 1) - C (t a) : MvPolynomial (Fin 1) K) ≠ 0 := fun h0 ↦ by
              have hdeg0 := congrArg totalDegree h0
              rw [totalDegree_X_sub_C, totalDegree_zero] at hdeg0
              exact one_ne_zero hdeg0
            have hne2 : (X (0 : Fin 1) - C (t a) : MvPolynomial (Fin 1) K) ^ d ≠ 0 :=
              pow_ne_zero _ hne1
            rw [pow_succ, totalDegree_mul_of_isDomain hne2 hne1, ihd, totalDegree_X_sub_C]
        rw [hpow_deg, add_comm]
    exact hprod_deg Finset.univ
  have hge : ∑ i, m i ≤ g.totalDegree := by
    rw [hh, totalDegree_mul_of_isDomain hP0 hh0, hPdeg]
    omega
  omega

private lemma bivariate_linear_decomp {K : Type*} [Field K] (α : MvPolynomial (Fin 2) K)
    (hα : α.totalDegree = 1) :
    α = C (α.coeff (Finsupp.single 0 1)) * X 0 +
        C (α.coeff (Finsupp.single 1 1)) * X 1 + C (α.coeff 0) ∧
      (α.coeff (Finsupp.single 0 1) ≠ 0 ∨ α.coeff (Finsupp.single 1 1) ≠ 0) := by
  let a₀ : K := α.coeff (Finsupp.single 0 1)
  let a₁ : K := α.coeff (Finsupp.single 1 1)
  let c : K := α.coeff 0
  have hα_form : α = C a₀ * X 0 + C a₁ * X 1 + C c := by
    ext μ
    have hadd (p q : MvPolynomial (Fin 2) K) : (p + q).coeff μ = p.coeff μ + q.coeff μ :=
      map_add (lcoeff K μ) p q
    rw [hadd, hadd, coeff_C, ← smul_eq_C_mul, ← smul_eq_C_mul, coeff_smul, coeff_smul, coeff_X,
      coeff_X, smul_eq_mul, smul_eq_mul]
    by_cases hμ0 : μ = 0
    · subst hμ0; simp [c]
    · by_cases hμs0 : μ = Finsupp.single 0 1
      · subst hμs0
        have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        simp [a₀, hne0, hne1]
      · by_cases hμs1 : μ = Finsupp.single 1 1
        · subst hμs1
          have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
            (Finsupp.single_ne_zero.mpr one_ne_zero).symm
          have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
            have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
          simp [a₁, hne0, hne1]
        · have hnot : μ ∉ α.support := by
            intro hmem
            have hd := (le_totalDegree hmem).trans_eq hα
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd
            rcases hm0 : μ 0 with _ | _ | k0
            · rcases hm1 : μ 1 with _ | _ | k1
              · exact hμ0 (by ext i; fin_cases i <;> simp [hm0, hm1])
              · exact hμs1 (by ext i; fin_cases i <;> simp [hm0, hm1])
              · omega
            · rcases hm1 : μ 1 with _ | k1
              · exact hμs0 (by ext i; fin_cases i <;> simp [hm0, hm1])
              · omega
            · omega
          rw [notMem_support_iff.mp hnot]
          simp [Ne.symm hμ0, Ne.symm hμs0, Ne.symm hμs1]
  have hne : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hα_form
    have hC : α = C c := by simpa using hα_form
    rw [hC, totalDegree_C] at hα
    exact zero_ne_one hα
  exact ⟨hα_form, hne⟩

private lemma exists_affineEquiv_pullback_line {K : Type*} [Field K] [Infinite K]
    (α₀ : MvPolynomial (Fin 2) K) (hα₀ : α₀.totalDegree = 1) :
    ∃ e : (Fin 2 → K) ≃ᵃ[K] (Fin 2 → K), affinePullback e α₀ = X 1 := by
  classical
  let a₀ : K := α₀.coeff (Finsupp.single 0 1)
  let a₁ : K := α₀.coeff (Finsupp.single 1 1)
  let c : K := α₀.coeff 0
  obtain ⟨hform, hne⟩ := bivariate_linear_decomp α₀ hα₀
  change α₀ = C a₀ * X 0 + C a₁ * X 1 + C c at hform
  change a₀ ≠ 0 ∨ a₁ ≠ 0 at hne
  let p₀ : Fin 2 → K := if a₀ ≠ 0 then ![-c / a₀, 0] else ![0, -c / a₁]
  let v : Fin 2 → K := ![-a₁, a₀]
  let w : Fin 2 → K := if a₀ ≠ 0 then ![a₀⁻¹, 0] else ![0, a₁⁻¹]
  have hev_p₀ : eval p₀ α₀ = 0 := by
    rw [hform]
    simp only [map_add, map_mul, eval_C, eval_X]
    dsimp only [p₀]
    split_ifs with ha₀
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      rw [mul_div_cancel₀ _ ha₀]
      ring
    · have ha₁ : a₁ ≠ 0 := hne.resolve_left ha₀
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
      rw [mul_div_cancel₀ _ ha₁]
      ring
  have hlin_v : a₀ * v 0 + a₁ * v 1 = 0 := by simp [v]; ring
  have hlin_w : a₀ * w 0 + a₁ * w 1 = 1 := by
    dsimp only [w]
    split_ifs with ha₀
    · simp [mul_inv_cancel₀ ha₀]
    · have ha₁ : a₁ ≠ 0 := hne.resolve_left ha₀
      simp [mul_inv_cancel₀ ha₁]
  let e_lin_fun : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun u ↦ u 0 • v + u 1 • w
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul, smul_add] }
  have hinj : Function.Injective e_lin_fun := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hev1 : a₀ * (e_lin_fun u) 0 + a₁ * (e_lin_fun u) 1 = 0 := by
      rw [hu]; simp
    have hu1 : u 1 = 0 := by
      calc
        u 1 = u 0 * (a₀ * v 0 + a₁ * v 1) + u 1 * (a₀ * w 0 + a₁ * w 1) := by
          rw [hlin_v, hlin_w]; ring
        _ = a₀ * (e_lin_fun u) 0 + a₁ * (e_lin_fun u) 1 := by
          simp only [e_lin_fun, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]; ring
        _ = 0 := hev1
    have hu0_vec : u 0 • v = 0 := by simpa [e_lin_fun, hu1] using hu
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      rcases hne with ha₀ | ha₁
      · exact ha₀ (by simpa [v] using congrFun hv0 1)
      · exact ha₁ (neg_eq_zero.mp (by simpa [v] using congrFun hv0 0))
    have hu0 : u 0 = 0 := (smul_eq_zero.mp hu0_vec).resolve_right hv_ne
    ext i; fin_cases i <;> assumption
  let e_lin : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
    LinearEquiv.ofBijective e_lin_fun ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin 2 → K) ≃ᵃ[K] (Fin 2 → K) :=
    e_lin.toAffineEquiv.trans (AffineEquiv.vaddConst K p₀)
  refine ⟨e, MvPolynomial.funext fun u ↦ ?_⟩
  have he_eq : e u = p₀ + e_lin_fun u := by
    ext i
    have he_lin : e_lin u = e_lin_fun u := rfl
    change (e_lin u +ᵥ p₀) i = (p₀ + e_lin_fun u) i
    rw [he_lin, vadd_eq_add, add_comm]
  rw [eval_affinePullback, he_eq, hform]
  simp only [map_add, map_mul, eval_C, eval_X, Pi.add_apply]
  have hev_p₀' : a₀ * p₀ 0 + a₁ * p₀ 1 + c = 0 := by
    have := hev_p₀; rw [hform] at this; simpa [map_add, map_mul] using this
  have hlin_u : a₀ * (e_lin_fun u) 0 + a₁ * (e_lin_fun u) 1 = u 1 := by
    calc
      a₀ * (e_lin_fun u) 0 + a₁ * (e_lin_fun u) 1
          = u 0 * (a₀ * v 0 + a₁ * v 1) + u 1 * (a₀ * w 0 + a₁ * w 1) := by
            simp only [e_lin_fun, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]; ring
      _ = u 1 := by rw [hlin_v, hlin_w]; ring
  calc
    a₀ * (p₀ 0 + (e_lin_fun u) 0) + a₁ * (p₀ 1 + (e_lin_fun u) 1) + c
        = (a₀ * p₀ 0 + a₁ * p₀ 1 + c) + (a₀ * (e_lin_fun u) 0 + a₁ * (e_lin_fun u) 1) := by ring
    _ = u 1 := by rw [hev_p₀', hlin_u, zero_add]

/-- **Proposition 1.12**: if a bivariate scheme on a line `α₀` has
multiplicity sum $n + 1$, then every polynomial $p \in \Pi_n^2$ vanishing on the scheme factors as
$p = \alpha_0 q$ with $q \in \Pi_{n-1}^2$ vanishing on $\mathcal{N} - 1$. -/
theorem vanish_eq_mul_of_collinear_sum_eq {n : ℕ} {ι K : Type*} [Fintype ι] [Field K]
    [CharZero K] (m : ι → ℕ) (x : ι → (Fin 2 → K)) (hx : Function.Injective x)
    (α₀ : MvPolynomial (Fin 2) K) (hα₀ : α₀.totalDegree = 1) (hsum : ∑ i, m i = n + 1)
    (hon : ∀ i, eval (x i) α₀ = 0) {p : MvPolynomial (Fin 2) K}
    (hp_deg : p ∈ restrictTotalDegree (Fin 2) K n)
    (hp_van : ∀ i (α : Fin 2 →₀ ℕ), α.degree < m i → eval (x i) (multiPDeriv α p) = 0) :
    ∃ q ∈ restrictTotalDegree (Fin 2) K (n - 1), p = α₀ * q ∧
      ∀ i (α : Fin 2 →₀ ℕ), α.degree < m i - 1 → eval (x i) (multiPDeriv α q) = 0 := by
  obtain ⟨e, he⟩ := exists_affineEquiv_pullback_line α₀ hα₀
  let ptilde : MvPolynomial (Fin 2) K := affinePullback e p
  let u : ι → (Fin 2 → K) := e.symm ∘ x
  have hu_inj : Function.Injective u := e.symm.injective.comp hx
  have hu1 : ∀ i, u i 1 = 0 := fun i ↦ by
    have h1 := eval_affinePullback e (e.symm (x i)) α₀
    rw [he, eval_X, e.apply_symm_apply, hon i] at h1
    simpa [u] using h1
  have hu0_inj : Function.Injective (fun i ↦ u i 0) := fun i j hij ↦ by
    apply hu_inj
    ext r; fin_cases r
    · exact hij
    · exact (hu1 i).trans (hu1 j).symm
  let g : MvPolynomial (Fin 1) K := coordSubst (1 : Fin 2) 0 ptilde
  have hg_deg : g.totalDegree ≤ n := by
    have hp' : ptilde ∈ restrictTotalDegree (Fin 2) K n :=
      affinePullback_mem_restrictTotalDegree e hp_deg
    have hg_mem : g ∈ restrictTotalDegree (Fin 1) K n := by
      dsimp only [g]
      rw [coordSubst_def]
      refine aeval_mem_restrictTotalDegree (fun r ↦ ?_) hp'
      refine Fin.succAboveCases (1 : Fin 2) ?_ (fun v ↦ ?_) r
      · simp
      · simp [totalDegree_X]
    exact (mem_restrictTotalDegree _ _ _).mp hg_mem
  have hp_ord (i : ι) : (m i : ℕ∞) ≤ ptilde.orderAt (u i) := by
    dsimp only [ptilde, u]
    rw [orderAt_affinePullback, Function.comp_apply, e.apply_symm_apply]
    exact forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp (hp_van i)
  have hg_ord (i : ι) : (m i : ℕ∞) ≤ g.orderAt (fun _ ↦ u i 0) := by
    refine (hp_ord i).trans ?_
    let ins : Fin 2 → MvPolynomial (Fin 1) K :=
      Fin.insertNth (1 : Fin 2) (C (0 : K)) (X : Fin 1 → MvPolynomial (Fin 1) K)
    have hpt : (fun r : Fin 2 ↦ eval (fun _ : Fin 1 ↦ u i 0) (ins r)) = u i := by
      ext r
      refine Fin.succAboveCases (1 : Fin 2) ?_ (fun v ↦ ?_) r
      · simp [ins, hu1 i]
      · dsimp only [ins]
        rw [Fin.insertNth_apply_succAbove, eval_X, Fin.eq_zero v]
        rfl
    calc
      ptilde.orderAt (u i) = ptilde.orderAt (fun r : Fin 2 ↦ eval (fun _ ↦ u i 0) (ins r)) := by
            rw [hpt]
      _ ≤ g.orderAt (fun _ ↦ u i 0) := by
            dsimp only [g]
            rw [coordSubst_def]
            exact orderAt_le_orderAt_aeval ins _ ptilde
  have hg0 : g = 0 :=
    eq_zero_of_orderAt_finOne_sum_gt (fun i ↦ u i 0) hu0_inj m g hg_ord (by omega)
  have hdvd : (X (1 : Fin 2) - C (0 : K)) ∣ ptilde :=
    (coordSubst_eq_zero_iff_X_sub_C_dvd (1 : Fin 2) 0 ptilde).mp hg0
  rw [C_0, sub_zero] at hdvd
  obtain ⟨qtilde, hqtilde⟩ := hdvd
  let q : MvPolynomial (Fin 2) K := affinePullback e.symm qtilde
  have hmul : p = α₀ * q := by
    have hpt : p = affinePullback e.symm ptilde := by
      dsimp only [ptilde]
      rw [← affinePullback_symm, AlgEquiv.symm_apply_apply]
    have hα_symm : affinePullback e.symm (X 1) = α₀ := by
      rw [← he, ← affinePullback_symm, AlgEquiv.symm_apply_apply]
    rw [hpt, hqtilde, map_mul, hα_symm]
  have hq_deg : q ∈ restrictTotalDegree (Fin 2) K (n - 1) := by
    rw [mem_restrictTotalDegree, totalDegree_affinePullback]
    by_cases hq0 : qtilde = 0
    · simp [hq0]
    · have hp_le : ptilde.totalDegree ≤ n := by
        simpa [ptilde] using (mem_restrictTotalDegree _ _ _).mp hp_deg
      rw [hqtilde, totalDegree_mul_of_isDomain (X_ne_zero 1) hq0, totalDegree_X] at hp_le
      omega
  refine ⟨q, hq_deg, hmul, fun i α hα ↦ ?_⟩
  refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ α hα
  have hα_ord : α₀.orderAt (x i) = 1 := by
    have hx_eq : x i = e (u i) := by simp [u]
    rw [hx_eq, ← orderAt_affinePullback, he]
    have hX : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) = X 1 - C (u i 1) := by
      rw [hu1 i, C_0, sub_zero]
    rw [hX]
    exact orderAt_X_sub_C (u i) 1
  have hp_x : (m i : ℕ∞) ≤ p.orderAt (x i) :=
    forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp (hp_van i)
  rw [hmul, orderAt_mul, hα_ord] at hp_x
  rcases hmi : m i with _ | d
  · simp
  · rw [hmi] at hp_x
    simp only [Nat.add_sub_cancel]
    have h1 : (1 : ℕ∞) + d ≤ 1 + q.orderAt (x i) := by
      simpa [add_comm] using hp_x
    exact (WithTop.add_le_add_iff_left (by simp : (1 : ℕ∞) ≠ ⊤)).mp h1

private lemma schemeCard_two_const_one (r : ℕ) :
    schemeCard 2 (fun _ : Fin r ↦ 1) = r := by
  simp [schemeCard_def]

/-- **Corollary 1.13**: for a $(\le)$-scheme $(\mathcal{N}, \mathcal{X})^2$
and a line $\alpha$ with $\alpha^\#_{\mathcal{N}, \mathcal{X}} = n + 1$,
$(\mathcal{N}, \mathcal{X})$ is $n$-solvable if and only if
$(\mathcal{N} - \Delta^\alpha_\mathcal{X}, \mathcal{X})$ is $(n - 1)$-solvable. -/
theorem isNSolvable_iff_sub_lineDelta {n : ℕ} {ι K : Type*} [Fintype ι] [Field K] [CharZero K]
    (m : ι → ℕ) (x : ι → (Fin 2 → K)) (hx : Function.Injective x)
    (hle : schemeCard 2 m ≤ (n + 2).choose 2) (α : MvPolynomial (Fin 2) K)
    (hα : α.totalDegree = 1) (hcount : curveCount m x α = n + 1) :
    IsNSolvable 2 n m x ↔ IsNSolvable 2 (n - 1) (fun i ↦ m i - curveDelta x α i) x := by
  classical
  let m₀ : ι → ℕ := fun i ↦ m i - curveDelta x α i
  have hcard_eq : schemeCard 2 m₀ + (n + 1) = schemeCard 2 m := by
    rw [← hcount]
    exact schemeCard_sub_curveDelta_add m x α
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [h0, totalDegree_zero] at hα
    exact zero_ne_one hα
  rcases n with _ | n
  · simp only [zero_add] at hle hcount hcard_eq
    have h0_choose : (0 + 2).choose 2 = 1 := by decide
    have hcard_le1 : schemeCard 2 m ≤ 1 := h0_choose ▸ hle
    have hm₀_zero : ∀ i, m₀ i = 0 := by
      intro i
      have hsub : schemeCard 2 m₀ = 0 := by omega
      rw [schemeCard_def] at hsub
      have hpt0 : pointParamCount 2 (m₀ i) = 0 :=
        Finset.sum_eq_zero_iff.mp hsub i (Finset.mem_univ i)
      have hm_le := le_pointParamCount (by norm_num : 1 ≤ 2) (m₀ i)
      omega
    have hsol0 : IsNSolvable 2 0 m₀ x := by
      rw [isNSolvable_iff]
      intro Λ
      refine ⟨0, zero_mem _, fun i γ hγ ↦ ?_⟩
      have : m₀ i = 0 := hm₀_zero i
      omega
    have hsol_m : IsNSolvable 2 0 m x := by
      have hex_i : ∃ i₀ : ι, m i₀ = 1 ∧ eval (x i₀) α = 0 := by
        by_contra hall
        push Not at hall
        have hzero : curveCount m x α = 0 := by
          rw [curveCount_def]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          split_ifs with hev
          · have hle_pt : pointParamCount 2 (m i) ≤ schemeCard 2 m := by
              rw [schemeCard_def]
              exact Finset.single_le_sum (f := fun j ↦ pointParamCount 2 (m j))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            have h1 : m i ≤ 1 := (le_pointParamCount (by norm_num : 1 ≤ 2) (m i)).trans
              (hle_pt.trans hcard_le1)
            have hne1 : m i ≠ 1 := fun h1' ↦ hall i h1' hev
            omega
          · rfl
        omega
      obtain ⟨i₀, hi₀, hev₀⟩ := hex_i
      have hother : ∀ i ≠ i₀, m i = 0 := fun i hii₀ ↦ by
        have hadd := Finset.add_sum_erase (Finset.univ : Finset ι)
          (fun j ↦ pointParamCount 2 (m j)) (Finset.mem_univ i₀)
        have hi_le : pointParamCount 2 (m i) ≤
            ∑ j ∈ Finset.univ.erase i₀, pointParamCount 2 (m j) :=
          Finset.single_le_sum (f := fun j ↦ pointParamCount 2 (m j))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ i⟩)
        rw [← schemeCard_def, hi₀, pointParamCount_one_right] at hadd
        have hmi_le := le_pointParamCount (by norm_num : 1 ≤ 2) (m i)
        omega
      rw [isNSolvable_iff]
      intro Λ
      refine ⟨C (Λ i₀ 0 (by rw [hi₀]; simp)),
        by rw [mem_restrictTotalDegree]; simp, fun i γ hγ ↦ ?_⟩
      by_cases hii₀ : i = i₀
      · subst hii₀
        have hγ0 : γ = 0 := Finsupp.ext fun r ↦
          Nat.eq_zero_of_le_zero ((Finsupp.le_degree r γ).trans (by rw [hi₀] at hγ; omega))
        subst hγ0
        simp
      · have : m i = 0 := hother i hii₀
        omega
    exact ⟨fun _ ↦ hsol0, fun _ ↦ hsol_m⟩
  · have hsucc_tri : (n + 1 + 2).choose 2 = (n + 2).choose 2 + (n + 2) := by
      rw [← tri_eq_choose, ← tri_eq_choose, tri_succ]
    rw [Nat.add_sub_cancel]
    constructor
    · intro hsol
      have hcard_le : schemeCard 2 m ≤ (n + 1 + 2).choose 2 :=
        schemeCard_le_of_isNSolvable m x hsol
      rw [exists_exact_extension_avoiding (by norm_num : 1 ≤ 2) m x hx hα_ne] at hsol
      obtain ⟨S, hS_inj, hS_avoid, hS_corr⟩ := hsol
      let r := (n + 1 + 2).choose 2 - schemeCard 2 m
      have hr_eq : (n + 2).choose 2 - schemeCard 2 m₀ = r := by
        dsimp only [r]
        omega
      rw [exists_exact_extension_iff (by norm_num : 1 ≤ 2) m₀ x hx]
      refine ⟨S ∘ Fin.cast hr_eq, ?_, ?_⟩
      · rintro (i | j) (i' | j') h
        · exact congrArg Sum.inl (hx (by simpa using h))
        · exfalso
          exact absurd (hS_inj (by simpa using h : Sum.elim x S (Sum.inl i) =
            Sum.elim x S (Sum.inr (Fin.cast hr_eq j')))) (by simp)
        · exfalso
          exact absurd (hS_inj (by simpa using h : Sum.elim x S (Sum.inr (Fin.cast hr_eq j)) =
            Sum.elim x S (Sum.inl i'))) (by simp)
        · have hj := hS_inj (by simpa using h : Sum.elim x S (Sum.inr (Fin.cast hr_eq j)) =
            Sum.elim x S (Sum.inr (Fin.cast hr_eq j')))
          exact congrArg Sum.inr (Fin.cast_injective hr_eq (Sum.inr.inj hj))
      · let m_sub := Sum.elim m₀ (fun _ : Fin ((n + 2).choose 2 - schemeCard 2 m₀) ↦ 1)
        let x_sub := Sum.elim x (S ∘ Fin.cast hr_eq)
        have hexact : schemeCard 2 m_sub = (n + 2).choose 2 := by
          rw [schemeCard_sumElim, schemeCard_two_const_one]
          omega
        have htfae_sub := (isNCorrect_tfae_of_exact m_sub x_sub hexact).out 1 3
        refine htfae_sub.mpr fun q hq_deg hq_van ↦ ?_
        have hp_deg : α * q ∈ restrictTotalDegree (Fin 2) K (n + 1) := by
          rw [mem_restrictTotalDegree] at hq_deg ⊢
          exact (totalDegree_mul α q).trans (by rw [hα]; omega)
        have hp_van : ∀ u (γ : Fin 2 →₀ ℕ),
            γ.degree < Sum.elim m (fun _ : Fin r ↦ 1) u →
              eval (Sum.elim x S u) (multiPDeriv γ (α * q)) = 0 := by
          rintro (i | j) γ hγ
          · refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ γ hγ
            simp only [Sum.elim_inl] at hγ ⊢
            have hq_ord : (m₀ i : ℕ∞) ≤ q.orderAt (x i) :=
              forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp
                (fun β hβ ↦ hq_van (Sum.inl i) β hβ)
            by_cases hev : eval (x i) α = 0
            · have hα_ord : (1 : ℕ∞) ≤ α.orderAt (x i) :=
                Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr hev)
              have hm_le : (m i : ℕ∞) ≤ 1 + m₀ i := by
                have hd : curveDelta x α i = 1 := curveDelta_eq_one_iff.mpr hev
                have : m i ≤ 1 + (m i - 1) := by omega
                norm_cast
                simpa [m₀, hd, add_comm] using this
              calc
                (m i : ℕ∞) ≤ 1 + m₀ i := hm_le
                _ ≤ α.orderAt (x i) + q.orderAt (x i) := add_le_add hα_ord hq_ord
                _ = (α * q).orderAt (x i) := (orderAt_mul α q (x i)).symm
            · have hd : curveDelta x α i = 0 := curveDelta_eq_zero_iff.mpr hev
              have hm₀_eq : m₀ i = m i := by simp [m₀, hd]
              calc
                (m i : ℕ∞) = (m₀ i : ℕ∞) := by rw [hm₀_eq]
                _ ≤ q.orderAt (x i) := hq_ord
                _ ≤ α.orderAt (x i) + q.orderAt (x i) := le_add_self
                _ = (α * q).orderAt (x i) := (orderAt_mul α q (x i)).symm
          · simp only [Sum.elim_inr] at hγ ⊢
            have hγ0 : γ = 0 := Finsupp.ext fun k ↦
              Nat.eq_zero_of_le_zero ((Finsupp.le_degree k γ).trans (by omega))
            subst hγ0
            have hqj := hq_van (Sum.inr (j.cast hr_eq.symm)) 0 (by simp [m_sub])
            simp only [multiPDeriv_zero, x_sub, Sum.elim_inr, Function.comp_apply,
              Fin.cast_cast, Fin.cast_refl, id_eq] at hqj
            simp only [multiPDeriv_zero, eval_mul, hqj, mul_zero]
        have hexact_m : schemeCard 2 (Sum.elim m (fun _ : Fin r ↦ 1)) = (n + 1 + 2).choose 2 := by
          rw [schemeCard_sumElim, schemeCard_two_const_one]
          omega
        have htfae_m := (isNCorrect_tfae_of_exact (Sum.elim m (fun _ : Fin r ↦ 1))
          (Sum.elim x S) hexact_m).out 1 3
        have hp0 : α * q = 0 := htfae_m.mp hS_corr (α * q) hp_deg hp_van
        exact (mul_eq_zero.mp hp0).resolve_left hα_ne
    · intro hsol0
      have hcard0_le : schemeCard 2 m₀ ≤ (n + 2).choose 2 :=
        schemeCard_le_of_isNSolvable m₀ x hsol0
      rw [exists_exact_extension_avoiding (by norm_num : 1 ≤ 2) m₀ x hx hα_ne] at hsol0
      obtain ⟨S, hS_inj, hS_avoid, hS_corr⟩ := hsol0
      let r := (n + 2).choose 2 - schemeCard 2 m₀
      have hr_eq : (n + 1 + 2).choose 2 - schemeCard 2 m = r := by
        dsimp only [r]
        omega
      rw [exists_exact_extension_iff (by norm_num : 1 ≤ 2) m x hx]
      refine ⟨S ∘ Fin.cast hr_eq, ?_, ?_⟩
      · rintro (i | j) (i' | j') h
        · exact congrArg Sum.inl (hx (by simpa using h))
        · exfalso
          exact absurd (hS_inj (by simpa using h : Sum.elim x S (Sum.inl i) =
            Sum.elim x S (Sum.inr (Fin.cast hr_eq j')))) (by simp)
        · exfalso
          exact absurd (hS_inj (by simpa using h : Sum.elim x S (Sum.inr (Fin.cast hr_eq j)) =
            Sum.elim x S (Sum.inl i'))) (by simp)
        · have hj := hS_inj (by simpa using h : Sum.elim x S (Sum.inr (Fin.cast hr_eq j)) =
            Sum.elim x S (Sum.inr (Fin.cast hr_eq j')))
          exact congrArg Sum.inr (Fin.cast_injective hr_eq (Sum.inr.inj hj))
      · let m_ext := Sum.elim m (fun _ : Fin ((n + 1 + 2).choose 2 - schemeCard 2 m) ↦ 1)
        let x_ext := Sum.elim x (S ∘ Fin.cast hr_eq)
        have hexact : schemeCard 2 m_ext = (n + 1 + 2).choose 2 := by
          rw [schemeCard_sumElim, schemeCard_two_const_one]
          omega
        have htfae_ext := (isNCorrect_tfae_of_exact m_ext x_ext hexact).out 1 3
        refine htfae_ext.mpr fun p hp_deg hp_van ↦ ?_
        let ι_on := {i : ι // eval (x i) α = 0}
        have hsum_on : ∑ i : ι_on, m i.1 = n + 2 := by
          rw [sum_subtype_eq_sum_ite, ← curveCount_def, hcount]
        obtain ⟨q, hq_deg, hmul, hq_on⟩ :=
          vanish_eq_mul_of_collinear_sum_eq (fun i : ι_on ↦ m i.1) (fun i : ι_on ↦ x i.1)
            (hx.comp Subtype.val_injective) α hα hsum_on (fun i ↦ i.2) hp_deg
            (fun i γ hγ ↦ hp_van (Sum.inl i.1) γ hγ)
        rw [Nat.add_sub_cancel] at hq_deg
        have hq_van : ∀ u (γ : Fin 2 →₀ ℕ),
            γ.degree < Sum.elim m₀ (fun _ : Fin r ↦ 1) u →
              eval (Sum.elim x S u) (multiPDeriv γ q) = 0 := by
          rintro (i | j) γ hγ
          · simp only [Sum.elim_inl] at hγ ⊢
            by_cases hev : eval (x i) α = 0
            · have hδ : curveDelta x α i = 1 := curveDelta_eq_one_iff.mpr hev
              have hγ' : γ.degree < m i - 1 := by simpa [m₀, hδ] using hγ
              exact hq_on ⟨i, hev⟩ γ hγ'
            · have hδ : curveDelta x α i = 0 := curveDelta_eq_zero_iff.mpr hev
              have hm₀_eq : m₀ i = m i := by simp [m₀, hδ]
              refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ γ hγ
              have hp_ord : (m i : ℕ∞) ≤ p.orderAt (x i) :=
                forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp
                  (fun β hβ ↦ hp_van (Sum.inl i) β hβ)
              rw [hmul, orderAt_mul, orderAt_eq_zero_iff.mpr hev, zero_add] at hp_ord
              simpa [hm₀_eq] using hp_ord
          · simp only [Sum.elim_inr] at hγ ⊢
            have hγ0 : γ = 0 := Finsupp.ext fun k ↦
              Nat.eq_zero_of_le_zero ((Finsupp.le_degree k γ).trans (by omega))
            subst hγ0
            have hpj := hp_van (Sum.inr (j.cast hr_eq.symm)) 0 (by simp [m_ext])
            simp only [multiPDeriv_zero, x_ext, Sum.elim_inr, Function.comp_apply,
              Fin.cast_cast, Fin.cast_refl, id_eq, hmul, eval_mul] at hpj
            simpa using (mul_eq_zero.mp hpj).resolve_left (hS_avoid j)
        have hexact0 : schemeCard 2 (Sum.elim m₀ (fun _ : Fin r ↦ 1)) = (n + 2).choose 2 := by
          rw [schemeCard_sumElim, schemeCard_two_const_one]
          omega
        have htfae0 := (isNCorrect_tfae_of_exact (Sum.elim m₀ (fun _ : Fin r ↦ 1))
          (Sum.elim x S) hexact0).out 1 3
        have hq0 : q = 0 := htfae0.mp hS_corr q hq_deg hq_van
        rw [hmul, hq0, mul_zero]

end LineReduction

section CurveBounds

/-- Curve bound $d(n, k) = \overline{n + 1} - \overline{n + 1 - k}$. -/
def curveBound (n k : ℕ) : ℕ :=
  tri (n + 1) - tri (n + 1 - k)

theorem curveBound_def (n k : ℕ) : curveBound n k = tri (n + 1) - tri (n + 1 - k) := rfl

@[simp]
theorem curveBound_one (n : ℕ) : curveBound n 1 = n + 1 := by
  rw [curveBound_def, show n + 1 - 1 = n by omega, tri_succ]
  omega

@[simp]
theorem curveBound_two {n : ℕ} (hn : 1 ≤ n) : curveBound n 2 = 2 * n + 1 := by
  rw [curveBound_def, show n + 1 - 2 = n - 1 by omega]
  have h1 : tri (n + 1) = tri n + (n + 1) := tri_succ n
  have h2 : tri n = tri (n - 1) + n := by
    have := tri_succ (n - 1)
    rwa [show n - 1 + 1 = n by omega] at this
  omega

private lemma tri_mono {a b : ℕ} (hab : a ≤ b) : tri a ≤ tri b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [tri_succ]; omega)

/-- Bivariate case of **Proposition 1.14**: if $(\mathcal{N}, \mathcal{X})^2$ is
$n$-solvable, then every plane curve $f$ of degree $1 \le d_f \le n$ satisfies
$f^\#_{\mathcal{N}, \mathcal{X}} \le d(n, d_f)$. -/
theorem curveCount_le_curveBound_two {n : ℕ} {ι K : Type*} [Fintype ι] [Field K] [CharZero K]
    (m : ι → ℕ) (x : ι → (Fin 2 → K)) (hx : Function.Injective x) (hsol : IsNSolvable 2 n m x)
    (f : MvPolynomial (Fin 2) K) (hf_pos : 1 ≤ f.totalDegree) (hf_le : f.totalDegree ≤ n) :
    curveCount m x f ≤ curveBound n f.totalDegree := by
  classical
  by_contra hgt
  push Not at hgt
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hf_pos; omega
  have hsol' := (exists_exact_extension_avoiding (by norm_num : 1 ≤ 2) m x hx hf_ne).mp hsol
  obtain ⟨S, -, hS_avoid, hS_corr⟩ := hsol'
  let r := (n + 2).choose 2 - schemeCard 2 m
  let m_ext := Sum.elim m (fun _ : Fin r ↦ 1)
  let x_ext := Sum.elim x S
  let m₀ : ι ⊕ Fin r → ℕ := fun u ↦ m_ext u - curveDelta x_ext f u
  have hcard_ext : schemeCard 2 m_ext = (n + 2).choose 2 := by
    have hle := schemeCard_le_of_isNSolvable m x hsol
    rw [schemeCard_sumElim]
    have hsr : schemeCard 2 (fun _ : Fin r ↦ 1) = r := by simp [schemeCard_def]
    rw [hsr]
    omega
  have hcnt_ext : curveCount m_ext x_ext f = curveCount m x f := by
    rw [curveCount_def, curveCount_def, Fintype.sum_sum_type]
    have hzero : ∑ j : Fin r, (if eval (x_ext (Sum.inr j)) f = 0 then m_ext (Sum.inr j) else 0) =
        0 := Finset.sum_eq_zero fun j _ ↦ by
      simp [x_ext, hS_avoid j]
    rw [hzero, add_zero]
    rfl
  have hcard_add : schemeCard 2 m₀ + curveCount m x f = (n + 2).choose 2 := by
    rw [← hcnt_ext, ← hcard_ext]
    exact schemeCard_sub_curveDelta_add m_ext x_ext f
  have hchoose_eq : (n + 2).choose 2 - curveBound n f.totalDegree =
      (n - f.totalDegree + 2).choose 2 := by
    rw [curveBound_def, show n + 1 - f.totalDegree = n - f.totalDegree + 1 by omega,
      ← tri_eq_choose, ← tri_eq_choose]
    have hmono : tri (n - f.totalDegree + 1) ≤ tri (n + 1) := tri_mono (by omega)
    omega
  have hlt : schemeCard 2 m₀ < (n - f.totalDegree + 2).choose 2 := by
    rw [← hchoose_eq]
    have hle_tri : curveBound n f.totalDegree ≤ (n + 2).choose 2 := by
      rw [curveBound_def, ← tri_eq_choose]
      exact Nat.sub_le _ _
    omega
  obtain ⟨p₀, hp₀_deg, hp₀_ne, hp₀_van⟩ := exists_ne_zero_vanish_of_lt m₀ x_ext hlt
  have hp_deg : f * p₀ ∈ restrictTotalDegree (Fin 2) K n := by
    rw [mem_restrictTotalDegree] at hp₀_deg ⊢
    exact (totalDegree_mul f p₀).trans (by omega)
  have hp_ne : f * p₀ ≠ 0 := mul_ne_zero hf_ne hp₀_ne
  have hp_van : ∀ u (γ : Fin 2 →₀ ℕ),
      γ.degree < m_ext u → eval (x_ext u) (multiPDeriv γ (f * p₀)) = 0 := by
    intro u γ hγ
    refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ γ hγ
    have hp₀_ord : (m₀ u : ℕ∞) ≤ p₀.orderAt (x_ext u) :=
      forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp (hp₀_van u)
    by_cases hev : eval (x_ext u) f = 0
    · have hf_ord : (1 : ℕ∞) ≤ f.orderAt (x_ext u) :=
        Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr hev)
      have hd : curveDelta x_ext f u = 1 := curveDelta_eq_one_iff.mpr hev
      have hm_le : (m_ext u : ℕ∞) ≤ 1 + m₀ u := by
        have : m_ext u ≤ 1 + (m_ext u - 1) := by omega
        norm_cast
        simpa [m₀, hd, add_comm] using this
      calc
        (m_ext u : ℕ∞) ≤ 1 + m₀ u := hm_le
        _ ≤ f.orderAt (x_ext u) + p₀.orderAt (x_ext u) := add_le_add hf_ord hp₀_ord
        _ = (f * p₀).orderAt (x_ext u) := (orderAt_mul f p₀ (x_ext u)).symm
    · have hd : curveDelta x_ext f u = 0 := curveDelta_eq_zero_iff.mpr hev
      have hm₀_eq : m₀ u = m_ext u := by simp [m₀, hd]
      calc
        (m_ext u : ℕ∞) = (m₀ u : ℕ∞) := by rw [hm₀_eq]
        _ ≤ p₀.orderAt (x_ext u) := hp₀_ord
        _ ≤ f.orderAt (x_ext u) + p₀.orderAt (x_ext u) := le_add_self
        _ = (f * p₀).orderAt (x_ext u) := (orderAt_mul f p₀ (x_ext u)).symm
  have htfae := (isNCorrect_tfae_of_exact m_ext x_ext hcard_ext).out 1 3
  exact hp_ne (htfae.mp hS_corr (f * p₀) hp_deg hp_van)

/-- **Proposition 1.14**: if $(\mathcal{N}, \mathcal{X})^k$ ($k \ge 2$) is
$n$-solvable, then every plane curve $(\varphi, f)$ of degree $1 \le d_f \le n$ satisfies
$f^\#_{\mathcal{N}, \mathcal{X}} \le d(n, d_f)$. -/
theorem planeCurveCount_le_curveBound {k n : ℕ} {ι K : Type*} [Fintype ι] [Field K] [CharZero K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) (hx : Function.Injective x) (hsol : IsNSolvable k n m x)
    (φ : (Fin 2 → K) →ᵃ[K] (Fin k → K)) (hφ : Function.Injective φ)
    (f : MvPolynomial (Fin 2) K) (hf_pos : 1 ≤ f.totalDegree) (hf_le : f.totalDegree ≤ n) :
    planeCurveCount m x φ f ≤ curveBound n f.totalDegree := by
  classical
  let ι₀ := {i : ι // x i ∈ Set.range φ}
  have hsol_sub : IsNSolvable k n (fun i : ι₀ ↦ m i.1) (fun i : ι₀ ↦ x i.1) :=
    isNSolvable_restrict_subtype (fun i ↦ x i ∈ Set.range φ) hsol
  choose u hu using fun i : ι₀ ↦ i.2
  have hu_inj : Function.Injective u := fun i j hij ↦ Subtype.ext (hx (by
    rw [← hu i, ← hu j, hij]))
  have hcomp : φ ∘ u = fun i : ι₀ ↦ x i.1 := funext hu
  have hsol₂ : IsNSolvable 2 n (fun i : ι₀ ↦ m i.1) u := by
    refine isNSolvable_of_affineInj _ u φ hφ ?_
    rwa [hcomp]
  have hle_cnt : planeCurveCount m x φ f ≤ curveCount (fun i : ι₀ ↦ m i.1) u f := by
    rw [planeCurveCount_def, curveCount_def]
    calc
      (∑ i : ι, if OnPlaneCurve φ f (x i) then m i else 0)
          = ∑ i : ι, if x i ∈ Set.range φ then
              (if OnPlaneCurve φ f (x i) then m i else 0) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs with hcur hmem hmem'
            · rfl
            · rcases hcur with ⟨v, hv, _⟩; exact absurd ⟨v, hv⟩ hmem
            · rfl
            · rfl
      _ = ∑ i : ι₀, if OnPlaneCurve φ f (x i.1) then m i.1 else 0 :=
            (sum_subtype_eq_sum_ite (fun i ↦ x i ∈ Set.range φ) _).symm
      _ ≤ ∑ i : ι₀, if eval (u i) f = 0 then m i.1 else 0 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have heqv : OnPlaneCurve φ f (x i.1) ↔ eval (u i) f = 0 := by
              simp only [onPlaneCurve_iff]
              constructor
              · rintro ⟨v, hv_eq, hv⟩
                have hv' : v = u i := hφ (hv_eq.trans (hu i).symm)
                rwa [← hv']
              · intro hv
                exact ⟨u i, hu i, hv⟩
            simp [heqv]
  exact hle_cnt.trans (curveCount_le_curveBound_two _ u hu_inj hsol₂ f hf_pos hf_le)

/-- **Corollary 1.15(i)**: $n$-solvability in dimension `k ≥ 2` implies the
$l/(n+1)$-condition. -/
theorem satisfiesLineCond_of_isNSolvable {k n : ℕ} (hk : 2 ≤ k) {ι K : Type*} [Fintype ι]
    [Field K] [CharZero K] (m : ι → ℕ) (x : ι → (Fin k → K)) (hx : Function.Injective x)
    (hsol : IsNSolvable k n m x) :
    SatisfiesLineCond k n m x := by
  classical
  rw [satisfiesLineCond_iff_planeCurve hk]
  intro φ hφ α hα
  rcases n with _ | n
  · have hcard : schemeCard k m ≤ (0 + k).choose k := schemeCard_le_of_isNSolvable m x hsol
    rw [zero_add, Nat.choose_self] at hcard
    have hsum : ∑ i, m i ≤ 1 := by
      calc
        ∑ i, m i ≤ schemeCard k m := by
          rw [schemeCard_def]
          exact Finset.sum_le_sum fun i _ ↦ le_pointParamCount (by omega) (m i)
        _ ≤ 1 := hcard
    rw [planeCurveCount_def]
    calc
      (∑ i, if OnPlaneCurve φ α (x i) then m i else 0) ≤ ∑ i, m i :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
      _ ≤ 0 + 1 := hsum
  · have hle := planeCurveCount_le_curveBound m x hx hsol φ hφ α (by rw [hα]) (by rw [hα]; omega)
    rwa [hα, curveBound_one] at hle

/-- **Corollary 1.15(ii)**: $n$-solvability in dimension `k ≥ 2` implies the
$c/(2n+1)$-condition. -/
theorem satisfiesConicCond_of_isNSolvable {k n : ℕ} {ι K : Type*} [Fintype ι] [Field K]
    [CharZero K] (m : ι → ℕ) (x : ι → (Fin k → K)) (hx : Function.Injective x)
    (hsol : IsNSolvable k n m x) :
    SatisfiesConicCond k n m x := by
  classical
  intro φ hφ β hβ
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hneq : (fun _ : Fin 2 ↦ (0 : K)) ≠ fun _ : Fin 2 ↦ (1 : K) := fun h ↦
      zero_ne_one (congrFun h 0)
    exact hneq (hφ (funext fun r ↦ r.elim0))
  rcases n with _ | _ | n
  · have hcard : schemeCard k m ≤ (0 + k).choose k := schemeCard_le_of_isNSolvable m x hsol
    rw [zero_add, Nat.choose_self] at hcard
    have hsum : ∑ i, m i ≤ 1 := by
      calc
        ∑ i, m i ≤ schemeCard k m := by
          rw [schemeCard_def]
          exact Finset.sum_le_sum fun i _ ↦ le_pointParamCount hk1 (m i)
        _ ≤ 1 := hcard
    rw [planeCurveCount_def]
    calc
      (∑ i, if OnPlaneCurve φ β (x i) then m i else 0) ≤ ∑ i, m i :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
      _ ≤ 2 * 0 + 1 := hsum
  · let ι₀ := {i : ι // x i ∈ Set.range φ}
    have hsol_sub : IsNSolvable k 1 (fun i : ι₀ ↦ m i.1) (fun i : ι₀ ↦ x i.1) :=
      isNSolvable_restrict_subtype (fun i ↦ x i ∈ Set.range φ) hsol
    choose u hu using fun i : ι₀ ↦ i.2
    have hcomp : φ ∘ u = fun i : ι₀ ↦ x i.1 := funext hu
    have hsol₂ : IsNSolvable 2 1 (fun i : ι₀ ↦ m i.1) u := by
      refine isNSolvable_of_affineInj _ u φ hφ ?_
      rwa [hcomp]
    have hcard : schemeCard 2 (fun i : ι₀ ↦ m i.1) ≤ (1 + 2).choose 2 :=
      schemeCard_le_of_isNSolvable _ u hsol₂
    have hchoose : (1 + 2).choose 2 = 3 := by decide
    have hsum_on : planeCurveCount m x φ β ≤ ∑ i : ι₀, m i.1 := by
      rw [planeCurveCount_def, sum_subtype_eq_sum_ite (fun i ↦ x i ∈ Set.range φ) m]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hcur hmem hmem
      · exact le_rfl
      · rcases hcur with ⟨v, hv, _⟩; exact absurd ⟨v, hv⟩ hmem
      · exact Nat.zero_le _
      · exact le_rfl
    calc
      planeCurveCount m x φ β ≤ ∑ i : ι₀, m i.1 := hsum_on
      _ ≤ schemeCard 2 (fun i : ι₀ ↦ m i.1) := by
          rw [schemeCard_def]
          exact Finset.sum_le_sum fun i _ ↦ le_pointParamCount (by norm_num) (m i.1)
      _ ≤ 2 * 1 + 1 := by omega
  · have hle := planeCurveCount_le_curveBound m x hx hsol φ hφ β
      (by rw [hβ]; omega) (by rw [hβ]; omega)
    rwa [hβ, curveBound_two (by omega)] at hle

/-- **Corollary 1.15**: if $(\mathcal{N}, \mathcal{X})^k$ ($k \ge 2$) is
$n$-solvable, then it satisfies both the $l/(n+1)$-condition and the $c/(2n+1)$-condition. -/
theorem satisfiesLineCond_and_conicCond_of_isNSolvable {k n : ℕ} (hk : 2 ≤ k) {ι K : Type*}
    [Fintype ι] [Field K] [CharZero K] (m : ι → ℕ) (x : ι → (Fin k → K))
    (hx : Function.Injective x) (hsol : IsNSolvable k n m x) :
    SatisfiesLineCond k n m x ∧ SatisfiesConicCond k n m x :=
  ⟨satisfiesLineCond_of_isNSolvable hk m x hx hsol,
    satisfiesConicCond_of_isNSolvable m x hx hsol⟩

/-- **Corollary 1.17**: every regular bivariate scheme $\mathcal{N}^2$
satisfies $n_1 + n_2 \le n + 1$ and $n_1 + \cdots + n_5 \le 2n + 1$ (zero-padded via
`schemeMult`). -/
theorem regular_scheme_bounds {s n : ℕ} {K : Type*} [Field K] [CharZero K]
    (m : Fin s → ℕ) (hreg : IsRegular K n m) :
    schemeMult m 0 + schemeMult m 1 ≤ n + 1 ∧
      ∑ j ∈ Finset.range 5, schemeMult m j ≤ 2 * n + 1 := by
  classical
  obtain ⟨x, hx, hind⟩ := hreg
  have hsol : IsNSolvable 2 n m x := (isNIndependent_iff_isNSolvable m x).mp hind
  have hline := satisfiesLineCond_of_isNSolvable (le_refl 2) m x hx hsol
  have hconic := satisfiesConicCond_of_isNSolvable m x hx hsol
  rw [satisfiesLineCond_two_iff] at hline
  rw [satisfiesConicCond_two_iff] at hconic
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge 0 s with hs0 | hs0
    · rcases lt_or_ge 1 s with hs1 | hs1
      · obtain ⟨α, hα, ha, hb⟩ := exists_line_through_two (x ⟨0, hs0⟩) (x ⟨1, hs1⟩)
        have hcnt := hline α hα
        rw [curveCount_def] at hcnt
        have hsum2 : m ⟨0, hs0⟩ + m ⟨1, hs1⟩ ≤
            ∑ i : Fin s, if eval (x i) α = 0 then m i else 0 := by
          have hs01 : ({⟨0, hs0⟩, ⟨1, hs1⟩} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
          have hsub := Finset.sum_le_sum_of_subset
            (f := fun i ↦ if eval (x i) α = 0 then m i else 0) hs01
          rw [Finset.sum_pair (by intro h; have := Fin.ext_iff.mp h; simp at this)] at hsub
          simpa [ha, hb] using hsub
        rw [schemeMult_lt _ hs0, schemeMult_lt _ hs1]
        exact hsum2.trans hcnt
      · have : s = 1 := by omega
        subst this
        obtain ⟨α, hα, ha, _⟩ := exists_line_through_two (x 0) (x 0)
        have hcnt := hline α hα
        rw [curveCount_def, Fin.sum_univ_one] at hcnt
        simp only [ha, ↓reduceIte] at hcnt
        rw [schemeMult_lt _ hs0, schemeMult_of_le _ (by omega : 1 ≤ 1)]
        exact hcnt
    · have : s = 0 := by omega
      subst this
      simp [schemeMult_of_le]
  · let y : Fin 5 → (Fin 2 → K) := fun j ↦ if h : j.1 < s then x ⟨j.1, h⟩ else 0
    obtain ⟨β, hβ, hy⟩ := exists_conic_through_five y
    have hcnt := hconic β hβ
    rw [curveCount_def] at hcnt
    have hsum5 : ∑ j ∈ Finset.range 5, schemeMult m j ≤
        ∑ i : Fin s, if eval (x i) β = 0 then m i else 0 := by
      have hrange : ∑ j ∈ Finset.range 5, schemeMult m j =
          ∑ i ∈ (Finset.univ.filter fun i : Fin s ↦ i.1 < 5), m i := by
        have hsplit : ∑ j ∈ Finset.range 5, schemeMult m j =
            (∑ j ∈ Finset.range (min 5 s), schemeMult m j) +
              ∑ j ∈ Finset.Ico (min 5 s) 5, schemeMult m j := by
          rw [Finset.sum_range_add_sum_Ico _ (Nat.min_le_left 5 s)]
        have hzero : ∑ j ∈ Finset.Ico (min 5 s) 5, schemeMult m j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj1 := (Finset.mem_Ico.mp hj).1
            have hj2 := (Finset.mem_Ico.mp hj).2
            have hsj : s ≤ j := by omega
            exact schemeMult_of_le m hsj
        rw [hsplit, hzero, add_zero]
        symm
        refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp hi).2 i.2)
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro j hj
          have hjm := Finset.mem_range.mp hj
          exact ⟨⟨j, lt_of_lt_of_le hjm (Nat.min_le_right 5 s)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hjm (Nat.min_le_left 5 s)⟩,
            rfl⟩
        · intro i _
          exact (schemeMult_lt m i.2).symm
      rw [hrange]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset
        (f := fun i ↦ if eval (x i) β = 0 then m i else 0)
        (Finset.filter_subset (fun i : Fin s ↦ i.1 < 5) Finset.univ))
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi5 : i.1 < 5 := (Finset.mem_filter.mp hi).2
      have hyi := hy ⟨i.1, hi5⟩
      dsimp only [y] at hyi
      simp only [i.2, ↓reduceDIte] at hyi
      simp [hyi]
    exact hsum5.trans hcnt

end CurveBounds

end Papers.arxiv_2509_14359
