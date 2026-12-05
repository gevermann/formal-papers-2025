module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Diego Rojas La Luz, Gheorghe
   Craciun, "Asymptotic Robustness in Biochemical Systems", arXiv:2505.21900,
   https://arxiv.org/abs/2505.21900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Asymptotic Limits of Continuous Algebraic Curves

This module formalizes the asymptotic limit theorem and leading-coefficient root trichotomies for
continuous real algebraic curves `P(x(λ), λ) = 0` as `λ → ∞`.

## Main declarations

- `bivariateEval`, `bivariateEvalRingHom`, `mvPolyFinTwoEquivPolyPoly`: evaluation and ring
  equivalence between `MvPolynomial (Fin 2) ℝ` and `Polynomial (Polynomial ℝ)`.
- `tendsto_ereal_of_continuousOn_poly_eq_zero`: existence of the extended-real limit in `[-∞, ∞]`
  for any continuous curve `x(λ)` annihilated by a nonzero bivariate polynomial `P(x, λ)`.
- `tendsto_real_or_atTop_or_atBot_of_continuousOn_poly_eq_zero`: real limit trichotomy (`ℝ`, `+∞`,
  or `-∞`).
- `leadingCoeff_eval_eq_zero_of_tendsto`: any finite limit `L : ℝ` of `x(λ)` as `λ → ∞` is a root
  of the leading coefficient `q(x)` of `P(x, λ)` with respect to `λ`.
- `tendsto_atTop_of_nonneg_of_forall_nonneg_ne_zero`,
  `tendsto_atTop_or_pos_of_nonneg_of_eval_zero_ne_zero`,
  `tendsto_real_of_eventually_nonneg_of_eventually_le`,
  `eventually_eq_const_of_natDegree_eq_zero`,
  `eventually_eq_pos_const_of_natDegree_eq_zero`: asymptotic root trichotomies and eventual
  constancy when `P` is independent of `λ`.

## Source correspondence

- `tendsto_ereal_of_continuousOn_poly_eq_zero`,
  `tendsto_real_or_atTop_or_atBot_of_continuousOn_poly_eq_zero`, and
  `leadingCoeff_eval_eq_zero_of_tendsto` formalize Lemma 5.4 (`lem:LimitExists`,
  `main_arXiv_251031.tex:472-514`).
- `tendsto_atTop_of_nonneg_of_forall_nonneg_ne_zero`,
  `tendsto_atTop_or_pos_of_nonneg_of_eval_zero_ne_zero`,
  `tendsto_real_of_eventually_nonneg_of_eventually_le`,
  `eventually_eq_const_of_natDegree_eq_zero`, and
  `eventually_eq_pos_const_of_natDegree_eq_zero` formalize Remark 5.5 (`rmk:root-of-q`,
  `main_arXiv_251031.tex:516-538`).
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace Papers.arxiv_2505_21900

/-! ### Bivariate polynomial evaluation and equivalence -/

/-- Evaluation of a bivariate polynomial `P : Polynomial (Polynomial ℝ)` (outer variable `λ`,
inner coefficients in `x`) at `(x, lam)` as a ring homomorphism into `ℝ`. -/
def bivariateEvalRingHom (x lam : ℝ) : Polynomial (Polynomial ℝ) →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom x) lam

/-- Evaluate a bivariate polynomial `P : Polynomial (Polynomial ℝ)` (viewed as a polynomial in `λ`
whose coefficients are univariate polynomials in `x`) at `(x, lam)`. -/
def bivariateEval (P : Polynomial (Polynomial ℝ)) (x lam : ℝ) : ℝ :=
  Polynomial.eval₂ (Polynomial.evalRingHom x) lam P

theorem bivariateEval_def (P : Polynomial (Polynomial ℝ)) (x lam : ℝ) :
    bivariateEval P x lam = Polynomial.eval₂ (Polynomial.evalRingHom x) lam P :=
  rfl

@[simp]
theorem bivariateEvalRingHom_apply (P : Polynomial (Polynomial ℝ)) (x lam : ℝ) :
    bivariateEvalRingHom x lam P = bivariateEval P x lam :=
  rfl

@[simp]
theorem bivariateEval_zero (x lam : ℝ) : bivariateEval 0 x lam = 0 := by
  simp [bivariateEval]

@[simp]
theorem bivariateEval_one (x lam : ℝ) : bivariateEval 1 x lam = 1 := by
  simp [bivariateEval]

@[simp]
theorem bivariateEval_C (p : Polynomial ℝ) (x lam : ℝ) :
    bivariateEval (Polynomial.C p) x lam = p.eval x := by
  simp [bivariateEval]

@[simp]
theorem bivariateEval_X (x lam : ℝ) : bivariateEval Polynomial.X x lam = lam := by
  simp [bivariateEval]

@[simp]
theorem bivariateEval_add (P Q : Polynomial (Polynomial ℝ)) (x lam : ℝ) :
    bivariateEval (P + Q) x lam = bivariateEval P x lam + bivariateEval Q x lam := by
  simp [bivariateEval]

@[simp]
theorem bivariateEval_sub (P Q : Polynomial (Polynomial ℝ)) (x lam : ℝ) :
    bivariateEval (P - Q) x lam = bivariateEval P x lam - bivariateEval Q x lam := by
  simp [bivariateEval, Polynomial.eval₂_sub]

@[simp]
theorem bivariateEval_neg (P : Polynomial (Polynomial ℝ)) (x lam : ℝ) :
    bivariateEval (-P) x lam = -bivariateEval P x lam := by
  simp [bivariateEval, Polynomial.eval₂_neg]

@[simp]
theorem bivariateEval_mul (P Q : Polynomial (Polynomial ℝ)) (x lam : ℝ) :
    bivariateEval (P * Q) x lam = bivariateEval P x lam * bivariateEval Q x lam := by
  simp [bivariateEval]

@[simp]
theorem bivariateEval_pow (P : Polynomial (Polynomial ℝ)) (n : ℕ) (x lam : ℝ) :
    bivariateEval (P ^ n) x lam = bivariateEval P x lam ^ n := by
  simp [bivariateEval, Polynomial.eval₂_pow]

@[simp]
theorem bivariateEval_monomial (n : ℕ) (p : Polynomial ℝ) (x lam : ℝ) :
    bivariateEval (Polynomial.monomial n p) x lam = p.eval x * lam ^ n := by
  simp [bivariateEval, Polynomial.eval₂_monomial]

theorem bivariateEval_eq_sum (P : Polynomial (Polynomial ℝ)) (x lam : ℝ) :
    bivariateEval P x lam = ∑ j ∈ P.support, (P.coeff j).eval x * lam ^ j := by
  rw [bivariateEval, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rfl

/-- Leading-term decomposition `P(x, λ) = λ ^ m * q(x) + r(x, λ)` where `m = P.natDegree`,
`q = P.leadingCoeff`, and `r = P.eraseLead`. -/
theorem bivariateEval_eq_add_eraseLead (P : Polynomial (Polynomial ℝ)) (x lam : ℝ) :
    bivariateEval P x lam =
      lam ^ P.natDegree * P.leadingCoeff.eval x + bivariateEval P.eraseLead x lam := by
  conv_lhs => rw [← P.eraseLead_add_monomial_natDegree_leadingCoeff]
  rw [bivariateEval_add, bivariateEval_monomial, add_comm, mul_comm]

/-- Ring equivalence between `MvPolynomial (Fin 2) ℝ` (with variable `0` representing `λ` and
variable `1` representing `x`) and `Polynomial (Polynomial ℝ)` (outer variable `λ`, inner
coefficients in `x`). -/
def mvPolyFinTwoEquivPolyPoly : MvPolynomial (Fin 2) ℝ ≃+* Polynomial (Polynomial ℝ) :=
  ((MvPolynomial.finSuccEquiv ℝ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)))).toRingEquiv

@[simp]
theorem mvPolyFinTwoEquivPolyPoly_C (r : ℝ) :
    mvPolyFinTwoEquivPolyPoly (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
  change ((MvPolynomial.finSuccEquiv ℝ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)))) (MvPolynomial.C r) = _
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl

@[simp]
theorem mvPolyFinTwoEquivPolyPoly_X_zero :
    mvPolyFinTwoEquivPolyPoly (MvPolynomial.X 0) = Polynomial.X := by
  simp [mvPolyFinTwoEquivPolyPoly, MvPolynomial.finSuccEquiv_X_zero]

@[simp]
theorem mvPolyFinTwoEquivPolyPoly_X_one :
    mvPolyFinTwoEquivPolyPoly (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X (0 : Fin 1).succ)) =
    Polynomial.C Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  simp [MvPolynomial.uniqueAlgEquiv_apply]

@[simp]
theorem mvPolyFinTwoEquivPolyPoly_symm_C_C (r : ℝ) :
    mvPolyFinTwoEquivPolyPoly.symm (Polynomial.C (Polynomial.C r)) = MvPolynomial.C r := by
  rw [← mvPolyFinTwoEquivPolyPoly_C, RingEquiv.symm_apply_apply]

@[simp]
theorem mvPolyFinTwoEquivPolyPoly_symm_X :
    mvPolyFinTwoEquivPolyPoly.symm Polynomial.X = MvPolynomial.X 0 := by
  rw [← mvPolyFinTwoEquivPolyPoly_X_zero, RingEquiv.symm_apply_apply]

@[simp]
theorem mvPolyFinTwoEquivPolyPoly_symm_C_X :
    mvPolyFinTwoEquivPolyPoly.symm (Polynomial.C Polynomial.X) = MvPolynomial.X 1 := by
  rw [← mvPolyFinTwoEquivPolyPoly_X_one, RingEquiv.symm_apply_apply]

@[simp]
theorem bivariateEval_mvPolyFinTwoEquivPolyPoly (P : MvPolynomial (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    bivariateEval (mvPolyFinTwoEquivPolyPoly P) (v 1) (v 0) = MvPolynomial.eval v P := by
  change (bivariateEvalRingHom (v 1) (v 0)).comp mvPolyFinTwoEquivPolyPoly.toRingHom P =
    MvPolynomial.eval v P
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro i
    rcases i with ⟨_ | _ | i, hi⟩
    · simp
    · simp
    · omega

@[simp]
theorem eval_mvPolyFinTwoEquivPolyPoly_symm
    (P : Polynomial (Polynomial ℝ)) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (mvPolyFinTwoEquivPolyPoly.symm P) = bivariateEval P (v 1) (v 0) := by
  rw [← bivariateEval_mvPolyFinTwoEquivPolyPoly, RingEquiv.apply_symm_apply]

/-! ### Asymptotic limit existence and leading-coefficient root property -/

private lemma exists_real_between_ereal {a b : EReal} (hab : a < b) :
    ∃ r : ℝ, a < (r : EReal) ∧ (r : EReal) < b := by
  obtain ⟨z, haz, hzb⟩ := exists_between hab
  have hz_top : z ≠ ⊤ := ne_of_lt (hzb.trans_le le_top)
  have hz_bot : z ≠ ⊥ := ne_of_gt (bot_le.trans_lt haz)
  lift z to ℝ using ⟨hz_top, hz_bot⟩
  exact ⟨z, haz, hzb⟩

private lemma tendsto_eraseLead_div_pow_atTop
    {α : Type*} {l : Filter α} (P : Polynomial (Polynomial ℝ)) {y lam : α → ℝ} {L : ℝ}
    (hy : Filter.Tendsto y l (nhds L)) (hlam : Filter.Tendsto lam l Filter.atTop) :
    Filter.Tendsto (fun a ↦ bivariateEval P.eraseLead (y a) (lam a) / (lam a) ^ P.natDegree)
      l (nhds 0) := by
  simp_rw [bivariateEval_eq_sum, Finset.sum_div]
  rw [← Finset.sum_const_zero (s := P.eraseLead.support)]
  refine tendsto_finsetSum P.eraseLead.support fun j hj ↦ ?_
  have hj_lt : j < P.natDegree := Polynomial.lt_natDegree_of_mem_eraseLead_support hj
  have hsub_ne : P.natDegree - j ≠ 0 := Nat.sub_ne_zero_of_lt hj_lt
  have hy_eval : Filter.Tendsto (fun a ↦ (P.eraseLead.coeff j).eval (y a)) l
      (nhds ((P.eraseLead.coeff j).eval L)) :=
    ((P.eraseLead.coeff j).continuous.tendsto L).comp hy
  have hlam_inv : Filter.Tendsto (fun a ↦ ((lam a) ^ (P.natDegree - j))⁻¹) l (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hsub_ne).comp hlam)
  have hprod : Filter.Tendsto
      (fun a ↦ (P.eraseLead.coeff j).eval (y a) * ((lam a) ^ (P.natDegree - j))⁻¹)
      l (nhds 0) := by
    simpa using hy_eval.mul hlam_inv
  refine hprod.congr' ?_
  filter_upwards [hlam (Filter.Ioi_mem_atTop 0)] with a ha
  have ha_ne : lam a ≠ 0 := ne_of_gt ha
  have hpow : (lam a) ^ P.natDegree = (lam a) ^ j * (lam a) ^ (P.natDegree - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hj_lt)]
  rw [hpow]
  field_simp

private lemma leadingCoeff_eval_eq_zero_of_tendsto_along
    {α : Type*} {l : Filter α} [l.NeBot]
    {P : Polynomial (Polynomial ℝ)} {y lam : α → ℝ} {L : ℝ}
    (hy : Filter.Tendsto y l (nhds L))
    (hlam : Filter.Tendsto lam l Filter.atTop)
    (hroot : ∀ᶠ a in l, bivariateEval P (y a) (lam a) = 0) :
    P.leadingCoeff.eval L = 0 := by
  have hq_tendsto :
      Filter.Tendsto (fun a ↦ P.leadingCoeff.eval (y a)) l (nhds (P.leadingCoeff.eval L)) :=
    (P.leadingCoeff.continuous.tendsto L).comp hy
  by_cases hdeg : P.natDegree = 0
  · have hP_eq : P = Polynomial.C P.leadingCoeff := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      rw [Polynomial.leadingCoeff, hdeg]
    have hzero : Filter.Tendsto (fun a ↦ P.leadingCoeff.eval (y a)) l (nhds 0) := by
      refine tendsto_const_nhds.congr' (hroot.mono fun a ha ↦ ?_)
      rw [hP_eq, bivariateEval_C] at ha
      exact ha.symm
    exact tendsto_nhds_unique hq_tendsto hzero
  · have h_neg : Filter.Tendsto
        (fun a ↦ -(bivariateEval P.eraseLead (y a) (lam a) / (lam a) ^ P.natDegree)) l
        (nhds 0) := by
      simpa using (tendsto_eraseLead_div_pow_atTop P hy hlam).neg
    have h_eq : ∀ᶠ a in l,
        -(bivariateEval P.eraseLead (y a) (lam a) / (lam a) ^ P.natDegree) =
          P.leadingCoeff.eval (y a) := by
      filter_upwards [hroot, hlam (Filter.Ioi_mem_atTop 0)] with a ha hpos
      have hpow : (lam a) ^ P.natDegree ≠ 0 := pow_ne_zero _ (ne_of_gt hpos)
      rw [bivariateEval_eq_add_eraseLead] at ha
      field_simp
      linarith
    exact tendsto_nhds_unique hq_tendsto (h_neg.congr' h_eq)

/-- If `x : ℝ → ℝ` is continuous on `(lam₀, ∞)` and satisfies `P(x(λ), λ) = 0` for all
`λ > lam₀` where `P` is a nonzero bivariate polynomial, then `x(λ)` converges in `EReal`
(`[-∞, ∞]`) as `λ → ∞`. -/
theorem tendsto_ereal_of_continuousOn_poly_eq_zero
    {P : Polynomial (Polynomial ℝ)} (hP : P ≠ 0) {lam₀ : ℝ} {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Set.Ioi lam₀))
    (hx_root : ∀ lam > lam₀, bivariateEval P (x lam) lam = 0) :
    ∃ L : EReal, Filter.Tendsto (fun lam ↦ (x lam : EReal)) Filter.atTop (nhds L) := by
  let f : ℝ → EReal := fun lam ↦ (x lam : EReal)
  have hle : Filter.liminf f Filter.atTop ≤ Filter.limsup f Filter.atTop :=
    Filter.liminf_le_limsup
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact ⟨Filter.liminf f Filter.atTop, tendsto_of_liminf_eq_limsup rfl heq.symm⟩
  · exfalso
    obtain ⟨r₁, har₁, hr₁b⟩ := exists_real_between_ereal hlt
    obtain ⟨r₂, hr₁₂, hr₂b⟩ := exists_real_between_ereal hr₁b
    have hr₁₂_real : r₁ < r₂ := EReal.coe_lt_coe_iff.1 hr₁₂
    have hsub : Set.Ioo r₁ r₂ ⊆ (P.leadingCoeff.roots.toFinset : Set ℝ) := by
      intro c ⟨hc1, hc2⟩
      have hac : Filter.liminf f Filter.atTop < (c : EReal) :=
        har₁.trans (EReal.coe_lt_coe_iff.2 hc1)
      have hcb : (c : EReal) < Filter.limsup f Filter.atTop :=
        (EReal.coe_lt_coe_iff.2 hc2).trans hr₂b
      have hfreq_lt : ∃ᶠ lam in Filter.atTop, x lam < c := by
        simpa [f] using Filter.frequently_lt_of_liminf_lt (h := hac)
      have hfreq_gt : ∃ᶠ lam in Filter.atTop, c < x lam := by
        simpa [f] using Filter.frequently_lt_of_lt_limsup (h := hcb)
      have h_exists : ∀ N : ℝ, ∃ lam > max lam₀ N, x lam = c := by
        intro N
        obtain ⟨lam₁, hlam₁_ge, hlam₁_lt⟩ :=
          Filter.frequently_atTop.1 hfreq_lt (max lam₀ N + 1)
        obtain ⟨lam₂, hlam₂_ge, hlam₂_gt⟩ :=
          Filter.frequently_atTop.1 hfreq_gt (max lam₀ N + 1)
        have hIcc_sub : Set.uIcc lam₁ lam₂ ⊆ Set.Ioi lam₀ := by
          intro t ht
          have hm : max lam₀ N + 1 ≤ min lam₁ lam₂ := le_min hlam₁_ge hlam₂_ge
          have hlt_t : lam₀ < t := by
            have h1 : lam₀ ≤ max lam₀ N := le_max_left _ _
            have h2 : min lam₁ lam₂ ≤ t := ht.1
            linarith
          exact hlt_t
        have hc_mem : c ∈ Set.uIcc (x lam₁) (x lam₂) :=
          ⟨min_le_of_left_le hlam₁_lt.le, le_max_of_le_right hlam₂_gt.le⟩
        obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
          intermediate_value_uIcc (hx_cont.mono hIcc_sub) hc_mem
        have hlam_gt : max lam₀ N < lam := by
          have hm : max lam₀ N + 1 ≤ min lam₁ lam₂ := le_min hlam₁_ge hlam₂_ge
          have h1 : min lam₁ lam₂ ≤ lam := hlam_mem.1
          linarith
        exact ⟨lam, hlam_gt, hlam_eq⟩
      choose u hu_gt hu_eq using h_exists
      have hu_tendsto : Filter.Tendsto u Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨Nat.ceil b, fun k hk ↦ ?_⟩
        have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
        have h2 : (Nat.ceil b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h3 : (k : ℝ) ≤ max lam₀ (k : ℝ) := le_max_right _ _
        have h4 : max lam₀ (k : ℝ) < u k := hu_gt k
        linarith
      have hy_tendsto : Filter.Tendsto (fun k ↦ x (u k)) Filter.atTop (nhds c) := by
        simp [hu_eq]
      have hroot_u : ∀ᶠ k in Filter.atTop, bivariateEval P (x (u k)) (u k) = 0 :=
        Eventually.of_forall fun k ↦
          hx_root (u k) (lt_of_le_of_lt (le_max_left _ _) (hu_gt k))
      have hqc : P.leadingCoeff.eval c = 0 :=
        leadingCoeff_eval_eq_zero_of_tendsto_along hy_tendsto hu_tendsto hroot_u
      exact Multiset.mem_toFinset.2
        ((Polynomial.mem_roots (Polynomial.leadingCoeff_ne_zero.2 hP)).2 hqc)
    have hfin : (Set.Ioo r₁ r₂).Finite :=
      (Finset.finite_toSet P.leadingCoeff.roots.toFinset).subset hsub
    exact (Set.Ioo_infinite hr₁₂_real) hfin

/-- Real limit trichotomy: under the hypotheses of `tendsto_ereal_of_continuousOn_poly_eq_zero`,
`x(λ)` converges to a finite real limit `L : ℝ`, diverges to `+∞`, or diverges to `-∞`. -/
theorem tendsto_real_or_atTop_or_atBot_of_continuousOn_poly_eq_zero
    {P : Polynomial (Polynomial ℝ)} (hP : P ≠ 0) {lam₀ : ℝ} {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Set.Ioi lam₀))
    (hx_root : ∀ lam > lam₀, bivariateEval P (x lam) lam = 0) :
    (∃ L : ℝ, Filter.Tendsto x Filter.atTop (nhds L)) ∨
      Filter.Tendsto x Filter.atTop Filter.atTop ∨
      Filter.Tendsto x Filter.atTop Filter.atBot := by
  obtain ⟨L, hL⟩ := tendsto_ereal_of_continuousOn_poly_eq_zero hP hx_cont hx_root
  cases L with
  | bot =>
    refine Or.inr (Or.inr (Filter.tendsto_atBot.2 fun y ↦ ?_))
    exact (EReal.tendsto_nhds_bot_iff_real.1 hL y).mono fun _ h ↦
      le_of_lt (EReal.coe_lt_coe_iff.1 h)
  | coe r =>
    exact Or.inl ⟨r, EReal.tendsto_coe.1 hL⟩
  | top =>
    refine Or.inr (Or.inl (Filter.tendsto_atTop.2 fun y ↦ ?_))
    exact (EReal.tendsto_nhds_top_iff_real.1 hL y).mono fun _ h ↦
      le_of_lt (EReal.coe_lt_coe_iff.1 h)

/-- Any finite real limit `L : ℝ` as `λ → ∞` of a solution curve `P(x(λ), λ) = 0` is a root of
the leading coefficient `P.leadingCoeff` with respect to `λ`. -/
theorem leadingCoeff_eval_eq_zero_of_tendsto
    {P : Polynomial (Polynomial ℝ)} {lam₀ : ℝ} {x : ℝ → ℝ} {L : ℝ}
    (hx_root : ∀ lam > lam₀, bivariateEval P (x lam) lam = 0)
    (hL : Filter.Tendsto x Filter.atTop (nhds L)) :
    P.leadingCoeff.eval L = 0 :=
  leadingCoeff_eval_eq_zero_of_tendsto_along hL tendsto_id
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ hx_root lam hlam)

/-! ### Root trichotomies and eventual constancy -/

private lemma not_tendsto_atBot_of_eventually_nonneg
    {x : ℝ → ℝ} (hnonneg : ∀ᶠ lam in Filter.atTop, 0 ≤ x lam)
    (hbot : Filter.Tendsto x Filter.atTop Filter.atBot) : False := by
  obtain ⟨lam, h1, h2⟩ := (hnonneg.and (Filter.tendsto_atBot.1 hbot (-1))).exists
  linarith

/-- If `x(λ)` is eventually nonnegative and the leading coefficient `P.leadingCoeff` has no
nonnegative real roots, then `x(λ) → +∞` as `λ → ∞`. -/
theorem tendsto_atTop_of_nonneg_of_forall_nonneg_ne_zero
    {P : Polynomial (Polynomial ℝ)} (hP : P ≠ 0) {lam₀ : ℝ} {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Set.Ioi lam₀))
    (hx_root : ∀ lam > lam₀, bivariateEval P (x lam) lam = 0)
    (hnonneg : ∀ᶠ lam in Filter.atTop, 0 ≤ x lam)
    (hq : ∀ r : ℝ, 0 ≤ r → P.leadingCoeff.eval r ≠ 0) :
    Filter.Tendsto x Filter.atTop Filter.atTop := by
  rcases tendsto_real_or_atTop_or_atBot_of_continuousOn_poly_eq_zero hP hx_cont hx_root with
    ⟨L, hL⟩ | htop | hbot
  · have hL_nonneg : 0 ≤ L := ge_of_tendsto hL hnonneg
    exact False.elim (hq L hL_nonneg (leadingCoeff_eval_eq_zero_of_tendsto hx_root hL))
  · exact htop
  · exact False.elim (not_tendsto_atBot_of_eventually_nonneg hnonneg hbot)

/-- If `x(λ)` is eventually nonnegative and `0` is not a root of `P.leadingCoeff`, then either
`x(λ)` converges to a strictly positive real limit `L > 0` or `x(λ) → +∞` as `λ → ∞`. -/
theorem tendsto_atTop_or_pos_of_nonneg_of_eval_zero_ne_zero
    {P : Polynomial (Polynomial ℝ)} (hP : P ≠ 0) {lam₀ : ℝ} {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Set.Ioi lam₀))
    (hx_root : ∀ lam > lam₀, bivariateEval P (x lam) lam = 0)
    (hnonneg : ∀ᶠ lam in Filter.atTop, 0 ≤ x lam)
    (hq0 : P.leadingCoeff.eval 0 ≠ 0) :
    (∃ L : ℝ, 0 < L ∧ Filter.Tendsto x Filter.atTop (nhds L)) ∨
      Filter.Tendsto x Filter.atTop Filter.atTop := by
  rcases tendsto_real_or_atTop_or_atBot_of_continuousOn_poly_eq_zero hP hx_cont hx_root with
    ⟨L, hL⟩ | htop | hbot
  · have hL_nonneg : 0 ≤ L := ge_of_tendsto hL hnonneg
    have hqL : P.leadingCoeff.eval L = 0 := leadingCoeff_eval_eq_zero_of_tendsto hx_root hL
    have hL_ne : L ≠ 0 := by
      rintro rfl
      exact hq0 hqL
    exact Or.inl ⟨L, lt_of_le_of_ne hL_nonneg hL_ne.symm, hL⟩
  · exact Or.inr htop
  · exact False.elim (not_tendsto_atBot_of_eventually_nonneg hnonneg hbot)

/-- If `x(λ)` is eventually bounded between `0` and `B`, then `x(λ)` converges to a finite
nonnegative root `L` of `P.leadingCoeff`. -/
theorem tendsto_real_of_eventually_nonneg_of_eventually_le
    {P : Polynomial (Polynomial ℝ)} (hP : P ≠ 0) {lam₀ : ℝ} {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Set.Ioi lam₀))
    (hx_root : ∀ lam > lam₀, bivariateEval P (x lam) lam = 0)
    (hnonneg : ∀ᶠ lam in Filter.atTop, 0 ≤ x lam)
    {B : ℝ} (hle : ∀ᶠ lam in Filter.atTop, x lam ≤ B) :
    ∃ L : ℝ, 0 ≤ L ∧ P.leadingCoeff.eval L = 0 ∧
      Filter.Tendsto x Filter.atTop (nhds L) := by
  rcases tendsto_real_or_atTop_or_atBot_of_continuousOn_poly_eq_zero hP hx_cont hx_root with
    ⟨L, hL⟩ | htop | hbot
  · exact ⟨L, ge_of_tendsto hL hnonneg, leadingCoeff_eval_eq_zero_of_tendsto hx_root hL, hL⟩
  · exfalso
    obtain ⟨lam, h1, h2⟩ := (hle.and (Filter.tendsto_atTop.1 htop (B + 1))).exists
    linarith
  · exact False.elim (not_tendsto_atBot_of_eventually_nonneg hnonneg hbot)

/-- When `P` has degree `0` in `λ`, any continuous solution curve `x(λ)` on `(lam₀, ∞)` is
constant and equal to a real root of `P.leadingCoeff`. -/
theorem eventually_eq_const_of_natDegree_eq_zero
    {P : Polynomial (Polynomial ℝ)} (hP : P ≠ 0) (hdeg : P.natDegree = 0)
    {lam₀ : ℝ} {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Set.Ioi lam₀))
    (hx_root : ∀ lam > lam₀, bivariateEval P (x lam) lam = 0) :
    ∃ c : ℝ, P.leadingCoeff.eval c = 0 ∧ ∀ lam > lam₀, x lam = c := by
  have hP_eq : P = Polynomial.C P.leadingCoeff := by
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    rw [Polynomial.leadingCoeff, hdeg]
  have hq_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP
  have himg_sub : x '' Set.Ioi lam₀ ⊆ (P.leadingCoeff.roots.toFinset : Set ℝ) := by
    rintro _ ⟨lam, hlam, rfl⟩
    have hzero : P.leadingCoeff.eval (x lam) = 0 := by
      have h := hx_root lam hlam
      rw [hP_eq, bivariateEval_C] at h
      exact h
    exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq_ne).2 hzero)
  have hS_fin : (x '' Set.Ioi lam₀).Finite :=
    (Finset.finite_toSet P.leadingCoeff.roots.toFinset).subset himg_sub
  have hS_pre : IsPreconnected (x '' Set.Ioi lam₀) :=
    isPreconnected_Ioi.image x hx_cont
  let c : ℝ := x (lam₀ + 1)
  have hc_mem : c ∈ x '' Set.Ioi lam₀ := ⟨lam₀ + 1, lt_add_one lam₀, rfl⟩
  have hqc : P.leadingCoeff.eval c = 0 := by
    have h := hx_root (lam₀ + 1) (lt_add_one lam₀)
    rw [hP_eq, bivariateEval_C] at h
    exact h
  refine ⟨c, hqc, fun lam hlam ↦ ?_⟩
  by_contra hne
  have hy_mem : x lam ∈ x '' Set.Ioi lam₀ := ⟨lam, hlam, rfl⟩
  have hsub_union : x '' Set.Ioi lam₀ ⊆ ({c} : Set ℝ) ∪ ((x '' Set.Ioi lam₀) \ {c}) := by
    intro z hz
    by_cases hzc : z = c
    · exact Or.inl hzc
    · exact Or.inr ⟨hz, hzc⟩
  obtain ⟨z, _, hzc, _, hzn⟩ :=
    isPreconnected_closed_iff.1 hS_pre {c} ((x '' Set.Ioi lam₀) \ {c})
      isClosed_singleton hS_fin.sdiff.isClosed hsub_union
      ⟨c, hc_mem, rfl⟩ ⟨x lam, hy_mem, hy_mem, hne⟩
  exact hzn hzc

/-- When `P` has degree `0` in `λ`, `x(λ)` is eventually nonnegative, and `0` is not a root of
`P.leadingCoeff`, `x(λ)` is constant on `(lam₀, ∞)` and equal to a strictly positive root of
`P.leadingCoeff`. -/
theorem eventually_eq_pos_const_of_natDegree_eq_zero
    {P : Polynomial (Polynomial ℝ)} (hP : P ≠ 0) (hdeg : P.natDegree = 0)
    {lam₀ : ℝ} {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Set.Ioi lam₀))
    (hx_root : ∀ lam > lam₀, bivariateEval P (x lam) lam = 0)
    (hnonneg : ∀ᶠ lam in Filter.atTop, 0 ≤ x lam)
    (hq0 : P.leadingCoeff.eval 0 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ P.leadingCoeff.eval c = 0 ∧ ∀ lam > lam₀, x lam = c := by
  obtain ⟨c, hqc, hconst⟩ :=
    eventually_eq_const_of_natDegree_eq_zero hP hdeg hx_cont hx_root
  obtain ⟨lam, hlam_gt, hlam_nonneg⟩ :=
    ((Filter.eventually_gt_atTop lam₀).and hnonneg).exists
  have hc_nonneg : 0 ≤ c := hconst lam hlam_gt ▸ hlam_nonneg
  have hc_ne : c ≠ 0 := by
    rintro rfl
    exact hq0 hqc
  exact ⟨c, lt_of_le_of_ne hc_nonneg hc_ne.symm, hqc, hconst⟩

end Papers.arxiv_2505_21900
