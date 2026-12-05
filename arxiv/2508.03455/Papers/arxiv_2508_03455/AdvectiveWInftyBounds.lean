module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2508_03455.AdvectiveStep
public import Papers.arxiv_2508_03455.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Papers.arxiv_2508_03455.BellPolynomials
import Papers.arxiv_2508_03455.PeriodicSobolev

/-!
# Inductive $W^{k,\infty}(\mathbb{T})$ Stability Bounds for the Advective Step

This module proves the higher-order Faà di Bruno jet identities, positive monotone bivariate
polynomial calculus (`IsPosMonoMv`), and inductive $W^{k,\infty}(\mathbb{T})$ stability estimate
for the implicit advective operator $\mathcal{S}_{\Delta t}^{\mathrm{A}}$ in `arXiv:2508.03455v2`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_03455.advectiveHigherDerivRHS`,
  `Papers.arxiv_2508_03455.gamma_mul_iteratedDeriv_eq_rhs_of_le_pred`,
  `Papers.arxiv_2508_03455.abs_advectiveHigherDerivRHS_le`: higher-order implicit differentiation
  algebra and Bell-jet scaling bounds.
* `Papers.arxiv_2508_03455.advectiveWInftyMvPoly`,
  `Papers.arxiv_2508_03455.advectiveWInftyPoly`,
  `Papers.arxiv_2508_03455.advectiveWInftyPoly_pos`,
  `Papers.arxiv_2508_03455.advectiveWInftyPoly_mono`: explicit bivariate polynomial governing the
  inductive $W^{k,\infty}(\mathbb{T})$ growth constant.
* `Papers.arxiv_2508_03455.wInftyNormT_advectiveStep_le`: inductive
  $W^{k,\infty}(\mathbb{T})$ stability estimate for $k \le s - 1$.

## Source correspondence

* Source file: `FSL_main.tex` (`arXiv:2508.03455v2`),
  Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

/-! ### 1. Higher-order Faà di Bruno identities for the implicit advective equation -/

/-- Differentiation of the Faà di Bruno Bell-jet sum $\sum_{k=1}^m G^{(k)}(H) B_{m,k}(H)$. -/
theorem hasDerivAt_sum_bellJet {m : ℕ} (hm : 1 ≤ m) {G H : ℝ → ℝ} {x : ℝ}
    (hH_jets : ∀ j, 1 ≤ j → j ≤ m → HasDerivAt (iteratedDeriv j H) (iteratedDeriv (j + 1) H x) x)
    (hG_jets : ∀ k, 1 ≤ k → k ≤ m → HasDerivAt (fun t ↦ iteratedDeriv k G (H t))
      (iteratedDeriv (k + 1) G (H x) * iteratedDeriv 1 H x) x) :
    HasDerivAt (fun t ↦ ∑ k ∈ Finset.Icc 1 m, iteratedDeriv k G (H t) * bellJet m k H t)
      (∑ k ∈ Finset.Icc 1 (m + 1), iteratedDeriv k G (H x) * bellJet (m + 1) k H x) x := by
  let ξ : ℕ → ℝ := fun j ↦ iteratedDeriv j H x
  have hsum : HasDerivAt
      (fun t ↦ ∑ k ∈ Finset.Icc 1 m, iteratedDeriv k G (H t) * bellJet m k H t)
      (∑ k ∈ Finset.Icc 1 m, ((iteratedDeriv (k + 1) G (H x) * ξ 1) * bellPoly m k ξ +
        iteratedDeriv k G (H x) * bellFormalDeriv m k ξ)) x :=
    HasDerivAt.fun_sum fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have h2 : HasDerivAt (bellJet m k H) (bellFormalDeriv m k ξ) x := by
        rw [bellJet_def]; exact hasDerivAt_bellPoly fun j hj1 _ ↦ hH_jets j hj1 (by omega)
      have hprod := (hG_jets k hk.1 hk.2).mul h2; rwa [bellJet_apply] at hprod
  refine hsum.congr_deriv ?_; rw [Finset.sum_add_distrib]
  have hfirst : ∑ k ∈ Finset.Icc 1 m, (iteratedDeriv (k + 1) G (H x) * ξ 1) * bellPoly m k ξ =
      ∑ k ∈ Finset.Icc 1 (m + 1),
        iteratedDeriv k G (H x) * (if 2 ≤ k then ξ 1 * bellPoly m (k - 1) ξ else 0) := by
    rw [show ∑ k ∈ Finset.Icc 1 m, (iteratedDeriv (k + 1) G (H x) * ξ 1) * bellPoly m k ξ =
        ∑ k ∈ Finset.Icc 2 (m + 1),
          iteratedDeriv k G (H x) * (if 2 ≤ k then ξ 1 * bellPoly m (k - 1) ξ else 0) from
      Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega),
          by rw [Finset.mem_Icc] at hk; omega⟩)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; simp [show 2 ≤ k + 1 by omega, mul_assoc])]
    refine Finset.sum_subset (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) fun k hk hnot ↦ ?_
    rw [Finset.mem_Icc] at hk hnot; simp [show ¬ 2 ≤ k by omega]
  have hsecond : ∑ k ∈ Finset.Icc 1 m, iteratedDeriv k G (H x) * bellFormalDeriv m k ξ =
      ∑ k ∈ Finset.Icc 1 (m + 1), iteratedDeriv k G (H x) * bellFormalDeriv m k ξ := by
    refine Finset.sum_subset (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) fun k hk hnot ↦ ?_
    rw [Finset.mem_Icc] at hk hnot; obtain rfl : k = m + 1 := by omega
    rw [bellFormalDeriv_def, bellIndices_eq_empty_of_lt (Nat.lt_succ_self m), Finset.sum_empty,
      mul_zero]
  rw [hfirst, hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  rw [← mul_add, add_comm, bellFormalDeriv_add_eq_bellPoly_succ hm hk.1 hk.2 ξ, bellJet_apply]

/-- Right-hand side of $\gamma(x) \partial_x^l w(x)$ after isolating the $l$-th derivative of
$w = \mathcal{S}_{\Delta t}^{\mathrm{A}}(v)$. -/
noncomputable def advectiveHigherDerivRHS (dt : ℝ) (f : ℝ → ℝ) (v : UnitAddCircle → ℝ)
    (l : ℕ) (x : ℝ) : ℝ :=
  deriv (periodicLift v) (approxCharLift dt (f ∘ advectiveStep dt f v) x) *
    ((if l = 1 then 1 else 0) - dt * ∑ j ∈ Finset.Icc 2 l,
      iteratedDeriv j f (periodicLift (advectiveStep dt f v) x) *
        bellJet l j (periodicLift (advectiveStep dt f v)) x) +
    ∑ k ∈ Finset.Icc 2 l,
      iteratedDeriv k (periodicLift v) (approxCharLift dt (f ∘ advectiveStep dt f v) x) *
        bellJet l k (approxCharLift dt (f ∘ advectiveStep dt f v)) x

/-- Unfolding identity for `advectiveHigherDerivRHS`. -/
theorem advectiveHigherDerivRHS_def (dt : ℝ) (f : ℝ → ℝ) (v : UnitAddCircle → ℝ) (l : ℕ) :
    advectiveHigherDerivRHS dt f v l = fun x : ℝ ↦
      deriv (periodicLift v) (approxCharLift dt (f ∘ advectiveStep dt f v) x) *
        ((if l = 1 then 1 else 0) - dt * ∑ j ∈ Finset.Icc 2 l,
          iteratedDeriv j f (periodicLift (advectiveStep dt f v) x) *
            bellJet l j (periodicLift (advectiveStep dt f v)) x) +
        ∑ k ∈ Finset.Icc 2 l,
          iteratedDeriv k (periodicLift v) (approxCharLift dt (f ∘ advectiveStep dt f v) x) *
            bellJet l k (approxCharLift dt (f ∘ advectiveStep dt f v)) x := by rfl

/-- Algebraic rearrangement yielding $\gamma(x) \partial_x^l w(x) = \mathrm{RHS}_l(x)$ from
Faà di Bruno jet identities for $w$ and $X$. -/
theorem gamma_mul_iteratedDeriv_eq_rhs_of_jets {dt : ℝ} {f : ℝ → ℝ}
    {v : UnitAddCircle → ℝ} {l : ℕ} (hl : 1 ≤ l) {x : ℝ}
    (hw_jet : iteratedDeriv l (periodicLift (advectiveStep dt f v)) x =
      ∑ k ∈ Finset.Icc 1 l,
        iteratedDeriv k (periodicLift v) (approxCharLift dt (f ∘ advectiveStep dt f v) x) *
          bellJet l k (approxCharLift dt (f ∘ advectiveStep dt f v)) x)
    (hX_jet : iteratedDeriv l (approxCharLift dt (f ∘ advectiveStep dt f v)) x =
      (if l = 1 then 1 else 0) - dt * ∑ j ∈ Finset.Icc 1 l,
        iteratedDeriv j f (periodicLift (advectiveStep dt f v) x) *
          bellJet l j (periodicLift (advectiveStep dt f v)) x) :
    advectiveGamma dt f v x * iteratedDeriv l (periodicLift (advectiveStep dt f v)) x =
      advectiveHigherDerivRHS dt f v l x := by
  have hIcc : Finset.Icc 1 l = insert 1 (Finset.Icc 2 l) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), bellJet_one hl] at hw_jet hX_jet; rw [hX_jet] at hw_jet
  rw [advectiveGamma_def, advectiveHigherDerivRHS]; simp only [iteratedDeriv_one] at hw_jet
  linarith

/-- Formula for $\partial_x^l X_{\Delta t}^1[f \circ w](x)$ when $1 \le l \le s - 1$. -/
theorem iteratedDeriv_approxCharLift_advectiveStep {s l : ℕ} (hs : 2 ≤ s) (hl1 : 1 ≤ l)
    (hls : l ≤ s - 1) {dt : ℝ} (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ}
    (hf : MemWInftyR s f) (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v) (x : ℝ) :
    iteratedDeriv l (approxCharLift dt (f ∘ advectiveStep dt f v)) x =
      (if l = 1 then 1 else 0) - dt * iteratedDeriv l
        (f ∘ periodicLift (advectiveStep dt f v)) x := by
  have hwC := contDiff_of_le_nat l (contDiff_periodicLift_advectiveStep hs hdt0 hf hv hdt) hls
  have hfC := contDiff_of_le_nat l (contDiff_of_memWInftyR (by omega) hf) hls
  have heq : approxCharLift dt (f ∘ advectiveStep dt f v) =
      id - (fun y : ℝ ↦ dt • (f ∘ periodicLift (advectiveStep dt f v)) y) := by
    ext y; simp [approxCharLift_apply, periodicLift_apply, smul_eq_mul, mul_comm]
  rw [heq, iteratedDeriv_sub contDiff_id.contDiffAt ((hfC.comp hwC).const_smul dt).contDiffAt,
    iteratedDeriv_fun_const_smul_field, smul_eq_mul]; congr 1
  rcases eq_or_lt_of_le hl1 with rfl | hgt
  · simp [iteratedDeriv_one]
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
    have hid : iteratedDeriv (k + 2) (id : ℝ → ℝ) = 0 := by
      ext y; rw [show k + 2 = (k + 1) + 1 by omega, iteratedDeriv_succ']
      simp [iteratedDeriv_const]
    simp [hid, show k + 2 ≠ 1 by omega]

/-- Pointwise identity $\gamma(x) \partial_x^l w(x) = \mathrm{RHS}_l(x)$ for $1 \le l \le s - 1$. -/
theorem gamma_mul_iteratedDeriv_eq_rhs_of_le_pred {s l : ℕ} (hs : 2 ≤ s) (hl1 : 1 ≤ l)
    (hls : l ≤ s - 1) {dt : ℝ} (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ}
    (hf : MemWInftyR s f) (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v) (x : ℝ) :
    advectiveGamma dt f v x * iteratedDeriv l (periodicLift (advectiveStep dt f v)) x =
      advectiveHigherDerivRHS dt f v l x := by
  have hwC := contDiff_of_le_nat l (contDiff_periodicLift_advectiveStep hs hdt0 hf hv hdt) hls
  have hfC := contDiff_of_le_nat l (contDiff_of_memWInftyR (by omega) hf) hls
  have hvC := contDiff_of_le_nat l (contDiff_periodicLift_of_memPeriodicHs (by omega) hv) hls
  have hXL_C := contDiff_approxCharLift_advectiveStep hs hls hdt0 hf hv hdt
  refine gamma_mul_iteratedDeriv_eq_rhs_of_jets hl1 ?_ ?_
  · conv_lhs => rw [funext fun y ↦ periodicLift_advectiveStep_eq hs hdt0 hf hv hdt y]
    exact iteratedDeriv_comp_eq_sum_bellJet hl1 hvC hXL_C x
  · rw [iteratedDeriv_approxCharLift_advectiveStep hs hl1 hls hdt0 hf hv hdt x,
      iteratedDeriv_comp_eq_sum_bellJet hl1 hfC hwC x]

/-- For $2 \le j \le m$ and $g \in C^m$, the Bell jet `bellJet m j g` is $C^1$. -/
theorem contDiff_one_bellJet_of_two_le {m j : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (m : ℕ) g)
    (hj2 : 2 ≤ j) (hjm : j ≤ m) : ContDiff ℝ 1 (bellJet m j g) := by
  have hprod : ∀ (S : Finset (Fin m)) (α : Fin m → ℕ), α ∈ bellIndices m j →
      ContDiff ℝ 1 (fun x ↦ ∏ r ∈ S, (iteratedDeriv (r.1 + 1) g x) ^ α r) := by
    classical
    intro S α hα; induction S using Finset.induction_on with
    | empty => simpa using contDiff_const (c := (1 : ℝ))
    | @insert r₀ T hr₀ ih =>
        have hr_cd : ContDiff ℝ 1 (fun x ↦ (iteratedDeriv (r₀.1 + 1) g x) ^ α r₀) := by
          rcases le_or_gt (r₀.1 + 1) (m - j + 1) with hr | hr
          · simpa using (contDiff_iteratedDeriv_nat (m := 1)
              (contDiff_of_le_nat (1 + (r₀.1 + 1)) hg (by omega))).pow (α r₀)
          · simp [apply_eq_zero_of_mem_bellIndices_of_lt hα hr, contDiff_const]
        simpa [Finset.prod_insert hr₀] using hr_cd.mul ih
  rw [show bellJet m j g = fun x ↦ ∑ α ∈ bellIndices m j,
      bellCoeff m α * ∏ r : Fin m, (iteratedDeriv (r.1 + 1) g x) ^ α r by
    ext x; rw [bellJet_apply, bellPoly_def]]
  exact ContDiff.sum fun α hα ↦ contDiff_const.mul (hprod Finset.univ α hα)

/-! ### 2. Positive monotone bivariate polynomials and stability polynomial constructors -/

/-- Predicate asserting that a bivariate polynomial is nonnegative on $\mathbb{R}^2$ and
monotone on $[0, \infty)^2$. -/
def IsPosMonoMv (P : MvPolynomial (Fin 2) ℝ) : Prop :=
  (∀ a b : ℝ, 0 ≤ MvPolynomial.eval ![a, b] P) ∧
    ∀ {a₁ a₂ b₁ b₂ : ℝ}, 0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ →
      MvPolynomial.eval ![a₁, b₁] P ≤ MvPolynomial.eval ![a₂, b₂] P

/-- Nonnegativity projection of `IsPosMonoMv`. -/
theorem IsPosMonoMv.nonneg {P : MvPolynomial (Fin 2) ℝ} (hP : IsPosMonoMv P) (a b : ℝ) :
    0 ≤ MvPolynomial.eval ![a, b] P := by exact hP.1 a b

/-- Monotonicity projection of `IsPosMonoMv` on $[0, \infty)^2$. -/
theorem IsPosMonoMv.mono {P : MvPolynomial (Fin 2) ℝ} (hP : IsPosMonoMv P)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    MvPolynomial.eval ![a₁, b₁] P ≤ MvPolynomial.eval ![a₂, b₂] P := by
  exact hP.2 ha₁ ha hb₁ hb

/-- Nonnegative constants satisfy `IsPosMonoMv`. -/
theorem isPosMonoMv_C (c : ℝ) (hc : 0 ≤ c) : IsPosMonoMv (MvPolynomial.C c) :=
  ⟨fun _ _ ↦ by simp [hc], fun _ _ _ _ ↦ by simp⟩

/-- Closure of `IsPosMonoMv` under addition. -/
theorem isPosMonoMv_add {P Q : MvPolynomial (Fin 2) ℝ} (hP : IsPosMonoMv P)
    (hQ : IsPosMonoMv Q) : IsPosMonoMv (P + Q) :=
  ⟨fun a b ↦ by simpa using add_nonneg (hP.1 a b) (hQ.1 a b),
    fun ha₁ ha hb₁ hb ↦ by simpa using add_le_add (hP.2 ha₁ ha hb₁ hb) (hQ.2 ha₁ ha hb₁ hb)⟩

/-- Closure of `IsPosMonoMv` under multiplication. -/
theorem isPosMonoMv_mul {P Q : MvPolynomial (Fin 2) ℝ} (hP : IsPosMonoMv P)
    (hQ : IsPosMonoMv Q) : IsPosMonoMv (P * Q) :=
  ⟨fun a b ↦ by simpa using mul_nonneg (hP.1 a b) (hQ.1 a b), fun {a₁ _ b₁ _} ha₁ ha hb₁ hb ↦ by
    simpa using mul_le_mul (hP.2 ha₁ ha hb₁ hb) (hQ.2 ha₁ ha hb₁ hb) (hQ.1 a₁ b₁) (hP.1 _ _)⟩

/-- Closure of `IsPosMonoMv` under natural-number powers. -/
theorem isPosMonoMv_pow {P : MvPolynomial (Fin 2) ℝ} (hP : IsPosMonoMv P) (n : ℕ) :
    IsPosMonoMv (P ^ n) :=
  ⟨fun a b ↦ by simpa using pow_nonneg (hP.1 a b) n, fun {a₁ _ b₁ _} ha₁ ha hb₁ hb ↦ by
    simpa using pow_le_pow_left₀ (hP.1 a₁ b₁) (hP.2 ha₁ ha hb₁ hb) n⟩

/-- Closure of `IsPosMonoMv` under finite sums. -/
theorem isPosMonoMv_sum {ι : Type*} (S : Finset ι) (F : ι → MvPolynomial (Fin 2) ℝ)
    (hF : ∀ i ∈ S, IsPosMonoMv (F i)) : IsPosMonoMv (∑ i ∈ S, F i) :=
  ⟨fun a b ↦ by simpa using Finset.sum_nonneg fun i hi ↦ (hF i hi).1 a b, fun ha₁ ha hb₁ hb ↦ by
    simpa using Finset.sum_le_sum fun i hi ↦ (hF i hi).2 ha₁ ha hb₁ hb⟩

private theorem le_one_add_sq (x : ℝ) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]

/-- `IsPosMonoMv` witness for $1 + X_0^2$. -/
theorem isPosMonoMv_sq0 : IsPosMonoMv (1 + (MvPolynomial.X 0) ^ 2) :=
  isPosMonoMv_add (by simpa using isPosMonoMv_C 1 zero_le_one)
    ⟨fun a _ ↦ by simp [sq_nonneg], fun ha₁ ha _ _ ↦ by simpa using pow_le_pow_left₀ ha₁ ha 2⟩

/-- `IsPosMonoMv` witness for $1 + (c X_1)^2$ when $0 \le c$. -/
theorem isPosMonoMv_sq1 (c : ℝ) (hc : 0 ≤ c) :
    IsPosMonoMv (1 + (MvPolynomial.C c * MvPolynomial.X 1) ^ 2) :=
  isPosMonoMv_add (by simpa using isPosMonoMv_C 1 zero_le_one) ⟨fun _ _ ↦ by simp [sq_nonneg],
    fun _ _ hb₁ hb ↦ by
      simpa using pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb hc) 2⟩

/-- Multivariate polynomial factor corresponding to `advB1`. -/
noncomputable def bellOneMv (l : ℕ) (Rf Mw : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  Rf * ∑ j ∈ Finset.Icc 2 l, MvPolynomial.C (bellPoly l j (fun _ ↦ 1)) * Mw ^ j

/-- Unfolding identity for `bellOneMv`. -/
theorem bellOneMv_def (l : ℕ) (Rf Mw : MvPolynomial (Fin 2) ℝ) :
    bellOneMv l Rf Mw =
      Rf * ∑ j ∈ Finset.Icc 2 l, MvPolynomial.C (bellPoly l j (fun _ ↦ 1)) * Mw ^ j := by rfl

/-- Multivariate polynomial factor corresponding to `advBmid`. -/
noncomputable def bellMidMv (l k : ℕ) (Rf Mw : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (bellPoly l k (fun _ ↦ 1)) * (1 + Rf * ∑ r ∈ Finset.Icc 1 (l - 1),
    ∑ j ∈ Finset.Icc 1 r, MvPolynomial.C (bellPoly r j (fun _ ↦ 1)) * Mw ^ j) ^ k

/-- Unfolding identity for `bellMidMv`. -/
theorem bellMidMv_def (l k : ℕ) (Rf Mw : MvPolynomial (Fin 2) ℝ) :
    bellMidMv l k Rf Mw =
      MvPolynomial.C (bellPoly l k (fun _ ↦ 1)) * (1 + Rf * ∑ r ∈ Finset.Icc 1 (l - 1),
        ∑ j ∈ Finset.Icc 1 r, MvPolynomial.C (bellPoly r j (fun _ ↦ 1)) * Mw ^ j) ^ k := by rfl

/-- Multivariate polynomial factor corresponding to `advBtop`. -/
noncomputable def bellTopMv (l : ℕ) (Rf Mw : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C ((2 : ℝ) ^ l) * (1 + Rf * Mw) ^ l

/-- Unfolding identity for `bellTopMv`. -/
theorem bellTopMv_def (l : ℕ) (Rf Mw : MvPolynomial (Fin 2) ℝ) :
    bellTopMv l Rf Mw = MvPolynomial.C ((2 : ℝ) ^ l) * (1 + Rf * Mw) ^ l := by rfl

/-- Auxiliary recursive bivariate polynomial builder for $W^{k,\infty}$ stability bounds. -/
noncomputable def advectiveWInftyMvAux :
    ℕ → MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℝ
  | 0, _, _ => 1
  | 1, Rf, Rv => 1 + MvPolynomial.C (3 / 2 : ℝ) * Rf * Rv
  | m + 2, Rf, Rv =>
      let P := advectiveWInftyMvAux (m + 1) Rf Rv; let Mw := (1 + P) * Rv
      let Q := bellOneMv (m + 2) Rf Mw +
        (∑ k ∈ Finset.Icc 2 (m + 1), bellMidMv (m + 2) k Rf Mw) + bellTopMv (m + 2) Rf Mw
      let G := MvPolynomial.C (3 / 2 : ℝ) * Rf * Rv
      P + G + Q + G * Q

private theorem isPosMonoMv_bellPieces (l : ℕ) {Rf Mw : MvPolynomial (Fin 2) ℝ}
    (hRf : IsPosMonoMv Rf) (hMw : IsPosMonoMv Mw) :
    IsPosMonoMv (bellOneMv l Rf Mw) ∧
      (∀ k, IsPosMonoMv (bellMidMv l k Rf Mw)) ∧ IsPosMonoMv (bellTopMv l Rf Mw) :=
  ⟨isPosMonoMv_mul hRf <| isPosMonoMv_sum _ _ fun j _ ↦
    isPosMonoMv_mul (isPosMonoMv_C _ (bellPoly_const_nonneg l j zero_le_one))
      (isPosMonoMv_pow hMw j),
   fun k ↦ isPosMonoMv_mul (isPosMonoMv_C _ (bellPoly_const_nonneg l k zero_le_one)) <|
    isPosMonoMv_pow (isPosMonoMv_add (by simpa using isPosMonoMv_C 1 zero_le_one) <|
      isPosMonoMv_mul hRf <| isPosMonoMv_sum _ _ fun r _ ↦ isPosMonoMv_sum _ _ fun j _ ↦
        isPosMonoMv_mul (isPosMonoMv_C _ (bellPoly_const_nonneg r j zero_le_one))
          (isPosMonoMv_pow hMw j)) k,
   isPosMonoMv_mul (isPosMonoMv_C _ (by positivity))
    (isPosMonoMv_pow (isPosMonoMv_add (by simpa using isPosMonoMv_C 1 zero_le_one)
      (isPosMonoMv_mul hRf hMw)) l)⟩

private theorem isPosMonoMv_advectiveWInftyMvAux (k : ℕ) {Rf Rv : MvPolynomial (Fin 2) ℝ}
    (hRf : IsPosMonoMv Rf) (hRv : IsPosMonoMv Rv) :
    IsPosMonoMv (advectiveWInftyMvAux k Rf Rv) ∧
      ∀ a b : ℝ, 1 ≤ MvPolynomial.eval ![a, b] (advectiveWInftyMvAux k Rf Rv) := by
  have h1 : IsPosMonoMv 1 := by simpa using isPosMonoMv_C 1 zero_le_one
  induction k with
  | zero => exact ⟨h1, fun _ _ ↦ by simp [advectiveWInftyMvAux]⟩
  | succ n ih =>
      rcases n with _ | m
      · have hG := isPosMonoMv_mul (isPosMonoMv_mul (isPosMonoMv_C (3 / 2) (by norm_num)) hRf) hRv
        exact ⟨isPosMonoMv_add h1 hG, fun a b ↦ by
          simp only [advectiveWInftyMvAux, map_add, map_one]; linarith [hG.1 a b]⟩
      · obtain ⟨hP, hP1⟩ := ih
        obtain ⟨hb1, hbmid, hbtop⟩ := isPosMonoMv_bellPieces (m + 2) hRf
          (isPosMonoMv_mul (isPosMonoMv_add h1 hP) hRv)
        have hQ := isPosMonoMv_add (isPosMonoMv_add hb1
          (isPosMonoMv_sum (Finset.Icc 2 (m + 1)) _ fun j _ ↦ hbmid j)) hbtop
        have hG := isPosMonoMv_mul (isPosMonoMv_mul (isPosMonoMv_C (3 / 2) (by norm_num)) hRf) hRv
        have hR := isPosMonoMv_add (isPosMonoMv_add hG hQ) (isPosMonoMv_mul hG hQ)
        refine ⟨by simpa [advectiveWInftyMvAux, add_assoc] using isPosMonoMv_add hP hR,
          fun a b ↦ ?_⟩
        have h0 := hR.1 a b; simp only [advectiveWInftyMvAux, map_add] at h0 ⊢; linarith [hP1 a b]

/-- Substitution identity for `advectiveWInftyMvAux` evaluation. -/
theorem eval_advectiveWInftyMvAux (k : ℕ) (Rf Rv : MvPolynomial (Fin 2) ℝ) (a b : ℝ) :
    MvPolynomial.eval ![a, b] (advectiveWInftyMvAux k Rf Rv) =
      MvPolynomial.eval ![MvPolynomial.eval ![a, b] Rf, MvPolynomial.eval ![a, b] Rv]
        (advectiveWInftyMvAux k (MvPolynomial.X 0) (MvPolynomial.X 1)) := by
  induction k with
  | zero | succ _ => ?_
  · simp [advectiveWInftyMvAux]
  · rename_i n ih; rcases n with _ | m
    · simp [advectiveWInftyMvAux]
    · simp only [advectiveWInftyMvAux, bellOneMv, bellMidMv, bellTopMv, map_add, map_mul,
        map_pow, map_one, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, ih]

/-- Explicit bivariate polynomial in `MvPolynomial (Fin 2) ℝ` governing inductive
$W^{k,\infty}(\mathbb{T})$ stability of `advectiveStep`. -/
noncomputable def advectiveWInftyMvPoly (k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  advectiveWInftyMvAux k (1 + (MvPolynomial.X 0) ^ 2) (1 + (MvPolynomial.X 1) ^ 2)

/-- Unfolding identity for `advectiveWInftyMvPoly`. -/
theorem advectiveWInftyMvPoly_def (k : ℕ) :
    advectiveWInftyMvPoly k =
      advectiveWInftyMvAux k (1 + (MvPolynomial.X 0) ^ 2) (1 + (MvPolynomial.X 1) ^ 2) := by rfl

/-- Explicit positive monotone polynomial function governing inductive $W^{k,\infty}(\mathbb{T})$
stability of `advectiveStep`. -/
noncomputable def advectiveWInftyPoly (k : ℕ) (Rf Rv : ℝ) : ℝ :=
  MvPolynomial.eval ![Rf, Rv] (advectiveWInftyMvPoly k)

/-- Unfolding identity for `advectiveWInftyPoly`. -/
theorem advectiveWInftyPoly_def (k : ℕ) (Rf Rv : ℝ) :
    advectiveWInftyPoly k Rf Rv = MvPolynomial.eval ![Rf, Rv] (advectiveWInftyMvPoly k) := by rfl

/-- Positivity of `advectiveWInftyPoly`. -/
theorem advectiveWInftyPoly_pos (k : ℕ) (Rf Rv : ℝ) : 0 < advectiveWInftyPoly k Rf Rv := by
  rw [advectiveWInftyPoly_def, advectiveWInftyMvPoly]
  linarith [(isPosMonoMv_advectiveWInftyMvAux k
    isPosMonoMv_sq0 (by simpa using isPosMonoMv_sq1 1 zero_le_one)).2 Rf Rv]

/-- Monotonicity of `advectiveWInftyPoly` on $[0, \infty)^2$. -/
theorem advectiveWInftyPoly_mono (k : ℕ) {Rf₁ Rf₂ Rv₁ Rv₂ : ℝ} (hRf : 0 ≤ Rf₁) (hf : Rf₁ ≤ Rf₂)
    (hRv : 0 ≤ Rv₁) (hv : Rv₁ ≤ Rv₂) :
    advectiveWInftyPoly k Rf₁ Rv₁ ≤ advectiveWInftyPoly k Rf₂ Rv₂ :=
  (isPosMonoMv_advectiveWInftyMvAux k isPosMonoMv_sq0
    (by simpa using isPosMonoMv_sq1 1 zero_le_one)).1.2 hRf hf hRv hv

/-- Scalar Bell-jet coefficient bounding the first-order flux derivative term. -/
noncomputable def advB1 (l : ℕ) (rf mw : ℝ) : ℝ :=
  rf * ∑ j ∈ Finset.Icc 2 l, bellPoly l j (fun _ ↦ 1) * mw ^ j

/-- Unfolding identity for `advB1`. -/
theorem advB1_def (l : ℕ) (rf mw : ℝ) :
    advB1 l rf mw = rf * ∑ j ∈ Finset.Icc 2 l, bellPoly l j (fun _ ↦ 1) * mw ^ j := by rfl

/-- Scalar Bell-jet coefficient bounding intermediate-order characteristic jet terms. -/
noncomputable def advBmid (l k : ℕ) (rf mw : ℝ) : ℝ :=
  bellPoly l k (fun _ ↦ 1) * (1 + rf * ∑ r ∈ Finset.Icc 1 (l - 1),
    ∑ j ∈ Finset.Icc 1 r, bellPoly r j (fun _ ↦ 1) * mw ^ j) ^ k

/-- Unfolding identity for `advBmid`. -/
theorem advBmid_def (l k : ℕ) (rf mw : ℝ) :
    advBmid l k rf mw = bellPoly l k (fun _ ↦ 1) * (1 + rf * ∑ r ∈ Finset.Icc 1 (l - 1),
      ∑ j ∈ Finset.Icc 1 r, bellPoly r j (fun _ ↦ 1) * mw ^ j) ^ k := by rfl

/-- Scalar Bell-jet coefficient bounding the top-order characteristic jet term. -/
noncomputable def advBtop (l : ℕ) (rf mw : ℝ) : ℝ := (2 : ℝ) ^ l * (1 + rf * mw) ^ l

/-- Unfolding identity for `advBtop`. -/
theorem advBtop_def (l : ℕ) (rf mw : ℝ) :
    advBtop l rf mw = (2 : ℝ) ^ l * (1 + rf * mw) ^ l := by rfl

/-- Nonnegativity of `advB1` for nonnegative arguments. -/
theorem advB1_nonneg (l : ℕ) {rf mw : ℝ} (hrf : 0 ≤ rf) (hmw : 0 ≤ mw) :
    0 ≤ advB1 l rf mw :=
  mul_nonneg hrf <| Finset.sum_nonneg fun j _ ↦
    mul_nonneg (bellPoly_const_nonneg l j zero_le_one) (pow_nonneg hmw j)

/-- Nonnegativity of `advBmid` for nonnegative arguments. -/
theorem advBmid_nonneg (l k : ℕ) {rf mw : ℝ} (hrf : 0 ≤ rf) (hmw : 0 ≤ mw) :
    0 ≤ advBmid l k rf mw :=
  mul_nonneg (bellPoly_const_nonneg l k zero_le_one) <| pow_nonneg (add_nonneg zero_le_one <|
    mul_nonneg hrf <| Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (bellPoly_const_nonneg r j zero_le_one) (pow_nonneg hmw j)) k

/-- Bivariate polynomial governing the $H^s(\mathbb{T})$ top-seminorm increment. -/
noncomputable def advectiveHsBsMv (s : ℕ) : MvPolynomial (Fin 2) ℝ :=
  let Rf := 1 + (MvPolynomial.X 0) ^ 2; let Rv2 := 1 + (MvPolynomial.C 2 * MvPolynomial.X 1) ^ 2
  let Mw := (1 + advectiveWInftyMvAux (s - 1) Rf Rv2) * Rv2
  let G := MvPolynomial.C 3 * Rf * Rv2; let J := MvPolynomial.C 6 * Rf * Rv2
  let Atop := G + bellTopMv s Rf Mw + G * bellTopMv s Rf Mw
  (1 + G) * (1 + J) * (bellOneMv s Rf Mw + ∑ k ∈ Finset.Icc 2 (s - 1), bellMidMv s k Rf Mw) +
    (Atop + J + Atop * J)

/-- Unfolding identity for `advectiveHsBsMv`. -/
theorem advectiveHsBsMv_def (s : ℕ) :
    advectiveHsBsMv s =
      let Rf := 1 + (MvPolynomial.X 0) ^ 2
      let Rv2 := 1 + (MvPolynomial.C 2 * MvPolynomial.X 1) ^ 2
      let Mw := (1 + advectiveWInftyMvAux (s - 1) Rf Rv2) * Rv2
      let G := MvPolynomial.C 3 * Rf * Rv2; let J := MvPolynomial.C 6 * Rf * Rv2
      let Atop := G + bellTopMv s Rf Mw + G * bellTopMv s Rf Mw
      (1 + G) * (1 + J) * (bellOneMv s Rf Mw + ∑ k ∈ Finset.Icc 2 (s - 1), bellMidMv s k Rf Mw) +
        (Atop + J + Atop * J) := by rfl

/-- `IsPosMonoMv` witness for `advectiveHsBsMv s`. -/
theorem isPosMonoMv_advectiveHsBsMv (s : ℕ) : IsPosMonoMv (advectiveHsBsMv s) := by
  have h1 : IsPosMonoMv 1 := by simpa using isPosMonoMv_C 1 zero_le_one
  have hRv2 := isPosMonoMv_sq1 2 (by norm_num)
  have hP := (isPosMonoMv_advectiveWInftyMvAux (s - 1) isPosMonoMv_sq0 hRv2).1
  obtain ⟨hb1, hbmid, hbtop⟩ := isPosMonoMv_bellPieces s isPosMonoMv_sq0
    (isPosMonoMv_mul (isPosMonoMv_add h1 hP) hRv2)
  have hG :=
    isPosMonoMv_mul (isPosMonoMv_mul (isPosMonoMv_C 3 (by norm_num)) isPosMonoMv_sq0) hRv2
  have hJ :=
    isPosMonoMv_mul (isPosMonoMv_mul (isPosMonoMv_C 6 (by norm_num)) isPosMonoMv_sq0) hRv2
  have hA := isPosMonoMv_add (isPosMonoMv_add hG hbtop) (isPosMonoMv_mul hG hbtop)
  exact isPosMonoMv_add (isPosMonoMv_mul (isPosMonoMv_mul (isPosMonoMv_add h1 hG)
    (isPosMonoMv_add h1 hJ)) (isPosMonoMv_add hb1 (isPosMonoMv_sum _ _ fun k _ ↦ hbmid k)))
    (isPosMonoMv_add (isPosMonoMv_add hA hJ) (isPosMonoMv_mul hA hJ))

/-! ### 3. Inductive $W^{k,\infty}(\mathbb{T})$ stability estimate -/

private theorem abs_bellJet_advectiveStep_le {s l j k : ℕ} (hs : 2 ≤ s) (hjk : l - j + 1 ≤ k)
    (hks : k ≤ s - 1) {dt mw : ℝ} (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ}
    (hf : MemWInftyR s f) (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v)
    (hmw : wInftyNormT k (advectiveStep dt f v) ≤ mw) (x : ℝ) :
    |bellJet l j (periodicLift (advectiveStep dt f v)) x| ≤
      bellPoly l j (fun _ ↦ 1) * mw ^ j := by
  have hwCm := contDiff_periodicLift_advectiveStep hs hdt0 hf hv hdt
  rw [bellJet_apply, ← bellPoly_const]; refine abs_bellPoly_le fun r _ hr ↦ ?_
  have h1 : |iteratedDeriv r (periodicLift (advectiveStep dt f v)) x| ≤
      sobolevSeminormT r ∞ (advectiveStep dt f v) := by
    simpa [sobolevSeminormT_def, periodicIteratedDeriv_coe] using
      abs_le_lpNormT_top_of_continuous (continuous_periodicIteratedDeriv_of_contDiff
        ((hr.trans hjk).trans hks) hwCm) (x : UnitAddCircle)
  exact h1.trans ((sobolevSeminormT_top_le_wInftyNormT (hr.trans hjk) _).trans hmw)

/-- Pointwise upper bound on `|advectiveHigherDerivRHS dt f v l x|` in terms of `advB1`,
`advBmid`, and `advBtop`. -/
theorem abs_advectiveHigherDerivRHS_le {s l : ℕ} (hs : 2 ≤ s) (hl2 : 2 ≤ l) (hls : l ≤ s)
    {dt rf mw : ℝ} (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ}
    (hf : MemWInftyR s f) (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v)
    (hrf : wInftyNormR l f ≤ rf) (hmw : wInftyNormT (l - 1) (advectiveStep dt f v) ≤ mw) {x : ℝ}
    (htop : |iteratedDeriv l f (periodicLift (advectiveStep dt f v) x) *
        bellJet l l (periodicLift (advectiveStep dt f v)) x| ≤
      rf * |bellJet l l (periodicLift (advectiveStep dt f v)) x|) :
    |advectiveHigherDerivRHS dt f v l x| ≤
      |iteratedDeriv 1 (periodicLift v) (approxCharLift dt (f ∘ advectiveStep dt f v) x)| *
          (advB1 l rf mw * dt) +
        (∑ k ∈ Finset.Icc 2 (l - 1), |iteratedDeriv k (periodicLift v)
          (approxCharLift dt (f ∘ advectiveStep dt f v) x)| * (advBmid l k rf mw * dt)) +
        |iteratedDeriv l (periodicLift v) (approxCharLift dt (f ∘ advectiveStep dt f v) x)| *
          (1 + advBtop l rf mw * dt) := by
  let w := advectiveStep dt f v; let XL := approxCharLift dt (f ∘ w)
  have hdt1 := ((lt_advectiveThreshold_iff hdt0 f v).mp hdt).1.le
  have hrf0 : 0 ≤ rf := (wInftyNormR_nonneg l f).trans hrf
  have hmw0 : 0 ≤ mw := (wInftyNormT_nonneg _ _).trans hmw
  have hIcc : Finset.Icc 2 l = insert l (Finset.Icc 2 (l - 1)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : l ∉ Finset.Icc 2 (l - 1) := by simp only [Finset.mem_Icc]; omega
  have hsum1 : |∑ r ∈ Finset.Icc 2 l,
      iteratedDeriv r f (periodicLift w x) * bellJet l r (periodicLift w) x| ≤ advB1 l rf mw := by
    rw [advB1, hIcc, Finset.mul_sum, Finset.sum_insert hnot, Finset.sum_insert hnot]
    exact (abs_add_le _ _).trans (add_le_add
      (htop.trans <| mul_le_mul_of_nonneg_left
        (abs_bellJet_advectiveStep_le hs (by omega) (by omega) hdt0 hf hv hdt hmw x) hrf0)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr ↦ by
        rw [Finset.mem_Icc] at hr; rw [abs_mul]
        exact mul_le_mul ((abs_iteratedDeriv_le_wInftySeminormR (by omega : r < s) hf _).trans
          ((wInftySeminormR_le_wInftyNormR (hr.2.trans (by omega : l - 1 ≤ l)) f).trans hrf))
          (abs_bellJet_advectiveStep_le hs (by omega) (by omega) hdt0 hf hv hdt hmw x)
          (abs_nonneg _) hrf0)))
  have hbell_top : |bellJet l l XL x| ≤ 1 + advBtop l rf mw * dt := by
    rw [advBtop, bellJet_apply]
    refine abs_bellPoly_self_char_le (by omega) hdt0 hdt1
      (η := fun _ ↦ deriv f (periodicLift w x) * deriv (periodicLift w) x)
      (by
        rw [iteratedDeriv_one, (hasDerivAt_approxCharLift_advectiveStep hs hdt0 hf hv hdt x).deriv]
        dsimp only [w]; ring)
      (by
        rw [abs_mul]; exact mul_le_mul ((abs_deriv_f_le hs hf _).trans
          ((wInftySeminormR_le_wInftyNormR (by omega : 1 ≤ l) f).trans hrf))
          ((abs_deriv_wL_le hs hdt0 hf hv hdt x).trans
            ((sobolevSeminormT_top_le_wInftyNormT (by omega : 1 ≤ l - 1) w).trans hmw))
          (abs_nonneg _) ((wInftySeminormR_nonneg 1 f).trans
            ((wInftySeminormR_le_wInftyNormR (by omega : 1 ≤ l) f).trans hrf)))
  have hbell_mid : ∀ k, 2 ≤ k → k ≤ l - 1 → |bellJet l k XL x| ≤ advBmid l k rf mw * dt := by
    intro k hk2 hkl
    set M := rf * ∑ r ∈ Finset.Icc 1 (l - 1),
      ∑ j ∈ Finset.Icc 1 r, bellPoly r j (fun _ ↦ 1) * mw ^ j
    have hM0 : 0 ≤ M := mul_nonneg hrf0 <| Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (bellPoly_const_nonneg r j zero_le_one) (pow_nonneg hmw0 j)
    have hη : ∀ r, 1 ≤ r → r ≤ l - k + 1 → |iteratedDeriv r (f ∘ periodicLift w) x| ≤ M := by
      intro r hr1 hr; have hr_pred : r ≤ l - 1 := by omega
      rw [iteratedDeriv_comp_eq_sum_bellJet hr1
        (contDiff_of_le_nat r (contDiff_of_memWInftyR (by omega) hf) (by omega))
        (contDiff_of_le_nat r (contDiff_periodicLift_advectiveStep hs hdt0 hf hv hdt)
          (by omega)) x]
      have hterm : |∑ j ∈ Finset.Icc 1 r, iteratedDeriv j f (periodicLift w x) *
            bellJet r j (periodicLift w) x| ≤
          rf * ∑ j ∈ Finset.Icc 1 r, bellPoly r j (fun _ ↦ 1) * mw ^ j := by
        rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
          fun j hj ↦ ?_)
        rw [Finset.mem_Icc] at hj; rw [abs_mul]
        exact mul_le_mul ((abs_iteratedDeriv_le_wInftySeminormR (by omega : j < s) hf _).trans
          ((wInftySeminormR_le_wInftyNormR (hj.2.trans (by omega : r ≤ l)) f).trans hrf))
          (abs_bellJet_advectiveStep_le hs (by omega) (by omega) hdt0 hf hv hdt hmw x)
          (abs_nonneg _) hrf0
      exact hterm.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun m ↦ ∑ j ∈ Finset.Icc 1 m, bellPoly m j (fun _ ↦ 1) * mw ^ j)
        (fun m _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (bellPoly_const_nonneg m j zero_le_one) (pow_nonneg hmw0 j))
        (Finset.mem_Icc.mpr ⟨hr1, hr_pred⟩)) hrf0)
    rw [advBmid, bellJet_apply, ← bellPoly_const l k (1 + M)]
    exact abs_bellPoly_char_le hk2 hkl hdt0 hdt1 hM0
      (by
        simpa [XL, w] using iteratedDeriv_approxCharLift_advectiveStep hs le_rfl
          (by omega : 1 ≤ s - 1) hdt0 hf hv hdt x)
      (fun r hr2 _ ↦ by
        simpa [XL, w, show r ≠ 1 by omega] using iteratedDeriv_approxCharLift_advectiveStep hs
          (by omega : 1 ≤ r) (by omega : r ≤ s - 1) hdt0 hf hv hdt x) hη
  unfold advectiveHigherDerivRHS
  rw [show (if l = 1 then (1 : ℝ) else 0) = 0 by simp [show l ≠ 1 by omega], zero_sub]
  have ht1 : |deriv (periodicLift v) (XL x) * (-(dt * ∑ r ∈ Finset.Icc 2 l,
        iteratedDeriv r f (periodicLift w x) * bellJet l r (periodicLift w) x))| ≤
      |iteratedDeriv 1 (periodicLift v) (XL x)| * (advB1 l rf mw * dt) := by
    rw [← iteratedDeriv_one, abs_mul, abs_neg, abs_mul, abs_of_nonneg hdt0]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum1 hdt0)
      (abs_nonneg _)).trans_eq (by ring)
  have ht2 : |∑ k ∈ Finset.Icc 2 l,
        iteratedDeriv k (periodicLift v) (XL x) * bellJet l k XL x| ≤
      |iteratedDeriv l (periodicLift v) (XL x)| * (1 + advBtop l rf mw * dt) +
        ∑ k ∈ Finset.Icc 2 (l - 1),
          |iteratedDeriv k (periodicLift v) (XL x)| * (advBmid l k rf mw * dt) := by
    rw [hIcc, Finset.sum_insert hnot]
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbell_top (abs_nonneg _))
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hbell_mid k hk.1 hk.2) (abs_nonneg _))))
  have hsum_bd := (abs_add_le _ _).trans (add_le_add ht1 ht2)
  dsimp only [XL, w] at hsum_bd; linarith [hsum_bd]

/-- Monotonicity wrapper for `(advectiveGamma dt f v x)⁻¹ ≤ 1 + c * rf * rv * dt`. -/
theorem gamma_inv_le_of_bounds {s : ℕ} (hs : 2 ≤ s) {dt rf rv c : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) (hrf : wInftySeminormR 1 f ≤ rf)
    (hrv : sobolevSeminormT 1 ∞ v ≤ rv) (hc : 3 / 2 ≤ c) (x : ℝ) :
    (advectiveGamma dt f v x)⁻¹ ≤ 1 + c * rf * rv * dt := by
  have hrf0 : 0 ≤ rf := (wInftySeminormR_nonneg 1 f).trans hrf
  have hrv0 : 0 ≤ rv := (sobolevSeminormT_nonneg 1 ∞ v).trans hrv
  have hprod := mul_le_mul_of_nonneg_right (mul_le_mul hrf hrv
    (sobolevSeminormT_nonneg 1 ∞ v) hrf0) hdt0
  have hcmul := mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hrf0 hrv0) hdt0)
  exact (advectiveGamma_bounds hs hdt0 hf hv hdt x).2.trans (by linarith)

/-- Monotonicity wrapper for the $L^2(\mathbb{T})$ Jacobian factor
$1 + 3 \Delta t |f|_{1,\infty}|v|_{1,\infty} \le 1 + 6 r_f r_v \Delta t$. -/
theorem one_add_mul_le_j {dt rf rv2 : ℝ} (hdt0 : 0 ≤ dt) (hrf0 : 0 ≤ rf) (hrv0 : 0 ≤ rv2)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : wInftySeminormR 1 f ≤ rf)
    (hv : sobolevSeminormT 1 ∞ v ≤ rv2) :
    1 + 3 * dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v ≤ 1 + 6 * rf * rv2 * dt := by
  have hprod := mul_le_mul_of_nonneg_left
    (mul_le_mul hf hv (sobolevSeminormT_nonneg 1 ∞ v) hrf0) hdt0
  have hnn : 0 ≤ dt * (rf * rv2) := mul_nonneg hdt0 (mul_nonneg hrf0 hrv0); linarith

/-- Inductive $W^{k,\infty}(\mathbb{T})$ stability estimate
$\|\mathcal{S}_{\Delta t}^{\mathrm{A}}(v)\|_{k,\infty} \le
(1 + C_{\mathrm{P}}(\|f\|_{k,\infty}, \|v\|_{k,\infty})\Delta t)\|v\|_{k,\infty}$ for
$k \le s - 1$. -/
theorem wInftyNormT_advectiveStep_le {s k : ℕ} (hs : 2 ≤ s) (hks : k ≤ s - 1) {dt : ℝ}
    (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v) :
    wInftyNormT k (advectiveStep dt f v) ≤
      (1 + advectiveWInftyPoly k (wInftyNormR k f) (wInftyNormT k v) * dt) * wInftyNormT k v := by
  let w := advectiveStep dt f v; have hdt1 := ((lt_advectiveThreshold_iff hdt0 f v).mp hdt).1.le
  have hw0 : ∀ r, sobolevSeminormT 0 ∞ w ≤ wInftyNormT r v := fun r ↦ by
    rw [sobolevSeminormT_zero]
    refine lpNormT_top_le_of_forall_le (wInftyNormT_nonneg r v) fun z ↦ ?_
    rw [(isAdvectiveFixedPoint_iff dt f v w).mp
      (isAdvectiveFixedPoint_advectiveStep_of_lt hs hdt0 hf hv hdt) z]
    exact (abs_le_lpNormT_top_of_continuous (continuous_of_memPeriodicHs (by omega) hv) _).trans
      ((sobolevSeminormT_zero ∞ v).symm.trans_le (sobolevSeminormT_top_le_wInftyNormT
        (Nat.zero_le r) v))
  induction k with
  | zero =>
      have hp0 := (advectiveWInftyPoly_pos 0 (wInftyNormR 0 f) (wInftyNormT 0 v)).le
      rw [wInftyNormT_def, Finset.sup'_le_iff]; intro j hj
      obtain rfl : j = 0 := by simpa using hj
      exact (hw0 0).trans (by
        nlinarith [mul_nonneg (mul_nonneg hp0 hdt0) (wInftyNormT_nonneg 0 v)])
  | succ n ih =>
      rcases n with _ | m
      · set rf0 := wInftyNormR 1 f; set rv0 := wInftyNormT 1 v
        have hp0 := (advectiveWInftyPoly_pos 1 rf0 rv0).le
        rw [wInftyNormT_def, Finset.sup'_le_iff]; intro j hj
        rcases eq_or_ne j 0 with rfl | hj1
        · exact (hw0 1).trans (by
            nlinarith [mul_nonneg (mul_nonneg hp0 hdt0) (wInftyNormT_nonneg 1 v)])
        · obtain rfl : j = 1 := by simp only [Finset.mem_range] at hj; omega
          have hpoly : (3 / 2 : ℝ) * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v ≤
              advectiveWInftyPoly 1 rf0 rv0 := by
            rw [advectiveWInftyPoly_def]; simp only [advectiveWInftyMvPoly, advectiveWInftyMvAux,
              map_add, map_mul, map_pow, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            linarith [mul_le_mul
              ((wInftySeminormR_le_wInftyNormR le_rfl f).trans (le_one_add_sq rf0))
              ((sobolevSeminormT_top_le_wInftyNormT le_rfl v).trans (le_one_add_sq rv0))
              (sobolevSeminormT_nonneg 1 ∞ v) (by positivity)]
          exact (sobolevSeminormT_one_top_advectiveStep_le_one_add hs hdt0 hf hv hdt).trans
            (mul_le_mul (by nlinarith) (sobolevSeminormT_top_le_wInftyNormT le_rfl v)
              (sobolevSeminormT_nonneg 1 ∞ v) (by positivity))
      · set l := m + 2; set rf0 := wInftyNormR l f; set rv0 := wInftyNormT l v
        set rf := 1 + rf0 ^ 2; set rv := 1 + rv0 ^ 2
        have hrf_le := le_one_add_sq rf0; have hrv_le := le_one_add_sq rv0
        have hrf0 : 0 ≤ rf := by positivity
        have hrv0 : 0 ≤ rv := by positivity
        set p := advectiveWInftyPoly (m + 1) rf0 rv0
        have hp_mono : advectiveWInftyPoly (m + 1) (wInftyNormR (m + 1) f)
            (wInftyNormT (m + 1) v) ≤ p :=
          advectiveWInftyPoly_mono (m + 1) (wInftyNormR_nonneg _ _)
            (wInftyNormR_mono (s₁ := m + 1) (s₂ := l) (by omega) f) (wInftyNormT_nonneg _ _)
            (wInftyNormT_mono (s₁ := m + 1) (s₂ := l) (by omega) v)
        have hp0 := (advectiveWInftyPoly_pos (m + 1) rf0 rv0).le
        have hih_le : wInftyNormT (m + 1) w ≤ (1 + p * dt) * rv0 :=
          (ih (by omega)).trans (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp_mono
            hdt0)) (wInftyNormT_mono (s₁ := m + 1) (s₂ := l) (by omega) v)
            (wInftyNormT_nonneg _ _) (by nlinarith))
        set mw := (1 + p) * rv
        have hmw : wInftyNormT (m + 1) w ≤ mw := hih_le.trans <| mul_le_mul
          (by nlinarith) hrv_le (wInftyNormT_nonneg _ _) (by nlinarith)
        have hmw0 : 0 ≤ mw := (wInftyNormT_nonneg _ _).trans hmw
        set q := advB1 l rf mw + (∑ k ∈ Finset.Icc 2 (m + 1), advBmid l k rf mw) + advBtop l rf mw
        set g := (3 / 2 : ℝ) * rf * rv
        have hq0 : 0 ≤ q := add_nonneg (add_nonneg (advB1_nonneg l hrf0 hmw0)
          (Finset.sum_nonneg fun k _ ↦ advBmid_nonneg l k hrf0 hmw0))
          (by dsimp [advBtop]; positivity)
        have hg0 : 0 ≤ g := by positivity
        have hpoly_eq : advectiveWInftyPoly l rf0 rv0 = p + g + q + g * q := by
          have hp_aux : p = MvPolynomial.eval ![rf, rv]
              (advectiveWInftyMvAux (m + 1) (MvPolynomial.X 0) (MvPolynomial.X 1)) := by
            have h1 := eval_advectiveWInftyMvAux (m + 1) (1 + (MvPolynomial.X 0) ^ 2)
              (1 + (MvPolynomial.X 1) ^ 2) rf0 rv0
            dsimp only [p]; rw [advectiveWInftyPoly_def, advectiveWInftyMvPoly, h1]; simp [rf, rv]
          have hl_aux := eval_advectiveWInftyMvAux l (1 + (MvPolynomial.X 0) ^ 2)
            (1 + (MvPolynomial.X 1) ^ 2) rf0 rv0
          rw [advectiveWInftyPoly_def, advectiveWInftyMvPoly, hl_aux]
          simp only [l, advectiveWInftyMvAux, bellOneMv, bellMidMv, bellTopMv, map_add, map_mul,
            map_pow, map_one, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← hp_aux]; dsimp only [q, advB1, advBmid, advBtop, g, mw, rf, rv]
        rw [wInftyNormT_def, Finset.sup'_le_iff]; intro j hj; rw [Finset.mem_range] at hj
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · refine ((sobolevSeminormT_top_le_wInftyNormT (by omega : j ≤ m + 1) w).trans
            hih_le).trans (mul_le_mul_of_nonneg_right ?_ (wInftyNormT_nonneg l v))
          rw [hpoly_eq]; nlinarith [mul_nonneg hg0 hq0]
        · rw [sobolevSeminormT_def]; refine lpNormT_top_le_of_forall_le (mul_nonneg
            (by linarith [mul_nonneg (advectiveWInftyPoly_pos l rf0 rv0).le hdt0])
            (wInftyNormT_nonneg l v)) fun z ↦ ?_
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z; rw [periodicIteratedDeriv_coe]
          have hid := gamma_mul_iteratedDeriv_eq_rhs_of_le_pred hs (by omega) hks hdt0 hf hv hdt x
          have hγ_pos : 0 < advectiveGamma dt f v x := by
            linarith [(advectiveGamma_bounds hs hdt0 hf hv hdt x).1]
          have hv_bd : ∀ r ≤ l, |iteratedDeriv r (periodicLift v)
              (approxCharLift dt (f ∘ w) x)| ≤ rv0 := fun r hr ↦ by
            have h0 : |iteratedDeriv r (periodicLift v) (approxCharLift dt (f ∘ w) x)| ≤
                sobolevSeminormT r ∞ v := by
              rw [sobolevSeminormT_def, ← periodicIteratedDeriv_coe, coe_approxCharLift]
              exact abs_le_lpNormT_top_of_continuous
                (continuous_periodicIteratedDeriv_of_memPeriodicHs (by omega : r < s) hv) _
            exact h0.trans (sobolevSeminormT_top_le_wInftyNormT hr v)
          have htop : |iteratedDeriv l f (periodicLift w x) * bellJet l l (periodicLift w) x| ≤
              rf * |bellJet l l (periodicLift w) x| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right
              ((abs_iteratedDeriv_le_wInftySeminormR (by omega : l < s) hf _).trans
                ((wInftySeminormR_le_wInftyNormR le_rfl f).trans hrf_le)) (abs_nonneg _)
          have hrhs_le : |advectiveHigherDerivRHS dt f v l x| ≤ (1 + q * dt) * rv0 := by
            have hraw := abs_advectiveHigherDerivRHS_le hs (by omega : 2 ≤ l) (by omega) hdt0 hf
              hv hdt hrf_le hmw htop
            have h1 := mul_le_mul_of_nonneg_right (hv_bd 1 (by omega))
              (mul_nonneg (advB1_nonneg l hrf0 hmw0) hdt0)
            have hmid : ∑ k ∈ Finset.Icc 2 (m + 1), |iteratedDeriv k (periodicLift v)
                (approxCharLift dt (f ∘ w) x)| * (advBmid l k rf mw * dt) ≤
                ∑ k ∈ Finset.Icc 2 (m + 1), rv0 * (advBmid l k rf mw * dt) :=
              Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
                (hv_bd k (by have := (Finset.mem_Icc.mp hk).2; omega))
                (mul_nonneg (advBmid_nonneg l k hrf0 hmw0) hdt0)
            have htop_b : |iteratedDeriv l (periodicLift v) (approxCharLift dt (f ∘ w) x)| *
                (1 + advBtop l rf mw * dt) ≤ rv0 * (1 + advBtop l rf mw * dt) :=
              mul_le_mul_of_nonneg_right (hv_bd l le_rfl) (by dsimp [advBtop]; positivity)
            rw [← Finset.mul_sum, ← Finset.sum_mul] at hmid
            dsimp only [w, q] at *; simp only [show l - 1 = m + 1 by omega] at hraw; linarith
          have hγ_le : (advectiveGamma dt f v x)⁻¹ ≤ 1 + g * dt := by
            simpa [g, mul_assoc] using gamma_inv_le_of_bounds hs hdt0 hf hv hdt
              ((wInftySeminormR_le_wInftyNormR (k := 1) (by omega) f).trans hrf_le)
              ((sobolevSeminormT_top_le_wInftyNormT (k := 1) (by omega) v).trans hrv_le) le_rfl x
          have hw_eq : |iteratedDeriv l (periodicLift w) x| =
              (advectiveGamma dt f v x)⁻¹ * |advectiveHigherDerivRHS dt f v l x| := by
            have := congrArg abs hid; rw [abs_mul, abs_of_pos hγ_pos] at this
            exact (eq_inv_mul_iff_mul_eq₀ hγ_pos.ne').mpr this
          rw [hw_eq, hpoly_eq]
          have hmul := (mul_le_mul hγ_le hrhs_le (abs_nonneg _) (by positivity)).trans_eq
            (by ring : (1 + g * dt) * ((1 + q * dt) * rv0) =
              (1 + (g + q) * dt + g * q * (dt * dt)) * rv0)
          refine hmul.trans (mul_le_mul_of_nonneg_right ?_ (wInftyNormT_nonneg l v))
          have hdt_sq : dt * dt ≤ dt := by nlinarith
          nlinarith [mul_nonneg hg0 hq0]

end Papers.arxiv_2508_03455
