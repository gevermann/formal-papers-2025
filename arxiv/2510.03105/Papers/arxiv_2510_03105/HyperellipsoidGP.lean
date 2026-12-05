module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Ghasemi, Murray Marshall, "Lower
   Bound for a Polynomial on a product of hyperellipsoids using geometric programming",
   arXiv:2510.03105, https://arxiv.org/abs/2510.03105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03105.UnconstrainedGP
public import PaperLib.Algebra.Order.RealNullstellensatz
public import PaperLib.Optimization.SumOfSquares.GramMatrix

import PaperLib.Optimization.SumOfSquares.SOSConvex
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Topology.Order.Basic

/-!
# Geometric-Programming Lower Bound on a Product of Hyperellipsoids

Formalization of Section 3 and the Lasserre hierarchy comparison of `arXiv:2510.03105`:

* **Lagrangian lower bound and Lasserre hierarchy**: `gpLagrangian` (`G(\lambda) = f -
  \sum_{j=1}^m \lambda_j g_j`), `mem_basicClosedSet_range_iff`, `polyInf` (`f_{*,\mathbf{g}}`),
  `sBound` (`s(f,\mathbf{g})`), and Lasserre's bounded-degree SOS hierarchy `IsLasserreSOS` /
  `lasserreSosBound` (`f_{\mathrm{sos},\mathbf{g}}^{(t)}`), together with `sBound_le_polyInf`
  and Footnote 2 (`sBound_le_lasserreSosBound`, `lasserreSosBound_le_polyInf`).
* **Product of hyperellipsoids**: `hyperellipsoidG` (`1 - \sum_{i \in I_j} (x_i / N_i)^d`),
  `hyperellipsoidC` (`c_j = \max\{ f_{d,i} N_i^d, 0 : i \in I_j \}`), `ellipsoidGpObjective`,
  `EllipsoidGPFeasible`, `ellipsoidGpRho`, and Theorem 3.1 (`the_algorithm`), proving
  `s(f,\mathbf{g}) = f(0) + \sum_{j=1}^m c_j - \rho`.

## Main declarations

* `Papers.arxiv_2510_03105.gpLagrangian`,
  `Papers.arxiv_2510_03105.mem_basicClosedSet_range_iff`,
  `Papers.arxiv_2510_03105.polyInf`,
  `Papers.arxiv_2510_03105.sBound`,
  `Papers.arxiv_2510_03105.IsLasserreSOS`,
  `Papers.arxiv_2510_03105.lasserreSosBound`.
* `Papers.arxiv_2510_03105.sBound_le_polyInf`,
  `Papers.arxiv_2510_03105.sBound_le_lasserreSosBound`,
  `Papers.arxiv_2510_03105.lasserreSosBound_le_polyInf`.
* `Papers.arxiv_2510_03105.hyperellipsoidG`,
  `Papers.arxiv_2510_03105.hyperellipsoidC`,
  `Papers.arxiv_2510_03105.ellipsoidGpObjective`,
  `Papers.arxiv_2510_03105.EllipsoidGPFeasible`,
  `Papers.arxiv_2510_03105.ellipsoidGpRho`,
  `Papers.arxiv_2510_03105.the_algorithm`.

## Source correspondence

Corresponds to `new_short_version3.tex` (`arXiv:2510.03105`):
- Section 1 (lines 52–68): `polyInf`, `IsLasserreSOS`, `lasserreSosBound`.
- Section 3 (lines 155–221, Footnote 2, Theorem 3.1, Program (3)):
  `gpLagrangian`, `sBound`, `sBound_le_polyInf`, `sBound_le_lasserreSosBound`,
  `lasserreSosBound_le_polyInf`, `hyperellipsoidG`, `hyperellipsoidC`,
  `ellipsoidGpObjective`, `EllipsoidGPFeasible`, `ellipsoidGpRho`, `the_algorithm`.
-/

@[expose] public section

namespace Papers.arxiv_2510_03105

open MvPolynomial

section LagrangianAndLasserre

variable {n m : ℕ}

/-- The Lagrangian polynomial `G(\lambda) = f - \sum_{j=1}^m \lambda_j g_j`. -/
noncomputable def gpLagrangian (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (lam : Fin m → ℝ) : MvPolynomial (Fin n) ℝ :=
  f - ∑ j : Fin m, C (lam j) * g j

/-- Definitional formula for `gpLagrangian`. -/
theorem gpLagrangian_def (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (lam : Fin m → ℝ) :
    gpLagrangian f g lam = f - ∑ j : Fin m, C (lam j) * g j := rfl

/-- Evaluation of `gpLagrangian` at a point `x : Fin n → ℝ`. -/
@[simp] theorem eval_gpLagrangian (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (lam : Fin m → ℝ) (x : Fin n → ℝ) :
    eval x (gpLagrangian f g lam) = eval x f - ∑ j : Fin m, lam j * eval x (g j) := by
  simp [gpLagrangian_def]

private lemma totalDegree_sub_le (p q : MvPolynomial (Fin n) ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  refine (totalDegree_add p (-q)).trans (max_le (le_max_left _ _) ?_)
  refine (Finset.sup_le fun α hα ↦ ?_).trans (le_max_right _ _)
  rw [mem_support_iff] at hα
  have hneg : (-q).coeff α = -q.coeff α := rfl
  rw [hneg, neg_ne_zero, ← mem_support_iff] at hα
  exact Finset.le_sup (f := Finsupp.degree) hα

/-- Total degree bound for `gpLagrangian` when `f` and each `g j` have degree at most `d`. -/
theorem totalDegree_gpLagrangian_le {d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ d)
    (hg : ∀ j : Fin m, (g j).totalDegree ≤ d) (lam : Fin m → ℝ) :
    (gpLagrangian f g lam).totalDegree ≤ d := by
  rw [gpLagrangian_def]
  refine (totalDegree_sub_le _ _).trans (max_le hf ?_)
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    refine (totalDegree_add _ _).trans (max_le ?_ ih)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hg j

/-- Membership in `MvPolynomial.basicClosedSet (Set.range g)` in terms of `j : Fin m`. -/
theorem mem_basicClosedSet_range_iff {g : Fin m → MvPolynomial (Fin n) ℝ}
    {x : Fin n → ℝ} :
    x ∈ MvPolynomial.basicClosedSet (Set.range g) ↔ ∀ j : Fin m, 0 ≤ eval x (g j) := by
  simp [MvPolynomial.mem_basicClosedSet_iff]

/-- The infimum `f_{*,\mathbf{g}} = \inf \{ f(x) : x \in K_{\mathbf{g}} \}` in `EReal`. -/
noncomputable def polyInf (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : EReal :=
  sInf ((fun x : Fin n → ℝ ↦ (eval x f : EReal)) ''
    MvPolynomial.basicClosedSet (Set.range g))

/-- Definitional formula for `polyInf`. -/
theorem polyInf_def (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    polyInf f g = sInf ((fun x : Fin n → ℝ ↦ (eval x f : EReal)) ''
      MvPolynomial.basicClosedSet (Set.range g)) := rfl

/-- The geometric-programming Lagrangian lower bound
`s(f,\mathbf{g}) = \sup \{ G(\lambda)_{\mathrm{gp}} : \lambda \in [0,\infty)^m \}`
in `EReal`. -/
noncomputable def sBound (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : EReal :=
  sSup ((fun lam : Fin m → ℝ ↦ gpLowerBound d (gpLagrangian f g lam)) ''
    {lam : Fin m → ℝ | ∀ j : Fin m, 0 ≤ lam j})

/-- Definitional formula for `sBound`. -/
theorem sBound_def (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    sBound d f g = sSup ((fun lam : Fin m → ℝ ↦ gpLowerBound d (gpLagrangian f g lam)) ''
      {lam : Fin m → ℝ | ∀ j : Fin m, 0 ≤ lam j}) := rfl

/-- `s(f,\mathbf{g}) \le f_{*,\mathbf{g}}`: for even `d \ge 2` and `\deg(f), \deg(g_j) \le d`,
`sBound d f g` is a lower bound for `f` on `K_{\mathbf{g}}`. -/
theorem sBound_le_polyInf {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hf : f.totalDegree ≤ d) (hg : ∀ j : Fin m, (g j).totalDegree ≤ d) :
    sBound d f g ≤ polyInf f g := by
  rw [sBound_def, polyInf_def]
  refine sSup_le ?_
  rintro a ⟨lam, hlam, rfl⟩
  refine le_sInf ?_
  rintro b ⟨x, hx, rfl⟩
  rw [mem_basicClosedSet_range_iff] at hx
  have hdeg : (gpLagrangian f g lam).totalDegree ≤ d :=
    totalDegree_gpLagrangian_le hf hg lam
  have hgp : gpLowerBound d (gpLagrangian f g lam) ≤
      ((eval x (gpLagrangian f g lam) : ℝ) : EReal) :=
    gpLowerBound_le_eval hd hd_even hdeg x
  have heval_le : eval x (gpLagrangian f g lam) ≤ eval x f := by
    rw [eval_gpLagrangian, sub_le_self_iff]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (hx j)
  exact hgp.trans (EReal.coe_le_coe_iff.mpr heval_le)

/-- Lasserre hierarchy membership of order `t`:
`p = \sigma_0 + \sum_{j=1}^m \sigma_j g_j` with `\sigma_0, \sigma_j` sums of squares,
`\deg(\sigma_0) \le t`, and `\deg(\sigma_j g_j) \le t`. -/
def IsLasserreSOS (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (σ₀ : MvPolynomial (Fin n) ℝ) (σ : Fin m → MvPolynomial (Fin n) ℝ),
    IsSumSq σ₀ ∧ σ₀.totalDegree ≤ t ∧
    (∀ j : Fin m, IsSumSq (σ j) ∧ (σ j * g j).totalDegree ≤ t) ∧
    p = σ₀ + ∑ j : Fin m, σ j * g j

/-- Definitional formula for `IsLasserreSOS`. -/
theorem isLasserreSOS_def (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    IsLasserreSOS t p g =
      (∃ (σ₀ : MvPolynomial (Fin n) ℝ) (σ : Fin m → MvPolynomial (Fin n) ℝ),
        IsSumSq σ₀ ∧ σ₀.totalDegree ≤ t ∧
        (∀ j : Fin m, IsSumSq (σ j) ∧ (σ j * g j).totalDegree ≤ t) ∧
        p = σ₀ + ∑ j : Fin m, σ j * g j) := rfl

/-- At even order `t = 2 * k`, `\sigma_0` in `IsLasserreSOS` is equivalently characterized by
`Optimization.SumOfSquares.IsBoundedDegreeSOS k \sigma_0`. -/
theorem isLasserreSOS_two_mul_iff_isBoundedDegreeSOS (k : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    IsLasserreSOS (2 * k) p g ↔
      ∃ (σ₀ : MvPolynomial (Fin n) ℝ) (σ : Fin m → MvPolynomial (Fin n) ℝ),
        Optimization.SumOfSquares.IsBoundedDegreeSOS k σ₀ ∧
        (∀ j : Fin m, IsSumSq (σ j) ∧ (σ j * g j).totalDegree ≤ 2 * k) ∧
        p = σ₀ + ∑ j : Fin m, σ j * g j := by
  simp only [isLasserreSOS_def,
    Optimization.SumOfSquares.isBoundedDegreeSOS_iff_isSumSq_and_totalDegree_le, and_assoc]

/-- Lasserre's order-`t` SOS lower bound
`f_{\mathrm{sos},\mathbf{g}}^{(t)} = \sup \{ r \in \mathbb{R} :
f - r = \sum_{j=0}^m \sigma_j g_j, \, \deg(\sigma_j g_j) \le t \}` in `EReal`. -/
noncomputable def lasserreSosBound (t : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | IsLasserreSOS t (f - C r) g})

/-- Definitional formula for `lasserreSosBound`. -/
theorem lasserreSosBound_def (t : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    lasserreSosBound t f g =
      sSup ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | IsLasserreSOS t (f - C r) g}) := rfl

/-- Soundness of Lasserre's SOS bound: `f_{\mathrm{sos},\mathbf{g}}^{(t)} \le
f_{*,\mathbf{g}}` for every order `t`. -/
theorem lasserreSosBound_le_polyInf (t : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    lasserreSosBound t f g ≤ polyInf f g := by
  rw [lasserreSosBound_def, polyInf_def]
  refine sSup_le ?_
  rintro a ⟨r, ⟨σ₀, σ, hσ₀_sq, _, hσ_sq, hdecomp⟩, rfl⟩
  refine le_sInf ?_
  rintro b ⟨x, hx, rfl⟩
  rw [mem_basicClosedSet_range_iff] at hx
  have hev := congrArg (eval x) hdecomp
  simp only [map_sub, eval_C, map_add, map_sum, map_mul] at hev
  have hσ₀_nn : 0 ≤ eval x σ₀ := MvPolynomial.isSumSq_eval_nonneg hσ₀_sq x
  have hsum_nn : 0 ≤ ∑ j : Fin m, eval x (σ j) * eval x (g j) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (MvPolynomial.isSumSq_eval_nonneg (hσ_sq j).1 x) (hx j)
  exact EReal.coe_le_coe_iff.mpr (by linarith)

private lemma exists_gpLowerBound_eq_coe_of_nonempty' {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ d)
    (hne : {z | GPFeasible d f z}.Nonempty) :
    ∃ r : ℝ, gpLowerBound d f = (r : EReal) ∧ IsSumOfBinomialSquares (f - C r) :=
  exists_gpLowerBound_eq_coe_of_nonempty hd hd_even hf hne

/-- Comparison with Lasserre's bounded-degree SOS hierarchy: for even `d \ge 2` and
`\deg(f), \deg(g_j) \le d`, `s(f,\mathbf{g}) \le f_{\mathrm{sos},\mathbf{g}}^{(d)}`. -/
theorem sBound_le_lasserreSosBound {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hf : f.totalDegree ≤ d) (hg : ∀ j : Fin m, (g j).totalDegree ≤ d) :
    sBound d f g ≤ lasserreSosBound d f g := by
  rw [sBound_def, lasserreSosBound_def]
  refine sSup_le ?_
  rintro a ⟨lam, hlam, rfl⟩
  dsimp only
  by_cases hne : {z | GPFeasible d (gpLagrangian f g lam) z}.Nonempty
  · have hdegG : (gpLagrangian f g lam).totalDegree ≤ d :=
      totalDegree_gpLagrangian_le hf hg lam
    obtain ⟨r, hr_eq, hr_sobs⟩ :=
      exists_gpLowerBound_eq_coe_of_nonempty' hd hd_even hdegG hne
    rw [hr_eq]
    refine le_sSup ⟨r, ⟨gpLagrangian f g lam - C r, fun j ↦ C (lam j),
      hr_sobs.isSumSq, ?_, fun j ↦ ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact (totalDegree_sub_le _ _).trans (max_le hdegG (by simp))
    · change IsSumSq (C (lam j))
      exact (isSumOfBinomialSquares_C (hlam j)).isSumSq
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact hg j
    · rw [gpLagrangian_def]
      ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [(gpLowerBound_eq_bot_iff hd_even _).mpr hne]
    exact bot_le

end LagrangianAndLasserre

section HyperellipsoidProgram

variable {n m : ℕ}

/-- The hyperellipsoid constraint polynomial
`g_j(x) = 1 - \sum_{i \in B} (x_i / N_i)^d`. -/
noncomputable def hyperellipsoidG (d : ℕ) (N : Fin n → ℝ)
    (B : Finset (Fin n)) : MvPolynomial (Fin n) ℝ :=
  1 - ∑ i ∈ B, C ((N i)⁻¹ ^ d) * X i ^ d

/-- Definitional formula for `hyperellipsoidG`. -/
theorem hyperellipsoidG_def (d : ℕ) (N : Fin n → ℝ) (B : Finset (Fin n)) :
    hyperellipsoidG d N B = 1 - ∑ i ∈ B, C ((N i)⁻¹ ^ d) * X i ^ d := rfl

/-- Evaluation of `hyperellipsoidG d N B` at `0` is `1` whenever `1 ≤ d`. -/
theorem eval_zero_hyperellipsoidG {d : ℕ} (hd : 1 ≤ d)
    (N : Fin n → ℝ) (B : Finset (Fin n)) :
    eval 0 (hyperellipsoidG d N B) = 1 := by
  have hd_ne : d ≠ 0 := by omega
  simp [hyperellipsoidG_def, hd_ne]

private lemma coeff_sub_eq (p q : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    (p - q).coeff α = p.coeff α - q.coeff α := by
  simp

/-- Total degree of `hyperellipsoidG d N B` is at most `d`. -/
theorem totalDegree_hyperellipsoidG_le (d : ℕ) (N : Fin n → ℝ) (B : Finset (Fin n)) :
    (hyperellipsoidG d N B).totalDegree ≤ d := by
  classical
  rw [hyperellipsoidG_def]
  refine (totalDegree_sub_le _ _).trans (max_le (by simp) ?_)
  induction B using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (totalDegree_add _ _).trans (max_le ?_ ih)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_pow _ d).trans (by simp)

/-- Every off-diagonal nonconstant monomial `α` has zero coefficient in `hyperellipsoidG d N B`. -/
theorem coeff_hyperellipsoidG_of_offdiag (d : ℕ) (N : Fin n → ℝ) (B : Finset (Fin n))
    {α : Fin n →₀ ℕ} (h0 : α ≠ 0) (hpure : ∀ i : Fin n, α ≠ pureDegIndex d i) :
    (hyperellipsoidG d N B).coeff α = 0 := by
  rw [hyperellipsoidG_def, coeff_sub_eq, coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h0),
    zero_sub, coeff_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (hpure i))]

/-- Diagonal pure degree-`d` coefficient of `hyperellipsoidG d N B` for `1 ≤ d`. -/
theorem diagCoeff_hyperellipsoidG {d : ℕ} (hd : 1 ≤ d) (N : Fin n → ℝ)
    (B : Finset (Fin n)) (i : Fin n) [DecidablePred (· ∈ B)] :
    diagCoeff (hyperellipsoidG d N B) d i = if i ∈ B then -(N i)⁻¹ ^ d else 0 := by
  have hd_ne : d ≠ 0 := by omega
  rw [diagCoeff_def, hyperellipsoidG_def, coeff_sub_eq, coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (pureDegIndex_ne_zero hd_ne i)),
    zero_sub, coeff_sum, ← Finset.sum_neg_distrib]
  have hterm : ∀ k ∈ B, -(C ((N k)⁻¹ ^ d) * X k ^ d).coeff (pureDegIndex d i) =
      if k = i then -(N i)⁻¹ ^ d else 0 := by
    intro k _
    rw [X_pow_eq_monomial, C_mul_monomial, coeff_monomial]
    simp only [pureDegIndex_def]
    by_cases hki : k = i
    · subst hki
      simp
    · have hne : Finsupp.single k d ≠ Finsupp.single i d :=
        fun h ↦ hki (pureDegIndex_injective hd_ne h)
      simp [hki, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs <;> rfl

/-- The block offset constant
`c_j = \max \{ f_{d,i} N_i^d, 0 : i \in I_j \}`. -/
noncomputable def hyperellipsoidC (f : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (N : Fin n → ℝ) (B : Finset (Fin n)) : ℝ :=
  B.fold max 0 (fun i ↦ diagCoeff f d i * N i ^ d)

/-- Definitional formula for `hyperellipsoidC`. -/
theorem hyperellipsoidC_def (f : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (N : Fin n → ℝ) (B : Finset (Fin n)) :
    hyperellipsoidC f d N B = B.fold max 0 (fun i ↦ diagCoeff f d i * N i ^ d) := rfl

/-- Nonnegativity `0 ≤ hyperellipsoidC f d N B`. -/
theorem hyperellipsoidC_nonneg (f : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (N : Fin n → ℝ) (B : Finset (Fin n)) :
    0 ≤ hyperellipsoidC f d N B := by
  classical
  rw [hyperellipsoidC_def]
  induction B using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.fold_insert hi]
    exact le_max_of_le_right ih

/-- Coordinate upper bound `diagCoeff f d i * N i ^ d ≤ hyperellipsoidC f d N B` for `i ∈ B`. -/
theorem diagCoeff_mul_pow_le_hyperellipsoidC (f : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (N : Fin n → ℝ) {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B) :
    diagCoeff f d i * N i ^ d ≤ hyperellipsoidC f d N B := by
  classical
  rw [hyperellipsoidC_def]
  induction B using Finset.induction_on with
  | empty => exact absurd hi (Finset.notMem_empty i)
  | insert k s hk ih =>
    rw [Finset.fold_insert hk]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih his)

/-- Objective function of the joint hyperellipsoid geometric program:
`\sum_{j=1}^m \mu_j + \sum_{\alpha \in \Delta(f)^{<d}} (d - |\alpha|)
\left[\left(\frac{f_\alpha}{d}\right)^d \left(\frac{\alpha}{\mathbf{z}_\alpha}\right)^\alpha
\right]^{1/(d - |\alpha|)}`. -/
noncomputable def ellipsoidGpObjective (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (p : ((Fin n →₀ ℕ) → Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  (∑ j : Fin m, p.2 j) + gpObjective d f p.1

/-- Definitional formula for `ellipsoidGpObjective`. -/
theorem ellipsoidGpObjective_def (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (p : ((Fin n →₀ ℕ) → Fin n → ℝ) × (Fin m → ℝ)) :
    ellipsoidGpObjective d f p = (∑ j : Fin m, p.2 j) + gpObjective d f p.1 := rfl

/-- Feasibility predicate for the joint hyperellipsoid geometric program. -/
def EllipsoidGPFeasible (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (N : Fin n → ℝ) (I : Fin m → Finset (Fin n))
    (p : ((Fin n →₀ ℕ) → Fin n → ℝ) × (Fin m → ℝ)) : Prop :=
  (∀ α ∈ deltaSet d f, ∀ i : Fin n, 0 ≤ p.1 α i) ∧
  (∀ α ∈ deltaSet d f, ∀ i : Fin n, p.1 α i = 0 ↔ α i = 0) ∧
  (∀ j : Fin m, ∀ i ∈ I j,
    ∑ α ∈ deltaSet d f, p.1 α i + (hyperellipsoidC f d N (I j) / N i ^ d - diagCoeff f d i) ≤
      p.2 j / N i ^ d) ∧
  (∀ α ∈ deltaEqSet d f,
    ∏ i : Fin n, (p.1 α i / (α i : ℝ)) ^ α i = (f.coeff α / (d : ℝ)) ^ d) ∧
  (∀ j : Fin m, hyperellipsoidC f d N (I j) ≤ p.2 j) ∧
  (∀ j : Fin m, 0 < p.2 j)

/-- Definitional formula for `EllipsoidGPFeasible`. -/
theorem ellipsoidGPFeasible_def (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (N : Fin n → ℝ) (I : Fin m → Finset (Fin n))
    (p : ((Fin n →₀ ℕ) → Fin n → ℝ) × (Fin m → ℝ)) :
    EllipsoidGPFeasible d f N I p =
      ((∀ α ∈ deltaSet d f, ∀ i : Fin n, 0 ≤ p.1 α i) ∧
       (∀ α ∈ deltaSet d f, ∀ i : Fin n, p.1 α i = 0 ↔ α i = 0) ∧
       (∀ j : Fin m, ∀ i ∈ I j,
         ∑ α ∈ deltaSet d f, p.1 α i +
           (hyperellipsoidC f d N (I j) / N i ^ d - diagCoeff f d i) ≤
           p.2 j / N i ^ d) ∧
       (∀ α ∈ deltaEqSet d f,
         ∏ i : Fin n, (p.1 α i / (α i : ℝ)) ^ α i = (f.coeff α / (d : ℝ)) ^ d) ∧
       (∀ j : Fin m, hyperellipsoidC f d N (I j) ≤ p.2 j) ∧
       (∀ j : Fin m, 0 < p.2 j)) := rfl

/-- Optimal value `\rho` of the joint hyperellipsoid geometric program in `EReal`. -/
noncomputable def ellipsoidGpRho (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (N : Fin n → ℝ) (I : Fin m → Finset (Fin n)) : EReal :=
  sInf ((fun p ↦ (ellipsoidGpObjective d f p : EReal)) ''
    {p | EllipsoidGPFeasible d f N I p})

/-- Definitional formula for `ellipsoidGpRho`. -/
theorem ellipsoidGpRho_def (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (N : Fin n → ℝ) (I : Fin m → Finset (Fin n)) :
    ellipsoidGpRho d f N I =
      sInf ((fun p ↦ (ellipsoidGpObjective d f p : EReal)) ''
        {p | EllipsoidGPFeasible d f N I p}) := rfl

/-- Nonnegativity of `ellipsoidGpObjective d f p` on `EllipsoidGPFeasible` when `d` is even. -/
theorem ellipsoidGpObjective_nonneg {d : ℕ} (hd_even : Even d)
    (f : MvPolynomial (Fin n) ℝ) (N : Fin n → ℝ) (I : Fin m → Finset (Fin n))
    {p : ((Fin n →₀ ℕ) → Fin n → ℝ) × (Fin m → ℝ)}
    (hp : EllipsoidGPFeasible d f N I p) :
    0 ≤ ellipsoidGpObjective d f p := by
  rw [ellipsoidGpObjective_def]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ (hp.2.2.2.2.2 j).le) ?_
  rw [gpObjective_def]
  exact Finset.sum_nonneg fun α hα ↦
    gpSummand_nonneg hd_even f (hp.1 α (mem_deltaLtSet_iff.mp hα).1)

private lemma exists_coe_eq_sInf_image_nonneg {α : Type*} {S : Set α} {φ : α → ℝ}
    (hne : S.Nonempty) (hnn : ∀ x ∈ S, 0 ≤ φ x) :
    ∃ r : ℝ, 0 ≤ r ∧ sInf ((fun x ↦ (φ x : EReal)) '' S) = (r : EReal) ∧
      IsGLB (φ '' S) r := by
  have himg_ne : (φ '' S).Nonempty := hne.image φ
  have hbdd : BddBelow (φ '' S) := ⟨0, by rintro y ⟨x, hx, rfl⟩; exact hnn x hx⟩
  let r : ℝ := sInf (φ '' S)
  have hr_glb : IsGLB (φ '' S) r := isGLB_csInf himg_ne hbdd
  have hr_nn : 0 ≤ r := hr_glb.2 (by rintro y ⟨x, hx, rfl⟩; exact hnn x hx)
  refine ⟨r, hr_nn, ?_, hr_glb⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀⟩ := hne
    let a : EReal := sInf ((fun x ↦ (φ x : EReal)) '' S)
    have htop_lt : a < ⊤ :=
      (sInf_le (Set.mem_image_of_mem _ hx₀)).trans_lt (EReal.coe_lt_top (φ x₀))
    have hbot_le : ((0 : ℝ) : EReal) ≤ a :=
      le_sInf (by rintro y ⟨x, hx, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hnn x hx))
    have hne_top : a ≠ ⊤ := htop_lt.ne
    have hne_bot : a ≠ ⊥ := fun hbot ↦ by
      rw [hbot] at hbot_le
      exact absurd hbot_le (not_le_of_gt (EReal.bot_lt_coe 0))
    have ha_eq : (a.toReal : EReal) = a := EReal.coe_toReal hne_top hne_bot
    change a ≤ (r : EReal)
    rw [← ha_eq, EReal.coe_le_coe_iff]
    refine hr_glb.2 ?_
    rintro y ⟨x, hx, rfl⟩
    have hle : (a.toReal : EReal) ≤ (φ x : EReal) := by
      rw [ha_eq]
      exact sInf_le (Set.mem_image_of_mem _ hx)
    exact EReal.coe_le_coe_iff.mp hle
  · refine le_sInf ?_
    rintro y ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hr_glb.1 (Set.mem_image_of_mem φ hx))

private lemma exists_coe_eq_sSup_of_bdd {S : Set EReal}
    (hlo : ∃ r₀ : ℝ, (r₀ : EReal) ∈ S) (hhi : ∃ u : ℝ, ∀ x ∈ S, x ≤ (u : EReal)) :
    ∃ s : ℝ, sSup S = (s : EReal) := by
  obtain ⟨r₀, hr₀⟩ := hlo
  obtain ⟨u, hu⟩ := hhi
  have hle_u : sSup S ≤ (u : EReal) := sSup_le hu
  have hr₀_le : (r₀ : EReal) ≤ sSup S := le_sSup hr₀
  have hne_top : sSup S ≠ ⊤ := (hle_u.trans_lt (EReal.coe_lt_top u)).ne
  have hne_bot : sSup S ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hr₀_le
    exact absurd hr₀_le (not_le_of_gt (EReal.bot_lt_coe r₀))
  exact ⟨(sSup S).toReal, (EReal.coe_toReal hne_top hne_bot).symm⟩

private lemma deltaSet_gpLagrangian_ellipsoid (d : ℕ)
    (f : MvPolynomial (Fin n) ℝ) (N : Fin n → ℝ) (I : Fin m → Finset (Fin n))
    (lam : Fin m → ℝ) :
    deltaSet d (gpLagrangian f (fun j ↦ hyperellipsoidG d N (I j)) lam) = deltaSet d f := by
  let G : MvPolynomial (Fin n) ℝ := gpLagrangian f (fun j ↦ hyperellipsoidG d N (I j)) lam
  have hcoeff_off : ∀ α : Fin n →₀ ℕ, α ≠ 0 → (∀ i : Fin n, α ≠ pureDegIndex d i) →
      G.coeff α = f.coeff α := by
    intro α h0 hpure
    dsimp only [G]
    rw [gpLagrangian_def, coeff_sub_eq, coeff_sum]
    have hsum0 : ∑ j : Fin m, (C (lam j) * hyperellipsoidG d N (I j)).coeff α = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [coeff_C_mul, coeff_hyperellipsoidG_of_offdiag d N (I j) h0 hpure, mul_zero]
    rw [hsum0, sub_zero]
  ext α
  rw [mem_deltaSet_iff, mem_deltaSet_iff, mem_omegaSet_iff, mem_omegaSet_iff]
  refine ⟨fun ⟨⟨hc, hnorm, h0, hpure⟩, hnsq⟩ ↦ ?_, fun ⟨⟨hc, hnorm, h0, hpure⟩, hnsq⟩ ↦ ?_⟩
  · have hceq := hcoeff_off α h0 hpure
    rw [hceq] at hc hnsq
    exact ⟨⟨hc, hnorm, h0, hpure⟩, hnsq⟩
  · have hceq := hcoeff_off α h0 hpure
    rw [hceq]
    exact ⟨⟨hc, hnorm, h0, hpure⟩, hnsq⟩

private lemma deltaLtSet_gpLagrangian_ellipsoid (d : ℕ)
    (f : MvPolynomial (Fin n) ℝ) (N : Fin n → ℝ) (I : Fin m → Finset (Fin n))
    (lam : Fin m → ℝ) :
    deltaLtSet d (gpLagrangian f (fun j ↦ hyperellipsoidG d N (I j)) lam) =
      deltaLtSet d f := by
  ext α
  simp [deltaLtSet_def, deltaSet_gpLagrangian_ellipsoid d]

private lemma deltaEqSet_gpLagrangian_ellipsoid (d : ℕ)
    (f : MvPolynomial (Fin n) ℝ) (N : Fin n → ℝ) (I : Fin m → Finset (Fin n))
    (lam : Fin m → ℝ) :
    deltaEqSet d (gpLagrangian f (fun j ↦ hyperellipsoidG d N (I j)) lam) =
      deltaEqSet d f := by
  ext α
  simp [deltaEqSet_def, deltaSet_gpLagrangian_ellipsoid d]

/-- Objective invariance of the Lagrangian under hyperellipsoid constraints. -/
theorem gpObjective_gpLagrangian_ellipsoid (d : ℕ)
    (f : MvPolynomial (Fin n) ℝ) (N : Fin n → ℝ) (I : Fin m → Finset (Fin n))
    (lam : Fin m → ℝ) (z : (Fin n →₀ ℕ) → Fin n → ℝ) :
    gpObjective d (gpLagrangian f (fun j ↦ hyperellipsoidG d N (I j)) lam) z =
      gpObjective d f z := by
  rw [gpObjective_def, gpObjective_def, deltaLtSet_gpLagrangian_ellipsoid d]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hmem := mem_omegaSet_iff.mp (deltaSet_subset_omegaSet d f (mem_deltaLtSet_iff.mp hα).1)
  have hcoeff : (gpLagrangian f (fun j ↦ hyperellipsoidG d N (I j)) lam).coeff α = f.coeff α := by
    rw [gpLagrangian_def, coeff_sub_eq, coeff_sum]
    have hsum0 : ∑ j : Fin m, (C (lam j) * hyperellipsoidG d N (I j)).coeff α = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [coeff_C_mul, coeff_hyperellipsoidG_of_offdiag d N (I j) hmem.2.2.1 hmem.2.2.2,
          mul_zero]
    rw [hsum0, sub_zero]
  simp [gpSummand_def, hcoeff]

private lemma diagCoeff_gpLagrangian_ellipsoid {d : ℕ} (hd : 2 ≤ d)
    (f : MvPolynomial (Fin n) ℝ) (N : Fin n → ℝ) (I : Fin m → Finset (Fin n))
    (hdisj : Pairwise (fun j₁ j₂ : Fin m ↦ Disjoint (I j₁) (I j₂)))
    (lam : Fin m → ℝ) {j : Fin m} {i : Fin n} (hi : i ∈ I j) :
    diagCoeff (gpLagrangian f (fun k ↦ hyperellipsoidG d N (I k)) lam) d i =
      diagCoeff f d i + lam j / N i ^ d := by
  classical
  have hd1 : 1 ≤ d := by omega
  rw [gpLagrangian_def, diagCoeff_sub, diagCoeff_sum]
  have hsum : ∑ k : Fin m, diagCoeff (C (lam k) * hyperellipsoidG d N (I k)) d i =
      -(lam j / N i ^ d) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        diagCoeff (C (lam k) * hyperellipsoidG d N (I k)) d i =
          if k = j then -(lam j / N i ^ d) else 0 := by
      intro k _
      rw [diagCoeff_C_mul, diagCoeff_hyperellipsoidG hd1 N (I k) i]
      by_cases hkj : k = j
      · subst hkj
        simp [hi, inv_pow, div_eq_mul_inv]
      · have hnot : i ∉ I k := fun hik ↦ Finset.disjoint_left.mp (hdisj hkj) hik hi
        simp [hkj, hnot]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  rw [hsum, sub_neg_eq_add]

/-- Feasibility characterization for the unconstrained GP of the hyperellipsoid Lagrangian. -/
theorem gpFeasible_gpLagrangian_ellipsoid_iff {d : ℕ} (hd : 2 ≤ d)
    (f : MvPolynomial (Fin n) ℝ) (N : Fin n → ℝ) (I : Fin m → Finset (Fin n))
    (hdisj : Pairwise (fun j₁ j₂ : Fin m ↦ Disjoint (I j₁) (I j₂)))
    (hcov : Finset.univ.biUnion I = Finset.univ)
    (lam : Fin m → ℝ) (z : (Fin n →₀ ℕ) → Fin n → ℝ) :
    GPFeasible d (gpLagrangian f (fun j ↦ hyperellipsoidG d N (I j)) lam) z ↔
      (∀ α ∈ deltaSet d f, ∀ i : Fin n, 0 ≤ z α i) ∧
      (∀ α ∈ deltaSet d f, ∀ i : Fin n, z α i = 0 ↔ α i = 0) ∧
      (∀ j : Fin m, ∀ i ∈ I j,
        ∑ α ∈ deltaSet d f, z α i ≤ diagCoeff f d i + lam j / N i ^ d) ∧
      (∀ α ∈ deltaEqSet d f,
        ∏ i : Fin n, (z α i / (α i : ℝ)) ^ α i = (f.coeff α / (d : ℝ)) ^ d) := by
  let G : MvPolynomial (Fin n) ℝ := gpLagrangian f (fun j ↦ hyperellipsoidG d N (I j)) lam
  have hdelta : deltaSet d G = deltaSet d f := deltaSet_gpLagrangian_ellipsoid d f N I lam
  have hdeltaEq : deltaEqSet d G = deltaEqSet d f := deltaEqSet_gpLagrangian_ellipsoid d f N I lam
  have hcoeffEq : ∀ α ∈ deltaEqSet d f, G.coeff α = f.coeff α := by
    intro α hα
    have hmem := mem_omegaSet_iff.mp (deltaSet_subset_omegaSet d f (mem_deltaEqSet_iff.mp hα).1)
    dsimp only [G]
    rw [gpLagrangian_def, coeff_sub_eq, coeff_sum]
    have hsum0 : ∑ j : Fin m, (C (lam j) * hyperellipsoidG d N (I j)).coeff α = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [coeff_C_mul, coeff_hyperellipsoidG_of_offdiag d N (I j) hmem.2.2.1 hmem.2.2.2,
          mul_zero]
    rw [hsum0, sub_zero]
  change (∀ α ∈ deltaSet d G, ∀ i : Fin n, 0 ≤ z α i) ∧
    (∀ α ∈ deltaSet d G, ∀ i : Fin n, z α i = 0 ↔ α i = 0) ∧
    (∀ i : Fin n, ∑ α ∈ deltaSet d G, z α i ≤ diagCoeff G d i) ∧
    (∀ α ∈ deltaEqSet d G,
      ∏ i : Fin n, (z α i / (α i : ℝ)) ^ α i = (G.coeff α / (d : ℝ)) ^ d) ↔ _
  rw [hdelta, hdeltaEq]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun j i hi ↦ ?_, fun α hα ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun i ↦ ?_, fun α hα ↦ ?_⟩⟩
  · rw [← diagCoeff_gpLagrangian_ellipsoid hd f N I hdisj lam hi]
    exact h3 i
  · rw [← hcoeffEq α hα]
    exact h4 α hα
  · have hi_mem : i ∈ Finset.univ.biUnion I := hcov ▸ Finset.mem_univ i
    rw [Finset.mem_biUnion] at hi_mem
    obtain ⟨j, _, hij⟩ := hi_mem
    rw [diagCoeff_gpLagrangian_ellipsoid hd f N I hdisj lam hij]
    exact h3 j i hij
  · rw [hcoeffEq α hα]
    exact h4 α hα

/-- Joint geometric-programming formula on a product of hyperellipsoids:
assuming `1 ≤ m`, `d ≥ 2` is an even integer with `f.totalDegree ≤ d`, `N i > 0` for all `i`,
and `I : Fin m → Finset (Fin n)` is a disjoint cover of `Finset.univ`, setting
`g j = 1 - ∑ i ∈ I j, (x_i / N_i)^d` and `c j = max { f_{d,i} N_i^d, 0 : i ∈ I j }` gives
`s(f,\mathbf{g}) = f(0) + \sum_{j=1}^m c_j - \rho` in `EReal`. -/
theorem the_algorithm {d : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d) (hd_even : Even d)
    (f : MvPolynomial (Fin n) ℝ) (hf : f.totalDegree ≤ d)
    (N : Fin n → ℝ) (hN : ∀ i : Fin n, 0 < N i)
    (I : Fin m → Finset (Fin n))
    (hdisj : Pairwise (fun j₁ j₂ : Fin m ↦ Disjoint (I j₁) (I j₂)))
    (hcov : Finset.univ.biUnion I = Finset.univ) :
    let g : Fin m → MvPolynomial (Fin n) ℝ := fun j ↦ hyperellipsoidG d N (I j)
    let c : Fin m → ℝ := fun j ↦ hyperellipsoidC f d N (I j)
    sBound d f g = ((eval 0 f + ∑ j : Fin m, c j : ℝ) : EReal) - ellipsoidGpRho d f N I := by
  intro g c
  have hd1 : 1 ≤ d := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdegG : ∀ lam : Fin m → ℝ, (gpLagrangian f g lam).totalDegree ≤ d := fun lam ↦
    totalDegree_gpLagrangian_le hf (fun j ↦ totalDegree_hyperellipsoidG_le d N (I j)) lam
  have heval0G : ∀ lam : Fin m → ℝ, eval 0 (gpLagrangian f g lam) = eval 0 f - ∑ j, lam j := by
    intro lam
    have hconst : ∀ j : Fin m, constantCoeff (g j) = 1 := fun j ↦ by
      have h1 := eval_zero_hyperellipsoidG hd1 N (I j)
      rwa [eval_zero] at h1
    simp only [eval_zero, gpLagrangian_def, map_sub, map_sum, map_mul, constantCoeff_C,
      hconst, mul_one]
  have hdir1 : ∀ lam : Fin m → ℝ, (∀ j, 0 ≤ lam j) →
      gpLowerBound d (gpLagrangian f g lam) ≤
        ((eval 0 f + ∑ j : Fin m, c j : ℝ) : EReal) - ellipsoidGpRho d f N I := by
    intro lam hlam
    by_cases hne : {z | GPFeasible d (gpLagrangian f g lam) z}.Nonempty
    · obtain ⟨z, hz⟩ := hne
      have hz' := (gpFeasible_gpLagrangian_ellipsoid_iff hd f N I hdisj hcov lam z).mp hz
      have hfeas_ell : ∀ ε : ℝ, 0 < ε →
          EllipsoidGPFeasible d f N I (z, fun j ↦ lam j + ε / (m : ℝ) + c j) := by
        intro ε hε
        refine ⟨hz'.1, hz'.2.1, fun j i hi ↦ ?_, hz'.2.2.2, fun j ↦ ?_, fun j ↦ ?_⟩
        · have hNd_pos : 0 < N i ^ d := pow_pos (hN i) d
          have hle_lam := hz'.2.2.1 j i hi
          have hle_mu : diagCoeff f d i + lam j / N i ^ d ≤
              diagCoeff f d i + (lam j + ε / (m : ℝ)) / N i ^ d :=
            add_le_add_right (div_le_div_of_nonneg_right
              (le_add_of_nonneg_right (a := lam j) (div_pos hε hm_pos).le) hNd_pos.le)
              (diagCoeff f d i)
          have hle_final : ∑ α ∈ deltaSet d f, z α i ≤
              diagCoeff f d i + (lam j + ε / (m : ℝ)) / N i ^ d :=
            hle_lam.trans hle_mu
          have hdiv_split : (lam j + ε / (m : ℝ) + c j) / N i ^ d =
              (lam j + ε / (m : ℝ)) / N i ^ d + c j / N i ^ d := add_div _ _ _
          dsimp only
          rw [hdiv_split]
          linarith
        · have h1 : 0 ≤ lam j + ε / (m : ℝ) := add_nonneg (hlam j) (div_pos hε hm_pos).le
          linarith
        · have h1 : 0 < lam j + ε / (m : ℝ) := add_pos_of_nonneg_of_pos (hlam j) (div_pos hε hm_pos)
          have h2 : 0 ≤ c j := hyperellipsoidC_nonneg f d N (I j)
          linarith
      have hell_ne : {p | EllipsoidGPFeasible d f N I p}.Nonempty :=
        ⟨_, hfeas_ell 1 zero_lt_one⟩
      obtain ⟨ρ, _, hρ_eq, hρ_glb⟩ := exists_coe_eq_sInf_image_nonneg hell_ne
        (fun p hp ↦ ellipsoidGpObjective_nonneg hd_even f N I hp)
      have hρ_le_of_feas : ∀ z', GPFeasible d (gpLagrangian f g lam) z' →
          ρ ≤ ∑ j : Fin m, lam j + ∑ j : Fin m, c j + gpObjective d f z' := by
        intro z' hz'
        have hz'' := (gpFeasible_gpLagrangian_ellipsoid_iff hd f N I hdisj hcov lam z').mp hz'
        have hfeas_ell' : ∀ ε : ℝ, 0 < ε →
            EllipsoidGPFeasible d f N I (z', fun j ↦ lam j + ε / (m : ℝ) + c j) := by
          intro ε hε
          refine ⟨hz''.1, hz''.2.1, fun j i hi ↦ ?_, hz''.2.2.2, fun j ↦ ?_, fun j ↦ ?_⟩
          · have hNd_pos : 0 < N i ^ d := pow_pos (hN i) d
            have hle_lam := hz''.2.2.1 j i hi
            have hle_mu : diagCoeff f d i + lam j / N i ^ d ≤
                diagCoeff f d i + (lam j + ε / (m : ℝ)) / N i ^ d :=
              add_le_add_right (div_le_div_of_nonneg_right
                (le_add_of_nonneg_right (a := lam j) (div_pos hε hm_pos).le) hNd_pos.le)
                (diagCoeff f d i)
            have hle_final : ∑ α ∈ deltaSet d f, z' α i ≤
                diagCoeff f d i + (lam j + ε / (m : ℝ)) / N i ^ d :=
              hle_lam.trans hle_mu
            have hdiv_split : (lam j + ε / (m : ℝ) + c j) / N i ^ d =
                (lam j + ε / (m : ℝ)) / N i ^ d + c j / N i ^ d := add_div _ _ _
            dsimp only
            rw [hdiv_split]
            linarith
          · have h1 : 0 ≤ lam j + ε / (m : ℝ) := add_nonneg (hlam j) (div_pos hε hm_pos).le
            linarith
          · have h1 : 0 < lam j + ε / (m : ℝ) :=
              add_pos_of_nonneg_of_pos (hlam j) (div_pos hε hm_pos)
            have h2 : 0 ≤ c j := hyperellipsoidC_nonneg f d N (I j)
            linarith
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hobj_mem : ellipsoidGpObjective d f (z', fun j ↦ lam j + ε / (m : ℝ) + c j) ∈
            ellipsoidGpObjective d f '' {p | EllipsoidGPFeasible d f N I p} :=
          Set.mem_image_of_mem _ (hfeas_ell' ε hε)
        have hobj_eq : ellipsoidGpObjective d f (z', fun j ↦ lam j + ε / (m : ℝ) + c j) =
            (∑ j : Fin m, lam j + ∑ j : Fin m, c j + gpObjective d f z') + ε := by
          rw [ellipsoidGpObjective_def]
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hm_cancel : (m : ℝ) * (ε / (m : ℝ)) = ε := mul_div_cancel₀ ε hm_pos.ne'
          linarith
        have hle := hρ_glb.1 hobj_mem
        linarith
      obtain ⟨r_lam, _, hr_lam_eq, hr_lam_glb⟩ := exists_coe_eq_sInf_image_nonneg ⟨z, hz⟩
        (fun _ h ↦ gpObjective_nonneg hd_even (gpLagrangian f g lam) h)
      have hr_lam_ge : ρ - ∑ j : Fin m, lam j - ∑ j : Fin m, c j ≤ r_lam := by
        refine hr_lam_glb.2 ?_
        rintro y ⟨z', hz', rfl⟩
        dsimp only
        rw [gpObjective_gpLagrangian_ellipsoid d f N I lam z']
        linarith [hρ_le_of_feas z' hz']
      have hrho_lam_eq : gpRho d (gpLagrangian f g lam) = (r_lam : EReal) := hr_lam_eq
      have hrho_ell_eq : ellipsoidGpRho d f N I = (ρ : EReal) := hρ_eq
      rw [gpLowerBound_def, heval0G, hrho_lam_eq, hrho_ell_eq, ← EReal.coe_sub, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [(gpLowerBound_eq_bot_iff hd_even _).mpr hne]
      exact bot_le
  have hdir2_pt : ∀ (z : (Fin n →₀ ℕ) → Fin n → ℝ) (μ : Fin m → ℝ),
      EllipsoidGPFeasible d f N I (z, μ) →
      ((eval 0 f + ∑ j : Fin m, c j - ellipsoidGpObjective d f (z, μ) : ℝ) : EReal) ≤
        sBound d f g := by
    intro z μ hp
    let lam : Fin m → ℝ := fun j ↦ μ j - c j
    have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ sub_nonneg.mpr (hp.2.2.2.2.1 j)
    have hz_feas : GPFeasible d (gpLagrangian f g lam) z := by
      rw [gpFeasible_gpLagrangian_ellipsoid_iff hd f N I hdisj hcov lam z]
      refine ⟨hp.1, hp.2.1, fun j i hi ↦ ?_, hp.2.2.2.1⟩
      have hle := hp.2.2.1 j i hi
      dsimp only [lam, c] at hle ⊢
      rw [sub_div]
      linarith
    obtain ⟨r_lam, _, hr_lam_eq, hr_lam_glb⟩ := exists_coe_eq_sInf_image_nonneg
      (S := {z | GPFeasible d (gpLagrangian f g lam) z}) ⟨z, hz_feas⟩
      (fun _ h ↦ gpObjective_nonneg hd_even (gpLagrangian f g lam) h)
    have hr_lam_le : r_lam ≤ gpObjective d f z := by
      rw [← gpObjective_gpLagrangian_ellipsoid d f N I lam z]
      exact hr_lam_glb.1 (Set.mem_image_of_mem _ hz_feas)
    have hobj_id : eval 0 f + ∑ j : Fin m, c j - ellipsoidGpObjective d f (z, μ) =
        eval 0 f - ∑ j : Fin m, lam j - gpObjective d f z := by
      rw [ellipsoidGpObjective_def]
      simp only [lam, Finset.sum_sub_distrib]
      ring
    have hgp_eq : gpLowerBound d (gpLagrangian f g lam) =
        ((eval 0 f - ∑ j : Fin m, lam j - r_lam : ℝ) : EReal) := by
      have hrho_lam_eq : gpRho d (gpLagrangian f g lam) = (r_lam : EReal) := hr_lam_eq
      rw [gpLowerBound_def, heval0G, hrho_lam_eq, ← EReal.coe_sub]
    have hle_gp :
        ((eval 0 f + ∑ j : Fin m, c j - ellipsoidGpObjective d f (z, μ) : ℝ) : EReal) ≤
          gpLowerBound d (gpLagrangian f g lam) := by
      rw [hobj_id, hgp_eq, EReal.coe_le_coe_iff]
      exact sub_le_sub_left hr_lam_le (eval 0 f - ∑ j : Fin m, lam j)
    exact hle_gp.trans (le_sSup (Set.mem_image_of_mem _ hlam_nn))
  refine le_antisymm (sSup_le ?_) ?_
  · rintro a ⟨lam, hlam, rfl⟩
    exact hdir1 lam hlam
  · by_cases hell_ne : {p | EllipsoidGPFeasible d f N I p}.Nonempty
    · obtain ⟨ρ, _, hρ_eq, hρ_glb⟩ := exists_coe_eq_sInf_image_nonneg hell_ne
        (fun p hp ↦ ellipsoidGpObjective_nonneg hd_even f N I hp)
      have hrho_ell_eq : ellipsoidGpRho d f N I = (ρ : EReal) := hρ_eq
      obtain ⟨⟨z₀, μ₀⟩, hp₀⟩ := hell_ne
      have hs_lo : ∃ r₀ : ℝ, (r₀ : EReal) ∈
          (fun lam : Fin m → ℝ ↦ gpLowerBound d (gpLagrangian f g lam)) ''
            {lam : Fin m → ℝ | ∀ j, 0 ≤ lam j} := by
        let lam₀ : Fin m → ℝ := fun j ↦ μ₀ j - c j
        have hlam₀_nn : ∀ j, 0 ≤ lam₀ j := fun j ↦ sub_nonneg.mpr (hp₀.2.2.2.2.1 j)
        have hz₀_feas : GPFeasible d (gpLagrangian f g lam₀) z₀ := by
          rw [gpFeasible_gpLagrangian_ellipsoid_iff hd f N I hdisj hcov lam₀ z₀]
          refine ⟨hp₀.1, hp₀.2.1, fun j i hi ↦ ?_, hp₀.2.2.2.1⟩
          have hle := hp₀.2.2.1 j i hi
          dsimp only [lam₀, c] at hle ⊢
          rw [sub_div]
          linarith
        obtain ⟨r₀, hr₀_eq, _⟩ := exists_gpLowerBound_eq_coe_of_nonempty' hd hd_even (hdegG lam₀)
          ⟨z₀, hz₀_feas⟩
        exact ⟨r₀, lam₀, hlam₀_nn, hr₀_eq⟩
      have hs_hi : ∃ u : ℝ, ∀ x ∈
          (fun lam : Fin m → ℝ ↦ gpLowerBound d (gpLagrangian f g lam)) ''
            {lam : Fin m → ℝ | ∀ j, 0 ≤ lam j},
          x ≤ (u : EReal) := by
        refine ⟨eval 0 f + ∑ j : Fin m, c j - ρ, ?_⟩
        rintro x ⟨lam, hlam, rfl⟩
        have h := hdir1 lam hlam
        rwa [hrho_ell_eq, ← EReal.coe_sub] at h
      obtain ⟨s, hs_eq⟩ := exists_coe_eq_sSup_of_bdd hs_lo hs_hi
      change _ ≤ sBound d f g
      rw [sBound_def, hs_eq, hrho_ell_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hρ_ge : eval 0 f + ∑ j : Fin m, c j - s ≤ ρ := by
        refine hρ_glb.2 ?_
        rintro y ⟨⟨z, μ⟩, hp, rfl⟩
        have hpt := hdir2_pt z μ hp
        rw [sBound_def, hs_eq, EReal.coe_le_coe_iff] at hpt
        linarith
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hell_ne
      have hrho_top : ellipsoidGpRho d f N I = ⊤ := by
        rw [ellipsoidGpRho_def, hell_ne, Set.image_empty, sInf_empty]
      rw [hrho_top, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      exact bot_le

end HyperellipsoidProgram

end Papers.arxiv_2510_03105
