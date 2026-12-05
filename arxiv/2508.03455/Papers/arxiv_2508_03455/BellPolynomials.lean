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

public import Papers.arxiv_2508_03455.Defs

import PaperLib.Analysis.Calculus.FaaDiBruno
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Partial Bell Polynomials, Faà di Bruno Jets, and Characteristic Scaling Bounds

This module develops the algebraic, combinatorial, and analytic properties of the partial Bell
polynomials `bellPoly`, Faà di Bruno jets `bellJet` and `periodicBellJet`, and formal jet
derivatives `bellFormalDeriv` used throughout the stability and consistency analysis of
`arXiv:2508.03455v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_03455.bellDenom_dvd_factorial`,
  `Papers.arxiv_2508_03455.iteratedDeriv_comp_eq_sum_bellJet`,
  `Papers.arxiv_2508_03455.periodicIteratedDeriv_comp_eq_sum_periodicBellJet`: integrality of
  Bell coefficients and classical real and periodic Faà di Bruno identities.
* `Papers.arxiv_2508_03455.bellPoly_one`, `Papers.arxiv_2508_03455.bellJet_one`,
  `Papers.arxiv_2508_03455.periodicBellJet_one`, `Papers.arxiv_2508_03455.bellPoly_self`,
  `Papers.arxiv_2508_03455.bellJet_self`, `Papers.arxiv_2508_03455.periodicBellJet_self`,
  `Papers.arxiv_2508_03455.bellPoly_congr`: boundary evaluations (`k = 1`, `k = l`, `l = 2`,
  and empty index regimes) and variable-support congruence up to order `l - k + 1`.
* `Papers.arxiv_2508_03455.bellBoundPoly`, `Papers.arxiv_2508_03455.abs_bellPoly_le`,
  `Papers.arxiv_2508_03455.abs_bellPoly_le_mul`, `Papers.arxiv_2508_03455.bellLipConst`,
  `Papers.arxiv_2508_03455.abs_bellPoly_sub_bellPoly_le`: monotone polynomial growth and local
  Lipschitz difference bounds.
* `Papers.arxiv_2508_03455.exists_two_le_pos_of_mem_bellIndices`,
  `Papers.arxiv_2508_03455.abs_bellPoly_char_le`,
  `Papers.arxiv_2508_03455.abs_bellPoly_self_char_le`: $\Delta t$-scaling estimates for
  approximate backward characteristics.
* `Papers.arxiv_2508_03455.bellFormalDeriv`,
  `Papers.arxiv_2508_03455.hasDerivAt_bellPoly`,
  `Papers.arxiv_2508_03455.bellFormalDeriv_add_eq_bellPoly_succ`: formal jet derivative chain
  rule and combinatorial Bell polynomial recurrence.

## Source correspondence

* Source file: `FSL_main.tex` (`arXiv:2508.03455v2`),
  Section 4 and Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03455

open scoped ContDiff

/-! ### 1. Bridge to `Analysis.faaDiBrunoPartitions` and classical Faà di Bruno -/

private def toFaaDiBruno (l : ℕ) (α : Fin l → ℕ) : Fin (l + 1) → ℕ :=
  Fin.cases 0 α

private def ofFaaDiBruno (l : ℕ) (ℓ : Fin (l + 1) → ℕ) : Fin l → ℕ :=
  fun j ↦ ℓ j.succ

private lemma ofFaaDiBruno_toFaaDiBruno (l : ℕ) (α : Fin l → ℕ) :
    ofFaaDiBruno l (toFaaDiBruno l α) = α := by
  ext j
  simp [ofFaaDiBruno, toFaaDiBruno]

private lemma toFaaDiBruno_ofFaaDiBruno {l : ℕ} {ℓ : Fin (l + 1) → ℕ} (h0 : ℓ 0 = 0) :
    toFaaDiBruno l (ofFaaDiBruno l ℓ) = ℓ := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [toFaaDiBruno, h0]
  · simp [toFaaDiBruno, ofFaaDiBruno]

private lemma prod_attach_Icc_eq_prod_fin {M : Type*} [CommMonoid M] (l : ℕ)
    (ℓ : Fin (l + 1) → ℕ) (F : ℕ → ℕ → M) :
    (∏ x ∈ (Finset.Icc 1 l).attach,
      F x.1 (ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩)) =
      ∏ j : Fin l, F (j.1 + 1) (ℓ j.succ) := by
  symm
  refine Finset.prod_bij
    (fun (j : Fin l) _ ↦ ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j.1, j.2⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun j₁ _ j₂ _ h ↦ ?_)
    (fun y _ ↦ ?_)
    (fun j _ ↦ rfl)
  · have hval : j₁.1 + 1 = j₂.1 + 1 := congrArg Subtype.val h
    exact Fin.ext (by omega)
  · have hy := Finset.mem_Icc.mp y.2
    refine ⟨⟨y.1 - 1, by omega⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    dsimp
    omega

private lemma sum_attach_Icc_eq_sum_fin {A : Type*} [AddCommMonoid A] (l : ℕ)
    (ℓ : Fin (l + 1) → ℕ) (F : ℕ → ℕ → A) :
    (∑ x ∈ (Finset.Icc 1 l).attach,
      F x.1 (ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩)) =
      ∑ j : Fin l, F (j.1 + 1) (ℓ j.succ) := by
  symm
  refine Finset.sum_bij
    (fun (j : Fin l) _ ↦ ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j.1, j.2⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun j₁ _ j₂ _ h ↦ ?_)
    (fun y _ ↦ ?_)
    (fun j _ ↦ rfl)
  · have hval : j₁.1 + 1 = j₂.1 + 1 := congrArg Subtype.val h
    exact Fin.ext (by omega)
  · have hy := Finset.mem_Icc.mp y.2
    refine ⟨⟨y.1 - 1, by omega⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    dsimp
    omega

private lemma toFaaDiBruno_mem_filter {l k : ℕ} {α : Fin l → ℕ} (hα : α ∈ bellIndices l k) :
    toFaaDiBruno l α ∈
      (Analysis.faaDiBrunoPartitions l).filter (fun ℓ ↦ Analysis.faaDiBrunoOrder l ℓ = k) := by
  obtain ⟨hsum, hord⟩ := (mem_bellIndices_iff α).mp hα
  rw [Finset.mem_filter, Analysis.mem_faaDiBrunoPartitions_iff, Analysis.faaDiBrunoOrder_def]
  rw [sum_attach_Icc_eq_sum_fin l (toFaaDiBruno l α) (fun m r ↦ m * r),
    sum_attach_Icc_eq_sum_fin l (toFaaDiBruno l α) (fun _ r ↦ r)]
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · simpa [toFaaDiBruno] using hsum
  · simpa [toFaaDiBruno] using hord

private lemma ofFaaDiBruno_mem_bellIndices {l k : ℕ} {ℓ : Fin (l + 1) → ℕ}
    (hℓ : ℓ ∈ (Analysis.faaDiBrunoPartitions l).filter
      (fun ℓ ↦ Analysis.faaDiBrunoOrder l ℓ = k)) :
    ofFaaDiBruno l ℓ ∈ bellIndices l k := by
  rw [Finset.mem_filter, Analysis.mem_faaDiBrunoPartitions_iff,
    Analysis.faaDiBrunoOrder_def] at hℓ
  rw [sum_attach_Icc_eq_sum_fin l ℓ (fun m r ↦ m * r),
    sum_attach_Icc_eq_sum_fin l ℓ (fun _ r ↦ r)] at hℓ
  obtain ⟨⟨_, hsum⟩, hord⟩ := hℓ
  exact (mem_bellIndices_iff (ofFaaDiBruno l ℓ)).mpr ⟨hsum, hord⟩

private lemma faaDiBrunoDenom_toFaaDiBruno (l : ℕ) (α : Fin l → ℕ) :
    Analysis.faaDiBrunoDenom l (toFaaDiBruno l α) =
      ∏ j : Fin l, (α j).factorial * ((j.1 + 1).factorial) ^ α j := by
  rw [Analysis.faaDiBrunoDenom_def,
    prod_attach_Icc_eq_prod_fin l (toFaaDiBruno l α) (fun m r ↦ r.factorial * m.factorial ^ r)]
  simp [toFaaDiBruno]

/-- Every multi-index $\alpha \in \mathcal{A}_{l,k}$ has stabilizer product dividing $l!$, so the
Bell polynomial coefficients $C_{l,\alpha}$ are positive integers. -/
theorem bellDenom_dvd_factorial {l k : ℕ} {α : Fin l → ℕ} (hα : α ∈ bellIndices l k) :
    (∏ j : Fin l, (α j).factorial * ((j.1 + 1).factorial) ^ α j) ∣ l.factorial := by
  rw [← faaDiBrunoDenom_toFaaDiBruno]
  exact Analysis.faaDiBrunoDenom_dvd_factorial
    (Finset.mem_filter.mp (toFaaDiBruno_mem_filter hα)).1

/-- Integer quotient representation of `bellCoeff l α` for $\alpha \in \mathcal{A}_{l,k}$. -/
theorem bellCoeff_eq_natCast {l k : ℕ} {α : Fin l → ℕ} (hα : α ∈ bellIndices l k) :
    bellCoeff l α =
      ((l.factorial / ∏ j : Fin l, (α j).factorial * ((j.1 + 1).factorial) ^ α j : ℕ) : ℝ) := by
  rw [bellCoeff_def]
  have hdvd := bellDenom_dvd_factorial hα
  have hpos : (0 : ℝ) <
      ((∏ j : Fin l, (α j).factorial * ((j.1 + 1).factorial) ^ α j : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun j _ ↦
      Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.factorial_pos _))
  rw [Nat.cast_div hdvd hpos.ne']
  push_cast
  rfl

private lemma bellCoeff_eq_faaDiBrunoCoeff {l k : ℕ} {α : Fin l → ℕ}
    (hα : α ∈ bellIndices l k) :
    bellCoeff l α = (Analysis.faaDiBrunoCoeff l (toFaaDiBruno l α) : ℝ) := by
  rw [bellCoeff_eq_natCast hα, Analysis.faaDiBrunoCoeff_def, faaDiBrunoDenom_toFaaDiBruno]

private lemma faaDiBrunoOrder_mem_Icc {l : ℕ} (hl : 1 ≤ l) {ℓ : Fin (l + 1) → ℕ}
    (hℓ : ℓ ∈ Analysis.faaDiBrunoPartitions l) :
    Analysis.faaDiBrunoOrder l ℓ ∈ Finset.Icc 1 l := by
  have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ).2
  rw [sum_attach_Icc_eq_sum_fin l ℓ (fun m r ↦ m * r)] at hsum
  rw [Finset.mem_Icc, Analysis.faaDiBrunoOrder_def,
    sum_attach_Icc_eq_sum_fin l ℓ (fun _ r ↦ r)]
  refine ⟨?_, ?_⟩
  · by_contra h0
    push Not at h0
    have hall : ∀ j ∈ (Finset.univ : Finset (Fin l)), ℓ j.succ = 0 :=
      Finset.sum_eq_zero_iff.mp (Nat.lt_one_iff.mp h0)
    have hzero : ∑ j : Fin l, (j.1 + 1) * ℓ j.succ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hall j hj, mul_zero]
    omega
  · calc ∑ j : Fin l, ℓ j.succ
        ≤ ∑ j : Fin l, (j.1 + 1) * ℓ j.succ :=
          Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos j.1)
      _ = l := hsum

/-- Classical univariate Faà di Bruno formula expressed via partial Bell jets `bellJet`. -/
theorem iteratedDeriv_comp_eq_sum_bellJet {l : ℕ} (hl : 1 ≤ l) {g h : ℝ → ℝ}
    (hg : ContDiff ℝ l g) (hh : ContDiff ℝ l h) (x : ℝ) :
    iteratedDeriv l (g ∘ h) x =
      ∑ k ∈ Finset.Icc 1 l, iteratedDeriv k g (h x) * bellJet l k h x := by
  classical
  rw [Analysis.iteratedDeriv_comp_eq_faaDiBruno hg hh x]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := Analysis.faaDiBrunoOrder l) (t := Finset.Icc 1 l)
    (fun ℓ hℓ ↦ faaDiBrunoOrder_mem_Icc hl hℓ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bellJet_apply, bellPoly_def, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun α _ ↦ toFaaDiBruno l α)
    (fun α hα ↦ toFaaDiBruno_mem_filter hα)
    (fun α₁ _ α₂ _ h ↦ by
      simpa [ofFaaDiBruno_toFaaDiBruno] using congrArg (ofFaaDiBruno l) h)
    (fun ℓ hℓ ↦ ⟨ofFaaDiBruno l ℓ, ofFaaDiBruno_mem_bellIndices hℓ,
      toFaaDiBruno_ofFaaDiBruno (Analysis.mem_faaDiBrunoPartitions_iff.mp
        (Finset.mem_filter.mp hℓ).1).1⟩)
    (fun α hα ↦ ?_)
  have hord : Analysis.faaDiBrunoOrder l (toFaaDiBruno l α) = k :=
    (Finset.mem_filter.mp (toFaaDiBruno_mem_filter hα)).2
  rw [hord, bellCoeff_eq_faaDiBrunoCoeff hα,
    prod_attach_Icc_eq_prod_fin l (toFaaDiBruno l α) (fun m r ↦ (iteratedDeriv m h x) ^ r)]
  simp only [toFaaDiBruno, Fin.cases_succ]
  ring

/-- Periodic Faà di Bruno formula on `UnitAddCircle` for smooth outer functions `g : ℝ → ℝ`
composed with smooth periodic profiles `v : UnitAddCircle → ℝ`. -/
theorem periodicIteratedDeriv_comp_eq_sum_periodicBellJet {l : ℕ} (hl : 1 ≤ l)
    {g : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hg : ContDiff ℝ l g)
    (hv : ContDiff ℝ l (periodicLift v)) (x : UnitAddCircle) :
    periodicIteratedDeriv l (g ∘ v) x =
      ∑ k ∈ Finset.Icc 1 l, iteratedDeriv k g (v x) * periodicBellJet l k v x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hcomp : periodicLift (g ∘ v) = g ∘ periodicLift v := by
    ext y
    simp
  rw [periodicIteratedDeriv_coe, hcomp, iteratedDeriv_comp_eq_sum_bellJet hl hg hv r]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [periodicBellJet_coe, periodicLift_apply]

/-! ### 2. Special cases and variable support of `bellPoly`, `bellJet`, and `periodicBellJet` -/

private lemma sum_mul_pred_add_eq_of_mem_bellIndices {l k : ℕ} {α : Fin l → ℕ}
    (hα : α ∈ bellIndices l k) :
    (∑ i : Fin l, i.1 * α i) + k = l := by
  obtain ⟨hsum, hord⟩ := (mem_bellIndices_iff α).mp hα
  calc (∑ i : Fin l, i.1 * α i) + k
      = (∑ i : Fin l, i.1 * α i) + ∑ i : Fin l, α i := by rw [hord]
    _ = ∑ i : Fin l, (i.1 * α i + α i) := (Finset.sum_add_distrib).symm
    _ = ∑ i : Fin l, (i.1 + 1) * α i :=
        Finset.sum_congr rfl fun i _ ↦ (Nat.succ_mul i.1 (α i)).symm
    _ = l := hsum

/-- Every nonempty multi-index $\alpha \in \mathcal{A}_{l,k}$ satisfies $k \le l$. -/
theorem le_of_mem_bellIndices {l k : ℕ} {α : Fin l → ℕ} (hα : α ∈ bellIndices l k) :
    k ≤ l := by
  have h := sum_mul_pred_add_eq_of_mem_bellIndices hα
  omega

/-- For $l \ge 1$, every multi-index $\alpha \in \mathcal{A}_{l,k}$ satisfies $1 \le k$. -/
theorem one_le_of_mem_bellIndices {l k : ℕ} (hl : 1 ≤ l) {α : Fin l → ℕ}
    (hα : α ∈ bellIndices l k) :
    1 ≤ k := by
  obtain ⟨hsum, hord⟩ := (mem_bellIndices_iff α).mp hα
  by_contra hk0
  push Not at hk0
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin l)), α i = 0 :=
    Finset.sum_eq_zero_iff.mp (hord.trans (Nat.lt_one_iff.mp hk0))
  have hzero : ∑ i : Fin l, (i.1 + 1) * α i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hall i hi, mul_zero]
  omega

/-- Support bound on Bell multi-indices: if $\alpha \in \mathcal{A}_{l,k}$ and
$j + 1 > l - k + 1$, then $\alpha_j = 0$. -/
theorem apply_eq_zero_of_mem_bellIndices_of_lt {l k : ℕ} {α : Fin l → ℕ}
    (hα : α ∈ bellIndices l k) {j : Fin l} (hj : l - k + 1 < j.1 + 1) :
    α j = 0 := by
  have hident := sum_mul_pred_add_eq_of_mem_bellIndices hα
  have hle : j.1 * α j ≤ ∑ i : Fin l, i.1 * α i :=
    Finset.single_le_sum (f := fun i : Fin l ↦ i.1 * α i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  by_contra hne
  have hpos : 1 ≤ α j := Nat.pos_of_ne_zero hne
  have hjle : j.1 ≤ j.1 * α j := Nat.le_mul_of_pos_right j.1 hpos
  omega

/-- `bellPoly l k ξ` depends on $\xi_m$ only for $1 \le m \le l - k + 1$. -/
theorem bellPoly_congr {l k : ℕ} {ξ₁ ξ₂ : ℕ → ℝ}
    (h : ∀ m, 1 ≤ m → m ≤ l - k + 1 → ξ₁ m = ξ₂ m) :
    bellPoly l k ξ₁ = bellPoly l k ξ₂ := by
  rw [bellPoly_def, bellPoly_def]
  refine Finset.sum_congr rfl fun α hα ↦ congrArg (bellCoeff l α * ·) ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rcases le_or_gt (j.1 + 1) (l - k + 1) with hj | hj
  · rw [h (j.1 + 1) (Nat.succ_pos j.1) hj]
  · rw [apply_eq_zero_of_mem_bellIndices_of_lt hα hj, pow_zero, pow_zero]

/-- The Bell multi-index set $\mathcal{A}_{l,k}$ is empty whenever $l < k$. -/
theorem bellIndices_eq_empty_of_lt {l k : ℕ} (h : l < k) :
    bellIndices l k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro α hα
  have hle := le_of_mem_bellIndices hα
  omega

/-- `bellPoly l k` vanishes identically whenever $l < k$. -/
theorem bellPoly_eq_zero_of_lt {l k : ℕ} (h : l < k) (ξ : ℕ → ℝ) :
    bellPoly l k ξ = 0 := by
  rw [bellPoly_def, bellIndices_eq_empty_of_lt h, Finset.sum_empty]

/-- For positive differentiation order $l + 1$, $\mathcal{A}_{l+1, 0}$ is empty. -/
theorem bellIndices_succ_zero (l : ℕ) :
    bellIndices (l + 1) 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro α hα
  have h1 := one_le_of_mem_bellIndices (Nat.succ_pos l) hα
  omega

/-- Zeroth-order Bell polynomial normalization $B_{0,0}(\xi) = 1$. -/
theorem bellPoly_zero_zero (ξ : ℕ → ℝ) :
    bellPoly 0 0 ξ = 1 := by
  have hset : bellIndices 0 0 = {Fin.elim0} := by
    ext α
    simp [Subsingleton.elim α Fin.elim0]
  rw [bellPoly_def, hset, Finset.sum_singleton, bellCoeff_def]
  simp

/-- Vanishing of $B_{l+1, 0}(\xi) = 0$. -/
@[simp]
theorem bellPoly_succ_zero (l : ℕ) (ξ : ℕ → ℝ) :
    bellPoly (l + 1) 0 ξ = 0 := by
  rw [bellPoly_def, bellIndices_succ_zero, Finset.sum_empty]

/-- Vanishing of $B_{0, k+1}(\xi) = 0$. -/
@[simp]
theorem bellPoly_zero_succ (k : ℕ) (ξ : ℕ → ℝ) :
    bellPoly 0 (k + 1) ξ = 0 :=
  bellPoly_eq_zero_of_lt (Nat.succ_pos k) ξ

private def singleLast (l : ℕ) (hl : 1 ≤ l) : Fin l → ℕ :=
  Pi.single ⟨l - 1, by omega⟩ 1

private lemma bellIndices_one {l : ℕ} (hl : 1 ≤ l) :
    bellIndices l 1 = {singleLast l hl} := by
  classical
  let i₀ : Fin l := ⟨l - 1, by omega⟩
  ext α
  simp only [mem_bellIndices_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hsum, hord⟩
    have hi₀_ne : α i₀ ≠ 0 := by
      intro h0
      have hbound : ∑ i : Fin l, (i.1 + 1) * α i ≤ ∑ i : Fin l, (l - 1) * α i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases eq_or_ne i i₀ with rfl | hne
        · simp [h0]
        · have hi_lt : i.1 ≠ l - 1 := fun hv ↦ hne (Fin.ext hv)
          have hi_le : i.1 + 1 ≤ l - 1 := by omega
          exact Nat.mul_le_mul_right (α i) hi_le
      rw [hsum, ← Finset.mul_sum, hord, mul_one] at hbound
      omega
    have hi₀_eq : α i₀ = 1 := by
      have hle : α i₀ ≤ ∑ i : Fin l, α i :=
        Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    have hrest : ∑ i ∈ Finset.univ.erase i₀, α i = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀)
      omega
    ext i
    rcases eq_or_ne i i₀ with rfl | hne
    · simpa [singleLast, i₀] using hi₀_eq
    · have hi0 : α i = 0 :=
        Finset.sum_eq_zero_iff.mp hrest i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
      rw [hi0, singleLast, Pi.single_eq_of_ne hne]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_single i₀]
      · dsimp [singleLast, i₀]
        rw [Pi.single_eq_same]
        omega
      · intro j _ hj
        rw [singleLast, Pi.single_eq_of_ne hj, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot
    · rw [Finset.sum_eq_single i₀]
      · dsimp [singleLast, i₀]
        exact Pi.single_eq_same _ _
      · intro j _ hj
        exact Pi.single_eq_of_ne hj _
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot

/-- First-order Bell polynomial identity $B_{l,1}(\xi) = \xi_l$ for $l \ge 1$. -/
theorem bellPoly_one {l : ℕ} (hl : 1 ≤ l) (ξ : ℕ → ℝ) :
    bellPoly l 1 ξ = ξ l := by
  classical
  let i₀ : Fin l := ⟨l - 1, by omega⟩
  rw [bellPoly_def, bellIndices_one hl, Finset.sum_singleton, bellCoeff_def]
  have hdenom : (∏ j : Fin l,
      ((singleLast l hl j).factorial : ℝ) *
        (((j.1 + 1).factorial : ℝ) ^ singleLast l hl j)) = (l.factorial : ℝ) := by
    rw [Finset.prod_eq_single i₀]
    · dsimp [singleLast, i₀]
      rw [Pi.single_eq_same, Nat.sub_add_cancel hl]
      simp
    · intro j _ hj
      rw [singleLast, Pi.single_eq_of_ne hj]
      simp
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot
  have hprod : (∏ j : Fin l, (ξ (j.1 + 1)) ^ singleLast l hl j) = ξ l := by
    rw [Finset.prod_eq_single i₀]
    · dsimp [singleLast, i₀]
      rw [Pi.single_eq_same, pow_one, Nat.sub_add_cancel hl]
    · intro j _ hj
      rw [singleLast, Pi.single_eq_of_ne hj, pow_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [hdenom, div_self hfac, one_mul, hprod]

/-- First-order Bell jet identity $\mathcal{B}_{l,1}(g)(x) = \partial_x^l g(x)$ for $l \ge 1$. -/
theorem bellJet_one {l : ℕ} (hl : 1 ≤ l) (g : ℝ → ℝ) (x : ℝ) :
    bellJet l 1 g x = iteratedDeriv l g x := by
  rw [bellJet_apply, bellPoly_one hl]

/-- Periodic first-order Bell jet identity $\mathcal{B}_{l,1}(v)(x) = \partial_x^l v(x)$ for
$l \ge 1$. -/
theorem periodicBellJet_one {l : ℕ} (hl : 1 ≤ l) (v : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    periodicBellJet l 1 v x = periodicIteratedDeriv l v x := by
  rw [periodicBellJet_apply, bellPoly_one hl]

private def singleZero (n : ℕ) : Fin (n + 1) → ℕ :=
  Pi.single 0 (n + 1)

private lemma bellIndices_self_succ (l : ℕ) :
    bellIndices (l + 1) (l + 1) = {singleZero l} := by
  classical
  ext α
  simp only [Finset.mem_singleton]
  constructor
  · intro hα
    have hpred := sum_mul_pred_add_eq_of_mem_bellIndices hα
    have hord := ((mem_bellIndices_iff α).mp hα).2
    have hzero_sum : ∑ i : Fin (l + 1), i.1 * α i = 0 := by omega
    have hall : ∀ i : Fin (l + 1), i ≠ 0 → α i = 0 := by
      intro i hi
      have hmul := Finset.sum_eq_zero_iff.mp hzero_sum i (Finset.mem_univ i)
      have hi_pos : i.1 ≠ 0 := Fin.val_ne_of_ne hi
      exact (mul_eq_zero.mp hmul).resolve_left hi_pos
    have h0_eq : α 0 = l + 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ α (Finset.mem_univ (0 : Fin (l + 1)))
      have herase : ∑ i ∈ Finset.univ.erase (0 : Fin (l + 1)), α i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hall i (Finset.mem_erase.mp hi).1
      omega
    ext i
    rcases eq_or_ne i 0 with rfl | hi
    · simpa [singleZero] using h0_eq
    · rw [hall i hi, singleZero, Pi.single_eq_of_ne hi]
  · rintro rfl
    rw [mem_bellIndices_iff]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_single (0 : Fin (l + 1))]
      · simp [singleZero]
      · intro j _ hj
        rw [singleZero, Pi.single_eq_of_ne hj, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ 0) hnot
    · rw [Finset.sum_eq_single (0 : Fin (l + 1))]
      · simp [singleZero]
      · intro j _ hj
        exact Pi.single_eq_of_ne hj _
      · intro hnot
        exact absurd (Finset.mem_univ 0) hnot

/-- Top-order Bell polynomial identity $B_{l,l}(\xi) = \xi_1^l$. -/
@[simp]
theorem bellPoly_self (l : ℕ) (ξ : ℕ → ℝ) :
    bellPoly l l ξ = (ξ 1) ^ l := by
  classical
  cases l with
  | zero =>
    rw [bellPoly_zero_zero, pow_zero]
  | succ n =>
    rw [bellPoly_def, bellIndices_self_succ n, Finset.sum_singleton, bellCoeff_def]
    have hdenom : (∏ j : Fin (n + 1),
        ((singleZero n j).factorial : ℝ) *
          (((j.1 + 1).factorial : ℝ) ^ singleZero n j)) =
        ((n + 1).factorial : ℝ) := by
      rw [Finset.prod_eq_single (0 : Fin (n + 1))]
      · simp [singleZero]
      · intro j _ hj
        rw [singleZero, Pi.single_eq_of_ne hj]
        simp
      · intro hnot
        exact absurd (Finset.mem_univ 0) hnot
    have hprod : (∏ j : Fin (n + 1),
        (ξ (j.1 + 1)) ^ singleZero n j) = (ξ 1) ^ (n + 1) := by
      rw [Finset.prod_eq_single (0 : Fin (n + 1))]
      · simp [singleZero]
      · intro j _ hj
        rw [singleZero, Pi.single_eq_of_ne hj, pow_zero]
      · intro hnot
        exact absurd (Finset.mem_univ 0) hnot
    have hfac : ((n + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    rw [hdenom, div_self hfac, one_mul, hprod]

/-- Top-order Bell jet identity $\mathcal{B}_{l,l}(g)(x) = (g'(x))^l$. -/
theorem bellJet_self (l : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    bellJet l l g x = (deriv g x) ^ l := by
  rw [bellJet_apply, bellPoly_self, iteratedDeriv_one]

/-- Periodic top-order Bell jet identity $\mathcal{B}_{l,l}(v)(x) = (\partial_x v(x))^l$. -/
theorem periodicBellJet_self (l : ℕ) (v : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    periodicBellJet l l v x = (periodicDeriv v x) ^ l := by
  rw [periodicBellJet_apply, bellPoly_self, periodicDeriv_def]

/-- Explicit second-order Bell polynomial formula $B_{2,1}(\xi) = \xi_2$. -/
theorem bellPoly_two_one (ξ : ℕ → ℝ) :
    bellPoly 2 1 ξ = ξ 2 :=
  bellPoly_one (by omega) ξ

/-- Explicit second-order Bell polynomial formula $B_{2,2}(\xi) = \xi_1^2$. -/
theorem bellPoly_two_two (ξ : ℕ → ℝ) :
    bellPoly 2 2 ξ = (ξ 1) ^ 2 :=
  bellPoly_self 2 ξ

/-! ### 3. Polynomial growth, local Lipschitz difference, and $\Delta t$-scaling bounds -/

/-- Homogeneity of `bellPoly l k` on constant sequences:
$B_{l,k}(c, \ldots, c) = B_{l,k}(1, \ldots, 1)\, c^k$. -/
theorem bellPoly_const (l k : ℕ) (c : ℝ) :
    bellPoly l k (fun _ ↦ c) = bellPoly l k (fun _ ↦ 1) * c ^ k := by
  rw [bellPoly_def, bellPoly_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hord := ((mem_bellIndices_iff α).mp hα).2
  have hprod : (∏ j : Fin l, c ^ α j) = c ^ k := by
    rw [Finset.prod_pow_eq_pow_sum, hord]
  simp [hprod]

/-- Nonnegativity of `bellPoly l k` on nonnegative constant sequences. -/
theorem bellPoly_const_nonneg (l k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ bellPoly l k (fun _ ↦ c) := by
  rw [bellPoly_def]
  refine Finset.sum_nonneg fun α _ ↦ ?_
  exact mul_nonneg (bellCoeff_pos l α).le (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hc _)

/-- Monotonicity of `bellPoly l k` on nonnegative constant sequences. -/
theorem bellPoly_const_mono (l k : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hle : c₁ ≤ c₂) :
    bellPoly l k (fun _ ↦ c₁) ≤ bellPoly l k (fun _ ↦ c₂) := by
  rw [bellPoly_const l k c₁, bellPoly_const l k c₂]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₁ hle k)
    (bellPoly_const_nonneg l k zero_le_one)

/-- Explicit nonnegative monotone polynomial majorant
$M \mapsto B_{l,k}(\max(M, 0), \ldots, \max(M, 0))$ for `bellPoly l k`. -/
noncomputable def bellBoundPoly (l k : ℕ) (M : ℝ) : ℝ :=
  bellPoly l k (fun _ ↦ max M 0)

/-- Unfolding identity for `bellBoundPoly`. -/
theorem bellBoundPoly_def (l k : ℕ) (M : ℝ) :
    bellBoundPoly l k M = bellPoly l k (fun _ ↦ max M 0) := by rfl

/-- Evaluation of `bellBoundPoly` for $M \ge 0$. -/
theorem bellBoundPoly_of_nonneg (l k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    bellBoundPoly l k M = bellPoly l k (fun _ ↦ M) := by
  rw [bellBoundPoly_def, max_eq_left hM]

/-- Nonnegativity of `bellBoundPoly`. -/
theorem bellBoundPoly_nonneg (l k : ℕ) (M : ℝ) :
    0 ≤ bellBoundPoly l k M :=
  bellPoly_const_nonneg l k (le_max_right M 0)

/-- Monotonicity of `bellBoundPoly` in the bound parameter $M$. -/
theorem bellBoundPoly_mono (l k : ℕ) {M₁ M₂ : ℝ} (h : M₁ ≤ M₂) :
    bellBoundPoly l k M₁ ≤ bellBoundPoly l k M₂ :=
  bellPoly_const_mono l k (le_max_right M₁ 0) (max_le_max_right 0 h)

/-- Sharp constant-sequence majorization of `bellPoly l k ξ` when $|\xi_m| \le M$ for all
$1 \le m \le l - k + 1$. -/
theorem abs_bellPoly_le {l k : ℕ} {M : ℝ} {ξ : ℕ → ℝ}
    (hξ : ∀ m, 1 ≤ m → m ≤ l - k + 1 → |ξ m| ≤ M) :
    |bellPoly l k ξ| ≤ bellPoly l k (fun _ ↦ M) := by
  rw [bellPoly_def, bellPoly_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
  rw [abs_mul, abs_of_pos (bellCoeff_pos l α), Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (bellCoeff_pos l α).le
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
  rw [abs_pow]
  rcases le_or_gt (j.1 + 1) (l - k + 1) with hj | hj
  · exact pow_le_pow_left₀ (abs_nonneg _) (hξ (j.1 + 1) (Nat.succ_pos j.1) hj) (α j)
  · rw [apply_eq_zero_of_mem_bellIndices_of_lt hα hj, pow_zero, pow_zero]

/-- Bound on `|bellPoly l k ξ|` in terms of `bellBoundPoly l k M`. -/
theorem abs_bellPoly_le_bellBoundPoly {l k : ℕ} {M : ℝ} {ξ : ℕ → ℝ}
    (hξ : ∀ m, 1 ≤ m → m ≤ l - k + 1 → |ξ m| ≤ M) :
    |bellPoly l k ξ| ≤ bellBoundPoly l k M := by
  rw [bellBoundPoly_def]
  exact abs_bellPoly_le fun m hm1 hm2 ↦ (hξ m hm1 hm2).trans (le_max_left M 0)

/-- Factored polynomial growth bound for $k \ge 1$, splitting off a linear factor of $M$:
$|B_{l,k}(\xi)| \le B_{l,k}(1, \ldots, 1)\, (1 + M)^{k - 1}\, M$. -/
theorem abs_bellPoly_le_mul {l k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 0 ≤ M) {ξ : ℕ → ℝ}
    (hξ : ∀ m, 1 ≤ m → m ≤ l - k + 1 → |ξ m| ≤ M) :
    |bellPoly l k ξ| ≤ bellPoly l k (fun _ ↦ (1 : ℝ)) * (1 + M) ^ (k - 1) * M := by
  have h1 : |bellPoly l k ξ| ≤ bellPoly l k (fun _ ↦ (1 : ℝ)) * M ^ k := by
    rw [← bellPoly_const]
    exact abs_bellPoly_le hξ
  have hpow : M ^ k ≤ (1 + M) ^ (k - 1) * M := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hM (by linarith) (k - 1)) hM
  calc |bellPoly l k ξ|
      ≤ bellPoly l k (fun _ ↦ (1 : ℝ)) * M ^ k := h1
    _ ≤ bellPoly l k (fun _ ↦ (1 : ℝ)) * ((1 + M) ^ (k - 1) * M) :=
        mul_le_mul_of_nonneg_left hpow (bellPoly_const_nonneg l k zero_le_one)
    _ = bellPoly l k (fun _ ↦ (1 : ℝ)) * (1 + M) ^ (k - 1) * M := (mul_assoc _ _ _).symm

private lemma abs_pow_sub_pow_le :
    ∀ (r : ℕ) {x y M : ℝ}, |x| ≤ M → |y| ≤ M →
      |x ^ r - y ^ r| ≤ (r : ℝ) * M ^ (r - 1) * |x - y|
  | 0, _, _, _, _, _ => by simp
  | 1, x, y, M, _, _ => by simp
  | n + 2, x, y, M, hx, hy => by
    have hM : 0 ≤ M := (abs_nonneg x).trans hx
    have hsplit : x ^ (n + 2) - y ^ (n + 2) =
        x * (x ^ (n + 1) - y ^ (n + 1)) + (x - y) * y ^ (n + 1) := by ring
    have hih := abs_pow_sub_pow_le (n + 1) hx hy
    simp only [Nat.add_sub_cancel] at hih ⊢
    rw [hsplit]
    calc |x * (x ^ (n + 1) - y ^ (n + 1)) + (x - y) * y ^ (n + 1)|
        ≤ |x * (x ^ (n + 1) - y ^ (n + 1))| + |(x - y) * y ^ (n + 1)| := abs_add_le _ _
      _ = |x| * |x ^ (n + 1) - y ^ (n + 1)| + |x - y| * |y| ^ (n + 1) := by
          rw [abs_mul, abs_mul, abs_pow]
      _ ≤ M * (((n + 1 : ℕ) : ℝ) * M ^ n * |x - y|) + |x - y| * M ^ (n + 1) := by
          refine add_le_add (mul_le_mul hx hih (abs_nonneg _) hM) ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy (n + 1))
            (abs_nonneg _)
      _ = ((n + 2 : ℕ) : ℝ) * M ^ (n + 1) * |x - y| := by push_cast; ring

private lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b c : ι → ℝ) (hc : ∀ j ∈ s, 0 ≤ c j)
    (ha : ∀ j ∈ s, |a j| ≤ c j) (hb : ∀ j ∈ s, |b j| ≤ c j) :
    |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤
      ∑ i ∈ s, (∏ j ∈ s.erase i, c j) * |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert m t hm ih =>
    rw [Finset.prod_insert hm, Finset.prod_insert hm, Finset.sum_insert hm,
      Finset.erase_insert hm]
    have hsplit : a m * ∏ j ∈ t, a j - b m * ∏ j ∈ t, b j =
        (∏ j ∈ t, a j) * (a m - b m) + b m * (∏ j ∈ t, a j - ∏ j ∈ t, b j) := by ring
    have hprod_a : |∏ j ∈ t, a j| ≤ ∏ j ∈ t, c j := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _)
        (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
    have hih := ih (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))
    have hbm : |b m| ≤ c m := hb m (Finset.mem_insert_self m t)
    have hcm : 0 ≤ c m := hc m (Finset.mem_insert_self m t)
    calc |a m * ∏ j ∈ t, a j - b m * ∏ j ∈ t, b j|
        = |(∏ j ∈ t, a j) * (a m - b m) + b m * (∏ j ∈ t, a j - ∏ j ∈ t, b j)| := by
          rw [hsplit]
      _ ≤ |(∏ j ∈ t, a j) * (a m - b m)| + |b m * (∏ j ∈ t, a j - ∏ j ∈ t, b j)| :=
          abs_add_le _ _
      _ = |∏ j ∈ t, a j| * |a m - b m| + |b m| * |∏ j ∈ t, a j - ∏ j ∈ t, b j| := by
          rw [abs_mul, abs_mul]
      _ ≤ (∏ j ∈ t, c j) * |a m - b m| +
            c m * ∑ i ∈ t, (∏ j ∈ t.erase i, c j) * |a i - b i| :=
          add_le_add (mul_le_mul_of_nonneg_right hprod_a (abs_nonneg _))
            (mul_le_mul hbm hih (abs_nonneg _) hcm)
      _ = (∏ j ∈ t, c j) * |a m - b m| +
            ∑ i ∈ t, (∏ j ∈ (insert m t).erase i, c j) * |a i - b i| := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : m ≠ i := fun h ↦ hm (h ▸ hi)
          have hm_erase : m ∉ t.erase i := fun h ↦ hm (Finset.mem_of_mem_erase h)
          rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hm_erase, mul_assoc]

/-- Explicit nonnegative monotone Lipschitz constant
$B_{l,k}(1, \ldots, 1)\, k\, \max(M, 0)^{k - 1}$ for `bellPoly l k` on $[-M, M]^{l-k+1}$. -/
noncomputable def bellLipConst (l k : ℕ) (M : ℝ) : ℝ :=
  bellPoly l k (fun _ ↦ 1) * (k : ℝ) * (max M 0) ^ (k - 1)

/-- Unfolding identity for `bellLipConst`. -/
theorem bellLipConst_def (l k : ℕ) (M : ℝ) :
    bellLipConst l k M = bellPoly l k (fun _ ↦ 1) * (k : ℝ) * (max M 0) ^ (k - 1) := by rfl

/-- Nonnegativity of `bellLipConst`. -/
theorem bellLipConst_nonneg (l k : ℕ) (M : ℝ) :
    0 ≤ bellLipConst l k M := by
  rw [bellLipConst_def]
  exact mul_nonneg (mul_nonneg (bellPoly_const_nonneg l k zero_le_one) (Nat.cast_nonneg k))
    (pow_nonneg (le_max_right M 0) (k - 1))

/-- Monotonicity of `bellLipConst` in the bound parameter $M$. -/
theorem bellLipConst_mono (l k : ℕ) {M₁ M₂ : ℝ} (h : M₁ ≤ M₂) :
    bellLipConst l k M₁ ≤ bellLipConst l k M₂ := by
  rw [bellLipConst_def, bellLipConst_def]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_right M₁ 0) (max_le_max_right 0 h) (k - 1))
    (mul_nonneg (bellPoly_const_nonneg l k zero_le_one) (Nat.cast_nonneg k))

/-- Local Lipschitz difference estimate for `bellPoly l k` on $[-M, M]^{l-k+1}$. -/
theorem abs_bellPoly_sub_bellPoly_le {l k : ℕ} {M : ℝ} (hM : 0 ≤ M) {ξ₁ ξ₂ : ℕ → ℝ}
    (hξ : ∀ m, 1 ≤ m → m ≤ l - k + 1 → |ξ₁ m| ≤ M ∧ |ξ₂ m| ≤ M) :
    |bellPoly l k ξ₁ - bellPoly l k ξ₂| ≤
      bellLipConst l k M * ∑ m ∈ Finset.Icc 1 (l - k + 1), |ξ₁ m - ξ₂ m| := by
  classical
  rw [bellLipConst_def, max_eq_left hM, bellPoly_def, bellPoly_def, ← Finset.sum_sub_distrib,
    bellPoly_def, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
  simp only [← mul_sub, abs_mul, abs_of_pos (bellCoeff_pos l α), one_pow, Finset.prod_const_one,
    mul_one]
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (bellCoeff_pos l α).le
  rw [← mul_assoc]
  cases l with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hM (k - 1)))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  | succ n =>
    have hk1 : 1 ≤ k := one_le_of_mem_bellIndices (Nat.succ_pos n) hα
    have hkl : k ≤ n + 1 := le_of_mem_bellIndices hα
    have hord : ∑ j : Fin (n + 1), α j = k := ((mem_bellIndices_iff α).mp hα).2
    have hprod_diff := abs_prod_sub_prod_le (Finset.univ : Finset (Fin (n + 1)))
      (fun j ↦ (ξ₁ (j.1 + 1)) ^ α j) (fun j ↦ (ξ₂ (j.1 + 1)) ^ α j) (fun j ↦ M ^ α j)
      (fun j _ ↦ pow_nonneg hM (α j))
      (fun j _ ↦ by
        rw [abs_pow]
        rcases le_or_gt (j.1 + 1) (n + 1 - k + 1) with hj | hj
        · exact pow_le_pow_left₀ (abs_nonneg _) (hξ (j.1 + 1) (Nat.succ_pos j.1) hj).1 (α j)
        · rw [apply_eq_zero_of_mem_bellIndices_of_lt hα hj, pow_zero, pow_zero])
      (fun j _ ↦ by
        rw [abs_pow]
        rcases le_or_gt (j.1 + 1) (n + 1 - k + 1) with hj | hj
        · exact pow_le_pow_left₀ (abs_nonneg _) (hξ (j.1 + 1) (Nat.succ_pos j.1) hj).2 (α j)
        · rw [apply_eq_zero_of_mem_bellIndices_of_lt hα hj, pow_zero, pow_zero])
    refine hprod_diff.trans ?_
    let s₁ := (Finset.univ : Finset (Fin (n + 1))).filter
      (fun i : Fin (n + 1) ↦ i.1 + 1 ≤ n + 1 - k + 1)
    have hfilt : ∑ i : Fin (n + 1),
        (∏ j ∈ Finset.univ.erase i, M ^ α j) *
          |(ξ₁ (i.1 + 1)) ^ α i - (ξ₂ (i.1 + 1)) ^ α i| =
        ∑ i ∈ s₁, (∏ j ∈ Finset.univ.erase i, M ^ α j) *
          |(ξ₁ (i.1 + 1)) ^ α i - (ξ₂ (i.1 + 1)) ^ α i| := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (n + 1) ↦ i.1 + 1 ≤ n + 1 - k + 1)]
      have hzero : ∑ i ∈ Finset.univ.filter
          (fun i : Fin (n + 1) ↦ ¬i.1 + 1 ≤ n + 1 - k + 1),
          (∏ j ∈ Finset.univ.erase i, M ^ α j) *
            |(ξ₁ (i.1 + 1)) ^ α i - (ξ₂ (i.1 + 1)) ^ α i| = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hgt : n + 1 - k + 1 < i.1 + 1 := by
          have := (Finset.mem_filter.mp hi).2
          omega
        rw [apply_eq_zero_of_mem_bellIndices_of_lt hα hgt, pow_zero, pow_zero, sub_self,
          abs_zero, mul_zero]
      rw [hzero, add_zero]
    rw [hfilt, Finset.mul_sum]
    have hterm_le : ∀ i ∈ s₁,
        (∏ j ∈ Finset.univ.erase i, M ^ α j) *
          |(ξ₁ (i.1 + 1)) ^ α i - (ξ₂ (i.1 + 1)) ^ α i| ≤
        (k : ℝ) * M ^ (k - 1) * |ξ₁ (i.1 + 1) - ξ₂ (i.1 + 1)| := by
      intro i hi
      rcases eq_or_ne (α i) 0 with hα0 | hαpos
      · rw [hα0, pow_zero, pow_zero, sub_self, abs_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hM (k - 1)))
          (abs_nonneg _)
      · have hi_le : i.1 + 1 ≤ n + 1 - k + 1 := (Finset.mem_filter.mp hi).2
        obtain ⟨hb1, hb2⟩ := hξ (i.1 + 1) (Nat.succ_pos i.1) hi_le
        have hpow_diff := abs_pow_sub_pow_le (α i) hb1 hb2
        have herase_prod : (∏ j ∈ Finset.univ.erase i, M ^ α j) =
            M ^ (∑ j ∈ Finset.univ.erase i, α j) := Finset.prod_pow_eq_pow_sum _ _ _
        have hsum_erase : (∑ j ∈ Finset.univ.erase i, α j) + (α i - 1) = k - 1 := by
          have hadd := Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)
          omega
        have hα_le_k : (α i : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)).trans hord.le
        calc (∏ j ∈ Finset.univ.erase i, M ^ α j) *
              |(ξ₁ (i.1 + 1)) ^ α i - (ξ₂ (i.1 + 1)) ^ α i|
            ≤ M ^ (∑ j ∈ Finset.univ.erase i, α j) *
                ((α i : ℝ) * M ^ (α i - 1) * |ξ₁ (i.1 + 1) - ξ₂ (i.1 + 1)|) := by
              rw [herase_prod]
              exact mul_le_mul_of_nonneg_left hpow_diff (pow_nonneg hM _)
          _ = (α i : ℝ) * (M ^ (∑ j ∈ Finset.univ.erase i, α j) * M ^ (α i - 1)) *
                |ξ₁ (i.1 + 1) - ξ₂ (i.1 + 1)| := by ring
          _ = (α i : ℝ) * M ^ (k - 1) * |ξ₁ (i.1 + 1) - ξ₂ (i.1 + 1)| := by
              rw [← pow_add, hsum_erase]
          _ ≤ (k : ℝ) * M ^ (k - 1) * |ξ₁ (i.1 + 1) - ξ₂ (i.1 + 1)| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hα_le_k (pow_nonneg hM (k - 1)))
                (abs_nonneg _)
    refine (Finset.sum_le_sum hterm_le).trans (le_of_eq ?_)
    refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
      (fun m hm ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    refine ⟨⟨m - 1, by omega⟩, ?_, by dsimp; omega⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp; omega⟩

/-- For $2 \le k \le l - 1$, every multi-index $\alpha \in \mathcal{A}_{l,k}$ has positive degree
in at least one higher-order variable $\xi_m$ with $m \ge 2$. -/
theorem exists_two_le_pos_of_mem_bellIndices {l k : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l - 1)
    {α : Fin l → ℕ} (hα : α ∈ bellIndices l k) :
    ∃ j : Fin l, 2 ≤ j.1 + 1 ∧ 1 ≤ α j := by
  have hlt : k < l := by omega
  have hpred := sum_mul_pred_add_eq_of_mem_bellIndices hα
  by_contra hnone
  push Not at hnone
  have hzero : ∑ j : Fin l, j.1 * α j = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases eq_or_ne j.1 0 with hj0 | hjpos
    · rw [hj0, zero_mul]
    · have hα0 : α j = 0 := Nat.lt_one_iff.mp (hnone j (by omega))
      rw [hα0, mul_zero]
  omega

/-- Characteristic $\Delta t$-scaling bound for intermediate orders $2 \le k \le l - 1$:
when $\xi_1 = 1 - \Delta t\, \eta_1$ and $\xi_m = -\Delta t\, \eta_m$ for $2 \le m \le l - k + 1$
with $|\eta_m| \le M$ and $0 \le \Delta t \le 1$, $|B_{l,k}(\xi)|$ gains a factor of $\Delta t$. -/
theorem abs_bellPoly_char_le {l k : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l - 1)
    {dt M : ℝ} (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) (hM : 0 ≤ M) {ξ η : ℕ → ℝ}
    (hξ1 : ξ 1 = 1 - dt * η 1)
    (hξ : ∀ m, 2 ≤ m → m ≤ l - k + 1 → ξ m = -dt * η m)
    (hη : ∀ m, 1 ≤ m → m ≤ l - k + 1 → |η m| ≤ M) :
    |bellPoly l k ξ| ≤ bellPoly l k (fun _ ↦ 1 + M) * dt := by
  classical
  have h1M : 0 ≤ 1 + M := by linarith
  rw [bellPoly_def, bellPoly_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
  rw [abs_mul, abs_of_pos (bellCoeff_pos l α), Finset.abs_prod, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (bellCoeff_pos l α).le
  obtain ⟨j₀, hj₀2, hαj₀⟩ := exists_two_le_pos_of_mem_bellIndices hk hkl hα
  have hj₀_le : j₀.1 + 1 ≤ l - k + 1 := by
    by_contra hgt
    push Not at hgt
    have := apply_eq_zero_of_mem_bellIndices_of_lt hα hgt
    omega
  have hfactor : ∀ j : Fin l, |ξ (j.1 + 1)| ^ α j ≤ (1 + M) ^ α j := by
    intro j
    rcases le_or_gt (j.1 + 1) (l - k + 1) with hj | hj
    · rcases eq_or_ne j.1 0 with hj0 | hjpos
      · have hj1 : j.1 + 1 = 1 := by omega
        have hη1 : |η 1| ≤ M := hη 1 le_rfl (by omega)
        have hbound : |ξ 1| ≤ 1 + M := by
          rw [hξ1]
          calc |1 - dt * η 1|
              ≤ |1| + |dt * η 1| := abs_sub _ _
            _ = 1 + dt * |η 1| := by rw [abs_one, abs_mul, abs_of_nonneg hdt0]
            _ ≤ 1 + 1 * M := by
                linarith [mul_le_mul hdt1 hη1 (abs_nonneg _) zero_le_one]
            _ = 1 + M := by ring
        rw [hj1]
        exact pow_le_pow_left₀ (abs_nonneg _) hbound (α j)
      · have hj2 : 2 ≤ j.1 + 1 := by omega
        have hηj : |η (j.1 + 1)| ≤ M := hη (j.1 + 1) (Nat.succ_pos j.1) hj
        have hbound : |ξ (j.1 + 1)| ≤ 1 + M := by
          rw [hξ (j.1 + 1) hj2 hj, neg_mul, abs_neg, abs_mul, abs_of_nonneg hdt0]
          linarith [mul_le_mul hdt1 hηj (abs_nonneg _) zero_le_one]
        exact pow_le_pow_left₀ (abs_nonneg _) hbound (α j)
    · rw [apply_eq_zero_of_mem_bellIndices_of_lt hα hj, pow_zero, pow_zero]
  have hj₀_bound : |ξ (j₀.1 + 1)| ^ α j₀ ≤ (1 + M) ^ α j₀ * dt := by
    have hηj₀ : |η (j₀.1 + 1)| ≤ M := hη (j₀.1 + 1) (Nat.succ_pos j₀.1) hj₀_le
    have hsingle : |ξ (j₀.1 + 1)| ≤ (1 + M) * dt := by
      rw [hξ (j₀.1 + 1) hj₀2 hj₀_le, neg_mul, abs_neg, abs_mul, abs_of_nonneg hdt0]
      calc dt * |η (j₀.1 + 1)|
          ≤ dt * M := mul_le_mul_of_nonneg_left hηj₀ hdt0
        _ ≤ dt * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hdt0
        _ = (1 + M) * dt := mul_comm _ _
    have hbase : |ξ (j₀.1 + 1)| ≤ 1 + M := by
      calc |ξ (j₀.1 + 1)|
          ≤ (1 + M) * dt := hsingle
        _ ≤ (1 + M) * 1 := mul_le_mul_of_nonneg_left hdt1 h1M
        _ = 1 + M := mul_one _
    calc |ξ (j₀.1 + 1)| ^ α j₀
        = |ξ (j₀.1 + 1)| ^ (α j₀ - 1) * |ξ (j₀.1 + 1)| := by
          conv_lhs => rw [← Nat.sub_add_cancel hαj₀, pow_succ]
      _ ≤ (1 + M) ^ (α j₀ - 1) * ((1 + M) * dt) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hbase _) hsingle
            (abs_nonneg _) (pow_nonneg h1M _)
      _ = ((1 + M) ^ (α j₀ - 1) * (1 + M)) * dt := (mul_assoc _ _ _).symm
      _ = (1 + M) ^ α j₀ * dt := by rw [← pow_succ, Nat.sub_add_cancel hαj₀]
  have herase : ∏ j ∈ Finset.univ.erase j₀, |ξ (j.1 + 1)| ^ α j ≤
      ∏ j ∈ Finset.univ.erase j₀, (1 + M) ^ α j :=
    Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) (fun j _ ↦ hfactor j)
  simp_rw [abs_pow]
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin l ↦ |ξ (j.1 + 1)| ^ α j)
    (Finset.mem_univ j₀)]
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin l ↦ (1 + M) ^ α j)
    (Finset.mem_univ j₀)]
  calc |ξ (j₀.1 + 1)| ^ α j₀ * ∏ j ∈ Finset.univ.erase j₀, |ξ (j.1 + 1)| ^ α j
      ≤ ((1 + M) ^ α j₀ * dt) * ∏ j ∈ Finset.univ.erase j₀, (1 + M) ^ α j :=
        mul_le_mul hj₀_bound herase
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
          (mul_nonneg (pow_nonneg h1M _) hdt0)
    _ = (1 + M) ^ α j₀ * (∏ j ∈ Finset.univ.erase j₀, (1 + M) ^ α j) * dt := by ring

/-- Pointwise triangle-inequality power bound $|(1 - \Delta t\, a)^l| \le (1 + \Delta t\, |a|)^l$
for $\Delta t \ge 0$. -/
theorem abs_one_sub_mul_pow_le {l : ℕ} {dt a : ℝ} (hdt0 : 0 ≤ dt) :
    |(1 - dt * a) ^ l| ≤ (1 + dt * |a|) ^ l := by
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ l
  calc |1 - dt * a|
      ≤ |1| + |dt * a| := abs_sub _ _
    _ = 1 + dt * |a| := by rw [abs_one, abs_mul, abs_of_nonneg hdt0]

/-- Binomial-geometric expansion bound $(1 + \Delta t\, |a|)^l \le 1 + 2^l (1 + M)^l \Delta t$
for $l \ge 1$, $0 \le \Delta t \le 1$, and $|a| \le M$. -/
theorem one_add_mul_abs_pow_le {l : ℕ} (hl : 1 ≤ l) {dt a M : ℝ}
    (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) (ha : |a| ≤ M) :
    (1 + dt * |a|) ^ l ≤ 1 + ((2 : ℝ) ^ l * (1 + M) ^ l) * dt := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have h1M : 1 ≤ 1 + M := by linarith
  have hgeom := geom_sum_mul_add (dt * |a|) l
  have hbase : dt * |a| + 1 ≤ 1 + M := by
    linarith [mul_le_mul hdt1 ha (abs_nonneg a) zero_le_one]
  have hsum_le : ∑ r ∈ Finset.range l, (dt * |a| + 1) ^ r ≤
      (l : ℝ) * (1 + M) ^ (l - 1) := by
    calc ∑ r ∈ Finset.range l, (dt * |a| + 1) ^ r
        ≤ ∑ _r ∈ Finset.range l, (1 + M) ^ (l - 1) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_lt : r < l := Finset.mem_range.mp hr
          have hr_le : r ≤ l - 1 := by omega
          calc (dt * |a| + 1) ^ r
              ≤ (1 + M) ^ r :=
                pow_le_pow_left₀ (by positivity) hbase r
            _ ≤ (1 + M) ^ (l - 1) := pow_le_pow_right₀ h1M hr_le
      _ = (l : ℝ) * (1 + M) ^ (l - 1) := by simp
  have hl2 : (l : ℝ) ≤ (2 : ℝ) ^ l := by
    exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  have hexp : (l - 1) + 1 = l := Nat.sub_add_cancel hl
  have hcoeff : (∑ r ∈ Finset.range l, (dt * |a| + 1) ^ r) * |a| ≤
      (2 : ℝ) ^ l * (1 + M) ^ l := by
    calc (∑ r ∈ Finset.range l, (dt * |a| + 1) ^ r) * |a|
        ≤ ((l : ℝ) * (1 + M) ^ (l - 1)) * (1 + M) :=
          mul_le_mul hsum_le (ha.trans (by linarith)) (abs_nonneg a)
            (mul_nonneg (Nat.cast_nonneg l) (pow_nonneg (by linarith) _))
      _ = (l : ℝ) * ((1 + M) ^ (l - 1) * (1 + M)) := mul_assoc _ _ _
      _ = (l : ℝ) * (1 + M) ^ l := by rw [← pow_succ, hexp]
      _ ≤ (2 : ℝ) ^ l * (1 + M) ^ l :=
          mul_le_mul_of_nonneg_right hl2 (pow_nonneg (by linarith) l)
  calc (1 + dt * |a|) ^ l
      = (dt * |a| + 1) ^ l := by ring
    _ = 1 + ((∑ r ∈ Finset.range l, (dt * |a| + 1) ^ r) * |a|) * dt := by
        linarith [hgeom]
    _ ≤ 1 + ((2 : ℝ) ^ l * (1 + M) ^ l) * dt := by
        linarith [mul_le_mul_of_nonneg_right hcoeff hdt0]

/-- Top-order characteristic Bell polynomial power bound
$|B_{l,l}(\xi)| \le (1 + \Delta t\, |\eta_1|)^l$ when $\xi_1 = 1 - \Delta t\, \eta_1$ and
$\Delta t \ge 0$. -/
theorem abs_bellPoly_self_char_le_pow {l : ℕ} {dt : ℝ} (hdt0 : 0 ≤ dt)
    {ξ η : ℕ → ℝ} (hξ1 : ξ 1 = 1 - dt * η 1) :
    |bellPoly l l ξ| ≤ (1 + dt * |η 1|) ^ l := by
  rw [bellPoly_self, hξ1]
  exact abs_one_sub_mul_pow_le hdt0

/-- Top-order characteristic Bell polynomial bound
$|B_{l,l}(\xi)| \le 1 + 2^l (1 + M)^l \Delta t$ when $\xi_1 = 1 - \Delta t\, \eta_1$,
$|\eta_1| \le M$, $l \ge 1$, and $0 \le \Delta t \le 1$. -/
theorem abs_bellPoly_self_char_le {l : ℕ} (hl : 1 ≤ l) {dt M : ℝ}
    (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) {ξ η : ℕ → ℝ}
    (hξ1 : ξ 1 = 1 - dt * η 1) (hη1 : |η 1| ≤ M) :
    |bellPoly l l ξ| ≤ 1 + ((2 : ℝ) ^ l * (1 + M) ^ l) * dt :=
  (abs_bellPoly_self_char_le_pow hdt0 hξ1).trans (one_add_mul_abs_pow_le hl hdt0 hdt1 hη1)

/-! ### 4. Formal jet derivative and combinatorial recurrence of `bellPoly` -/

/-- Formal jet derivative $\sum_{j=1}^m \xi_{j+1} \partial_{\xi_j} B_{m,k}(\xi)$ of the partial
Bell polynomial `bellPoly m k`. -/
noncomputable def bellFormalDeriv (m k : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ α ∈ bellIndices m k, bellCoeff m α *
    ∑ i : Fin m, (α i : ℝ) * (ξ (i.1 + 1)) ^ (α i - 1) * ξ (i.1 + 2) *
      ∏ j ∈ Finset.univ.erase i, (ξ (j.1 + 1)) ^ α j

/-- Unfolding identity for `bellFormalDeriv`. -/
theorem bellFormalDeriv_def (m k : ℕ) (ξ : ℕ → ℝ) :
    bellFormalDeriv m k ξ =
      ∑ α ∈ bellIndices m k, bellCoeff m α *
        ∑ i : Fin m, (α i : ℝ) * (ξ (i.1 + 1)) ^ (α i - 1) * ξ (i.1 + 2) *
          ∏ j ∈ Finset.univ.erase i, (ξ (j.1 + 1)) ^ α j := by rfl

/-- `bellFormalDeriv m k ξ` depends on $\xi_j$ only for $1 \le j \le m - k + 2$. -/
theorem bellFormalDeriv_congr {m k : ℕ} {ξ₁ ξ₂ : ℕ → ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ m - k + 2 → ξ₁ j = ξ₂ j) :
    bellFormalDeriv m k ξ₁ = bellFormalDeriv m k ξ₂ := by
  rw [bellFormalDeriv_def, bellFormalDeriv_def]
  refine Finset.sum_congr rfl fun α hα ↦ congrArg (bellCoeff m α * ·) ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_or_gt (i.1 + 1) (m - k + 1) with hi | hi
  · rw [h (i.1 + 1) (Nat.succ_pos i.1) (by omega), h (i.1 + 2) (by omega) (by omega)]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rcases le_or_gt (j.1 + 1) (m - k + 1) with hj | hj
    · rw [h (j.1 + 1) (Nat.succ_pos j.1) (by omega)]
    · rw [apply_eq_zero_of_mem_bellIndices_of_lt hα hj, pow_zero, pow_zero]
  · rw [apply_eq_zero_of_mem_bellIndices_of_lt hα hi]
    simp

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {A : ι → ℝ → ℝ} {A' : ι → ℝ} {x : ℝ}
    (hA : ∀ i ∈ s, HasDerivAt (A i) (A' i) x) :
    HasDerivAt (fun t ↦ ∏ j ∈ s, A j t)
      (∑ i ∈ s, A' i * ∏ j ∈ s.erase i, A j x) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | insert a t ha ih =>
    have hprod_eq : (fun t₀ ↦ ∏ j ∈ insert a t, A j t₀) =
        fun t₀ ↦ A a t₀ * ∏ j ∈ t, A j t₀ := by
      ext t₀
      exact Finset.prod_insert ha
    rw [hprod_eq, Finset.sum_insert ha, Finset.erase_insert ha]
    have hderiv := (hA a (Finset.mem_insert_self a t)).mul
      (ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)))
    refine hderiv.congr_deriv ?_
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    have ha_erase : a ∉ t.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert ha_erase]
    ring

/-- Chain rule for differentiating $t \mapsto B_{m,k}(\zeta_1(t), \ldots, \zeta_{m-k+1}(t))$
whenever $\zeta_j'(x) = \zeta_{j+1}(x)$ for $1 \le j \le m - k + 1$. -/
theorem hasDerivAt_bellPoly {m k : ℕ} {ζ : ℕ → ℝ → ℝ} {x : ℝ}
    (hζ : ∀ j, 1 ≤ j → j ≤ m - k + 1 → HasDerivAt (ζ j) (ζ (j + 1) x) x) :
    HasDerivAt (fun t ↦ bellPoly m k (fun j ↦ ζ j t))
      (bellFormalDeriv m k (fun j ↦ ζ j x)) x := by
  classical
  have hfun : (fun t ↦ bellPoly m k (fun j ↦ ζ j t)) =
      fun t ↦ ∑ α ∈ bellIndices m k, bellCoeff m α * ∏ j : Fin m, (ζ (j.1 + 1) t) ^ α j := by
    ext t
    exact bellPoly_def m k (fun j ↦ ζ j t)
  rw [hfun, bellFormalDeriv_def]
  refine HasDerivAt.fun_sum fun α hα ↦ ?_
  refine HasDerivAt.const_mul (bellCoeff m α) ?_
  refine hasDerivAt_finset_prod Finset.univ fun i _ ↦ ?_
  rcases eq_or_ne (α i) 0 with h0 | hpos
  · rw [h0]
    simpa using hasDerivAt_const x (1 : ℝ)
  · have hi_le : i.1 + 1 ≤ m - k + 1 := by
      by_contra hgt
      push Not at hgt
      exact hpos (apply_eq_zero_of_mem_bellIndices_of_lt hα hgt)
    exact (hζ (i.1 + 1) (Nat.succ_pos i.1) hi_le).pow (α i)

private lemma iteratedDeriv_monomial_div_factorial_zero (k r : ℕ) :
    iteratedDeriv r (fun y : ℝ ↦ y ^ k / (k.factorial : ℝ)) 0 =
      if r = k then 1 else 0 := by
  have hfun : (fun y : ℝ ↦ y ^ k / (k.factorial : ℝ)) =
      fun y : ℝ ↦ ((k.factorial : ℝ)⁻¹) * y ^ k := by
    ext y
    ring
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  rcases lt_trichotomy r k with hlt | rfl | hgt
  · have hsub : k - r ≠ 0 := by omega
    simp [hlt.ne, zero_pow hsub]
  · simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  · simp [hgt.ne', Nat.descFactorial_of_lt hgt]

/-- Combinatorial recurrence for partial Bell polynomials: for $1 \le m$ and $1 \le k \le m + 1$,
$\sum_{j=1}^m \xi_{j+1} \partial_{\xi_j} B_{m,k}(\xi) +
  \mathbf{1}_{k \ge 2}\, \xi_1 B_{m,k-1}(\xi) = B_{m+1,k}(\xi)$. -/
theorem bellFormalDeriv_add_eq_bellPoly_succ {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hkm : k ≤ m + 1) (ξ : ℕ → ℝ) :
    bellFormalDeriv m k ξ + (if 2 ≤ k then ξ 1 * bellPoly m (k - 1) ξ else 0) =
      bellPoly (m + 1) k ξ := by
  classical
  let h : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.Icc 1 (m + 1), ξ j * (t ^ j / (j.factorial : ℝ))
  let g : ℝ → ℝ := fun y ↦ y ^ k / (k.factorial : ℝ)
  have hh_term : ∀ (j n : ℕ),
      ContDiff ℝ n (fun t : ℝ ↦ ξ j * (t ^ j / (j.factorial : ℝ))) :=
    fun j _ ↦ contDiff_const.mul ((contDiff_id.pow j).div_const _)
  have hh_smooth : ∀ n : ℕ, ContDiff ℝ n h :=
    fun n ↦ ContDiff.sum fun j _ ↦ hh_term j n
  have hg_smooth : ∀ n : ℕ, ContDiff ℝ n g :=
    fun _ ↦ (contDiff_id.pow k).div_const _
  have hh0 : h 0 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    simp [zero_pow (by omega : j ≠ 0)]
  have hh_deriv0 : ∀ r ∈ Finset.Icc 1 (m + 1), iteratedDeriv r h 0 = ξ r := by
    intro r hr
    have hh_eq : h = ∑ j ∈ Finset.Icc 1 (m + 1),
        fun t : ℝ ↦ ξ j * (t ^ j / (j.factorial : ℝ)) := by
      ext t
      simp [h]
    have hsum_d : iteratedDeriv r h 0 =
        ∑ j ∈ Finset.Icc 1 (m + 1),
          iteratedDeriv r (fun t : ℝ ↦ ξ j * (t ^ j / (j.factorial : ℝ))) 0 := by
      rw [hh_eq]
      exact iteratedDeriv_sum fun j _ ↦ (hh_term j r).contDiffAt
    rw [hsum_d, Finset.sum_eq_single r]
    · rw [iteratedDeriv_const_mul_field, iteratedDeriv_monomial_div_factorial_zero]
      simp
    · intro j _ hjr
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_monomial_div_factorial_zero]
      simp [hjr.symm]
    · intro hnot
      exact absurd hr hnot
  have hg_deriv0 : ∀ r : ℕ, iteratedDeriv r g 0 = if r = k then 1 else 0 :=
    iteratedDeriv_monomial_div_factorial_zero k
  have hrhs : iteratedDeriv (m + 1) (g ∘ h) 0 = bellPoly (m + 1) k ξ := by
    rw [iteratedDeriv_comp_eq_sum_bellJet (by omega)
      (hg_smooth (m + 1)) (hh_smooth (m + 1)) 0, hh0]
    have hk_mem : k ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨hk, hkm⟩
    rw [Finset.sum_eq_single k]
    · simp only [hg_deriv0 k, ↓reduceIte, one_mul, bellJet_apply]
      exact bellPoly_congr fun j hj1 hj2 ↦
        hh_deriv0 j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
    · intro r _ hrk
      simp [hg_deriv0 r, hrk]
    · intro hnot
      exact absurd hk_mem hnot
  have hh_hasDeriv : ∀ j : ℕ, HasDerivAt (iteratedDeriv j h) (iteratedDeriv (j + 1) h 0) 0 := by
    intro j
    have hlt : (j : WithTop ℕ∞) < ((j + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
    have hdiff : DifferentiableAt ℝ (iteratedDeriv j h) 0 :=
      ((hh_smooth (j + 1)).differentiable_iteratedDeriv j hlt).differentiableAt
    rw [iteratedDeriv_succ]
    exact hdiff.hasDerivAt
  have hh_hasDeriv0 : HasDerivAt h (ξ 1) 0 := by
    have hd := hh_hasDeriv 0
    rw [iteratedDeriv_zero, hh_deriv0 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)] at hd
    exact hd
  have hg_hasDeriv : ∀ r : ℕ, HasDerivAt (iteratedDeriv r g) (iteratedDeriv (r + 1) g 0) 0 := by
    intro r
    have hlt : (r : WithTop ℕ∞) < ((r + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
    have hdiff : DifferentiableAt ℝ (iteratedDeriv r g) 0 :=
      ((hg_smooth (r + 1)).differentiable_iteratedDeriv r hlt).differentiableAt
    rw [iteratedDeriv_succ]
    exact hdiff.hasDerivAt
  have hcomp_eq : iteratedDeriv m (g ∘ h) =
      fun t ↦ ∑ r ∈ Finset.Icc 1 m, iteratedDeriv r g (h t) * bellJet m r h t := by
    ext t
    exact iteratedDeriv_comp_eq_sum_bellJet hm (hg_smooth m) (hh_smooth m) t
  have hsum_hasDeriv :
      HasDerivAt (fun t ↦ ∑ r ∈ Finset.Icc 1 m, iteratedDeriv r g (h t) * bellJet m r h t)
        (∑ r ∈ Finset.Icc 1 m,
          ((iteratedDeriv (r + 1) g 0 * ξ 1) * bellJet m r h 0 +
            iteratedDeriv r g 0 * bellFormalDeriv m r (fun j ↦ iteratedDeriv j h 0))) 0 := by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    have hA : HasDerivAt (fun t ↦ iteratedDeriv r g (h t))
        (iteratedDeriv (r + 1) g 0 * ξ 1) 0 := by
      have hg_at : HasDerivAt (iteratedDeriv r g) (iteratedDeriv (r + 1) g 0) (h 0) := by
        rw [hh0]
        exact hg_hasDeriv r
      exact hg_at.comp 0 hh_hasDeriv0
    have hB : HasDerivAt (fun t ↦ bellJet m r h t)
        (bellFormalDeriv m r (fun j ↦ iteratedDeriv j h 0)) 0 := by
      rw [bellJet_def]
      exact hasDerivAt_bellPoly fun j _ _ ↦ hh_hasDeriv j
    exact (hA.mul hB).congr_deriv (by rw [hh0])
  have hlhs_deriv : iteratedDeriv (m + 1) (g ∘ h) 0 =
      (∑ r ∈ Finset.Icc 1 m, (iteratedDeriv (r + 1) g 0 * ξ 1) * bellJet m r h 0) +
      (∑ r ∈ Finset.Icc 1 m,
        iteratedDeriv r g 0 * bellFormalDeriv m r (fun j ↦ iteratedDeriv j h 0)) := by
    rw [iteratedDeriv_succ, hcomp_eq, hsum_hasDeriv.deriv, Finset.sum_add_distrib]
  have hsum1 : (∑ r ∈ Finset.Icc 1 m, (iteratedDeriv (r + 1) g 0 * ξ 1) * bellJet m r h 0) =
      if 2 ≤ k then ξ 1 * bellPoly m (k - 1) ξ else 0 := by
    split_ifs with hk2
    · have hk1_mem : k - 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (k - 1)]
      · rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        simp only [hg_deriv0 k, ↓reduceIte, one_mul, bellJet_apply]
        congr 1
        exact bellPoly_congr fun j hj1 hj2 ↦
          hh_deriv0 j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
      · intro r _ hrne
        have hr1 : r + 1 ≠ k := by omega
        simp [hg_deriv0 (r + 1), hr1]
      · intro hnot
        exact absurd hk1_mem hnot
    · refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrne : r + 1 ≠ k := by omega
      simp [hg_deriv0 (r + 1), hrne]
  have hsum2 : (∑ r ∈ Finset.Icc 1 m,
      iteratedDeriv r g 0 * bellFormalDeriv m r (fun j ↦ iteratedDeriv j h 0)) =
      bellFormalDeriv m k ξ := by
    rcases lt_or_eq_of_le hkm with hlt | rfl
    · have hk_mem : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hk, Nat.lt_succ_iff.mp hlt⟩
      rw [Finset.sum_eq_single k]
      · simp only [hg_deriv0 k, ↓reduceIte, one_mul]
        exact bellFormalDeriv_congr fun j hj1 hj2 ↦
          hh_deriv0 j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
      · intro r _ hrk
        simp [hg_deriv0 r, hrk]
      · intro hnot
        exact absurd hk_mem hnot
    · have hzero_lhs : (∑ r ∈ Finset.Icc 1 m,
          iteratedDeriv r g 0 * bellFormalDeriv m r (fun j ↦ iteratedDeriv j h 0)) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
        have hrne : r ≠ m + 1 := by omega
        simp [hg_deriv0 r, hrne]
      have hzero_rhs : bellFormalDeriv m (m + 1) ξ = 0 := by
        rw [bellFormalDeriv_def, bellIndices_eq_empty_of_lt (Nat.lt_succ_self m),
          Finset.sum_empty]
      rw [hzero_lhs, hzero_rhs]
  linarith [hrhs, hlhs_deriv, hsum1, hsum2]

end Papers.arxiv_2508_03455
