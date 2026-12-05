module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Sünderhauf, Zalán Németh, Adnaan
   Walayat, Andrew Patterson, Bjorn K. Berntson, "Matrix inversion polynomials for the quantum
   singular value transformation", arXiv:2507.15537, https://arxiv.org/abs/2507.15537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Group

/-!
# Domains and Uniform Norms for Matrix Inversion Polynomials

Core domain and uniform-norm definitions for the formalization of Sünderhauf, Németh, Walayat,
Patterson, and Berntson, *Matrix inversion polynomials for the quantum singular value
transformation* (`arXiv:2507.15537`).

## Main definitions

* `Papers.arxiv_2507_15537.invDomain`: the symmetric target domain `S(a) = [-1, -a] ∪ [a, 1]`
  (Section 1, Eq. (1); Section 2.1, Theorem 1).
* `Papers.arxiv_2507_15537.supNormOn`: the uniform norm `‖f‖_{∞, A} = sup_{x ∈ A} |f(x)|` on a
  subset `A ⊆ ℝ` (Section 1, Eq. (3); Appendix A).

## Main results

* Compactness, nonemptiness, symmetry, and nonzero-element properties of `invDomain a` for
  `a ∈ (0, 1)`.
* Semantic API for `supNormOn`: upper/lower bounds, attainment on compact nonempty sets, scaling,
  and triangle-type inequalities.
-/

public section

namespace Papers.arxiv_2507_15537

/-- The symmetric domain `S(a) := [-1, -a] ∪ [a, 1]` on which `1 / x` is approximated
(`main.tex`, Section 1, Eq. (1); Section 2.1, Theorem 1). -/
@[expose] def invDomain (a : ℝ) : Set ℝ :=
  Set.Icc (-1) (-a) ∪ Set.Icc a 1

/-- The uniform (infinity) norm `‖f‖_{∞, A} := sup_{x ∈ A} |f(x)|` of a real-valued function on
a subset `A ⊆ ℝ` (`main.tex`, Appendix A, Eq. after L382). -/
@[expose] noncomputable def supNormOn (A : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' A)

/-- Membership characterization for `invDomain a`. -/
theorem mem_invDomain_iff {a x : ℝ} :
    x ∈ invDomain a ↔ (-1 ≤ x ∧ x ≤ -a) ∨ (a ≤ x ∧ x ≤ 1) :=
  Iff.rfl

/-- Equivalent absolute-value characterization of `invDomain a` for `0 ≤ a`. -/
theorem mem_invDomain_iff_abs {a x : ℝ} (ha : 0 ≤ a) :
    x ∈ invDomain a ↔ a ≤ |x| ∧ |x| ≤ 1 := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [abs_of_nonpos (by linarith)]
      constructor <;> linarith
    · rw [abs_of_nonneg (by linarith)]
      exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rcases le_total 0 x with hx | hx
    · right
      rw [abs_of_nonneg hx] at h1 h2
      exact ⟨h1, h2⟩
    · left
      rw [abs_of_nonpos hx] at h1 h2
      constructor <;> linarith

/-- Every point of `invDomain a` is nonzero when `0 < a`. -/
theorem ne_zero_of_mem_invDomain {a x : ℝ} (ha : 0 < a) (hx : x ∈ invDomain a) : x ≠ 0 := by
  rcases hx with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith

/-- The domain `invDomain a` is symmetric under negation. -/
theorem neg_mem_invDomain_iff {a x : ℝ} : -x ∈ invDomain a ↔ x ∈ invDomain a := by
  simp only [mem_invDomain_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-- For `a ≤ 1`, the right endpoint `1` lies in `invDomain a`. -/
theorem one_mem_invDomain {a : ℝ} (ha : a ≤ 1) : (1 : ℝ) ∈ invDomain a :=
  Or.inr ⟨ha, le_rfl⟩

/-- For `a ≤ 1`, the domain `invDomain a` is nonempty. -/
theorem invDomain_nonempty {a : ℝ} (ha : a ≤ 1) : (invDomain a).Nonempty :=
  ⟨1, one_mem_invDomain ha⟩

/-- The domain `invDomain a` is compact. -/
theorem isCompact_invDomain (a : ℝ) : IsCompact (invDomain a) :=
  isCompact_Icc.union isCompact_Icc

/-- Every element of `invDomain a` lies in `[-1, 1]` when `0 ≤ a`. -/
theorem invDomain_subset_Icc {a : ℝ} (ha : 0 ≤ a) : invDomain a ⊆ Set.Icc (-1) 1 := by
  rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith

/-- `[a, 1]` is a subset of `invDomain a`. -/
theorem Icc_subset_invDomain (a : ℝ) : Set.Icc a 1 ⊆ invDomain a :=
  Set.subset_union_right

/-- If `f` is continuous on a compact set `A`, then `(|f ·|) '' A` is bounded above. -/
theorem bddAbove_abs_image_of_continuousOn {A : Set ℝ} {f : ℝ → ℝ}
    (hA : IsCompact A) (hf : ContinuousOn f A) :
    BddAbove ((fun x ↦ |f x|) '' A) :=
  (hA.image_of_continuousOn hf.abs).bddAbove

/-- `supNormOn A f` is nonnegative when `A` is nonempty and `|f|` is bounded above on `A`. -/
theorem supNormOn_nonneg {A : Set ℝ} {f : ℝ → ℝ}
    (hA : A.Nonempty) (hbdd : BddAbove ((fun x ↦ |f x|) '' A)) :
    0 ≤ supNormOn A f := by
  obtain ⟨x, hx⟩ := hA
  exact le_trans (abs_nonneg (f x)) (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- Pointwise bound by `supNormOn A f` when `|f|` is bounded above on `A`. -/
theorem abs_le_supNormOn {A : Set ℝ} {f : ℝ → ℝ}
    (hbdd : BddAbove ((fun x ↦ |f x|) '' A)) {x : ℝ} (hx : x ∈ A) :
    |f x| ≤ supNormOn A f :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `supNormOn A f` on a nonempty set `A`. -/
theorem supNormOn_le_iff {A : Set ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hA : A.Nonempty) (hbdd : BddAbove ((fun x ↦ |f x|) '' A)) :
    supNormOn A f ≤ M ↔ ∀ x ∈ A, |f x| ≤ M := by
  constructor
  · intro h x hx
    exact le_trans (abs_le_supNormOn hbdd hx) h
  · intro h
    exact csSup_le (hA.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- `supNormOn A f ≤ M` whenever `A` is nonempty and `|f x| ≤ M` on `A` (no `BddAbove` needed). -/
theorem supNormOn_le_of_forall_abs_le {A : Set ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hA : A.Nonempty) (h : ∀ x ∈ A, |f x| ≤ M) :
    supNormOn A f ≤ M :=
  csSup_le (hA.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- If `|f x| ≤ M` on `A` and `|f x₀| = M` for some `x₀ ∈ A`, then `supNormOn A f = M`. -/
theorem supNormOn_eq_of_le_of_exists_eq {A : Set ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hle : ∀ x ∈ A, |f x| ≤ M) (heq : ∃ x ∈ A, |f x| = M) :
    supNormOn A f = M := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := heq
  have hbdd : BddAbove ((fun x ↦ |f x|) '' A) :=
    ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩
  apply le_antisymm
  · exact supNormOn_le_of_forall_abs_le ⟨x₀, hx₀⟩ hle
  · rw [← hfx₀]
    exact abs_le_supNormOn hbdd hx₀

/-- Congruence of `supNormOn` under pointwise equality on `A`. -/
theorem supNormOn_congr {A : Set ℝ} {f g : ℝ → ℝ} (h : Set.EqOn f g A) :
    supNormOn A f = supNormOn A g := by
  unfold supNormOn
  congr 1
  ext y
  simp only [Set.mem_image]
  constructor <;> (rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [h hx]⟩)

/-- `supNormOn` is invariant under negation of the function. -/
theorem supNormOn_neg (A : Set ℝ) (f : ℝ → ℝ) :
    supNormOn A (fun x ↦ -f x) = supNormOn A f := by
  unfold supNormOn
  congr 1
  ext y
  simp only [Set.mem_image]
  constructor <;> (rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp [abs_neg]⟩)

/-- Two uniform norms coincide whenever the images of `|f|` and `|g|` coincide. -/
theorem supNormOn_eq_of_abs_image_eq {A B : Set ℝ} {f g : ℝ → ℝ}
    (h : (fun x ↦ |f x|) '' A = (fun y ↦ |g y|) '' B) :
    supNormOn A f = supNormOn B g := by
  unfold supNormOn
  rw [h]

/-- Scaling of `supNormOn` by a real constant on a nonempty bounded domain. -/
theorem supNormOn_const_mul {A : Set ℝ} {f : ℝ → ℝ} (c : ℝ)
    (hA : A.Nonempty) (hbdd : BddAbove ((fun x ↦ |f x|) '' A)) :
    supNormOn A (fun x ↦ c * f x) = |c| * supNormOn A f := by
  have hbdd' : BddAbove ((fun x ↦ |c * f x|) '' A) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨|c| * B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨x, hx, rfl⟩) (abs_nonneg c)
  apply le_antisymm
  · refine supNormOn_le_of_forall_abs_le hA fun x hx ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_supNormOn hbdd hx) (abs_nonneg c)
  · rcases eq_or_lt_of_le (abs_nonneg c) with hc | hc
    · rw [← hc, zero_mul]
      exact supNormOn_nonneg hA hbdd'
    · rw [← le_div_iff₀' hc]
      refine supNormOn_le_of_forall_abs_le hA fun x hx ↦ ?_
      rw [le_div_iff₀' hc, ← abs_mul]
      exact abs_le_supNormOn hbdd' hx

/-- Uniform norm on a compact nonempty set is attained by a continuous function. -/
theorem exists_eq_supNormOn_of_continuousOn {A : Set ℝ} {f : ℝ → ℝ}
    (hA : IsCompact A) (hne : A.Nonempty) (hf : ContinuousOn f A) :
    ∃ x ∈ A, |f x| = supNormOn A f := by
  obtain ⟨x₀, hx₀, hmax⟩ := hA.exists_isMaxOn hne hf.abs
  refine ⟨x₀, hx₀, ?_⟩
  symm
  exact supNormOn_eq_of_le_of_exists_eq (fun x hx ↦ hmax hx) ⟨x₀, hx₀, rfl⟩

/-- Uniform norm of an odd function on `invDomain a` equals its uniform norm on `[a, 1]`. -/
theorem supNormOn_invDomain_eq_Icc_of_odd {a : ℝ} {f : ℝ → ℝ}
    (hodd : ∀ x ∈ invDomain a, f (-x) = -f x) :
    supNormOn (invDomain a) f = supNormOn (Set.Icc a 1) f := by
  unfold supNormOn
  congr 1
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨h1, h2⟩ | hx'
    · refine ⟨-x, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hodd x (Or.inl ⟨h1, h2⟩), abs_neg]
    · exact ⟨x, hx', rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, Or.inr hx, rfl⟩

/-- For any function `f` on `invDomain a` with `a ≤ 1`, its odd part has no larger uniform norm. -/
theorem supNormOn_oddPart_le {a : ℝ} (ha : a ≤ 1) {f : ℝ → ℝ}
    (hbdd : BddAbove ((fun x ↦ |f x|) '' invDomain a)) :
    supNormOn (invDomain a) (fun x ↦ (f x - f (-x)) / 2) ≤ supNormOn (invDomain a) f := by
  refine supNormOn_le_of_forall_abs_le (invDomain_nonempty ha) fun x hx ↦ ?_
  have h1 : |f x| ≤ supNormOn (invDomain a) f := abs_le_supNormOn hbdd hx
  have h2 : |f (-x)| ≤ supNormOn (invDomain a) f :=
    abs_le_supNormOn hbdd (neg_mem_invDomain_iff.mpr hx)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    |f x - f (-x)| ≤ |f x| + |f (-x)| := abs_sub (f x) (f (-x))
    _ ≤ supNormOn (invDomain a) f + supNormOn (invDomain a) f := add_le_add h1 h2
    _ = supNormOn (invDomain a) f * 2 := by ring

end Papers.arxiv_2507_15537
