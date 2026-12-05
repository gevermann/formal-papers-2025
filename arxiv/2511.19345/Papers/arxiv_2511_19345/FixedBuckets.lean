module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Aledo, Concepción Domínguez, Juan
   de Dios Jaime-Alcántara, Mercedes Landete, "An optimization-based approach to ranking
   aggregation with weak order outputs", arXiv:2511.19345, https://arxiv.org/abs/2511.19345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2511_19345.OBOPFormulation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fixed-Bucket and Prescribed-Size Weak-Order Formulations

Assignment-based and representative-based integer programming formulations for weak-order rank
aggregation with `p` nonempty buckets, prescribed and equal bucket-size variants, valid-inequality
and continuous-`x` integrality theorems, and `p`-OBOP / prescribed-size OBOP specializations.

## Main declarations

* `Papers.arxiv_2511_19345.IsPBucketAssignFeasible`,
  `Papers.arxiv_2511_19345.IsPBucketAssignRelaxed`,
  `Papers.arxiv_2511_19345.BucketOrder.toAssignMatrix`,
  `Papers.arxiv_2511_19345.BucketOrder.toAssignMatrixCast`: assignment-based `p`-bucket model.
* `Papers.arxiv_2511_19345.IsPrescribedSizeAssignFeasible`,
  `Papers.arxiv_2511_19345.IsPrescribedSizeAssignRelaxed`: prescribed and equal-size variants.
* `Papers.arxiv_2511_19345.IsPBucketRepFeasible`,
  `Papers.arxiv_2511_19345.IsPBucketRepAltFeasible`,
  `Papers.arxiv_2511_19345.IsEqualSizeRepFeasible`: representative-based `p`-bucket models.
* `Papers.arxiv_2511_19345.IsPBucketOBOPOptimal`,
  `Papers.arxiv_2511_19345.IsPrescribedSizeOBOPOptimal`,
  `Papers.arxiv_2511_19345.IsPBucketRepFeasible.isPBucketOBOPOptimal_of_milp`,
  `Papers.arxiv_2511_19345.IsEqualSizeRepFeasible.isPrescribedSizeOBOPOptimal_of_milp`:
  constrained OBOP optimality predicates and representative-based MILP optimality theorems.

## Source correspondence

* `arXiv:2511.19345`, `main.tex` §4.1 (`\label{sec:numero_fijo}`, L488–646):
  `\label{mod:p-bucket_1}` (`\label{eq:elemento_en_bucket_3}`–`\label{eq:naturaleza_y_3}`),
  Propositions 2–3, `\label{mod:p-bucket_2}`
  (`\label{eq:p_buckets_4}`–`\label{eq:naturaleza_beta_4}`), Propositions 4–5;
  §5.2.2 (`p`-OBOP and reinforced MILP, L1170–1179).

## Formalization Notes

None in the sections covered by this module.
-/

namespace Papers.arxiv_2511_19345
open scoped BigOperators Finset

public section

private lemma binary_bounds {a : ℝ} (ha : a = 0 ∨ a = 1) : 0 ≤ a ∧ a ≤ 1 := by
  rcases ha with rfl | rfl <;> constructor <;> norm_num
private lemma ite_one_zero_eq_one_iff {P : Prop} [Decidable P] :
    (if P then (1 : ℝ) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h]
private lemma exists_eq_one_of_sum_eq_one {α : Type*} {S : Finset α} {f : α → ℝ}
    (hbin : ∀ a ∈ S, f a = 0 ∨ f a = 1) (hsum : ∑ a ∈ S, f a = 1) : ∃ a₀ ∈ S, f a₀ = 1 := by
  by_contra hall; push Not at hall
  linarith [Finset.sum_eq_zero fun a ha ↦ (hbin a ha).resolve_right (hall a ha)]
private lemma eq_ite_of_mem_eq_one {α : Type*} [DecidableEq α] {S : Finset α} {f : α → ℝ}
    {a₀ : α} (hbin : ∀ a ∈ S, f a = 0 ∨ f a = 1) (hsum : ∑ a ∈ S, f a = 1)
    (ha₀ : a₀ ∈ S) (hfa₀ : f a₀ = 1) {b : α} (hb : b ∈ S) :
    f b = if b = a₀ then 1 else 0 := by
  split_ifs with heq
  · exact heq ▸ hfa₀
  · refine (hbin b hb).resolve_right fun hfb ↦ ?_
    have hsub : ({b, a₀} : Finset α) ⊆ S := fun c hc ↦
      (Finset.mem_insert.1 hc).elim (fun h ↦ h ▸ hb) (fun h ↦ Finset.mem_singleton.1 h ▸ ha₀)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun c hc _ ↦
      (binary_bounds (hbin c hc)).1
    rw [Finset.sum_pair heq, hfb, hfa₀, hsum] at hle; linarith
private lemma ofWeakOrderFeasible_toWeakOrderMatrix_eq {n : ℕ} (B : BucketOrder n)
    (hx : IsWeakOrderFeasible B.toWeakOrderMatrix) : BucketOrder.ofWeakOrderFeasible hx = B :=
  (BucketOrder.ofWeakOrderFeasible_congr hx B.isWeakOrderFeasible_toWeakOrderMatrix
    fun _ _ _ ↦ rfl).trans B.ofWeakOrderFeasible_toWeakOrderMatrix

/-! ### Assignment-based fixed-bucket and prescribed-size formulations -/

section AssignModel
variable {n p : ℕ} {x x₁ x₂ : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin n) (Fin p) ℝ}

/-- Feasibility predicate for the assignment-based `p`-bucket integer programming formulation. -/
def IsPBucketAssignFeasible (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin n) (Fin p) ℝ) :
    Prop :=
  (∀ r, ∑ u, y r u = 1) ∧ (∀ u, 1 ≤ ∑ r, y r u) ∧
    (∀ r s u, r < s → y r u + y s u ≤ x r s + x s r) ∧ (∀ r s u, r ≠ s → u.1 + 1 < p →
      x s r + (∑ v ∈ Finset.univ.filter (· ≤ u), y r v) +
        (∑ v ∈ Finset.univ.filter (u < ·), y s v) ≤ 2) ∧
    HasOffDiagBinary x ∧ (∀ r u, y r u = 0 ∨ y r u = 1)
theorem isPBucketAssignFeasible_def (x : Matrix (Fin n) (Fin n) ℝ)
    (y : Matrix (Fin n) (Fin p) ℝ) :
    IsPBucketAssignFeasible x y = ((∀ r, ∑ u, y r u = 1) ∧ (∀ u, 1 ≤ ∑ r, y r u) ∧
      (∀ r s u, r < s → y r u + y s u ≤ x r s + x s r) ∧ (∀ r s u, r ≠ s → u.1 + 1 < p →
        x s r + (∑ v ∈ Finset.univ.filter (· ≤ u), y r v) +
          (∑ v ∈ Finset.univ.filter (u < ·), y s v) ≤ 2) ∧
      HasOffDiagBinary x ∧ (∀ r u, y r u = 0 ∨ y r u = 1)) := by rfl
@[simp] theorem isPBucketAssignFeasible_iff :
    IsPBucketAssignFeasible x y ↔ (∀ r, ∑ u, y r u = 1) ∧ (∀ u, 1 ≤ ∑ r, y r u) ∧
      (∀ r s u, r < s → y r u + y s u ≤ x r s + x s r) ∧ (∀ r s u, r ≠ s → u.1 + 1 < p →
        x s r + (∑ v ∈ Finset.univ.filter (· ≤ u), y r v) +
          (∑ v ∈ Finset.univ.filter (u < ·), y s v) ≤ 2) ∧
      HasOffDiagBinary x ∧ (∀ r u, y r u = 0 ∨ y r u = 1) := Iff.rfl

/-- Continuous-`x` relaxation of `IsPBucketAssignFeasible` (`0 ≤ x r s ≤ 1` for `r ≠ s`). -/
def IsPBucketAssignRelaxed (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin n) (Fin p) ℝ) :
    Prop :=
  (∀ r, ∑ u, y r u = 1) ∧ (∀ u, 1 ≤ ∑ r, y r u) ∧
    (∀ r s u, r < s → y r u + y s u ≤ x r s + x s r) ∧ (∀ r s u, r ≠ s → u.1 + 1 < p →
      x s r + (∑ v ∈ Finset.univ.filter (· ≤ u), y r v) +
        (∑ v ∈ Finset.univ.filter (u < ·), y s v) ≤ 2) ∧
    (∀ r s, r ≠ s → 0 ≤ x r s ∧ x r s ≤ 1) ∧ (∀ r u, y r u = 0 ∨ y r u = 1)
@[simp] theorem isPBucketAssignRelaxed_iff :
    IsPBucketAssignRelaxed x y ↔ (∀ r, ∑ u, y r u = 1) ∧ (∀ u, 1 ≤ ∑ r, y r u) ∧
      (∀ r s u, r < s → y r u + y s u ≤ x r s + x s r) ∧ (∀ r s u, r ≠ s → u.1 + 1 < p →
        x s r + (∑ v ∈ Finset.univ.filter (· ≤ u), y r v) +
          (∑ v ∈ Finset.univ.filter (u < ·), y s v) ≤ 2) ∧
      (∀ r s, r ≠ s → 0 ≤ x r s ∧ x r s ≤ 1) ∧ (∀ r u, y r u = 0 ∨ y r u = 1) := Iff.rfl

/-- Canonical binary item-to-bucket assignment matrix of a bucket order `B`. -/
def BucketOrder.toAssignMatrix (B : BucketOrder n) : Matrix (Fin n) (Fin B.numBuckets) ℝ :=
  Matrix.of fun r u ↦ if B.bucketIdx r = u then 1 else 0
@[simp] theorem BucketOrder.toAssignMatrix_apply (B : BucketOrder n) (r : Fin n)
    (u : Fin B.numBuckets) : B.toAssignMatrix r u = if B.bucketIdx r = u then 1 else 0 := by rfl

/-- Canonical binary item-to-bucket assignment matrix of `B` cast along `h : B.numBuckets = p`. -/
def BucketOrder.toAssignMatrixCast (B : BucketOrder n) (h : B.numBuckets = p) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun r u ↦ if Fin.cast h (B.bucketIdx r) = u then 1 else 0
@[simp] theorem BucketOrder.toAssignMatrixCast_apply (B : BucketOrder n) (h : B.numBuckets = p)
    (r : Fin n) (u : Fin p) :
    B.toAssignMatrixCast h r u = if Fin.cast h (B.bucketIdx r) = u then 1 else 0 := by rfl

private lemma sum_toAssignMatrix (B : BucketOrder n) (u : Fin B.numBuckets) :
    ∑ r : Fin n, B.toAssignMatrix r u = (#(B.buckets u) : ℝ) := by
  simp only [BucketOrder.toAssignMatrix_apply]; rw [Finset.sum_boole, B.buckets_eq_filter u]
private noncomputable def assignIdx (hrow : ∀ r : Fin n, ∑ u : Fin p, y r u = 1)
    (hyb : ∀ r u, y r u = 0 ∨ y r u = 1) (r : Fin n) : Fin p :=
  (exists_eq_one_of_sum_eq_one (fun u _ ↦ hyb r u) (hrow r)).choose
private lemma assignIdx_spec (hrow : ∀ r : Fin n, ∑ u : Fin p, y r u = 1)
    (hyb : ∀ r u, y r u = 0 ∨ y r u = 1) (r : Fin n) : y r (assignIdx hrow hyb r) = 1 :=
  (exists_eq_one_of_sum_eq_one (fun u _ ↦ hyb r u) (hrow r)).choose_spec.2
private lemma assignIdx_eq (hrow : ∀ r : Fin n, ∑ u : Fin p, y r u = 1)
    (hyb : ∀ r u, y r u = 0 ∨ y r u = 1) (r : Fin n) (u : Fin p) :
    y r u = if u = assignIdx hrow hyb r then 1 else 0 :=
  eq_ite_of_mem_eq_one (fun v _ ↦ hyb r v) (hrow r) (Finset.mem_univ _)
    (assignIdx_spec hrow hyb r) (Finset.mem_univ u)
private lemma assign_core (hrow : ∀ r, ∑ u, y r u = 1)
    (htie : ∀ r s u, r < s → y r u + y s u ≤ x r s + x s r)
    (hord : ∀ r s u, r ≠ s → u.1 + 1 < p → x s r + (∑ v ∈ Finset.univ.filter (· ≤ u), y r v) +
      (∑ v ∈ Finset.univ.filter (u < ·), y s v) ≤ 2)
    (hxb : ∀ r s, r ≠ s → 0 ≤ x r s ∧ x r s ≤ 1) (hyb : ∀ r u, y r u = 0 ∨ y r u = 1) :
    (∀ r s, r ≠ s → x r s = if assignIdx hrow hyb r ≤ assignIdx hrow hyb s then 1 else 0) ∧
      IsWeakOrderFeasible x := by
  have hcomp : HasWeakOrderComparability x := hasWeakOrderComparability_iff.2 fun r s hrs ↦ by
    linarith [assignIdx_spec hrow hyb r, (binary_bounds (hyb s (assignIdx hrow hyb r))).1,
      htie r s (assignIdx hrow hyb r) hrs]
  have hlt0 : ∀ a b, a ≠ b → assignIdx hrow hyb a < assignIdx hrow hyb b → x b a = 0 := by
    intro a b hab hlt
    have hua : (assignIdx hrow hyb a).1 + 1 < p := by
      have hub := (assignIdx hrow hyb b).2
      have hv : (assignIdx hrow hyb a).1 < (assignIdx hrow hyb b).1 := hlt; omega
    have hs1 : ∑ v ∈ Finset.univ.filter (· ≤ assignIdx hrow hyb a), y a v = 1 := by
      simp [assignIdx_eq hrow hyb a, Finset.sum_ite_eq']
    have hs2 : ∑ v ∈ Finset.univ.filter (assignIdx hrow hyb a < ·), y b v = 1 := by
      simp [assignIdx_eq hrow hyb b, Finset.sum_ite_eq', hlt]
    linarith [hord a b (assignIdx hrow hyb a) hab hua, (hxb b a (Ne.symm hab)).1]
  have hx_eq : ∀ r s, r ≠ s →
      x r s = if assignIdx hrow hyb r ≤ assignIdx hrow hyb s then 1 else 0 := fun r s hrs ↦ by
    have hxrs := hxb r s hrs; have hxsr := hxb s r (Ne.symm hrs)
    rcases lt_trichotomy (assignIdx hrow hyb r) (assignIdx hrow hyb s) with hlt | heq | hgt
    · simp [hlt.le, show x r s = 1 by linarith [hlt0 r s hrs hlt, hcomp.le_add_of_ne hrs]]
    · have hyr := assignIdx_spec hrow hyb r; have hys := heq ▸ assignIdx_spec hrow hyb s
      simp [heq, show x r s = 1 from (lt_or_gt_of_ne hrs).elim
        (fun hrlt ↦ by linarith [htie r s (assignIdx hrow hyb r) hrlt])
        (fun hslt ↦ by linarith [htie s r (assignIdx hrow hyb r) hslt])]
    · simp [not_le.2 hgt, hlt0 s r (Ne.symm hrs) hgt]
  refine ⟨hx_eq, isWeakOrderFeasible_iff.2 ⟨hcomp, hasWeakOrderTransitivity_iff.2 ?_,
    hasOffDiagBinary_iff.2 fun r s hrs ↦ by rw [hx_eq r s hrs]; split_ifs <;> simp⟩⟩
  intro r s t hrs hst htr; rw [hx_eq r s hrs, hx_eq s t hst, hx_eq r t htr.symm]
  split_ifs with h1 h2 h3 <;> norm_num; exact absurd (le_trans h1 h2) h3

/-- Comparability holds already on the continuous-`x` relaxation of the assignment model. -/
theorem IsPBucketAssignRelaxed.hasWeakOrderComparability (h : IsPBucketAssignRelaxed x y) :
    HasWeakOrderComparability x :=
  (assign_core h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).2.comparability

/-- Off-diagonal entries of `x` in `IsPBucketAssignRelaxed` are uniquely determined by `y`. -/
theorem IsPBucketAssignRelaxed.eq_of_offDiag (h₁ : IsPBucketAssignRelaxed x₁ y)
    (h₂ : IsPBucketAssignRelaxed x₂ y) {r s : Fin n} (hrs : r ≠ s) : x₁ r s = x₂ r s := by
  rw [(assign_core h₁.1 h₁.2.2.1 h₁.2.2.2.1 h₁.2.2.2.2.1 h₁.2.2.2.2.2).1 r s hrs,
    (assign_core h₂.1 h₂.2.2.1 h₂.2.2.2.1 h₂.2.2.2.2.1 h₂.2.2.2.2.2).1 r s hrs]

/-- Relaxing off-diagonal integrality on `x` to `0 ≤ x r s ≤ 1` (`r ≠ s`) is exact. -/
theorem isPBucketAssignRelaxed_iff_isPBucketAssignFeasible :
    IsPBucketAssignRelaxed x y ↔ IsPBucketAssignFeasible x y :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    (assign_core h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).2.binary, h.2.2.2.2.2⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun _ _ hrs ↦ ⟨h.2.2.2.2.1.nonneg hrs, h.2.2.2.2.1.le_one hrs⟩, h.2.2.2.2.2⟩⟩

/-- Every feasible pair of `IsPBucketAssignFeasible` projects to `IsWeakOrderFeasible x`. -/
theorem IsPBucketAssignFeasible.isWeakOrderFeasible (h : IsPBucketAssignFeasible x y) :
    IsWeakOrderFeasible x :=
  have hr := isPBucketAssignRelaxed_iff_isPBucketAssignFeasible.2 h
  (assign_core hr.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2).2

/-- Comparability holds for every feasible solution of `IsPBucketAssignFeasible`. -/
theorem IsPBucketAssignFeasible.hasWeakOrderComparability (h : IsPBucketAssignFeasible x y) :
    HasWeakOrderComparability x := h.isWeakOrderFeasible.comparability

/-- Triangle transitivity holds for every feasible solution of `IsPBucketAssignFeasible`. -/
theorem IsPBucketAssignFeasible.hasWeakOrderTransitivity (h : IsPBucketAssignFeasible x y) :
    HasWeakOrderTransitivity x := h.isWeakOrderFeasible.transitivity

/-- Every bucket order `B` lifts via `B.toAssignMatrix` to `IsPBucketAssignFeasible`. -/
theorem BucketOrder.isPBucketAssignFeasible_toAssignMatrix (B : BucketOrder n) :
    IsPBucketAssignFeasible B.toWeakOrderMatrix B.toAssignMatrix := by
  have hwo := B.isWeakOrderFeasible_toWeakOrderMatrix
  refine ⟨fun r ↦ by simp [toAssignMatrix_apply], fun u ↦ ?_, fun r s u hrs ↦ ?_,
    fun r s u _ _ ↦ ?_, hwo.binary, fun r u ↦ by
      simp only [toAssignMatrix_apply]; split_ifs <;> simp⟩
  · rcases B.nonempty_bucket u with ⟨r₀, hr₀⟩
    rw [sum_toAssignMatrix]; exact_mod_cast Finset.card_pos.2 ⟨r₀, hr₀⟩
  · have hcomp := hasWeakOrderComparability_iff.1 hwo.comparability r s hrs
    simp only [toAssignMatrix_apply]; split_ifs with hru hsu
    · rw [toWeakOrderMatrix_apply, toWeakOrderMatrix_apply, hru, hsu]; simp
    all_goals linarith
  · rw [show ∑ v ∈ Finset.univ.filter (· ≤ u), B.toAssignMatrix r v =
        if B.bucketIdx r ≤ u then 1 else 0 by simp [toAssignMatrix_apply, Finset.sum_ite_eq],
      show ∑ v ∈ Finset.univ.filter (u < ·), B.toAssignMatrix s v =
        if u < B.bucketIdx s then 1 else 0 by simp [toAssignMatrix_apply, Finset.sum_ite_eq],
      toWeakOrderMatrix_apply]
    split_ifs with hsr hru hus <;> norm_num; exact not_lt.2 (le_trans hsr hru) hus

/-- Every `B : BucketOrder n` with `h : B.numBuckets = p` lifts via `B.toAssignMatrixCast h`. -/
theorem BucketOrder.isPBucketAssignFeasible_toAssignMatrixCast (B : BucketOrder n)
    (h : B.numBuckets = p) :
    IsPBucketAssignFeasible B.toWeakOrderMatrix (B.toAssignMatrixCast h) :=
  h ▸ B.isPBucketAssignFeasible_toAssignMatrix

/-- Any `(x, y)` satisfying `IsPBucketAssignFeasible x y` induces a `p`-bucket order matching `y`
on bucket assignments and matching `x` off the diagonal. -/
theorem IsPBucketAssignFeasible.ofWeakOrderFeasible_spec (h : IsPBucketAssignFeasible x y) :
    (BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible).numBuckets = p ∧
      (∀ r u, y r u = 1 ↔
        ((BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible).bucketIdx r : ℕ) = (u : ℕ)) ∧
      (∀ r s, r ≠ s → x r s =
        (BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible).toWeakOrderMatrix r s) := by
  have hr := isPBucketAssignRelaxed_iff_isPBucketAssignFeasible.2 h
  have hx_eq := (assign_core hr.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2).1
  have hsurj : Function.Surjective (assignIdx hr.1 hr.2.2.2.2.2) := fun u ↦ by
    by_contra hnone; push Not at hnone
    have h0 : ∑ r : Fin n, y r u = 0 := Finset.sum_eq_zero fun r _ ↦ by
      rw [assignIdx_eq hr.1 hr.2.2.2.2.2 r u]
      exact ite_eq_right_iff.2 fun hu ↦ (hnone r hu.symm).elim
    linarith [h.2.1 u]
  have heqB : BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible =
      BucketOrder.ofSurjective (assignIdx hr.1 hr.2.2.2.2.2) hsurj :=
    BucketOrder.eq_of_bucketIdx_le_iff fun r s ↦ by
      rw [BucketOrder.bucketIdx_ofWeakOrderFeasible_le_iff,
        BucketOrder.bucketIdx_ofSurjective, BucketOrder.bucketIdx_ofSurjective]
      by_cases hrs : r = s
      · subst hrs; exact ⟨fun _ ↦ le_rfl, fun _ ↦ weakOrderRel_refl x r⟩
      · rw [weakOrderRel_of_ne_iff hrs, hx_eq r s hrs, ite_one_zero_eq_one_iff]; exact Iff.rfl
  refine ⟨by rw [heqB, BucketOrder.numBuckets_ofSurjective], fun r u ↦ ?_, fun r s hrs ↦
    (BucketOrder.toWeakOrderMatrix_ofWeakOrderFeasible_apply_of_ne
      h.isWeakOrderFeasible hrs).symm⟩
  have hc : ∀ {B₁ B₂ : BucketOrder n}, B₁ = B₂ → (B₁.bucketIdx r : ℕ) = (B₂.bucketIdx r : ℕ) :=
    fun hEq ↦ by subst hEq; rfl
  rw [assignIdx_eq hr.1 hr.2.2.2.2.2 r u, ite_one_zero_eq_one_iff, Fin.ext_iff,
    (hc heqB).trans (congrArg Fin.val (BucketOrder.bucketIdx_ofSurjective _ hsurj r)), eq_comm]

/-- Bidirectional characterization on `B : BucketOrder n` for `IsPBucketAssignFeasible`. -/
theorem BucketOrder.exists_isPBucketAssignFeasible_iff (B : BucketOrder n) :
    (∃ y : Matrix (Fin n) (Fin p) ℝ, IsPBucketAssignFeasible B.toWeakOrderMatrix y) ↔
      B.numBuckets = p :=
  ⟨fun ⟨_, hy⟩ ↦ ofWeakOrderFeasible_toWeakOrderMatrix_eq B hy.isWeakOrderFeasible ▸
    hy.ofWeakOrderFeasible_spec.1,
    fun h ↦ ⟨B.toAssignMatrixCast h, B.isPBucketAssignFeasible_toAssignMatrixCast h⟩⟩

/-- Assignment-based formulation with prescribed bucket sizes `q : Fin p → ℕ`. -/
def IsPrescribedSizeAssignFeasible (q : Fin p → ℕ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  (∀ r, ∑ u, y r u = 1) ∧ (∀ u, ∑ r, y r u = (q u : ℝ)) ∧
    (∀ r s u, r < s → y r u + y s u ≤ x r s + x s r) ∧ (∀ r s u, r ≠ s → u.1 + 1 < p →
      x s r + (∑ v ∈ Finset.univ.filter (· ≤ u), y r v) +
        (∑ v ∈ Finset.univ.filter (u < ·), y s v) ≤ 2) ∧
    HasOffDiagBinary x ∧ (∀ r u, y r u = 0 ∨ y r u = 1)
@[simp] theorem isPrescribedSizeAssignFeasible_iff {q : Fin p → ℕ} :
    IsPrescribedSizeAssignFeasible q x y ↔ (∀ r, ∑ u, y r u = 1) ∧ (∀ u, ∑ r, y r u = (q u : ℝ)) ∧
      (∀ r s u, r < s → y r u + y s u ≤ x r s + x s r) ∧ (∀ r s u, r ≠ s → u.1 + 1 < p →
        x s r + (∑ v ∈ Finset.univ.filter (· ≤ u), y r v) +
          (∑ v ∈ Finset.univ.filter (u < ·), y s v) ≤ 2) ∧
      HasOffDiagBinary x ∧ (∀ r u, y r u = 0 ∨ y r u = 1) := Iff.rfl

/-- Continuous-`x` relaxation of `IsPrescribedSizeAssignFeasible`. -/
def IsPrescribedSizeAssignRelaxed (q : Fin p → ℕ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  (∀ r, ∑ u, y r u = 1) ∧ (∀ u, ∑ r, y r u = (q u : ℝ)) ∧
    (∀ r s u, r < s → y r u + y s u ≤ x r s + x s r) ∧ (∀ r s u, r ≠ s → u.1 + 1 < p →
      x s r + (∑ v ∈ Finset.univ.filter (· ≤ u), y r v) +
        (∑ v ∈ Finset.univ.filter (u < ·), y s v) ≤ 2) ∧
    (∀ r s, r ≠ s → 0 ≤ x r s ∧ x r s ≤ 1) ∧ (∀ r u, y r u = 0 ∨ y r u = 1)

/-- Relaxing `HasOffDiagBinary x` to `0 ≤ x r s ≤ 1` (`r ≠ s`) remains exact under prescribed
bucket sizes. -/
theorem isPrescribedSizeAssignRelaxed_iff_feasible {q : Fin p → ℕ} :
    IsPrescribedSizeAssignRelaxed q x y ↔ IsPrescribedSizeAssignFeasible q x y :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    (assign_core h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).2.binary, h.2.2.2.2.2⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun _ _ hrs ↦ ⟨h.2.2.2.2.1.nonneg hrs, h.2.2.2.2.1.le_one hrs⟩, h.2.2.2.2.2⟩⟩

/-- Weak-order feasibility holds for every solution of `IsPrescribedSizeAssignFeasible`. -/
theorem IsPrescribedSizeAssignFeasible.isWeakOrderFeasible {q : Fin p → ℕ}
    (h : IsPrescribedSizeAssignFeasible q x y) : IsWeakOrderFeasible x :=
  have hr := isPrescribedSizeAssignRelaxed_iff_feasible.2 h
  (assign_core hr.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2).2

/-- Every feasible solution of `IsPrescribedSizeAssignFeasible q` satisfies `∑ u, q u = n`. -/
theorem IsPrescribedSizeAssignFeasible.sum_eq {q : Fin p → ℕ}
    (h : IsPrescribedSizeAssignFeasible q x y) : ∑ u : Fin p, q u = n := by
  have hreal : (∑ u : Fin p, (q u : ℝ)) = (n : ℝ) := by
    rw [← Finset.sum_congr rfl fun u _ ↦ h.2.1 u, Finset.sum_comm,
      Finset.sum_congr rfl fun r _ ↦ h.1 r]; simp
  exact_mod_cast hreal

/-- Positive prescribed sizes imply `IsPBucketAssignFeasible`. -/
theorem IsPrescribedSizeAssignFeasible.isPBucketAssignFeasible {q : Fin p → ℕ}
    (hq : ∀ u : Fin p, 1 ≤ q u) (h : IsPrescribedSizeAssignFeasible q x y) :
    IsPBucketAssignFeasible x y :=
  ⟨h.1, fun u ↦ by rw [h.2.1 u]; exact_mod_cast hq u,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Equivalence between `B.toComposition.blocks = List.ofFn q` and matching bucket sizes. -/
theorem BucketOrder.blocks_toComposition_eq_ofFn_iff (B : BucketOrder n) (q : Fin p → ℕ) :
    B.toComposition.blocks = List.ofFn q ↔
      ∃ h : B.numBuckets = p, ∀ u : Fin B.numBuckets, #(B.buckets u) = q (Fin.cast h u) := by
  rw [B.blocks_toComposition]
  refine ⟨fun heq ↦ ?_, fun ⟨h, hcard⟩ ↦ by subst h; congr 1; funext u; exact hcard u⟩
  have hlen : B.numBuckets = p := by simpa using congrArg List.length heq
  subst hlen; exact ⟨rfl, fun u ↦ congrFun (List.ofFn_injective heq) u⟩

/-- Under `∀ u, 1 ≤ q u`, any feasible `(x, y)` of `IsPrescribedSizeAssignFeasible q` induces a
bucket order with composition blocks `List.ofFn q`. -/
theorem IsPrescribedSizeAssignFeasible.blocks_toComposition {q : Fin p → ℕ}
    (hq : ∀ u : Fin p, 1 ≤ q u) (h : IsPrescribedSizeAssignFeasible q x y) :
    (BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible).toComposition.blocks =
      List.ofFn q := by
  let hp := h.isPBucketAssignFeasible hq
  rw [(BucketOrder.ofWeakOrderFeasible hp.isWeakOrderFeasible).blocks_toComposition_eq_ofFn_iff]
  refine ⟨hp.ofWeakOrderFeasible_spec.1, fun u ↦ ?_⟩
  let v : Fin p := Fin.cast hp.ofWeakOrderFeasible_spec.1 u
  have hy_eq : ∀ r, y r v =
      (BucketOrder.ofWeakOrderFeasible hp.isWeakOrderFeasible).toAssignMatrix r u := fun r ↦ by
    rw [BucketOrder.toAssignMatrix_apply]; rcases h.2.2.2.2.2 r v with hy0 | hy1
    · exact hy0.trans (ite_eq_right_iff.2 fun heq ↦ by
        linarith [(hp.ofWeakOrderFeasible_spec.2.1 r v).2 (congrArg Fin.val heq)]).symm
    · exact hy1.trans (ite_eq_left_iff.2 fun hne ↦
        (hne (Fin.ext ((hp.ofWeakOrderFeasible_spec.2.1 r v).1 hy1))).elim).symm
  have hcol := (Finset.sum_congr rfl fun r _ ↦ hy_eq r).trans
    (sum_toAssignMatrix (BucketOrder.ofWeakOrderFeasible hp.isWeakOrderFeasible) u)
  rw [h.2.1 v] at hcol; exact_mod_cast hcol.symm

/-- Exact characterization of `IsPrescribedSizeAssignFeasible q` on `B` when `∀ u, 1 ≤ q u`. -/
theorem BucketOrder.exists_isPrescribedSizeAssignFeasible_iff {q : Fin p → ℕ} (B : BucketOrder n)
    (hq : ∀ u : Fin p, 1 ≤ q u) :
    (∃ y : Matrix (Fin n) (Fin p) ℝ, IsPrescribedSizeAssignFeasible q B.toWeakOrderMatrix y) ↔
      ∃ h : B.numBuckets = p, ∀ u : Fin B.numBuckets, #(B.buckets u) = q (Fin.cast h u) := by
  rw [← B.blocks_toComposition_eq_ofFn_iff]
  refine ⟨fun ⟨_, hy⟩ ↦ ofWeakOrderFeasible_toWeakOrderMatrix_eq B hy.isWeakOrderFeasible ▸
    hy.blocks_toComposition hq, fun hb ↦ ?_⟩
  rcases (B.blocks_toComposition_eq_ofFn_iff q).1 hb with ⟨h, hcard⟩
  subst h; have hp := B.isPBucketAssignFeasible_toAssignMatrix
  refine ⟨B.toAssignMatrix, hp.1, fun u ↦ ?_, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  rw [sum_toAssignMatrix B u, hcard u]; rfl

/-- Equal-size specialization `q = fun _ ↦ q₀` (`1 ≤ q₀`) of prescribed-size assignment. -/
theorem BucketOrder.exists_isPrescribedSizeAssignFeasible_const_iff {q₀ : ℕ} (B : BucketOrder n)
    (hq₀ : 1 ≤ q₀) :
    (∃ y : Matrix (Fin n) (Fin p) ℝ,
      IsPrescribedSizeAssignFeasible (fun _ ↦ q₀) B.toWeakOrderMatrix y) ↔
      B.numBuckets = p ∧ ∀ u : Fin B.numBuckets, #(B.buckets u) = q₀ := by
  rw [B.exists_isPrescribedSizeAssignFeasible_iff (fun _ ↦ hq₀)]
  exact ⟨fun ⟨h, hc⟩ ↦ ⟨h, hc⟩, fun ⟨h, hc⟩ ↦ ⟨h, hc⟩⟩

end AssignModel

/-! ### Representative-based fixed-bucket formulation and equal-size adaptation -/

section RepModel
variable {n p q : ℕ} {x : Matrix (Fin n) (Fin n) ℝ} {alpha : Fin n → ℝ}
  {beta : Matrix (Fin n) (Fin n) ℝ}

/-- Feasibility predicate for the representative-based `p`-bucket formulation. -/
def IsPBucketRepFeasible (p : ℕ) (x : Matrix (Fin n) (Fin n) ℝ)
    (alpha : Fin n → ℝ) (beta : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  HasWeakOrderComparability x ∧ HasWeakOrderTransitivity x ∧ (∑ r, alpha r = (p : ℝ)) ∧
    (∀ r s, r < s → beta r s ≤ alpha s) ∧
    (∀ r, (∑ s ∈ Finset.univ.filter (r < ·), beta r s) + alpha r = 1) ∧
    (∀ r s, r < s → beta r s ≤ x r s) ∧ (∀ r s, r < s → beta r s ≤ x s r) ∧
    (∀ r s, r < s → x r s + x s r + alpha r ≤ 2) ∧ HasOffDiagBinary x ∧
    (∀ r, alpha r = 0 ∨ alpha r = 1) ∧ (∀ r s, r < s → beta r s = 0 ∨ beta r s = 1)
@[simp] theorem isPBucketRepFeasible_iff :
    IsPBucketRepFeasible p x alpha beta ↔
      HasWeakOrderComparability x ∧ HasWeakOrderTransitivity x ∧ (∑ r, alpha r = (p : ℝ)) ∧
        (∀ r s, r < s → beta r s ≤ alpha s) ∧
        (∀ r, (∑ s ∈ Finset.univ.filter (r < ·), beta r s) + alpha r = 1) ∧
        (∀ r s, r < s → beta r s ≤ x r s) ∧ (∀ r s, r < s → beta r s ≤ x s r) ∧
        (∀ r s, r < s → x r s + x s r + alpha r ≤ 2) ∧ HasOffDiagBinary x ∧
        (∀ r, alpha r = 0 ∨ alpha r = 1) ∧
        (∀ r s, r < s → beta r s = 0 ∨ beta r s = 1) := Iff.rfl

/-- Weak-order feasibility projection of `IsPBucketRepFeasible`. -/
theorem IsPBucketRepFeasible.isWeakOrderFeasible (h : IsPBucketRepFeasible p x alpha beta) :
    IsWeakOrderFeasible x := isWeakOrderFeasible_iff.2 ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.1⟩

/-- Valid tie inequality `beta r s + alpha s ≤ x r s + x s r` (`r < s`). -/
theorem IsPBucketRepFeasible.add_alpha_le_add (h : IsPBucketRepFeasible p x alpha beta)
    {r s : Fin n} (hrs : r < s) : beta r s + alpha s ≤ x r s + x s r := by
  have hcomp := hasWeakOrderComparability_iff.1 h.1 r s hrs
  have has := (binary_bounds (h.2.2.2.2.2.2.2.2.2.1 s)).2
  rcases h.2.2.2.2.2.2.2.2.2.2 r s hrs with hb0 | hb1
  · linarith
  · linarith [h.2.2.2.2.2.1 r s hrs, h.2.2.2.2.2.2.1 r s hrs]

/-- Alternative representative-based `p`-bucket formulation replacing `beta r s ≤ x r s` and
`beta r s ≤ x s r` (`r < s`) with `beta r s + alpha s ≤ x r s + x s r` (`r < s`). -/
def IsPBucketRepAltFeasible (p : ℕ) (x : Matrix (Fin n) (Fin n) ℝ)
    (alpha : Fin n → ℝ) (beta : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  HasWeakOrderComparability x ∧ HasWeakOrderTransitivity x ∧ (∑ r, alpha r = (p : ℝ)) ∧
    (∀ r s, r < s → beta r s ≤ alpha s) ∧
    (∀ r, (∑ s ∈ Finset.univ.filter (r < ·), beta r s) + alpha r = 1) ∧
    (∀ r s, r < s → beta r s + alpha s ≤ x r s + x s r) ∧
    (∀ r s, r < s → x r s + x s r + alpha r ≤ 2) ∧ HasOffDiagBinary x ∧
    (∀ r, alpha r = 0 ∨ alpha r = 1) ∧ (∀ r s, r < s → beta r s = 0 ∨ beta r s = 1)
@[simp] theorem isPBucketRepAltFeasible_iff :
    IsPBucketRepAltFeasible p x alpha beta ↔
      HasWeakOrderComparability x ∧ HasWeakOrderTransitivity x ∧ (∑ r, alpha r = (p : ℝ)) ∧
        (∀ r s, r < s → beta r s ≤ alpha s) ∧
        (∀ r, (∑ s ∈ Finset.univ.filter (r < ·), beta r s) + alpha r = 1) ∧
        (∀ r s, r < s → beta r s + alpha s ≤ x r s + x s r) ∧
        (∀ r s, r < s → x r s + x s r + alpha r ≤ 2) ∧ HasOffDiagBinary x ∧
        (∀ r, alpha r = 0 ∨ alpha r = 1) ∧
        (∀ r s, r < s → beta r s = 0 ∨ beta r s = 1) := Iff.rfl

/-- Exact equivalence between the alternative and original representative-based formulations. -/
theorem isPBucketRepAltFeasible_iff_isPBucketRepFeasible :
    IsPBucketRepAltFeasible p x alpha beta ↔ IsPBucketRepFeasible p x alpha beta := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun r s hrs ↦ ?_,
    fun r s hrs ↦ ?_, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      fun _ _ hrs ↦ h.add_alpha_le_add hrs, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩⟩
  all_goals rcases h.2.2.2.2.2.2.2.2.2 r s hrs with hb | hb <;>
    linarith [h.2.2.2.1 r s hrs, h.2.2.2.2.2.1 r s hrs, h.2.2.2.2.2.2.2.1.nonneg hrs.ne,
      h.2.2.2.2.2.2.2.1.le_one hrs.ne, h.2.2.2.2.2.2.2.1.nonneg hrs.ne.symm,
      h.2.2.2.2.2.2.2.1.le_one hrs.ne.symm]

/-- Canonical representative indicator vector `alpha` of `B`. -/
def BucketOrder.toRepVec (B : BucketOrder n) : Fin n → ℝ := fun r ↦
  if r = (B.buckets (B.bucketIdx r)).max' (B.nonempty_bucket (B.bucketIdx r)) then 1 else 0
@[simp] theorem BucketOrder.toRepVec_apply (B : BucketOrder n) (r : Fin n) :
    B.toRepVec r =
      if r = (B.buckets (B.bucketIdx r)).max' (B.nonempty_bucket (B.bucketIdx r))
      then 1 else 0 := by rfl

/-- Canonical representative-assignment matrix `beta` of `B`. -/
def BucketOrder.toRepMatrix (B : BucketOrder n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r s ↦
  if r < s ∧ s = (B.buckets (B.bucketIdx r)).max' (B.nonempty_bucket (B.bucketIdx r))
  then 1 else 0
@[simp] theorem BucketOrder.toRepMatrix_apply (B : BucketOrder n) (r s : Fin n) :
    B.toRepMatrix r s =
      if r < s ∧ s = (B.buckets (B.bucketIdx r)).max' (B.nonempty_bucket (B.bucketIdx r))
      then 1 else 0 := by rfl

private abbrev bucketRep (B : BucketOrder n) (u : Fin B.numBuckets) : Fin n :=
  (B.buckets u).max' (B.nonempty_bucket u)
private lemma bucketIdx_bucketRep (B : BucketOrder n) (u : Fin B.numBuckets) :
    B.bucketIdx (bucketRep B u) = u :=
  (B.mem_buckets_iff_bucketIdx_eq _ u).1 (Finset.max'_mem (B.buckets u) (B.nonempty_bucket u))
private lemma sum_toRepVec_eq_numBuckets (B : BucketOrder n) :
    ∑ r : Fin n, B.toRepVec r = (B.numBuckets : ℝ) := by
  have hinj : Function.Injective (bucketRep B) := fun u v huv ↦ by
    rw [← bucketIdx_bucketRep B u, ← bucketIdx_bucketRep B v]; exact congrArg B.bucketIdx huv
  have hfilter : (Finset.univ.filter fun r : Fin n ↦ r = bucketRep B (B.bucketIdx r)) =
      Finset.univ.image (bucketRep B) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hr ↦ ⟨B.bucketIdx r, hr.symm⟩,
      fun ⟨u, hu⟩ ↦ hu ▸ congrArg (bucketRep B) (bucketIdx_bucketRep B u).symm⟩
  simp only [BucketOrder.toRepVec_apply]; rw [Finset.sum_boole, hfilter,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Every `B : BucketOrder n` with `B.numBuckets = p` lifts to `IsPBucketRepFeasible p`. -/
theorem BucketOrder.isPBucketRepFeasible_toRep (B : BucketOrder n) (hnum : B.numBuckets = p) :
    IsPBucketRepFeasible p B.toWeakOrderMatrix B.toRepVec B.toRepMatrix := by
  have hwo := B.isWeakOrderFeasible_toWeakOrderMatrix
  have hbnd : ∀ r s, r < s →
      (B.toRepMatrix r s ≤ B.toRepVec s ∧ B.toRepMatrix r s ≤ B.toWeakOrderMatrix r s ∧
        B.toRepMatrix r s ≤ B.toWeakOrderMatrix s r) := fun r s _ ↦ by
    simp only [toRepMatrix_apply, toRepVec_apply, toWeakOrderMatrix_apply]
    by_cases h1 : r < s ∧ s = bucketRep B (B.bucketIdx r)
    · have hidx : B.bucketIdx s = B.bucketIdx r := h1.2 ▸ bucketIdx_bucketRep B (B.bucketIdx r)
      have hsrep := h1.2.trans (congrArg (bucketRep B) hidx.symm)
      rw [ite_eq_left_iff.2 fun hn ↦ (hn h1).elim, ite_eq_left_iff.2 fun hn ↦ (hn hsrep).elim]
      simp [hidx]
    · rw [ite_eq_right_iff.2 fun hn ↦ (h1 hn).elim]; split_ifs <;> constructor <;> norm_num
  refine ⟨hwo.comparability, hwo.transitivity, by rw [sum_toRepVec_eq_numBuckets B, hnum],
    fun r s hrs ↦ (hbnd r s hrs).1, fun r ↦ ?_, fun r s hrs ↦ (hbnd r s hrs).2.1,
    fun r s hrs ↦ (hbnd r s hrs).2.2, fun r s hrs ↦ ?_, hwo.binary,
    fun r ↦ by simp only [toRepVec_apply]; split_ifs <;> simp,
    fun r s _ ↦ by simp only [toRepMatrix_apply]; split_ifs <;> simp⟩
  · have hc : (∑ s ∈ Finset.univ.filter (r < ·), B.toRepMatrix r s) = ∑ s ∈
        Finset.univ.filter (r < ·), (if s = bucketRep B (B.bucketIdx r) then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun s hs ↦ by simp [toRepMatrix_apply, (Finset.mem_filter.1 hs).2]
    rw [hc, Finset.sum_ite_eq', toRepVec_apply]; simp only [Finset.mem_filter, Finset.mem_univ,
      true_and]
    rcases lt_or_eq_of_le (Finset.le_max' _ r (B.mem_buckets_bucketIdx r)) with hlt | heq
    · rw [ite_eq_left_iff.2 fun hn ↦ (hn hlt).elim,
        ite_eq_right_iff.2 fun hn ↦ (hlt.ne hn).elim]; ring
    · rw [ite_eq_right_iff.2 fun hlt ↦ (hlt.ne heq).elim,
        ite_eq_left_iff.2 fun hne ↦ (hne heq).elim]; ring
  · simp only [toWeakOrderMatrix_apply, toRepVec_apply]; split_ifs with h1 h2 h3 <;> norm_num
    exact not_lt.2 (h3 ▸ Finset.le_max' _ s
      ((B.mem_buckets_iff_bucketIdx_eq s (B.bucketIdx r)).2 (le_antisymm h1 h2).symm)) hrs

private lemma rep_eq_toRep (h : IsPBucketRepFeasible p x alpha beta) :
    alpha = (BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible).toRepVec ∧
      ∀ r s, r < s →
        beta r s = (BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible).toRepMatrix r s := by
  let B := BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible
  have ha0_of_lt : ∀ {r s}, r < s → B.bucketIdx r = B.bucketIdx s → alpha r = 0 := by
    intro r s hrs hsame
    have heq :=
      (BucketOrder.bucketIdx_ofWeakOrderFeasible_eq_iff h.isWeakOrderFeasible r s).1 hsame
    have hxrs := (weakOrderRel_of_ne_iff hrs.ne).1 heq.1
    have hxsr := (weakOrderRel_of_ne_iff hrs.ne.symm).1 heq.2
    exact (h.2.2.2.2.2.2.2.2.2.1 r).resolve_right fun _ ↦ by linarith [h.2.2.2.2.2.2.2.1 r s hrs]
  have hmax : ∀ {r t}, r < t → beta r t = 1 → t = bucketRep B (B.bucketIdx r) := by
    intro r t hrt hbt; have hxbin := h.2.2.2.2.2.2.2.2.1
    have hxrs1 : x r t = 1 := by linarith [h.2.2.2.2.2.1 r t hrt, hxbin.le_one hrt.ne]
    have hxsr1 : x t r = 1 := by linarith [h.2.2.2.2.2.2.1 r t hrt, hxbin.le_one hrt.ne.symm]
    have hsame := (BucketOrder.bucketIdx_ofWeakOrderFeasible_eq_iff h.isWeakOrderFeasible r t).2
      ⟨weakOrderRel_iff.2 (Or.inr hxrs1), weakOrderRel_iff.2 (Or.inr hxsr1)⟩
    have hat1 : alpha t = 1 := by
      linarith [h.2.2.2.1 r t hrt, (binary_bounds (h.2.2.2.2.2.2.2.2.2.1 t)).2]
    exact eq_of_le_of_not_lt
      (Finset.le_max' _ t ((B.mem_buckets_iff_bucketIdx_eq t _).2 hsame.symm)) fun ht_lt ↦ by
        linarith [ha0_of_lt ht_lt (hsame.symm.trans (bucketIdx_bucketRep B (B.bucketIdx r)).symm)]
  have halpha : alpha = B.toRepVec := by
    ext r; rw [BucketOrder.toRepVec_apply]
    rcases lt_or_eq_of_le (Finset.le_max' _ r (B.mem_buckets_bucketIdx r)) with hlt | heq
    · rw [ha0_of_lt hlt (bucketIdx_bucketRep B (B.bucketIdx r)).symm]
      exact (ite_eq_right_iff.2 fun hn ↦ (hlt.ne hn).elim).symm
    · have hsum0 : ∑ s ∈ Finset.univ.filter (r < ·), beta r s = 0 :=
        Finset.sum_eq_zero fun s hs ↦ (h.2.2.2.2.2.2.2.2.2.2 r s (Finset.mem_filter.1 hs).2)
          |>.resolve_right fun hb1 ↦ not_le.2 (Finset.mem_filter.1 hs).2
            (heq ▸ (hmax (Finset.mem_filter.1 hs).2 hb1).le)
      have hrow := h.2.2.2.2.1 r; rw [hsum0, zero_add] at hrow
      exact hrow.trans (ite_eq_left_iff.2 fun hne ↦ (hne heq).elim).symm
  refine ⟨halpha, fun r s hrs ↦ ?_⟩; rw [BucketOrder.toRepMatrix_apply]
  by_cases hs_eq : s = bucketRep B (B.bucketIdx r)
  · have ha0 : alpha r = 0 := (congrFun halpha r).trans (by
      rw [BucketOrder.toRepVec_apply]
      exact ite_eq_right_iff.2 fun hr_eq ↦ (hrs.ne (hr_eq.trans hs_eq.symm)).elim)
    have hrow := h.2.2.2.2.1 r; rw [ha0, add_zero] at hrow
    rcases exists_eq_one_of_sum_eq_one
      (fun t ht ↦ h.2.2.2.2.2.2.2.2.2.2 r t (Finset.mem_filter.1 ht).2) hrow with ⟨s₀, hs₀, hbs₀⟩
    have hbs : beta r s = 1 := (hs_eq.trans (hmax (Finset.mem_filter.1 hs₀).2 hbs₀).symm) ▸ hbs₀
    exact hbs.trans (ite_eq_left_iff.2 fun hn ↦ (hn ⟨hrs, hs_eq⟩).elim).symm
  · rw [ite_eq_right_iff.2 fun h1 ↦ (hs_eq h1.2).elim]
    exact (h.2.2.2.2.2.2.2.2.2.2 r s hrs).resolve_right fun hb1 ↦ hs_eq (hmax hrs hb1)

/-- In `IsPBucketRepFeasible p`, `alpha r = 1` iff `r` is the maximum element of its bucket. -/
theorem IsPBucketRepFeasible.alpha_eq_one_iff (h : IsPBucketRepFeasible p x alpha beta)
    (r : Fin n) :
    alpha r = 1 ↔ r = ((BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible).buckets
      ((BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible).bucketIdx r)).max'
      ((BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible).nonempty_bucket _) := by
  rw [congrFun (rep_eq_toRep h).1 r, BucketOrder.toRepVec_apply, ite_one_zero_eq_one_iff]

/-- In `IsPBucketRepFeasible p`, for `r < s`, `beta r s = 1` iff `s` is the maximum element of
`r`'s bucket. -/
theorem IsPBucketRepFeasible.beta_eq_one_iff (h : IsPBucketRepFeasible p x alpha beta)
    {r s : Fin n} (hrs : r < s) :
    beta r s = 1 ↔ s = ((BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible).buckets
      ((BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible).bucketIdx r)).max'
      ((BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible).nonempty_bucket _) := by
  rw [(rep_eq_toRep h).2 r s hrs, BucketOrder.toRepMatrix_apply, ite_one_zero_eq_one_iff,
    and_iff_right hrs]

/-- Every `(x, alpha, beta)` satisfying `IsPBucketRepFeasible p` induces a `p`-bucket order. -/
theorem IsPBucketRepFeasible.numBuckets_ofWeakOrderFeasible
    (h : IsPBucketRepFeasible p x alpha beta) :
    (BucketOrder.ofWeakOrderFeasible h.isWeakOrderFeasible).numBuckets = p := by
  have hsum := h.2.2.1; rw [(rep_eq_toRep h).1, sum_toRepVec_eq_numBuckets] at hsum
  exact_mod_cast hsum

/-- Bidirectional characterization on `B : BucketOrder n` for `IsPBucketRepFeasible p`. -/
theorem BucketOrder.exists_isPBucketRepFeasible_iff (B : BucketOrder n) :
    (∃ alpha beta, IsPBucketRepFeasible p B.toWeakOrderMatrix alpha beta) ↔ B.numBuckets = p :=
  ⟨fun ⟨_, _, hr⟩ ↦ ofWeakOrderFeasible_toWeakOrderMatrix_eq B hr.isWeakOrderFeasible ▸
    hr.numBuckets_ofWeakOrderFeasible,
    fun h ↦ ⟨B.toRepVec, B.toRepMatrix, B.isPBucketRepFeasible_toRep h⟩⟩

/-- Equal-size adaptation of the representative-based `p`-bucket formulation. -/
def IsEqualSizeRepFeasible (p q : ℕ) (x : Matrix (Fin n) (Fin n) ℝ)
    (alpha : Fin n → ℝ) (beta : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPBucketRepFeasible p x alpha beta ∧
    ∀ s, ∑ r ∈ Finset.univ.filter (· < s), beta r s = ((q : ℝ) - 1) * alpha s
@[simp] theorem isEqualSizeRepFeasible_iff :
    IsEqualSizeRepFeasible p q x alpha beta ↔ IsPBucketRepFeasible p x alpha beta ∧
      ∀ s, ∑ r ∈ Finset.univ.filter (· < s), beta r s = ((q : ℝ) - 1) * alpha s := Iff.rfl

/-- Representative-feasibility projection of `IsEqualSizeRepFeasible`. -/
theorem IsEqualSizeRepFeasible.repFeasible (h : IsEqualSizeRepFeasible p q x alpha beta) :
    IsPBucketRepFeasible p x alpha beta := h.1

private lemma sum_lt_toRepMatrix_eq (B : BucketOrder n) (s : Fin n) :
    ∑ r ∈ Finset.univ.filter (· < s), B.toRepMatrix r s =
      if s = bucketRep B (B.bucketIdx s) then (#(B.buckets (B.bucketIdx s)) : ℝ) - 1 else 0 := by
  split_ifs with hs_rep
  · have hfilter : ((Finset.univ.filter (· < s)).filter fun r : Fin n ↦
        r < s ∧ s = bucketRep B (B.bucketIdx r)) = (B.buckets (B.bucketIdx s)).erase s := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      refine ⟨fun ⟨hrs, _, hs_eq⟩ ↦ ⟨hrs.ne, ?_⟩, fun ⟨hrne, hrmem⟩ ↦ ?_⟩
      · rw [B.mem_buckets_iff_bucketIdx_eq, hs_eq, bucketIdx_bucketRep]
      · have hidx := (B.mem_buckets_iff_bucketIdx_eq r (B.bucketIdx s)).1 hrmem
        have hs_eq := hs_rep.trans (congrArg (bucketRep B) hidx.symm)
        have hrlt := lt_of_le_of_ne (hs_eq ▸ Finset.le_max' _ r (B.mem_buckets_bucketIdx r)) hrne
        exact ⟨hrlt, hrlt, hs_eq⟩
    simp only [BucketOrder.toRepMatrix_apply]; rw [Finset.sum_boole, hfilter]
    have hsmem := B.mem_buckets_bucketIdx s
    rw [Finset.card_erase_of_mem hsmem, Nat.cast_sub (Finset.card_pos.2 ⟨s, hsmem⟩)]; simp
  · refine Finset.sum_eq_zero fun r _ ↦ ?_; rw [BucketOrder.toRepMatrix_apply]
    refine ite_eq_right_iff.2 fun ⟨_, hs_eq⟩ ↦ absurd ?_ hs_rep
    have hidx : B.bucketIdx s = B.bucketIdx r := hs_eq ▸ bucketIdx_bucketRep B (B.bucketIdx r)
    exact hs_eq.trans (congrArg (bucketRep B) hidx.symm)

/-- Every `B : BucketOrder n` with `B.numBuckets = p` and `#(B.buckets u) = q` lifts to
`IsEqualSizeRepFeasible p q`. -/
theorem BucketOrder.isEqualSizeRepFeasible_toRep (B : BucketOrder n) (hnum : B.numBuckets = p)
    (hcard : ∀ u : Fin B.numBuckets, #(B.buckets u) = q) :
    IsEqualSizeRepFeasible p q B.toWeakOrderMatrix B.toRepVec B.toRepMatrix := by
  refine ⟨B.isPBucketRepFeasible_toRep hnum, fun s ↦ ?_⟩
  rw [sum_lt_toRepMatrix_eq B s, BucketOrder.toRepVec_apply, hcard (B.bucketIdx s)]
  split_ifs <;> ring

/-- Every feasible solution of `IsEqualSizeRepFeasible p q` induces equal bucket sizes `q`. -/
theorem IsEqualSizeRepFeasible.card_buckets_eq (h : IsEqualSizeRepFeasible p q x alpha beta)
    (u : Fin (BucketOrder.ofWeakOrderFeasible h.repFeasible.isWeakOrderFeasible).numBuckets) :
    #((BucketOrder.ofWeakOrderFeasible h.repFeasible.isWeakOrderFeasible).buckets u) = q := by
  let B := BucketOrder.ofWeakOrderFeasible h.repFeasible.isWeakOrderFeasible
  let s := bucketRep B u; have hs_idx : B.bucketIdx s = u := bucketIdx_bucketRep B u
  have hs_rep : s = bucketRep B (B.bucketIdx s) := congrArg (bucketRep B) hs_idx.symm
  have hbeta : (∑ r ∈ Finset.univ.filter (· < s), beta r s) =
      ∑ r ∈ Finset.univ.filter (· < s), B.toRepMatrix r s :=
    Finset.sum_congr rfl fun r hr ↦ (rep_eq_toRep h.repFeasible).2 r s (Finset.mem_filter.1 hr).2
  have heq := h.2 s
  rw [hbeta, sum_lt_toRepMatrix_eq B s, ite_eq_left_iff.2 fun hn ↦ (hn hs_rep).elim, hs_idx,
    (h.repFeasible.alpha_eq_one_iff s).2 hs_rep] at heq
  exact_mod_cast (show (#(B.buckets u) : ℝ) = (q : ℝ) by linarith)

/-- Every feasible solution of `IsEqualSizeRepFeasible p q` satisfies `p * q = n`. -/
theorem IsEqualSizeRepFeasible.mul_eq (h : IsEqualSizeRepFeasible p q x alpha beta) :
    p * q = n := by
  have hc := (BucketOrder.ofWeakOrderFeasible h.repFeasible.isWeakOrderFeasible).sum_card_buckets
  rwa [Finset.sum_congr rfl fun u _ ↦ h.card_buckets_eq u, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, h.repFeasible.numBuckets_ofWeakOrderFeasible, smul_eq_mul] at hc

/-- Exact characterization of `IsEqualSizeRepFeasible p q` on `B : BucketOrder n`. -/
theorem BucketOrder.exists_isEqualSizeRepFeasible_iff (B : BucketOrder n) :
    (∃ alpha beta, IsEqualSizeRepFeasible p q B.toWeakOrderMatrix alpha beta) ↔
      B.numBuckets = p ∧ ∀ u : Fin B.numBuckets, #(B.buckets u) = q := by
  refine ⟨fun ⟨_, _, heq⟩ ↦ ?_,
    fun ⟨hnum, hcard⟩ ↦ ⟨B.toRepVec, B.toRepMatrix, B.isEqualSizeRepFeasible_toRep hnum hcard⟩⟩
  have hB := ofWeakOrderFeasible_toWeakOrderMatrix_eq B heq.repFeasible.isWeakOrderFeasible
  refine ⟨hB ▸ heq.repFeasible.numBuckets_ofWeakOrderFeasible, ?_⟩
  have hcard := heq.card_buckets_eq; rw [hB] at hcard; exact hcard

end RepModel

/-! ### Fixed-bucket and prescribed-size OBOP optimality -/

/-- Optimality predicate for the `p`-bucket Optimal Bucket Order Problem (`p`-OBOP). -/
def IsPBucketOBOPOptimal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : ℕ)
    (B : BucketOrder n) : Prop :=
  B.numBuckets = p ∧
    ∀ B' : BucketOrder n, B'.numBuckets = p →
      obopDist B.bucketMatrix C ≤ obopDist B'.bucketMatrix C
@[simp] theorem isPBucketOBOPOptimal_iff {n p : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {B : BucketOrder n} : IsPBucketOBOPOptimal C p B ↔
      B.numBuckets = p ∧ ∀ B' : BucketOrder n, B'.numBuckets = p →
        obopDist B.bucketMatrix C ≤ obopDist B'.bucketMatrix C := Iff.rfl

/-- Optimality predicate for the prescribed-size Optimal Bucket Order Problem. -/
def IsPrescribedSizeOBOPOptimal {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (q : Fin p → ℕ)
    (B : BucketOrder n) : Prop :=
  B.toComposition.blocks = List.ofFn q ∧
    ∀ B' : BucketOrder n, B'.toComposition.blocks = List.ofFn q →
      obopDist B.bucketMatrix C ≤ obopDist B'.bucketMatrix C
@[simp] theorem isPrescribedSizeOBOPOptimal_iff {n p : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin p → ℕ} {B : BucketOrder n} : IsPrescribedSizeOBOPOptimal C q B ↔
      B.toComposition.blocks = List.ofFn q ∧
        ∀ B' : BucketOrder n, B'.toComposition.blocks = List.ofFn q →
          obopDist B.bucketMatrix C ≤ obopDist B'.bucketMatrix C := Iff.rfl

/-- If no globally optimal OBOP bucket order has `p` buckets, every `p`-bucket order has strictly
larger OBOP distance than any globally optimal solution `B₀`. -/
theorem IsOBOPOptimal.lt_of_forall_numBuckets_ne {n p : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {B₀ B : BucketOrder n} (hopt : IsOBOPOptimal C B₀)
    (hne : ∀ B₁ : BucketOrder n, IsOBOPOptimal C B₁ → B₁.numBuckets ≠ p)
    (hB : B.numBuckets = p) : obopDist B₀.bucketMatrix C < obopDist B.bucketMatrix C := by
  refine lt_of_le_of_ne (isOBOPOptimal_iff.1 hopt B) fun heq ↦ hne B ?_ hB
  rw [isOBOPOptimal_iff]; exact fun B' ↦ heq ▸ isOBOPOptimal_iff.1 hopt B'

/-- Any optimal solution `(x, y, d)` of the assignment-based `p`-OBOP MILP induces a `p`-OBOP
optimal bucket order `B` with `obopMILPObj d = obopDist B.bucketMatrix C`. -/
theorem IsPBucketAssignFeasible.isPBucketOBOPOptimal_of_milp {n p : ℕ}
    {C x d : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin n) (Fin p) ℝ}
    (hC : IsPairOrderMatrix C) (hfeas : IsPBucketAssignFeasible x y) (hd : HasOBOPDevBounds C x d)
    (hmin : ∀ (x' d' : Matrix (Fin n) (Fin n) ℝ) (y' : Matrix (Fin n) (Fin p) ℝ),
      IsPBucketAssignFeasible x' y' → HasOBOPDevBounds C x' d' → obopMILPObj d ≤ obopMILPObj d') :
    IsPBucketOBOPOptimal C p (BucketOrder.ofWeakOrderFeasible hfeas.isWeakOrderFeasible) ∧
      obopMILPObj d =
        obopDist (BucketOrder.ofWeakOrderFeasible hfeas.isWeakOrderFeasible).bucketMatrix C := by
  have hlo := obopDist_le_obopMILPObj hC
    (isOBOPMILPFeasible_iff.2 ⟨hfeas.isWeakOrderFeasible, hd⟩)
  have hub : ∀ B' : BucketOrder n, B'.numBuckets = p →
      obopMILPObj d ≤ obopDist B'.bucketMatrix C := fun B' hB' ↦ by
    have hhi := hmin B'.toWeakOrderMatrix (tightOBOPDev C B'.toWeakOrderMatrix)
      (B'.toAssignMatrixCast hB') (B'.isPBucketAssignFeasible_toAssignMatrixCast hB')
      (hasOBOPDevBounds_tightOBOPDev C B'.toWeakOrderMatrix)
    rwa [B'.obopMILPObj_tightOBOPDev_toWeakOrderMatrix hC] at hhi
  exact ⟨⟨hfeas.ofWeakOrderFeasible_spec.1, fun B' hB' ↦ le_trans hlo (hub B' hB')⟩,
    le_antisymm (hub _ hfeas.ofWeakOrderFeasible_spec.1) hlo⟩

/-- Any optimal solution `(x, y, d)` of the prescribed-size `p`-OBOP MILP with `∀ u, 1 ≤ q u`
induces a prescribed-size OBOP optimal bucket order `B` with `obopMILPObj d = D(B, C)`. -/
theorem IsPrescribedSizeAssignFeasible.isPrescribedSizeOBOPOptimal_of_milp {n p : ℕ}
    {q : Fin p → ℕ} (hq : ∀ u : Fin p, 1 ≤ q u)
    {C x d : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin n) (Fin p) ℝ}
    (hC : IsPairOrderMatrix C) (hfeas : IsPrescribedSizeAssignFeasible q x y)
    (hd : HasOBOPDevBounds C x d)
    (hmin : ∀ (x' d' : Matrix (Fin n) (Fin n) ℝ) (y' : Matrix (Fin n) (Fin p) ℝ),
      IsPrescribedSizeAssignFeasible q x' y' → HasOBOPDevBounds C x' d' →
        obopMILPObj d ≤ obopMILPObj d') :
    IsPrescribedSizeOBOPOptimal C q (BucketOrder.ofWeakOrderFeasible hfeas.isWeakOrderFeasible) ∧
      obopMILPObj d =
        obopDist (BucketOrder.ofWeakOrderFeasible hfeas.isWeakOrderFeasible).bucketMatrix C := by
  have hlo := obopDist_le_obopMILPObj hC (isOBOPMILPFeasible_iff.2 ⟨hfeas.isWeakOrderFeasible, hd⟩)
  have hub : ∀ B' : BucketOrder n, B'.toComposition.blocks = List.ofFn q →
      obopMILPObj d ≤ obopDist B'.bucketMatrix C := fun B' hB' ↦ by
    rcases (B'.exists_isPrescribedSizeAssignFeasible_iff hq).2
      ((B'.blocks_toComposition_eq_ofFn_iff q).1 hB') with ⟨y', hy'⟩
    have hhi := hmin B'.toWeakOrderMatrix (tightOBOPDev C B'.toWeakOrderMatrix) y' hy'
      (hasOBOPDevBounds_tightOBOPDev C B'.toWeakOrderMatrix)
    rwa [B'.obopMILPObj_tightOBOPDev_toWeakOrderMatrix hC] at hhi
  exact ⟨⟨hfeas.blocks_toComposition hq, fun B' hB' ↦ le_trans hlo (hub B' hB')⟩,
    le_antisymm (hub _ (hfeas.blocks_toComposition hq)) hlo⟩

/-- Reinforcing the assignment-based `p`-bucket formulation (or its prescribed-size variant) with
weak-order comparability and transitivity leaves the feasible region unchanged. -/
theorem isPBucketAssignFeasible_reinforced_iff {n p : ℕ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin n) (Fin p) ℝ} :
    (IsPBucketAssignFeasible x y ∧ HasWeakOrderComparability x ∧ HasWeakOrderTransitivity x) ↔
      IsPBucketAssignFeasible x y :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.hasWeakOrderComparability, h.hasWeakOrderTransitivity⟩⟩

/-- Reinforcing `IsPrescribedSizeAssignFeasible` with weak-order comparability and transitivity
leaves its feasible region unchanged. -/
theorem isPrescribedSizeAssignFeasible_reinforced_iff {n p : ℕ} {q : Fin p → ℕ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin n) (Fin p) ℝ} :
    (IsPrescribedSizeAssignFeasible q x y ∧ HasWeakOrderComparability x ∧
      HasWeakOrderTransitivity x) ↔ IsPrescribedSizeAssignFeasible q x y :=
  ⟨fun h ↦ h.1,
    fun h ↦ ⟨h, h.isWeakOrderFeasible.comparability, h.isWeakOrderFeasible.transitivity⟩⟩

/-- Any optimal solution `(x, alpha, beta, d)` of the representative-based `p`-OBOP MILP induces a
`p`-OBOP optimal bucket order `B` with `obopMILPObj d = obopDist B.bucketMatrix C`. -/
theorem IsPBucketRepFeasible.isPBucketOBOPOptimal_of_milp {n p : ℕ}
    {C x d : Matrix (Fin n) (Fin n) ℝ} {alpha : Fin n → ℝ} {beta : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsPairOrderMatrix C) (hfeas : IsPBucketRepFeasible p x alpha beta)
    (hd : HasOBOPDevBounds C x d)
    (hmin : ∀ (x' d' : Matrix (Fin n) (Fin n) ℝ) (alpha' : Fin n → ℝ)
      (beta' : Matrix (Fin n) (Fin n) ℝ),
      IsPBucketRepFeasible p x' alpha' beta' → HasOBOPDevBounds C x' d' →
        obopMILPObj d ≤ obopMILPObj d') :
    IsPBucketOBOPOptimal C p (BucketOrder.ofWeakOrderFeasible hfeas.isWeakOrderFeasible) ∧
      obopMILPObj d =
        obopDist (BucketOrder.ofWeakOrderFeasible hfeas.isWeakOrderFeasible).bucketMatrix C := by
  have hlo := obopDist_le_obopMILPObj hC
    (isOBOPMILPFeasible_iff.2 ⟨hfeas.isWeakOrderFeasible, hd⟩)
  have hub : ∀ B' : BucketOrder n, B'.numBuckets = p →
      obopMILPObj d ≤ obopDist B'.bucketMatrix C := fun B' hB' ↦ by
    have hhi := hmin B'.toWeakOrderMatrix (tightOBOPDev C B'.toWeakOrderMatrix)
      B'.toRepVec B'.toRepMatrix (B'.isPBucketRepFeasible_toRep hB')
      (hasOBOPDevBounds_tightOBOPDev C B'.toWeakOrderMatrix)
    rwa [B'.obopMILPObj_tightOBOPDev_toWeakOrderMatrix hC] at hhi
  exact ⟨⟨hfeas.numBuckets_ofWeakOrderFeasible, fun B' hB' ↦ le_trans hlo (hub B' hB')⟩,
    le_antisymm (hub _ hfeas.numBuckets_ofWeakOrderFeasible) hlo⟩

/-- Any optimal solution `(x, alpha, beta, d)` of the equal-size representative-based `p`-OBOP
MILP (`1 ≤ q`) induces a prescribed-size OBOP optimal bucket order `B` with
`obopMILPObj d = obopDist B.bucketMatrix C`. -/
theorem IsEqualSizeRepFeasible.isPrescribedSizeOBOPOptimal_of_milp {n p q : ℕ} (hq : 1 ≤ q)
    {C x d : Matrix (Fin n) (Fin n) ℝ} {alpha : Fin n → ℝ} {beta : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsPairOrderMatrix C) (hfeas : IsEqualSizeRepFeasible p q x alpha beta)
    (hd : HasOBOPDevBounds C x d)
    (hmin : ∀ (x' d' : Matrix (Fin n) (Fin n) ℝ) (alpha' : Fin n → ℝ)
      (beta' : Matrix (Fin n) (Fin n) ℝ),
      IsEqualSizeRepFeasible p q x' alpha' beta' → HasOBOPDevBounds C x' d' →
        obopMILPObj d ≤ obopMILPObj d') :
    IsPrescribedSizeOBOPOptimal C (fun _ : Fin p ↦ q)
        (BucketOrder.ofWeakOrderFeasible hfeas.repFeasible.isWeakOrderFeasible) ∧
      obopMILPObj d = obopDist
        (BucketOrder.ofWeakOrderFeasible hfeas.repFeasible.isWeakOrderFeasible).bucketMatrix C := by
  have hlo := obopDist_le_obopMILPObj hC
    (isOBOPMILPFeasible_iff.2 ⟨hfeas.repFeasible.isWeakOrderFeasible, hd⟩)
  have hblocks :
      (BucketOrder.ofWeakOrderFeasible hfeas.repFeasible.isWeakOrderFeasible).toComposition.blocks =
        List.ofFn (fun _ : Fin p ↦ q) := by
    rw [(BucketOrder.ofWeakOrderFeasible
      hfeas.repFeasible.isWeakOrderFeasible).blocks_toComposition_eq_ofFn_iff]
    refine ⟨hfeas.repFeasible.numBuckets_ofWeakOrderFeasible, fun u ↦ ?_⟩
    exact ((hfeas.card_buckets_eq u).trans (Nat.sub_add_cancel hq).symm).trans
      (Nat.sub_add_cancel hq)
  have hub : ∀ B' : BucketOrder n, B'.toComposition.blocks = List.ofFn (fun _ : Fin p ↦ q) →
      obopMILPObj d ≤ obopDist B'.bucketMatrix C := fun B' hB' ↦ by
    rcases (B'.blocks_toComposition_eq_ofFn_iff (fun _ : Fin p ↦ q)).1 hB' with ⟨hnum', hcard'⟩
    rcases B'.exists_isEqualSizeRepFeasible_iff.2 ⟨hnum', hcard'⟩ with ⟨alpha', beta', heq'⟩
    have hhi := hmin B'.toWeakOrderMatrix (tightOBOPDev C B'.toWeakOrderMatrix) alpha' beta' heq'
      (hasOBOPDevBounds_tightOBOPDev C B'.toWeakOrderMatrix)
    rwa [B'.obopMILPObj_tightOBOPDev_toWeakOrderMatrix hC] at hhi
  exact ⟨⟨hblocks, fun B' hB' ↦ le_trans hlo (hub B' hB')⟩,
    le_antisymm (hub _ hblocks) hlo⟩

/-- Canonical `p = 3` prescribed bucket sizes `(⌈n / 10⌉, ⌈n / 5⌉, n - q₁ - q₂)` from the
experimental prescribed-size `p`-OBOP variant. -/
def threeBucketSizes (n : ℕ) : Fin 3 → ℕ
  | 0 => (n + 9) / 10
  | 1 => (n + 4) / 5
  | 2 => n - (n + 9) / 10 - (n + 4) / 5

/-- For every `3 ≤ n`, `threeBucketSizes n` equals `(⌈n / 10⌉, ⌈n / 5⌉, n - q₁ - q₂)`, has
strictly positive bucket sizes, and sums to `n`. -/
theorem threeBucketSizes_spec {n : ℕ} (hn : 3 ≤ n) :
    (∀ u : Fin 3, 1 ≤ threeBucketSizes n u) ∧ ∑ u : Fin 3, threeBucketSizes n u = n ∧
      (threeBucketSizes n 0 : ℝ) = (⌈(n : ℝ) / 10⌉ : ℝ) ∧
      (threeBucketSizes n 1 : ℝ) = (⌈(n : ℝ) / 5⌉ : ℝ) := by
  have hq0 : 1 ≤ (n + 9) / 10 := by omega
  have hq1 : 1 ≤ (n + 4) / 5 := by omega
  have hsum_le : (n + 9) / 10 + (n + 4) / 5 + 1 ≤ n := by omega
  have hc10 : ⌈(n : ℝ) / 10⌉ = (((n + 9) / 10 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff]; constructor
    · rw [Int.cast_natCast]
      have hloR : 10 * (((n + 9) / 10 : ℕ) : ℝ) < (n : ℝ) + 10 := by
        exact_mod_cast (by omega : 10 * ((n + 9) / 10) < n + 10)
      linarith
    · rw [Int.cast_natCast]
      have hhiR : (n : ℝ) ≤ 10 * (((n + 9) / 10 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 10 * ((n + 9) / 10))
      linarith
  have hc5 : ⌈(n : ℝ) / 5⌉ = (((n + 4) / 5 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff]; constructor
    · rw [Int.cast_natCast]
      have hloR : 5 * (((n + 4) / 5 : ℕ) : ℝ) < (n : ℝ) + 5 := by
        exact_mod_cast (by omega : 5 * ((n + 4) / 5) < n + 5)
      linarith
    · rw [Int.cast_natCast]
      have hhiR : (n : ℝ) ≤ 5 * (((n + 4) / 5 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 5 * ((n + 4) / 5))
      linarith
  refine ⟨fun u ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases u <;> dsimp [threeBucketSizes] <;> omega
  · simp [Fin.sum_univ_three, threeBucketSizes]; omega
  · rw [hc10]; norm_cast
  · rw [hc5]; norm_cast

end

end Papers.arxiv_2511_19345
