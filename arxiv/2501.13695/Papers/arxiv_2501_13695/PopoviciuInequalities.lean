module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2501_13695.ConesAndAmann
public import Papers.arxiv_2501_13695.SubmodularityAndLSE

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Papers.arxiv_2501_13695.MatrixTraceAndDet
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Tomić–Weyl Weak Majorization and Popoviciu-Type Functional Inequalities (Section 5)

Formalization of Section 5 of Constantin P. Niculescu, *Old and New on Strongly
Subadditive/Superadditive Functions* (`arXiv:2501.13695`), including:

- **Theorem 7 (`\label{thmTW}`, Tomić–Weyl theorem on weak majorization)**:
  - `tomic_weyl_weaklySubmajorizedBy` and `tomic_weyl_antitone_sum_le`: if `f` is convex and
    nondecreasing on a convex interval `I` containing the coordinates of `a, b : Fin n → ℝ`,
    `a` is nonincreasing, and `∑_{k ≤ m} a k ≤ ∑_{k ≤ m} b k` for every `m`, then
    `∑ k, f (a k) ≤ ∑ k, f (b k)`.
  - `not_tomic_weyl_monotone_reverse_counterexample` and
    `tomic_weyl_monotone_antitone_convex_sum_ge`: explicit counterexample (`n = 2`, `a = ![1, 1]`,
    `b = ![1, 2]`, `f = id`) refuting the second clause of Theorem 7 for nondecreasing `f` when
    `b` is nondecreasing, together with the repaired reverse inequality when `f` is convex and
    nonincreasing.
- **Theorem 8 (`\label{thm_Pop_gen}`, Popoviciu-type functional inequalities)**:
  - `comp_isStronglySuperadditiveOn_of_convexOn_mono`,
    `comp_isStronglySuperadditiveOn_of_zero_nonpos`, `popoviciu_ineq_of_isStronglySuperadditiveOn`,
    `popoviciu_ineq_dual_concave_antitone`, and
    `popoviciu_ineq_of_isStronglySubadditiveOn_concave_mono`: preservation of the four-term strong
    superadditivity inequality under composition with a nondecreasing convex function `f`, the
    symmetrized Popoviciu inequality
    `(2 / 3) * (f (Φ (x + y)) + f (Φ (y + z)) + f (Φ (x + z))) ≤
      (f (Φ x) + f (Φ y) + f (Φ z)) / 3 + f (Φ (x + y + z))`,
    and its dual forms.
- **Corollary 7 (`det_rpow_popoviciu_ineq`, `det_popoviciu_ineq`, and
  `not_det_rpow_popoviciu_unscaled_counterexample`)**:
  - Explicit counterexample (`n = 1`, `A = 0`, `B = 1`, `C = 0`, `p = 1`) showing that omitting
    `(det B)^p` and the `1 / 3` normalization factor in Corollary 7 fails (`4 / 3 ≰ 1`), and proof
    of the repaired determinant-power Popoviciu inequality for all positive semidefinite matrices
    `A, B, C` and `p ≥ 1`.
- **Remark 5 (`comonotonic_popoviciu_ineq` and `lse_comonotonic_popoviciu_ineq`)**:
  - Extension of Theorem 8 to cone-monotone comonotonic strongly superadditive functionals on
    pairwise comonotonic triples, instantiated to `lse n` on the nonnegative orthant `ℝ₊^n`.

## Formalization Notes

- In Section 5, Theorem 7 (`\label{thmTW}`, p. 15), the second clause states that for a
  nondecreasing convex function `f` and `∑_{k ≤ m} a_k ≤ ∑_{k ≤ m} b_k`, if `b_0 ≤ ⋯ ≤ b_{n-1}`
  then `∑ f(b_k) ≤ ∑ f(a_k)`. For `n = 2`, `a = ![1, 1]`, `b = ![1, 2]`, and `f = id`, all
  hypotheses hold while `∑ f(b_k) = 3 > 2 = ∑ f(a_k)`
  (`not_tomic_weyl_monotone_reverse_counterexample`). The reversed inequality holds when `f` is
  convex and *nonincreasing* (`tomic_weyl_monotone_antitone_convex_sum_ge`).
- In Section 5, Corollary 7 (p. 16), the left-hand side of the Popoviciu inequality for
  `(det ·)^p` omits `(det B)^p` and the `1 / 3` factor, writing
  `(det A)^p + (det C)^p + det(A + B + C)^p ≥ (2/3)[(det(A+B))^p + (det(B+C))^p + (det(A+C))^p]`.
  For `n = 1`, `A = 0`, `B = 1`, `C = 0`, `p = 1`, the left-hand side is `1` while the right-hand
  side is `4 / 3 > 1` (`not_det_rpow_popoviciu_unscaled_counterexample`). Including
  `((det A)^p + (det B)^p + (det C)^p) / 3` restores the valid inequality
  (`det_rpow_popoviciu_ineq`).
-/

@[expose] public section

open Filter Set Topology
open scoped MatrixOrder

namespace Papers.arxiv_2501_13695

/-! ### 1. Theorem 7: Tomić–Weyl Theorem on Weak Majorization -/

section TomicWeyl

private theorem weaklySubmajorizedBy_of_antitone_sum_le {n : ℕ} {a b : Fin n → ℝ}
    (ha_anti : Antitone a)
    (hsum : ∀ m : Fin n,
      ∑ k ∈ Finset.univ.filter (· ≤ m), a k ≤ ∑ k ∈ Finset.univ.filter (· ≤ m), b k) :
    TauCeti.WeaklySubmajorizedBy a b := by
  rw [TauCeti.weaklySubmajorizedBy_def]
  intro r
  rw [TauCeti.decSort_eq_self_of_antitone ha_anti]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · rcases le_or_gt r n with hrn | hnr
    · set m : Fin n := ⟨r - 1, by omega⟩
      have hfilter :
          (Finset.univ.filter fun k : Fin n ↦ k.val < r) = Finset.univ.filter (· ≤ m) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, m]
        omega
      have hcard : (Finset.univ.filter (· ≤ m)).card = r := by
        have hIic : Finset.univ.filter (· ≤ m) = Finset.Iic m := by
          ext k
          simp
        rw [hIic, Fin.card_Iic]
        simp only [m]
        omega
      rw [TauCeti.prefixSum_def, hfilter]
      calc
        ∑ k ∈ Finset.univ.filter (· ≤ m), a k
            ≤ ∑ k ∈ Finset.univ.filter (· ≤ m), b k := hsum m
        _ ≤ TauCeti.prefixSum (Finset.univ.filter (· ≤ m)).card (TauCeti.decSort b) :=
            TauCeti.sum_le_prefixSum_decSort b _
        _ = TauCeti.prefixSum r (TauCeti.decSort b) := by rw [hcard]
    · rw [TauCeti.prefixSum_of_le (le_of_lt hnr), TauCeti.prefixSum_of_le (le_of_lt hnr)]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · set m : Fin n := ⟨n - 1, by omega⟩
        have huniv : Finset.univ.filter (· ≤ m) = Finset.univ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, m]
          omega
        have hm := hsum m
        rw [huniv] at hm
        simpa only [TauCeti.sum_decSort] using hm

/-- **Theorem 7 (`\label{thmTW}`, Tomić–Weyl theorem, weak submajorization form)**: if `f` is
convex and nondecreasing on a convex set `I` containing all coordinates of `a, b : Fin n → ℝ` and
`a ≺_w b`, then `∑ k, f (a k) ≤ ∑ k, f (b k)`. -/
theorem tomic_weyl_weaklySubmajorizedBy {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {a b : Fin n → ℝ}
    (hf : ConvexOn ℝ I f) (hf_mono : MonotoneOn f I)
    (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hsub : TauCeti.WeaklySubmajorizedBy a b) :
    ∑ k : Fin n, f (a k) ≤ ∑ k : Fin n, f (b k) :=
  (hsub.comp_convexOn_mono hf hf_mono ha hb).sum_le

/-- **Theorem 7 (`\label{thmTW}`, Tomić–Weyl theorem on weak majorization)**: let `f` be a
nondecreasing convex function on a convex interval `I` containing all coordinates of
`a, b : Fin n → ℝ`. If `a` is nonincreasing (`a 0 ≥ ⋯ ≥ a (n - 1)`) and
`∑_{k ≤ m} a k ≤ ∑_{k ≤ m} b k` for every `m : Fin n`, then `∑ k, f (a k) ≤ ∑ k, f (b k)`. -/
theorem tomic_weyl_antitone_sum_le {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {a b : Fin n → ℝ}
    (hf : ConvexOn ℝ I f) (hf_mono : MonotoneOn f I)
    (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (ha_anti : Antitone a)
    (hsum : ∀ m : Fin n,
      ∑ k ∈ Finset.univ.filter (· ≤ m), a k ≤ ∑ k ∈ Finset.univ.filter (· ≤ m), b k) :
    ∑ k : Fin n, f (a k) ≤ ∑ k : Fin n, f (b k) :=
  tomic_weyl_weaklySubmajorizedBy hf hf_mono ha hb
    (weaklySubmajorizedBy_of_antitone_sum_le ha_anti hsum)

/-- **Erratum counterexample to the second clause of Theorem 7**: keeping `f`
nondecreasing and convex (`f = id` on `ℝ`) and `∑_{k ≤ m} a k ≤ ∑_{k ≤ m} b k`, the assumption
that `b` is nondecreasing (`b 0 ≤ b 1`) does not reverse the inequality: for `a = ![1, 1]` and
`b = ![1, 2]`, `∑ k, id (b k) = 3 > 2 = ∑ k, id (a k)`. -/
theorem not_tomic_weyl_monotone_reverse_counterexample :
    ∃ (a b : Fin 2 → ℝ),
      ConvexOn ℝ Set.univ (id : ℝ → ℝ) ∧
      MonotoneOn (id : ℝ → ℝ) Set.univ ∧
      Monotone b ∧
      (∀ m : Fin 2,
        ∑ k ∈ Finset.univ.filter (· ≤ m), a k ≤ ∑ k ∈ Finset.univ.filter (· ≤ m), b k) ∧
      ¬ (∑ k : Fin 2, id (b k) ≤ ∑ k : Fin 2, id (a k)) := by
  refine ⟨![1, 1], ![1, 2], convexOn_id convex_univ, monotoneOn_id, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro m
    fin_cases m <;> simp [Finset.sum_filter, Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]

/-- **Repaired reverse direction of Theorem 7**: if `f` is convex and
*nonincreasing* on `I`, `b` is nondecreasing (`b 0 ≤ ⋯ ≤ b (n - 1)`), and
`∑_{k ≤ m} a k ≤ ∑_{k ≤ m} b k` for every `m : Fin n`, then `∑ k, f (b k) ≤ ∑ k, f (a k)`. -/
theorem tomic_weyl_monotone_antitone_convex_sum_ge {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    {a b : Fin n → ℝ}
    (hf : ConvexOn ℝ I f) (hf_anti : AntitoneOn f I)
    (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hb_mono : Monotone b)
    (hsum : ∀ m : Fin n,
      ∑ k ∈ Finset.univ.filter (· ≤ m), a k ≤ ∑ k ∈ Finset.univ.filter (· ≤ m), b k) :
    ∑ k : Fin n, f (b k) ≤ ∑ k : Fin n, f (a k) := by
  let I' : Set ℝ := Neg.neg ⁻¹' I
  let g : ℝ → ℝ := fun t ↦ f (-t)
  have hI' : Convex ℝ I' := by
    intro x hx y hy u v hu hv huv
    simp only [I', Set.mem_preimage] at hx hy ⊢
    convert hf.1 hx hy hu hv huv using 1
    ring
  have hg : ConvexOn ℝ I' g := by
    refine ⟨hI', fun x hx y hy u v hu hv huv ↦ ?_⟩
    simp only [g, I', Set.mem_preimage] at hx hy ⊢
    convert hf.2 hx hy hu hv huv using 2
    ring
  have hg_mono : MonotoneOn g I' :=
    fun x hx y hy hxy ↦ hf_anti hy hx (neg_le_neg hxy)
  have hsum' : ∀ m : Fin n,
      ∑ k ∈ Finset.univ.filter (· ≤ m), (-b) k ≤ ∑ k ∈ Finset.univ.filter (· ≤ m), (-a) k := by
    intro m
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_le_neg_iff]
    exact hsum m
  have hres := tomic_weyl_antitone_sum_le hg hg_mono
    (fun i ↦ by simp [I', hb i]) (fun i ↦ by simp [I', ha i]) hb_mono.neg hsum'
  simpa only [g, Pi.neg_apply, neg_neg] using hres

end TomicWeyl

/-! ### 2. Theorem 8: Popoviciu-Type Functional Inequalities -/

section PopoviciuFunctional

private theorem forall_sum_filter_le_fin2 {a b : Fin 2 → ℝ}
    (h0 : a 0 ≤ b 0) (h1 : a 0 + a 1 ≤ b 0 + b 1) (m : Fin 2) :
    ∑ k ∈ Finset.univ.filter (· ≤ m), a k ≤ ∑ k ∈ Finset.univ.filter (· ≤ m), b k := by
  fin_cases m
  · simp [Finset.sum_filter, h0]
  · simp [Finset.sum_filter, Fin.sum_univ_two, h1]

private theorem four_term_comp_of_convexOn_mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {CE : ConvexCone ℝ E} {Φ : E → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hΦ_mono : ∀ ⦃u v : E⦄, u ∈ CE → v ∈ CE → v - u ∈ CE → Φ u ≤ Φ v)
    (hΦI : ∀ u ∈ (CE : Set E), Φ u ∈ I)
    (hf : ConvexOn ℝ I f) (hf_mono : MonotoneOn f I)
    {x y z : E} (hx : x ∈ CE) (hy : y ∈ CE) (hz : z ∈ CE)
    (hΦ_four : Φ (x + z) + Φ (y + z) ≤ Φ (x + y + z) + Φ z) :
    f (Φ (x + z)) + f (Φ (y + z)) ≤ f (Φ (x + y + z)) + f (Φ z) := by
  have hordered : ∀ ⦃x' y' : E⦄, x' ∈ CE → y' ∈ CE →
      Φ (x' + z) + Φ (y' + z) ≤ Φ (x' + y' + z) + Φ z →
      Φ (x' + z) ≤ Φ (y' + z) →
      f (Φ (x' + z)) + f (Φ (y' + z)) ≤ f (Φ (x' + y' + z)) + f (Φ z) := by
    intro x' y' hx' hy' hfour hle
    let a : Fin 2 → ℝ := ![Φ (y' + z), Φ (x' + z)]
    let b : Fin 2 → ℝ := ![Φ (x' + y' + z), Φ z]
    have ha_anti : Antitone a := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [a]
    have haI : ∀ i, a i ∈ I := by
      intro i
      fin_cases i
      · exact hΦI (y' + z) (CE.add_mem hy' hz)
      · exact hΦI (x' + z) (CE.add_mem hx' hz)
    have hbI : ∀ i, b i ∈ I := by
      intro i
      fin_cases i
      · exact hΦI (x' + y' + z) (CE.add_mem (CE.add_mem hx' hy') hz)
      · exact hΦI z hz
    have ha0_le_b0 : a 0 ≤ b 0 := by
      simp only [a, b, Matrix.cons_val_zero]
      have hdiff : (x' + y' + z) - (y' + z) ∈ CE := by
        convert hx' using 1
        abel
      exact hΦ_mono (CE.add_mem hy' hz) (CE.add_mem (CE.add_mem hx' hy') hz) hdiff
    have ha1_le_b1 : a 0 + a 1 ≤ b 0 + b 1 := by
      simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    have htw := tomic_weyl_antitone_sum_le hf hf_mono haI hbI ha_anti
      (forall_sum_filter_le_fin2 ha0_le_b0 ha1_le_b1)
    simp only [Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one] at htw
    linarith
  rcases le_total (Φ (x + z)) (Φ (y + z)) with hxy | hyx
  · exact hordered hx hy hΦ_four hxy
  · have hfour' : Φ (y + z) + Φ (x + z) ≤ Φ (y + x + z) + Φ z := by
      rw [add_comm y x]
      linarith
    have hres := hordered hy hx hfour' hyx
    rw [add_comm y x] at hres
    linarith

/-- **Theorem 8 (`\label{thm_Pop_gen}`, equation `\ref{eq_Pop_type}`)**: if `Φ` is strongly
superadditive and cone-monotone on a convex cone `CE`, and `f` is nondecreasing and convex on a
convex set `I` containing `Φ '' CE`, then `f ∘ Φ` satisfies the four-term strong superadditivity
inequality `f (Φ (x + z)) + f (Φ (y + z)) ≤ f (Φ (x + y + z)) + f (Φ z)` for all
`x, y, z ∈ CE`. -/
theorem comp_isStronglySuperadditiveOn_of_convexOn_mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {CE : ConvexCone ℝ E} {Φ : E → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hΦ : IsStronglySuperadditiveOn CE Φ)
    (hΦ_mono : ∀ ⦃u v : E⦄, u ∈ CE → v ∈ CE → v - u ∈ CE → Φ u ≤ Φ v)
    (hΦI : ∀ u ∈ (CE : Set E), Φ u ∈ I)
    (hf : ConvexOn ℝ I f) (hf_mono : MonotoneOn f I) :
    ∀ ⦃x y z : E⦄, x ∈ CE → y ∈ CE → z ∈ CE →
      f (Φ (x + z)) + f (Φ (y + z)) ≤ f (Φ (x + y + z)) + f (Φ z) :=
  fun _ _ _ hx hy hz ↦
    four_term_comp_of_convexOn_mono hΦ_mono hΦI hf hf_mono hx hy hz (hΦ.2 hx hy hz)

/-- When `0 ∈ CE` and `f (Φ 0) ≤ 0`, the composite `f ∘ Φ` in Theorem 8 is strongly superadditive
on `CE` in the full sense of `IsStronglySuperadditiveOn`. -/
theorem comp_isStronglySuperadditiveOn_of_zero_nonpos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {CE : ConvexCone ℝ E} {Φ : E → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (h0 : (0 : E) ∈ CE) (hf0 : f (Φ 0) ≤ 0)
    (hΦ : IsStronglySuperadditiveOn CE Φ)
    (hΦ_mono : ∀ ⦃u v : E⦄, u ∈ CE → v ∈ CE → v - u ∈ CE → Φ u ≤ Φ v)
    (hΦI : ∀ u ∈ (CE : Set E), Φ u ∈ I)
    (hf : ConvexOn ℝ I f) (hf_mono : MonotoneOn f I) :
    IsStronglySuperadditiveOn CE (f ∘ Φ) := by
  rw [isStronglySuperadditiveOn_iff_zero_nonpos h0]
  exact ⟨hf0, comp_isStronglySuperadditiveOn_of_convexOn_mono hΦ hΦ_mono hΦI hf hf_mono⟩

/-- **Theorem 8 (`\label{thm_Pop_gen}`, Popoviciu-type functional inequality)**: under the
hypotheses of `comp_isStronglySuperadditiveOn_of_convexOn_mono`, symmetrizing over cyclic
permutations of `(x, y, z)` yields
`(2 / 3) * (f (Φ (x + y)) + f (Φ (y + z)) + f (Φ (x + z))) ≤
  (f (Φ x) + f (Φ y) + f (Φ z)) / 3 + f (Φ (x + y + z))`. -/
theorem popoviciu_ineq_of_isStronglySuperadditiveOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {CE : ConvexCone ℝ E} {Φ : E → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hΦ : IsStronglySuperadditiveOn CE Φ)
    (hΦ_mono : ∀ ⦃u v : E⦄, u ∈ CE → v ∈ CE → v - u ∈ CE → Φ u ≤ Φ v)
    (hΦI : ∀ u ∈ (CE : Set E), Φ u ∈ I)
    (hf : ConvexOn ℝ I f) (hf_mono : MonotoneOn f I)
    {x y z : E} (hx : x ∈ CE) (hy : y ∈ CE) (hz : z ∈ CE) :
    (2 / 3 : ℝ) * (f (Φ (x + y)) + f (Φ (y + z)) + f (Φ (x + z))) ≤
      (f (Φ x) + f (Φ y) + f (Φ z)) / 3 + f (Φ (x + y + z)) := by
  have h1 := comp_isStronglySuperadditiveOn_of_convexOn_mono hΦ hΦ_mono hΦI hf hf_mono hx hy hz
  have h2 := comp_isStronglySuperadditiveOn_of_convexOn_mono hΦ hΦ_mono hΦI hf hf_mono hy hz hx
  have h3 := comp_isStronglySuperadditiveOn_of_convexOn_mono hΦ hΦ_mono hΦI hf hf_mono hz hx hy
  have hyzx : y + z + x = x + y + z := by abel
  have hzxy : z + x + y = x + y + z := by abel
  rw [add_comm y x, add_comm z x, hyzx] at h2
  rw [add_comm z y, hzxy] at h3
  linarith

/-- **Theorem 8 (`\label{thm_Pop_gen}`, dual concave-antitone Popoviciu inequality)**: when `f` is
concave and nonincreasing on `I`, the Popoviciu inequality reverses direction. -/
theorem popoviciu_ineq_dual_concave_antitone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {CE : ConvexCone ℝ E} {Φ : E → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hΦ : IsStronglySuperadditiveOn CE Φ)
    (hΦ_mono : ∀ ⦃u v : E⦄, u ∈ CE → v ∈ CE → v - u ∈ CE → Φ u ≤ Φ v)
    (hΦI : ∀ u ∈ (CE : Set E), Φ u ∈ I)
    (hf : ConcaveOn ℝ I f) (hf_anti : AntitoneOn f I)
    {x y z : E} (hx : x ∈ CE) (hy : y ∈ CE) (hz : z ∈ CE) :
    (f (Φ x) + f (Φ y) + f (Φ z)) / 3 + f (Φ (x + y + z)) ≤
      (2 / 3 : ℝ) * (f (Φ (x + y)) + f (Φ (y + z)) + f (Φ (x + z))) := by
  have hres :=
    popoviciu_ineq_of_isStronglySuperadditiveOn hΦ hΦ_mono hΦI hf.neg hf_anti.neg hx hy hz
  simp only [Pi.neg_apply] at hres
  linarith

/-- **Dual strongly subadditive Popoviciu inequality**: if `Φ` is strongly subadditive and
cone-monotone on `CE`, and `f` is concave and nondecreasing on `I`, then
`(f (Φ x) + f (Φ y) + f (Φ z)) / 3 + f (Φ (x + y + z)) ≤
  (2 / 3) * (f (Φ (x + y)) + f (Φ (y + z)) + f (Φ (x + z)))`. -/
theorem popoviciu_ineq_of_isStronglySubadditiveOn_concave_mono {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    {CE : ConvexCone ℝ E} {Φ : E → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hΦ : IsStronglySubadditiveOn CE Φ)
    (hΦ_mono : ∀ ⦃u v : E⦄, u ∈ CE → v ∈ CE → v - u ∈ CE → Φ u ≤ Φ v)
    (hΦI : ∀ u ∈ (CE : Set E), Φ u ∈ I)
    (hf : ConcaveOn ℝ I f) (hf_mono : MonotoneOn f I)
    {x y z : E} (hx : x ∈ CE) (hy : y ∈ CE) (hz : z ∈ CE) :
    (f (Φ x) + f (Φ y) + f (Φ z)) / 3 + f (Φ (x + y + z)) ≤
      (2 / 3 : ℝ) * (f (Φ (x + y)) + f (Φ (y + z)) + f (Φ (x + z))) := by
  have hfour_sub : ∀ ⦃u v w : E⦄, u ∈ CE → v ∈ CE → w ∈ CE →
      f (Φ (u + v + w)) + f (Φ w) ≤ f (Φ (u + w)) + f (Φ (v + w)) := by
    intro u v w hu hv hw
    let a : Fin 2 → ℝ := ![Φ w, Φ (u + v + w)]
    let b : Fin 2 → ℝ := ![min (Φ (u + w)) (Φ (v + w)), max (Φ (u + w)) (Φ (v + w))]
    have hb_mono : Monotone b := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [b]
    have haI : ∀ i, a i ∈ I := by
      intro i
      fin_cases i
      · exact hΦI w hw
      · exact hΦI (u + v + w) (CE.add_mem (CE.add_mem hu hv) hw)
    have hbI : ∀ i, b i ∈ I := by
      intro i
      fin_cases i
      · rcases min_cases (Φ (u + w)) (Φ (v + w)) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
          simp only [b, hmin]
        · exact hΦI (u + w) (CE.add_mem hu hw)
        · exact hΦI (v + w) (CE.add_mem hv hw)
      · rcases max_cases (Φ (u + w)) (Φ (v + w)) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;>
          simp only [b, hmax]
        · exact hΦI (u + w) (CE.add_mem hu hw)
        · exact hΦI (v + w) (CE.add_mem hv hw)
    have hw_uw : Φ w ≤ Φ (u + w) := by
      have hdiff : (u + w) - w ∈ CE := by
        convert hu using 1
        abel
      exact hΦ_mono hw (CE.add_mem hu hw) hdiff
    have hw_vw : Φ w ≤ Φ (v + w) := by
      have hdiff : (v + w) - w ∈ CE := by
        convert hv using 1
        abel
      exact hΦ_mono hw (CE.add_mem hv hw) hdiff
    have ha0_le_b0 : a 0 ≤ b 0 := by
      simp only [a, b, Matrix.cons_val_zero]
      exact le_min hw_uw hw_vw
    have ha1_le_b1 : a 0 + a 1 ≤ b 0 + b 1 := by
      simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hminmax := min_add_max (Φ (u + w)) (Φ (v + w))
      linarith [hΦ.2 hu hv hw]
    have htw := tomic_weyl_monotone_antitone_convex_sum_ge hf.neg hf_mono.neg haI hbI hb_mono
      (forall_sum_filter_le_fin2 ha0_le_b0 ha1_le_b1)
    simp only [Fin.sum_univ_two, Pi.neg_apply, a, b, Matrix.cons_val_zero,
      Matrix.cons_val_one] at htw
    have hfminmax : f (min (Φ (u + w)) (Φ (v + w))) + f (max (Φ (u + w)) (Φ (v + w))) =
        f (Φ (u + w)) + f (Φ (v + w)) := by
      rcases le_total (Φ (u + w)) (Φ (v + w)) with h | h <;>
        simp [h, add_comm]
    linarith
  have h1 := hfour_sub hx hy hz
  have h2 := hfour_sub hy hz hx
  have h3 := hfour_sub hz hx hy
  have hyzx : y + z + x = x + y + z := by abel
  have hzxy : z + x + y = x + y + z := by abel
  rw [add_comm y x, add_comm z x, hyzx] at h2
  rw [add_comm z y, hzxy] at h3
  linarith

end PopoviciuFunctional

/-! ### 3. Corollary 7: Determinant Power Popoviciu Inequality -/

section DeterminantPopoviciu

/-- **Erratum counterexample to Corollary 7 (p. 16)**: in `arXiv:2501.13695`, Corollary 7 omits
`(det B)^p` and the `1 / 3` scaling factor on the single-matrix terms, writing
`(det A)^p + (det C)^p + det(A + B + C)^p ≥ (2/3)[(det(A+B))^p + (det(B+C))^p + (det(A+C))^p]`.
For `n = 1`, `A = 0`, `B = 1`, `C = 0`, and `p = 1`, all three matrices are positive semidefinite
yet the left-hand side equals `1` while the right-hand side equals `4 / 3 > 1`. -/
theorem not_det_rpow_popoviciu_unscaled_counterexample :
    ∃ (A B C : Matrix (Fin 1) (Fin 1) ℝ),
      A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧
      ¬ ((2 / 3 : ℝ) *
          (((A + B).det) ^ (1 : ℝ) + ((B + C).det) ^ (1 : ℝ) + ((A + C).det) ^ (1 : ℝ)) ≤
          (A.det) ^ (1 : ℝ) + (C.det) ^ (1 : ℝ) + ((A + B + C).det) ^ (1 : ℝ)) := by
  refine ⟨0, 1, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.one, Matrix.PosSemidef.zero, ?_⟩
  simp only [zero_add, add_zero, Matrix.det_zero, Matrix.det_one, Real.rpow_one]
  norm_num

/-- **Repaired Corollary 7**: for all positive semidefinite matrices
`A, B, C : Matrix (Fin n) (Fin n) ℝ` and every real exponent `p ≥ 1`,
`(2 / 3) * ((det (A + B))^p + (det (B + C))^p + (det (A + C))^p) ≤
  ((det A)^p + (det B)^p + (det C)^p) / 3 + (det (A + B + C))^p`. -/
theorem det_rpow_popoviciu_ineq {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) {p : ℝ} (hp : 1 ≤ p) :
    (2 / 3 : ℝ) * (((A + B).det) ^ p + ((B + C).det) ^ p + ((A + C).det) ^ p) ≤
      ((A.det) ^ p + (B.det) ^ p + (C.det) ^ p) / 3 + ((A + B + C).det) ^ p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Matrix.det_isEmpty, Real.one_rpow]
    norm_num
  · have hdet_mono : ∀ ⦃U V : Matrix (Fin n) (Fin n) ℝ⦄,
        U ∈ posSemidefCone n → V ∈ posSemidefCone n → V - U ∈ posSemidefCone n →
          U.det ≤ V.det := by
      intro U V hU _ hVU
      have hVeq : U + (V - U) = V := add_sub_cancel U V
      simpa only [hVeq] using Matrix.PosSemidef.det_le_det_add hU hVU
    have hrpow_mono : MonotoneOn (fun t : ℝ ↦ t ^ p) (Set.Ici (0 : ℝ)) :=
      fun x hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy (zero_le_one.trans hp)
    exact popoviciu_ineq_of_isStronglySuperadditiveOn
      (det_isStronglySuperadditiveOn_posSemidefCone hn)
      hdet_mono
      (fun _ hU ↦ Matrix.PosSemidef.det_nonneg hU)
      (convexOn_rpow hp)
      hrpow_mono
      hA hB hC

/-- **Linear (`p = 1`) Popoviciu inequality for determinants**: for all positive semidefinite
matrices `A, B, C : Matrix (Fin n) (Fin n) ℝ`,
`(2 / 3) * ((A + B).det + (B + C).det + (A + C).det) ≤
  (A.det + B.det + C.det) / 3 + (A + B + C).det`. -/
theorem det_popoviciu_ineq {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    (2 / 3 : ℝ) * ((A + B).det + (B + C).det + (A + C).det) ≤
      (A.det + B.det + C.det) / 3 + (A + B + C).det := by
  simpa only [Real.rpow_one] using det_rpow_popoviciu_ineq hA hB hC le_rfl

end DeterminantPopoviciu

/-! ### 4. Remark 5: Comonotonic Popoviciu Inequalities -/

section ComonotonicPopoviciu

/-- **Remark 5 (four-term comonotonic form)**: if `Φ : (ι → ℝ) → ℝ` is cone-monotone on a convex
cone `CE` and has nonnegative second-order differences `0 ≤ secondDiffOp u v Φ w` for all
comonotonic `u, v ∈ CE` and `w ∈ CE`, then for any pairwise comonotonic triple `x, y, z ∈ CE` and
any nondecreasing convex function `f` on a convex set `I` containing `Φ '' CE`,
`f (Φ (x + z)) + f (Φ (y + z)) ≤ f (Φ (x + y + z)) + f (Φ z)`. -/
theorem comonotonic_four_term_of_convexOn_mono {ι : Type*}
    {CE : ConvexCone ℝ (ι → ℝ)} {Φ : (ι → ℝ) → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hΦ_mono : ∀ ⦃u v : ι → ℝ⦄, u ∈ CE → v ∈ CE → v - u ∈ CE → Φ u ≤ Φ v)
    (hΦ_com : ∀ ⦃u v w : ι → ℝ⦄, u ∈ CE → v ∈ CE → w ∈ CE →
      AreComonotonic u v → 0 ≤ secondDiffOp u v Φ w)
    (hΦI : ∀ u ∈ (CE : Set (ι → ℝ)), Φ u ∈ I)
    (hf : ConvexOn ℝ I f) (hf_mono : MonotoneOn f I)
    {x y z : ι → ℝ} (hx : x ∈ CE) (hy : y ∈ CE) (hz : z ∈ CE)
    (hcom : AreComonotonic x y ∧ AreComonotonic y z ∧ AreComonotonic z x) :
    f (Φ (x + z)) + f (Φ (y + z)) ≤ f (Φ (x + y + z)) + f (Φ z) := by
  have h2 := hΦ_com hx hy hz hcom.1
  rw [secondDiffOp_eq] at h2
  exact four_term_comp_of_convexOn_mono hΦ_mono hΦI hf hf_mono hx hy hz (by linarith)

/-- **Remark 5 (comonotonic Popoviciu inequality)**: under the hypotheses of
`comonotonic_four_term_of_convexOn_mono`, for any pairwise comonotonic `x, y, z ∈ CE`,
`(2 / 3) * (f (Φ (x + y)) + f (Φ (y + z)) + f (Φ (x + z))) ≤
  (f (Φ x) + f (Φ y) + f (Φ z)) / 3 + f (Φ (x + y + z))`. -/
theorem comonotonic_popoviciu_ineq {ι : Type*}
    {CE : ConvexCone ℝ (ι → ℝ)} {Φ : (ι → ℝ) → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hΦ_mono : ∀ ⦃u v : ι → ℝ⦄, u ∈ CE → v ∈ CE → v - u ∈ CE → Φ u ≤ Φ v)
    (hΦ_com : ∀ ⦃u v w : ι → ℝ⦄, u ∈ CE → v ∈ CE → w ∈ CE →
      AreComonotonic u v → 0 ≤ secondDiffOp u v Φ w)
    (hΦI : ∀ u ∈ (CE : Set (ι → ℝ)), Φ u ∈ I)
    (hf : ConvexOn ℝ I f) (hf_mono : MonotoneOn f I)
    {x y z : ι → ℝ} (hx : x ∈ CE) (hy : y ∈ CE) (hz : z ∈ CE)
    (hcom : AreComonotonic x y ∧ AreComonotonic y z ∧ AreComonotonic z x) :
    (2 / 3 : ℝ) * (f (Φ (x + y)) + f (Φ (y + z)) + f (Φ (x + z))) ≤
      (f (Φ x) + f (Φ y) + f (Φ z)) / 3 + f (Φ (x + y + z)) := by
  have h1 := comonotonic_four_term_of_convexOn_mono hΦ_mono hΦ_com hΦI hf hf_mono hx hy hz
    ⟨hcom.1, hcom.2.1, hcom.2.2⟩
  have h2 := comonotonic_four_term_of_convexOn_mono hΦ_mono hΦ_com hΦI hf hf_mono hy hz hx
    ⟨hcom.2.1, hcom.2.2, hcom.1⟩
  have h3 := comonotonic_four_term_of_convexOn_mono hΦ_mono hΦ_com hΦI hf hf_mono hz hx hy
    ⟨hcom.2.2, hcom.1, hcom.2.1⟩
  have hyzx : y + z + x = x + y + z := by abel
  have hzxy : z + x + y = x + y + z := by abel
  rw [add_comm y x, add_comm z x, hyzx] at h2
  rw [add_comm z y, hzxy] at h3
  linarith

/-- **Remark 5 (dual concave-antitone comonotonic Popoviciu inequality)**: when `f` is concave
and nonincreasing on `I`, the comonotonic Popoviciu inequality reverses direction. -/
theorem comonotonic_popoviciu_ineq_dual_concave_antitone {ι : Type*}
    {CE : ConvexCone ℝ (ι → ℝ)} {Φ : (ι → ℝ) → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hΦ_mono : ∀ ⦃u v : ι → ℝ⦄, u ∈ CE → v ∈ CE → v - u ∈ CE → Φ u ≤ Φ v)
    (hΦ_com : ∀ ⦃u v w : ι → ℝ⦄, u ∈ CE → v ∈ CE → w ∈ CE →
      AreComonotonic u v → 0 ≤ secondDiffOp u v Φ w)
    (hΦI : ∀ u ∈ (CE : Set (ι → ℝ)), Φ u ∈ I)
    (hf : ConcaveOn ℝ I f) (hf_anti : AntitoneOn f I)
    {x y z : ι → ℝ} (hx : x ∈ CE) (hy : y ∈ CE) (hz : z ∈ CE)
    (hcom : AreComonotonic x y ∧ AreComonotonic y z ∧ AreComonotonic z x) :
    (f (Φ x) + f (Φ y) + f (Φ z)) / 3 + f (Φ (x + y + z)) ≤
      (2 / 3 : ℝ) * (f (Φ (x + y)) + f (Φ (y + z)) + f (Φ (x + z))) := by
  have hres :=
    comonotonic_popoviciu_ineq hΦ_mono hΦ_com hΦI hf.neg hf_anti.neg hx hy hz hcom
  simp only [Pi.neg_apply] at hres
  linarith

private theorem lse_apply (n : ℕ) (x : Fin n → ℝ) :
    lse n x = Real.log ((1 / (n : ℝ)) * ∑ k : Fin n, Real.exp (x k)) :=
  rfl

/-- The log-sum-exp function `lse n` is coordinatewise nondecreasing on `ℝ^n`. -/
theorem lse_monotone {n : ℕ} {u v : Fin n → ℝ} (huv : u ≤ v) :
    lse n u ≤ lse n v := by
  rw [lse_apply, lse_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hc_pos : 0 < (1 / (n : ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
    have hsum_pos : 0 < ∑ k : Fin n, Real.exp (u k) :=
      Finset.sum_pos (fun k _ ↦ Real.exp_pos (u k))
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    have hsum_le : ∑ k : Fin n, Real.exp (u k) ≤ ∑ k : Fin n, Real.exp (v k) :=
      Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr (huv k)
    exact Real.log_le_log (mul_pos hc_pos hsum_pos) (mul_le_mul_of_nonneg_left hsum_le hc_pos.le)

/-- **Remark 5 (Popoviciu inequality for `lse n` on `ℝ₊^n`)**: for every `n > 0`, any convex
nondecreasing function `f` on a convex set `I` containing `lse n '' ℝ₊^n`, and any pairwise
comonotonic vectors `x, y, z ∈ ℝ₊^n`,
`(2 / 3) * (f (lse n (x + y)) + f (lse n (y + z)) + f (lse n (x + z))) ≤
  (f (lse n x) + f (lse n y) + f (lse n z)) / 3 + f (lse n (x + y + z))`. -/
theorem lse_comonotonic_popoviciu_ineq {n : ℕ} (hn : 0 < n) {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) (hf_mono : MonotoneOn f I)
    (hlseI : ∀ u ∈ (piNonnegCone n : Set (Fin n → ℝ)), lse n u ∈ I)
    {x y z : Fin n → ℝ} (hx : x ∈ piNonnegCone n) (hy : y ∈ piNonnegCone n)
    (hz : z ∈ piNonnegCone n)
    (hcom : AreComonotonic x y ∧ AreComonotonic y z ∧ AreComonotonic z x) :
    (2 / 3 : ℝ) * (f (lse n (x + y)) + f (lse n (y + z)) + f (lse n (x + z))) ≤
      (f (lse n x) + f (lse n y) + f (lse n z)) / 3 + f (lse n (x + y + z)) := by
  have hlse_mono : ∀ ⦃u v : Fin n → ℝ⦄,
      u ∈ piNonnegCone n → v ∈ piNonnegCone n → v - u ∈ piNonnegCone n → lse n u ≤ lse n v := by
    intro u v _ _ hvu
    refine lse_monotone fun i ↦ ?_
    have hi := hvu i
    simp only [Pi.sub_apply] at hi
    linarith
  exact comonotonic_popoviciu_ineq hlse_mono
    (fun _ _ _ _ _ _ huv ↦ lse_comonotonic_secondDiffOp_nonneg hn huv)
    hlseI hf hf_mono hx hy hz hcom

end ComonotonicPopoviciu

end Papers.arxiv_2501_13695
