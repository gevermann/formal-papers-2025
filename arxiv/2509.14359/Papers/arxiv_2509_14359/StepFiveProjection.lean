module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hakop Hakopian, Anush Khachatryan, "On the extension of a class of Hermite multivariate
interpolation problems", arXiv:2509.14359, https://arxiv.org/abs/2509.14359. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_14359.ConicTheory

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Higher-Dimensional Step 5 Reduction, Skew-Lines Obstruction, and Planar Horace Method

This module formalizes the higher-dimensional geometry (`2n+2_journal.2.tex:671-677`) needed for
`Theorem \ref{th:2n+2}` in Hakopian and Khachatryan (*On the extension of a class of Hermite
multivariate interpolation problems*, `arXiv:2509.14359`):

1. **Generic linear projection reduction $k \ge 3 \to 3$**: for every $k \ge 3$, an injective
   point configuration in $\mathbb{K}^k$ satisfying the $l/(n+1)$- and $c/(2n+1)$-conditions
   projects linearly onto $\mathbb{K}^3$ preserving injectivity and both conditions, so that
   $n$-solvability in $\mathbb{K}^3$ lifts to $n$-solvability in $\mathbb{K}^k$
   (`Papers.arxiv_2509_14359.exists_dim_three_reduction_of_ge_three`).
2. **Explicit $k = 3 \to 2$ projection obstruction**: for $n = 2$ and the $(\le)$-scheme
   $\mathcal{N} = \{1, 1, 1, 1, 1, 1; 2\}$ ($\sum n_i = 6 = 2n + 2$), six distinct points lying
   three each on two skew lines in $\mathbb{K}^3$ satisfy the $l/3$-condition, the $c/5$-condition,
   and $2$-solvability in $\mathbb{K}^3$, yet under **every** surjective linear map
   $\pi : \mathbb{K}^3 \to_{\mathbb{K}} \mathbb{K}^2$ the projected configuration either fails
   injectivity or violates the $l/3$- or $c/5$-condition
   (`Papers.arxiv_2509_14359.step_five_dim_three_skew_lines_obstruction`).
3. **Coplanar $k = 3 \to 2$ reduction and non-coplanar planar Horace proof in $\mathbb{K}^3$**:
   while linear projection from $\mathbb{K}^3$ to $\mathbb{K}^2$ is obstructed on skew lines,
   every coplanar configuration in $\mathbb{K}^3$ embeds from an injective planar configuration
   preserving both conditions (`Papers.arxiv_2509_14359.exists_coplanar_two_reduction`), and
   every non-coplanar configuration in $\mathbb{K}^3$ for a bivariate $(\le)$-scheme with
   $\sum n_i \le 2n + 2$ satisfying $l/(n+1)$ is $n$-solvable via planar Horace reduction
   (`Papers.arxiv_2509_14359.isNSolvable_three_of_not_coplanar`), completing Step 5 for all
   $k \ge 2$.

## Main declarations

* `Papers.arxiv_2509_14359.exists_dim_three_reduction_of_ge_three`: generic linear projection
  reduction from dimension $k \ge 3$ to dimension $3$.
* `Papers.arxiv_2509_14359.step_five_dim_three_skew_lines_obstruction`: counterexample to the
  $k = 3 \to 2$ linear-projection claim in Step 5 of `Theorem \ref{th:2n+2}`.
* `Papers.arxiv_2509_14359.exists_coplanar_two_reduction`: affine embedding reduction from
  coplanar configurations in $\mathbb{K}^3$ to $\mathbb{K}^2$.
* `Papers.arxiv_2509_14359.isNSolvable_three_of_not_coplanar`: planar Horace proof of
  $n$-solvability in $\mathbb{K}^3$ for non-coplanar configurations.

## Source correspondence

* `2n+2_journal.2.tex`:
  * `\label{th:2n+2}` Step 5 — `Papers.arxiv_2509_14359.exists_dim_three_reduction_of_ge_three`,
    `Papers.arxiv_2509_14359.step_five_dim_three_skew_lines_obstruction`,
    `Papers.arxiv_2509_14359.exists_coplanar_two_reduction`,
    `Papers.arxiv_2509_14359.isNSolvable_three_of_not_coplanar`

## Formalization notes

In Step 5 (`2n+2_journal.2.tex:671-677`), the proof sketch asserts that any point set in dimension
$k \ge 3$ satisfying the $l/(n+1)$- and $c/(2n+1)$-conditions projects linearly to dimension
$k - 1$ preserving both conditions, inductively reaching $k = 2$. Generic linear projection works
from $k \ge 4$ down to $k = 3$ (`exists_dim_three_reduction_of_ge_three`), whereas the $k = 3 \to 2$
linear projection fails on the skew-lines configuration
(`step_five_dim_three_skew_lines_obstruction`). Nevertheless, the theorem statement itself holds in
dimension $3$ (and hence for all $k \ge 2$) by combining `exists_coplanar_two_reduction` with the
planar Horace reduction `isNSolvable_three_of_not_coplanar`.
-/

@[expose] public section

namespace Papers.arxiv_2509_14359

open MvPolynomial
open scoped Papers.arxiv_2509_14359

section StepFiveAndSkewLines

private lemma bivariate_linear_decomp_step5 {K : Type*} [Field K]
    (α : MvPolynomial (Fin 2) K) (hα : α.totalDegree = 1) :
    α = C (α.coeff (Finsupp.single 0 1)) * X 0 +
      C (α.coeff (Finsupp.single 1 1)) * X 1 + C (α.coeff 0) := by
  ext μ
  have hadd (p q : MvPolynomial (Fin 2) K) : (p + q).coeff μ = p.coeff μ + q.coeff μ :=
    map_add (lcoeff K μ) p q
  rw [hadd, hadd, coeff_C, ← smul_eq_C_mul, ← smul_eq_C_mul, coeff_smul, coeff_smul, coeff_X,
    coeff_X, smul_eq_mul, smul_eq_mul]
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  · by_cases hμs0 : μ = Finsupp.single 0 1
    · subst hμs0
      have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      simp [hne0, hne1]
    · by_cases hμs1 : μ = Finsupp.single 1 1
      · subst hμs1
        have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        simp [hne0, hne1]
      · have hnot : μ ∉ α.support := by
          intro hmem
          have hd := (le_totalDegree hmem).trans_eq hα
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd
          rcases hm0 : μ 0 with _ | _ | _
          · rcases hm1 : μ 1 with _ | _ | _
            · exact hμ0 (by ext i; fin_cases i <;> simp [hm0, hm1])
            · exact hμs1 (by ext i; fin_cases i <;> simp [hm0, hm1])
            · omega
          · rcases hm1 : μ 1 with _ | _
            · exact hμs0 (by ext i; fin_cases i <;> simp [hm0, hm1])
            · omega
          · omega
        rw [notMem_support_iff.mp hnot]
        simp [Ne.symm hμ0, Ne.symm hμs0, Ne.symm hμs1]

/-- **Higher-dimensional Step 5 reduction to $k = 3$**: for any $k \ge 3$ and
any injective configuration $x : \iota \to (\mathrm{Fin}\,k \to \mathbb{K})$ over a
characteristic-zero field satisfying the $l/(n+1)$- and $c/(2n+1)$-conditions, repeated generic
linear projection yields an injective configuration $y : \iota \to (\mathrm{Fin}\,3 \to \mathbb{K})$
preserving both conditions such that $n$-solvability in dimension $3$ implies $n$-solvability in
dimension $k$. -/
theorem exists_dim_three_reduction_of_ge_three {k n : ℕ} (hk : 3 ≤ k) {ι K : Type*} [Fintype ι]
    [Field K] [CharZero K] (m : ι → ℕ) (x : ι → (Fin k → K)) (hx : Function.Injective x)
    (hline : SatisfiesLineCond k n m x) (hconic : SatisfiesConicCond k n m x) :
    ∃ y : ι → (Fin 3 → K),
      Function.Injective y ∧ SatisfiesLineCond 3 n m y ∧ SatisfiesConicCond 3 n m y ∧
      (IsNSolvable 3 n m y → IsNSolvable k n m x) := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨x, hx, hline, hconic, id⟩
  | succ d hd ih =>
    obtain ⟨w, hw_inj, hw_col, hw_cop⟩ := exists_generic_proj_coplanar hd x hx
    have hline_d : SatisfiesLineCond d n m (projDir w ∘ x) :=
      satisfiesLineCond_projDir m x w hw_col hline
    have hconic_d : SatisfiesConicCond d n m (projDir w ∘ x) :=
      satisfiesConicCond_projDir m x w hw_col hw_cop hline hconic
    obtain ⟨y, hy_inj, hy_line, hy_conic, hlift⟩ := ih (projDir w ∘ x) hw_inj hline_d hconic_d
    refine ⟨y, hy_inj, hy_line, hy_conic, fun hsol3 ↦ ?_⟩
    exact isNSolvable_of_affineSurj (by omega : 1 ≤ d) m x (projDir w).toAffineMap
      (projDir_surjective w) (hlift hsol3)

private def skewLinesPts (K : Type*) [Semiring K] : Fin 6 → (Fin 3 → K) :=
  ![![0, 0, 0], ![1, 0, 0], ![2, 0, 0], ![0, 0, 1], ![0, 1, 1], ![0, 2, 1]]

private lemma skewLinesPts_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (skewLinesPts K) := by
  intro i j hij
  have h0 := congrFun hij 0
  have h1 := congrFun hij 1
  have h2 := congrFun hij 2
  fin_cases i <;> fin_cases j <;> simp [skewLinesPts] at h0 h1 h2 ⊢

private lemma skewLinesPts_first_line {K : Type*} [Ring K] (i : Fin 6) (hi : i.1 < 3) :
    ∃ t : K, skewLinesPts K i = ![t, 0, 0] := by
  fin_cases i <;> simp at hi
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private lemma skewLinesPts_second_line {K : Type*} [Ring K] (i : Fin 6) (hi : 3 ≤ i.1) :
    ∃ s : K, skewLinesPts K i = ![0, s, 1] := by
  fin_cases i <;> simp at hi
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private lemma skewLinesPts_satisfiesLineCond (K : Type*) [Field K] [CharZero K] :
    SatisfiesLineCond 3 2 (fun _ : Fin 6 ↦ 1) (skewLinesPts K) := by
  classical
  intro L hL
  rw [affineSubspaceCount_def]
  let S := Finset.univ.filter fun i : Fin 6 ↦ skewLinesPts K i ∈ L
  have hS_le3 : S.card ≤ 3 := by
    by_contra hgt3
    have hS_gt : 4 ≤ S.card := Nat.lt_of_not_ge hgt3
    let S₁ := S.filter fun i : Fin 6 ↦ i.1 < 3
    let S₂ := S.filter fun i : Fin 6 ↦ 3 ≤ i.1
    have hunion : S = S₁ ∪ S₂ := by
      ext i
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      by_cases hi : i ∈ S
      · simp only [hi, true_and, true_iff]; omega
      · simp [hi]
    have hsum_card : S.card ≤ S₁.card + S₂.card := by
      rw [hunion]; exact Finset.card_union_le S₁ S₂
    have h_two_in (T : Finset (Fin 6)) (hT_sub : T ⊆ S) (hT2 : 2 ≤ T.card) :
        ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ skewLinesPts K a ∈ L ∧ skewLinesPts K b ∈ L := by
      obtain ⟨U, hU_sub, hU2⟩ := Finset.exists_subset_card_eq hT2
      obtain ⟨a, b, hab, hU_eq⟩ := Finset.card_eq_two.mp hU2
      rw [hU_eq] at hU_sub
      refine ⟨a, hU_sub (by simp), b, hU_sub (by simp), hab, ?_, ?_⟩
      · exact (Finset.mem_filter.mp (hT_sub (hU_sub (by simp)))).2
      · exact (Finset.mem_filter.mp (hT_sub (hU_sub (by simp)))).2
    have hL_not_both : ¬ ((∃ i ∈ S₁, True) ∧ (∃ j ∈ S₂, True)) ∨
        (S₁.card < 2 ∧ S₂.card < 2) := by
      by_cases h1_ge2 : 2 ≤ S₁.card
      · left
        rintro ⟨_, ⟨j, hj2, _⟩⟩
        obtain ⟨a, ha1, b, hb1, hab, haL, hbL⟩ := h_two_in S₁ (Finset.filter_subset _ _) h1_ge2
        obtain ⟨ta, hta⟩ := skewLinesPts_first_line (K := K) a (Finset.mem_filter.mp ha1).2
        obtain ⟨tb, htb⟩ := skewLinesPts_first_line (K := K) b (Finset.mem_filter.mp hb1).2
        obtain ⟨sj, hsj⟩ := skewLinesPts_second_line (K := K) j (Finset.mem_filter.mp hj2).2
        have hjL : skewLinesPts K j ∈ L :=
          (Finset.mem_filter.mp (Finset.filter_subset _ _ hj2)).2
        have hab_ne : skewLinesPts K a ≠ skewLinesPts K b := (skewLinesPts_injective K).ne hab
        have hdir_le : Submodule.span K ({skewLinesPts K b -ᵥ skewLinesPts K a} :
            Set (Fin 3 → K)) ≤ L.direction :=
          (Submodule.span_singleton_le_iff_mem _ _).mpr (AffineSubspace.vsub_mem_direction hbL haL)
        have hdir_eq : Submodule.span K ({skewLinesPts K b -ᵥ skewLinesPts K a} :
            Set (Fin 3 → K)) = L.direction :=
          Submodule.eq_of_le_of_finrank_eq hdir_le
            ((finrank_span_singleton (vsub_ne_zero.mpr hab_ne.symm)).trans hL.symm)
        have hvsub_mem : skewLinesPts K j -ᵥ skewLinesPts K a ∈
            Submodule.span K ({skewLinesPts K b -ᵥ skewLinesPts K a} : Set (Fin 3 → K)) :=
          hdir_eq ▸ AffineSubspace.vsub_mem_direction hjL haL
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hvsub_mem
        have hz2 := congrFun ht 2
        simp only [vsub_eq_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsj, hta, htb,
          Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Fin.succ_zero_eq_one] at hz2
        norm_num at hz2
      · by_cases h2_ge2 : 2 ≤ S₂.card
        · left
          rintro ⟨⟨i, hi1, _⟩, _⟩
          obtain ⟨a, ha2, b, hb2, hab, haL, hbL⟩ := h_two_in S₂ (Finset.filter_subset _ _) h2_ge2
          obtain ⟨sa, hsa⟩ := skewLinesPts_second_line (K := K) a (Finset.mem_filter.mp ha2).2
          obtain ⟨sb, hsb⟩ := skewLinesPts_second_line (K := K) b (Finset.mem_filter.mp hb2).2
          obtain ⟨ti, hti⟩ := skewLinesPts_first_line (K := K) i (Finset.mem_filter.mp hi1).2
          have hiL : skewLinesPts K i ∈ L :=
            (Finset.mem_filter.mp (Finset.filter_subset _ _ hi1)).2
          have hab_ne : skewLinesPts K a ≠ skewLinesPts K b := (skewLinesPts_injective K).ne hab
          have hdir_le : Submodule.span K ({skewLinesPts K b -ᵥ skewLinesPts K a} :
              Set (Fin 3 → K)) ≤ L.direction :=
            (Submodule.span_singleton_le_iff_mem _ _).mpr
              (AffineSubspace.vsub_mem_direction hbL haL)
          have hdir_eq : Submodule.span K ({skewLinesPts K b -ᵥ skewLinesPts K a} :
              Set (Fin 3 → K)) = L.direction :=
            Submodule.eq_of_le_of_finrank_eq hdir_le
              ((finrank_span_singleton (vsub_ne_zero.mpr hab_ne.symm)).trans hL.symm)
          have hvsub_mem : skewLinesPts K i -ᵥ skewLinesPts K a ∈
              Submodule.span K ({skewLinesPts K b -ᵥ skewLinesPts K a} : Set (Fin 3 → K)) :=
            hdir_eq ▸ AffineSubspace.vsub_mem_direction hiL haL
          obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hvsub_mem
          have hz2 := congrFun ht 2
          simp only [vsub_eq_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hti, hsa, hsb,
            Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
            Fin.succ_zero_eq_one] at hz2
          norm_num at hz2
        · right; omega
    have hS₁_le3 : S₁.card ≤ 3 := by
      calc
        S₁.card = (S₁.image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range 3).card := Finset.card_le_card fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        _ = 3 := Finset.card_range 3
    have hS₂_le3 : S₂.card ≤ 3 := by
      calc
        S₂.card = (S₂.image (fun i : Fin 6 ↦ i.1 - 3)).card :=
          (Finset.card_image_of_injOn fun a ha b hb h ↦ by
            have ha3 := (Finset.mem_filter.mp ha).2
            have hb3 := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega)).symm
        _ ≤ (Finset.range 3).card := Finset.card_le_card fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have := i.2
          exact Finset.mem_range.mpr (by omega)
        _ = 3 := Finset.card_range 3
    rcases hL_not_both with hnot | ⟨h1, h2⟩
    · by_cases hS₂_empty : S₂ = ∅
      · rw [hS₂_empty, Finset.card_empty] at hsum_card; omega
      · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS₂_empty
        have hS₁_empty : S₁ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          exact hnot ⟨⟨i, hi, trivial⟩, ⟨j, hj, trivial⟩⟩
        rw [hS₁_empty, Finset.card_empty] at hsum_card; omega
    · omega
  rw [← Finset.sum_filter]
  change ∑ _ ∈ S, (1 : ℕ) ≤ 3
  simp [hS_le3]

private lemma skewLinesPts_satisfiesConicCond (K : Type*) [Field K] [CharZero K] :
    SatisfiesConicCond 3 2 (fun _ : Fin 6 ↦ 1) (skewLinesPts K) := by
  classical
  intro φ _ β _
  rw [planeCurveCount_def]
  let S := Finset.univ.filter fun i : Fin 6 ↦ OnPlaneCurve φ β (skewLinesPts K i)
  have hS_le4 : S.card ≤ 4 := by
    by_contra hgt4
    have hS_gt : 5 ≤ S.card := Nat.lt_of_not_ge hgt4
    let S₁ := S.filter fun i : Fin 6 ↦ i.1 < 3
    let S₂ := S.filter fun i : Fin 6 ↦ 3 ≤ i.1
    have hunion : S = S₁ ∪ S₂ := by
      ext i
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      by_cases hi : i ∈ S
      · simp only [hi, true_and, true_iff]; omega
      · simp [hi]
    have hsum_card : S.card ≤ S₁.card + S₂.card := by
      rw [hunion]; exact Finset.card_union_le S₁ S₂
    have hS₁_le3 : S₁.card ≤ 3 := by
      calc
        S₁.card = (S₁.image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range 3).card := Finset.card_le_card fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        _ = 3 := Finset.card_range 3
    have hS₂_le3 : S₂.card ≤ 3 := by
      calc
        S₂.card = (S₂.image (fun i : Fin 6 ↦ i.1 - 3)).card :=
          (Finset.card_image_of_injOn fun a ha b hb h ↦ by
            have ha3 := (Finset.mem_filter.mp ha).2
            have hb3 := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega)).symm
        _ ≤ (Finset.range 3).card := Finset.card_le_card fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have := i.2
          exact Finset.mem_range.mpr (by omega)
        _ = 3 := Finset.card_range 3
    have hS₁_ge2 : 2 ≤ S₁.card := by omega
    have hS₂_ge2 : 2 ≤ S₂.card := by omega
    have hdiff_aff (a b : Fin 2 → K) : φ.linear (a - b) = φ a - φ b := by
      have h := φ.map_vadd b (a - b)
      rw [vadd_eq_add, vadd_eq_add, sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    have h_line_in_range (T : Finset (Fin 6)) (hT_sub : T ⊆ S) :
        ∀ a b : Fin 6, a ∈ T → b ∈ T →
          ∀ c : K, (1 - c) • skewLinesPts K a + c • skewLinesPts K b ∈ Set.range φ := by
      intro a b ha hb c
      obtain ⟨ua, hua, _⟩ := (onPlaneCurve_iff _ _ _).mp (Finset.mem_filter.mp (hT_sub ha)).2
      obtain ⟨ub, hub, _⟩ := (onPlaneCurve_iff _ _ _).mp (Finset.mem_filter.mp (hT_sub hb)).2
      have hpt_eq : (1 - c) • ua + c • ub = (c • (ub - ua)) +ᵥ ua := by
        rw [vadd_eq_add, sub_smul, one_smul, smul_sub]
        abel
      have himg_eq : (1 - c) • skewLinesPts K a + c • skewLinesPts K b =
          (c • (skewLinesPts K b - skewLinesPts K a)) +ᵥ skewLinesPts K a := by
        rw [vadd_eq_add, sub_smul, one_smul, smul_sub]
        abel
      refine ⟨(1 - c) • ua + c • ub, ?_⟩
      rw [hpt_eq, φ.map_vadd, map_smul, hdiff_aff, hua, hub, himg_eq]
    obtain ⟨U₁, hU₁_sub, hU₁2⟩ := Finset.exists_subset_card_eq hS₁_ge2
    obtain ⟨a₁, b₁, hab₁, hU₁_eq⟩ := Finset.card_eq_two.mp hU₁2
    rw [hU₁_eq] at hU₁_sub
    obtain ⟨U₂, hU₂_sub, hU₂2⟩ := Finset.exists_subset_card_eq hS₂_ge2
    obtain ⟨a₂, b₂, hab₂, hU₂_eq⟩ := Finset.card_eq_two.mp hU₂2
    rw [hU₂_eq] at hU₂_sub
    obtain ⟨ta, hta⟩ := skewLinesPts_first_line (K := K) a₁
      (Finset.mem_filter.mp (hU₁_sub (by simp))).2
    obtain ⟨tb, htb⟩ := skewLinesPts_first_line (K := K) b₁
      (Finset.mem_filter.mp (hU₁_sub (by simp))).2
    obtain ⟨sa, hsa⟩ := skewLinesPts_second_line (K := K) a₂
      (Finset.mem_filter.mp (hU₂_sub (by simp))).2
    obtain ⟨sb, hsb⟩ := skewLinesPts_second_line (K := K) b₂
      (Finset.mem_filter.mp (hU₂_sub (by simp))).2
    have hta_ne : tb - ta ≠ 0 := by
      intro h0
      have : ta = tb := (sub_eq_zero.mp h0).symm
      exact (skewLinesPts_injective K).ne hab₁ (by rw [hta, htb, this])
    have hsa_ne : sb - sa ≠ 0 := by
      intro h0
      have : sa = sb := (sub_eq_zero.mp h0).symm
      exact (skewLinesPts_injective K).ne hab₂ (by rw [hsa, hsb, this])
    have hp000 : (![0, 0, 0] : Fin 3 → K) ∈ Set.range φ := by
      have h := h_line_in_range S₁ (Finset.filter_subset _ _) a₁ b₁
        (hU₁_sub (by simp)) (hU₁_sub (by simp)) (-ta * (tb - ta)⁻¹)
      have heq : (1 - -ta * (tb - ta)⁻¹) • skewLinesPts K a₁ +
          (-ta * (tb - ta)⁻¹) • skewLinesPts K b₁ = ![0, 0, 0] := by
        rw [hta, htb]
        ext r; fin_cases r <;> simp
        field_simp [hta_ne]
        ring
      rwa [heq] at h
    have hp100 : (![1, 0, 0] : Fin 3 → K) ∈ Set.range φ := by
      have h := h_line_in_range S₁ (Finset.filter_subset _ _) a₁ b₁
        (hU₁_sub (by simp)) (hU₁_sub (by simp)) ((1 - ta) * (tb - ta)⁻¹)
      have heq : (1 - (1 - ta) * (tb - ta)⁻¹) • skewLinesPts K a₁ +
          ((1 - ta) * (tb - ta)⁻¹) • skewLinesPts K b₁ = ![1, 0, 0] := by
        rw [hta, htb]
        ext r; fin_cases r <;> simp
        field_simp [hta_ne]
        ring
      rwa [heq] at h
    have hp001 : (![0, 0, 1] : Fin 3 → K) ∈ Set.range φ := by
      have h := h_line_in_range S₂ (Finset.filter_subset _ _) a₂ b₂
        (hU₂_sub (by simp)) (hU₂_sub (by simp)) (-sa * (sb - sa)⁻¹)
      have heq : (1 - -sa * (sb - sa)⁻¹) • skewLinesPts K a₂ +
          (-sa * (sb - sa)⁻¹) • skewLinesPts K b₂ = ![0, 0, 1] := by
        rw [hsa, hsb]
        ext r; fin_cases r <;> simp
        field_simp [hsa_ne]; ring
      rwa [heq] at h
    have hp011 : (![0, 1, 1] : Fin 3 → K) ∈ Set.range φ := by
      have h := h_line_in_range S₂ (Finset.filter_subset _ _) a₂ b₂
        (hU₂_sub (by simp)) (hU₂_sub (by simp)) ((1 - sa) * (sb - sa)⁻¹)
      have heq : (1 - (1 - sa) * (sb - sa)⁻¹) • skewLinesPts K a₂ +
          ((1 - sa) * (sb - sa)⁻¹) • skewLinesPts K b₂ = ![0, 1, 1] := by
        rw [hsa, hsb]
        ext r; fin_cases r <;> simp
        field_simp [hsa_ne]; ring
      rwa [heq] at h
    obtain ⟨u₀, hu₀⟩ := hp000
    obtain ⟨u₁, hu₁⟩ := hp100
    obtain ⟨u₂, hu₂⟩ := hp001
    obtain ⟨u₃, hu₃⟩ := hp011
    have hdep : ¬ LinearIndependent K ![u₁ - u₀, u₂ - u₀, u₃ - u₀] := by
      intro hli
      have hcard := hli.fintype_card_le_finrank
      simp at hcard
    apply hdep
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmap := congrArg φ.linear hg
    simp only [map_zero, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one] at hmap
    rw [map_add, map_add, map_smul, map_smul, map_smul, hdiff_aff, hdiff_aff, hdiff_aff,
      hu₀, hu₁, hu₂, hu₃] at hmap
    have hc0 := congrFun hmap 0
    have hc1 := congrFun hmap 1
    have hc2 := congrFun hmap 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hc0 hc1 hc2
    intro r
    fin_cases r <;> simp_all
  rw [← Finset.sum_filter]
  change ∑ _ ∈ S, (1 : ℕ) ≤ 2 * 2 + 1
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  omega

private lemma skewLinesPts_isNSolvable (K : Type*) [Field K] [CharZero K] :
    IsNSolvable 3 2 (fun _ : Fin 6 ↦ 1) (skewLinesPts K) := by
  classical
  rw [isNSolvable_iff]
  intro rhs
  let v : Fin 6 → K := fun i ↦ rhs i 0 (by simp)
  let a₀ : K := v 0
  let a₁ : K := (-3 * v 0 + 4 * v 1 - v 2) / 2
  let a₂ : K := (v 0 - 2 * v 1 + v 2) / 2
  let c₀ : K := v 3 - a₀
  let b₁ : K := (-3 * v 3 + 4 * v 4 - v 5) / 2
  let b₂ : K := (v 3 - 2 * v 4 + v 5) / 2
  let p : MvPolynomial (Fin 3) K :=
    C a₀ + C a₁ * X 0 + C a₂ * X 0 ^ 2 + C c₀ * X 2 + C b₁ * X 1 + C b₂ * X 1 ^ 2
  refine ⟨p, ?_, ?_⟩
  · rw [mem_restrictTotalDegree]
    have hle : ∀ q : MvPolynomial (Fin 3) K, q ∈ ({C a₀, C a₁ * X 0, C a₂ * X 0 ^ 2,
        C c₀ * X 2, C b₁ * X 1, C b₂ * X 1 ^ 2} : Finset (MvPolynomial (Fin 3) K)) →
        q.totalDegree ≤ 2 := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X_pow])
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X_pow])
    refine (totalDegree_add _ _).trans (max_le ?_ (hle _ (by simp)))
    refine (totalDegree_add _ _).trans (max_le ?_ (hle _ (by simp)))
    refine (totalDegree_add _ _).trans (max_le ?_ (hle _ (by simp)))
    refine (totalDegree_add _ _).trans (max_le ?_ (hle _ (by simp)))
    exact (totalDegree_add _ _).trans (max_le (hle _ (by simp)) (hle _ (by simp)))
  · intro i α hα
    have hα0 : α = 0 := Finsupp.ext fun r ↦
      Nat.eq_zero_of_le_zero ((Finsupp.le_degree r α).trans (by omega))
    subst hα0
    rw [multiPDeriv_zero]
    change eval (skewLinesPts K i) p = v i
    fin_cases i
    · simp [p, skewLinesPts, a₀, a₁, a₂, c₀, b₁, b₂]
    · simp [p, skewLinesPts, a₀, a₁, a₂, c₀, b₁, b₂]; ring
    · simp [p, skewLinesPts, a₀, a₁, a₂, c₀, b₁, b₂]; ring
    · simp [p, skewLinesPts, a₀, a₁, a₂, c₀, b₁, b₂]
    · simp [p, skewLinesPts, a₀, a₁, a₂, c₀, b₁, b₂]; ring
    · simp [p, skewLinesPts, a₀, a₁, a₂, c₀, b₁, b₂]; ring

/-- **Higher-dimensional Step 5 obstruction at $k = 3 \to 2$**: for $n = 2$ and
the $(\le)$-scheme $\mathcal{N} = \{1, 1, 1, 1, 1, 1; 2\}$ ($\sum n_i = 6 = 2n + 2$), six distinct
points lying three each on two skew lines in $\mathbb{K}^3$ satisfy the $l/3$-condition, the
$c/5$-condition, and $2$-solvability in $\mathbb{K}^3$, yet under **every** surjective linear map
$\pi : \mathbb{K}^3 \to_{\mathbb{K}} \mathbb{K}^2$ the projected configuration fails injectivity
or violates either the $l/3$-condition or the $c/5$-condition. -/
theorem step_five_dim_three_skew_lines_obstruction (K : Type*) [Field K] [CharZero K] :
    ∃ (m : Fin 6 → ℕ) (x : Fin 6 → (Fin 3 → K)),
      Function.Injective x ∧
      schemeCard 2 m ≤ (2 + 2).choose 2 ∧
      (∑ i, m i) = 2 * 2 + 2 ∧
      SatisfiesLineCond 3 2 m x ∧
      SatisfiesConicCond 3 2 m x ∧
      IsNSolvable 3 2 m x ∧
      ∀ π : (Fin 3 → K) →ₗ[K] (Fin 2 → K), Function.Surjective π →
        ¬ (Function.Injective (π ∘ x) ∧
            SatisfiesLineCond 2 2 m (π ∘ x) ∧
            SatisfiesConicCond 2 2 m (π ∘ x)) := by
  classical
  let m : Fin 6 → ℕ := fun _ ↦ 1
  let x : Fin 6 → (Fin 3 → K) := skewLinesPts K
  have hcard6 : schemeCard 2 m = 6 := by
    simp [m, schemeCard_def]
  refine ⟨m, x, skewLinesPts_injective K,
    by rw [hcard6]; decide,
    by simp [m],
    skewLinesPts_satisfiesLineCond K,
    skewLinesPts_satisfiesConicCond K,
    skewLinesPts_isNSolvable K, ?_⟩
  intro π _ ⟨hinj, _, hconic⟩
  rw [satisfiesConicCond_two_iff] at hconic
  have hne01 : π (x 0) ≠ π (x 1) := hinj.ne (by decide : (0 : Fin 6) ≠ 1)
  have hne34 : π (x 3) ≠ π (x 4) := hinj.ne (by decide : (3 : Fin 6) ≠ 4)
  obtain ⟨α₁, hα₁_deg, hα₁_0, hα₁_1⟩ := exists_line_through_two (π (x 0)) (π (x 1))
  obtain ⟨α₂, hα₂_deg, hα₂_3, hα₂_4⟩ := exists_line_through_two (π (x 3)) (π (x 4))
  have hα₁_2 : eval (π (x 2)) α₁ = 0 := by
    have h2_eq : x 2 = (2 : K) • x 1 - x 0 := by
      ext r; fin_cases r <;> simp [x, skewLinesPts]
    have hπ2 : π (x 2) = (2 : K) • π (x 1) - π (x 0) := by
      rw [h2_eq, map_sub, map_smul]
    have hlin := bivariate_linear_decomp_step5 α₁ hα₁_deg
    rw [hlin] at hα₁_0 hα₁_1 ⊢
    rw [hπ2]
    simp only [map_add, map_mul, eval_C, eval_X, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hα₁_0 hα₁_1 ⊢
    linear_combination 2 * hα₁_1 - hα₁_0
  have hα₂_5 : eval (π (x 5)) α₂ = 0 := by
    have h5_eq : x 5 = (2 : K) • x 4 - x 3 := by
      ext r; fin_cases r <;> simp [x, skewLinesPts]; norm_num
    have hπ5 : π (x 5) = (2 : K) • π (x 4) - π (x 3) := by
      rw [h5_eq, map_sub, map_smul]
    have hlin := bivariate_linear_decomp_step5 α₂ hα₂_deg
    rw [hlin] at hα₂_3 hα₂_4 ⊢
    rw [hπ5]
    simp only [map_add, map_mul, eval_C, eval_X, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hα₂_3 hα₂_4 ⊢
    linear_combination 2 * hα₂_4 - hα₂_3
  let β : MvPolynomial (Fin 2) K := α₁ * α₂
  have hα₁_ne : α₁ ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hα₁_deg; omega
  have hα₂_ne : α₂ ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hα₂_deg; omega
  have hβ_deg : β.totalDegree = 2 := by
    rw [totalDegree_mul_of_isDomain hα₁_ne hα₂_ne, hα₁_deg, hα₂_deg]
  have hβ_cnt := hconic β hβ_deg
  rw [curveCount_def] at hβ_cnt
  have hvan_all : ∀ i : Fin 6, eval ((π ∘ x) i) β = 0 := by
    intro i
    simp only [Function.comp_apply, β, map_mul, mul_eq_zero]
    fin_cases i
    · exact Or.inl hα₁_0
    · exact Or.inl hα₁_1
    · exact Or.inl hα₁_2
    · exact Or.inr hα₂_3
    · exact Or.inr hα₂_4
    · exact Or.inr hα₂_5
  have hsum6 : (∑ i : Fin 6, if eval ((π ∘ x) i) β = 0 then m i else 0) = 6 := by
    have hterm : (∑ i : Fin 6, if eval ((π ∘ x) i) β = 0 then m i else 0) = ∑ _ : Fin 6, 1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvi : eval (π (x i)) β = 0 := hvan_all i
      simp [m, hvi]
    rw [hterm]
    simp
  omega

end StepFiveAndSkewLines

section PlanarHoraceThree

private lemma exists_affineEquiv_plane_coordTwo_zero {K : Type*} [Field K]
    (H : AffineSubspace K (Fin 3 → K)) (hH : Module.finrank K H.direction = 2)
    (hH_ne : (H : Set (Fin 3 → K)).Nonempty) :
    ∃ e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K), ∀ z : Fin 3 → K, z ∈ H ↔ (e.symm z) 2 = 0 := by
  obtain ⟨p₀, hp₀⟩ := hH_ne
  let bH := Module.finBasisOfFinrankEq K H.direction hH
  have hH_ne_top : H.direction ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_fin_fun] at hH
    omega
  obtain ⟨v₂, hv₂⟩ := SetLike.exists_notMem_of_ne_top H.direction hH_ne_top
  let v₀ : Fin 3 → K := (bH 0).1
  let v₁ : Fin 3 → K := (bH 1).1
  let e_lin_fun : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun u ↦ u 0 • v₀ + u 1 • v₁ + u 2 • v₂
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul, smul_add] }
  have hinj : Function.Injective e_lin_fun := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hu2 : u 2 = 0 := by
      by_contra hu2_ne
      apply hv₂
      have hv₂_eq : v₂ = (-(u 2)⁻¹ * u 0) • v₀ + (-(u 2)⁻¹ * u 1) • v₁ := by
        have hsc := congrArg ((u 2)⁻¹ • ·) hu
        dsimp only [e_lin_fun, LinearMap.coe_mk, AddHom.coe_mk] at hsc
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hu2_ne,
          one_smul, smul_zero] at hsc
        rw [eq_neg_of_add_eq_zero_right hsc, neg_add, ← neg_smul, ← neg_smul]
        congr 2 <;> ring
      rw [hv₂_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (bH 0).2) (Submodule.smul_mem _ _ (bH 1).2)
    have h01_sub : u 0 • bH 0 + u 1 • bH 1 = 0 := Subtype.ext (by
      simpa [e_lin_fun, hu2, v₀, v₁] using hu)
    have hli := Fintype.linearIndependent_iff.mp bH.linearIndependent ![u 0, u 1]
      (by simpa [Fin.sum_univ_two] using h01_sub)
    have hu0 : u 0 = 0 := hli 0
    have hu1 : u 1 = 0 := hli 1
    ext r; fin_cases r <;> assumption
  let e_lin : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
    LinearEquiv.ofBijective e_lin_fun ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K) :=
    e_lin.toAffineEquiv.trans (AffineEquiv.vaddConst K p₀)
  have he_apply (u : Fin 3 → K) : e u = (u 0 • v₀ + u 1 • v₁ + u 2 • v₂) +ᵥ p₀ := rfl
  refine ⟨e, fun z ↦ ?_⟩
  set u := e.symm z
  have hz : z = e u := (e.apply_symm_apply z).symm
  rw [hz, he_apply]
  constructor
  · intro hmem
    have hdir : u 0 • v₀ + u 1 • v₁ + u 2 • v₂ ∈ H.direction := by
      have := AffineSubspace.vsub_mem_direction hmem hp₀
      rwa [vadd_vsub] at this
    have hsub : u 2 • v₂ ∈ H.direction := by
      have h01 : u 0 • v₀ + u 1 • v₁ ∈ H.direction :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (bH 0).2) (Submodule.smul_mem _ _ (bH 1).2)
      simpa using Submodule.sub_mem _ hdir h01
    by_contra hu2_ne
    exact hv₂ (by
      simpa [smul_smul, inv_mul_cancel₀ hu2_ne] using
        Submodule.smul_mem H.direction (u 2)⁻¹ hsub)
  · intro hu2
    rw [hu2, zero_smul, add_zero]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (bH 0).2) (Submodule.smul_mem _ _ (bH 1).2)) hp₀

private lemma exists_submodule_le_finrank_two {K : Type*} [Field K]
    (V : Submodule K (Fin 3 → K)) (hV : Module.finrank K V ≤ 2) :
    ∃ W : Submodule K (Fin 3 → K), V ≤ W ∧ Module.finrank K W = 2 := by
  rcases hdim : Module.finrank K V with _ | _ | _ | _
  · have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hdim
    let e₀ : Fin 3 → K := ![1, 0, 0]
    let e₁ : Fin 3 → K := ![0, 1, 0]
    have hli : LinearIndependent K ![e₀, e₁] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 := congrFun hg 0
      have h1 := congrFun hg 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, e₀, e₁] at h0 h1
      intro i; fin_cases i <;> simp_all
    refine ⟨Submodule.span K (Set.range ![e₀, e₁]), hbot ▸ bot_le, ?_⟩
    simpa using finrank_span_eq_card hli
  · let b := Module.finBasisOfFinrankEq K V hdim
    let v₀ : Fin 3 → K := (b 0).1
    have hV_ne_top : V ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top, Module.finrank_fin_fun] at hdim
      omega
    obtain ⟨v₁, hv₁⟩ := SetLike.exists_notMem_of_ne_top V hV_ne_top
    have hli : LinearIndependent K ![v₀, v₁] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hg1 : g 1 = 0 := by
        by_contra hg1_ne
        apply hv₁
        have hv₁_eq : v₁ = (-(g 1)⁻¹ * g 0) • v₀ := by
          have hsc := congrArg ((g 1)⁻¹ • ·) hg
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hg1_ne, one_smul, smul_zero] at hsc
          rw [eq_neg_of_add_eq_zero_right hsc, ← neg_smul]
          congr 1; ring
        rw [hv₁_eq]
        exact Submodule.smul_mem V _ (b 0).2
      have hg0_vec : g 0 • b 0 = 0 := Subtype.ext (by simpa [hg1, v₀] using hg)
      have hg0 : g 0 = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent ![g 0]
        (by simpa [Fin.sum_univ_one] using hg0_vec) 0
      intro i; fin_cases i <;> assumption
    let W := Submodule.span K (Set.range ![v₀, v₁])
    have hVW : V ≤ W := by
      intro w hw
      have hw_eq := b.sum_repr ⟨w, hw⟩
      rw [Fin.sum_univ_one] at hw_eq
      have hw_val : w = (b.repr ⟨w, hw⟩ 0) • v₀ := congrArg Subtype.val hw_eq.symm
      rw [hw_val]
      exact Submodule.smul_mem W _ (Submodule.subset_span ⟨0, rfl⟩)
    exact ⟨W, hVW, by simpa [W] using finrank_span_eq_card hli⟩
  · exact ⟨V, le_rfl, hdim⟩
  · omega

/-- If a finite configuration in $\mathbb{K}^3$ over a characteristic-zero field is coplanar and
satisfies the $l/(n+1)$- and $c/(2n+1)$-conditions, it embeds affinely from an injective planar
configuration $y : \iota \to (\mathrm{Fin}\,2 \to \mathbb{K})$ satisfying both conditions whose
$n$-solvability lifts back to $\mathbb{K}^3$. -/
theorem exists_coplanar_two_reduction {n : ℕ} {ι K : Type*} [Fintype ι]
    [Field K] [CharZero K] (m : ι → ℕ) (x : ι → (Fin 3 → K)) (hx : Function.Injective x)
    (hcop : Coplanar K (Set.range x)) (hline : SatisfiesLineCond 3 n m x)
    (hconic : SatisfiesConicCond 3 n m x) :
    ∃ y : ι → (Fin 2 → K),
      Function.Injective y ∧ SatisfiesLineCond 2 n m y ∧ SatisfiesConicCond 2 n m y ∧
      (IsNSolvable 2 n m y → IsNSolvable 3 n m x) := by
  classical
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    obtain ⟨W, hVW, hW2⟩ :=
      exists_submodule_le_finrank_two (vectorSpan K (Set.range x)) hcop.finrank_le_two
    let H : AffineSubspace K (Fin 3 → K) := AffineSubspace.mk' (x i₀) W
    have hH_dir : Module.finrank K H.direction = 2 := by
      rwa [AffineSubspace.direction_mk']
    obtain ⟨e, he_H⟩ :=
      exists_affineEquiv_plane_coordTwo_zero H hH_dir ⟨x i₀, AffineSubspace.self_mem_mk' _ _⟩
    have hx_H (i : ι) : x i ∈ H := by
      rw [AffineSubspace.mem_mk']
      exact hVW (vsub_mem_vectorSpan K ⟨i, rfl⟩ ⟨i₀, rfl⟩)
    have hz2 (i : ι) : (e.symm (x i)) 2 = 0 := (he_H (x i)).mp (hx_H i)
    let y : ι → (Fin 2 → K) := fun i u ↦ (e.symm (x i)) u.castSucc
    have hins (i : ι) : Fin.insertNth (2 : Fin 3) (0 : K) (y i) = e.symm (x i) := by
      ext r; fin_cases r
      · rfl
      · rfl
      · simpa using (hz2 i).symm
    let ins_lin : (Fin 2 → K) →ₗ[K] (Fin 3 → K) :=
      { toFun := fun u ↦ Fin.insertNth (2 : Fin 3) 0 u
        map_add' := fun a b ↦ by
          ext r; refine Fin.succAboveCases (2 : Fin 3) ?_ (fun _ ↦ ?_) r <;> simp
        map_smul' := fun c a ↦ by
          ext r; refine Fin.succAboveCases (2 : Fin 3) ?_ (fun _ ↦ ?_) r <;> simp }
    let φ : (Fin 2 → K) →ᵃ[K] (Fin 3 → K) := e.toAffineMap.comp ins_lin.toAffineMap
    have hφ_inj : Function.Injective φ := e.injective.comp fun u v huv ↦ by
      ext j; fin_cases j
      · exact congrFun huv 0
      · exact congrFun huv 1
    have hφ_y (i : ι) : φ (y i) = x i := by
      change e (Fin.insertNth (2 : Fin 3) 0 (y i)) = x i
      rw [hins i, e.apply_symm_apply]
    have hy_inj : Function.Injective y := fun i j hij ↦
      hx (by rw [← hφ_y i, ← hφ_y j, hij])
    have hline_y : SatisfiesLineCond 2 n m y := by
      intro L₀ hL₀
      let L : AffineSubspace K (Fin 3 → K) := L₀.map φ
      have hφ_lin_inj : Function.Injective φ.linear := fun u v huv ↦ hφ_inj (by
        have h1 := φ.map_vadd 0 u
        have h2 := φ.map_vadd 0 v
        simp only [vadd_eq_add, add_zero] at h1 h2
        rw [h1, h2, huv])
      have hL_dim : Module.finrank K L.direction = 1 := by
        rw [AffineSubspace.map_direction]
        exact
          ((Submodule.equivMapOfInjective φ.linear hφ_lin_inj L₀.direction).symm.finrank_eq).trans
            hL₀
      have hcnt : affineSubspaceCount m y L₀ = affineSubspaceCount m x L := by
        rw [affineSubspaceCount_def, affineSubspaceCount_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have heqv : y i ∈ L₀ ↔ x i ∈ L := by
          simp only [L, AffineSubspace.mem_map]
          exact ⟨fun hy ↦ ⟨y i, hy, hφ_y i⟩, fun ⟨u, hu, hux⟩ ↦ by
            rwa [hφ_inj (hux.trans (hφ_y i).symm)] at hu⟩
        simp [heqv]
      rw [hcnt]
      exact hline L hL_dim
    have hconic_y : SatisfiesConicCond 2 n m y := by
      rw [satisfiesConicCond_two_iff]
      intro β hβ
      have hcnt : curveCount m y β = planeCurveCount m x φ β := by
        rw [curveCount_def, planeCurveCount_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have heqv : eval (y i) β = 0 ↔ OnPlaneCurve φ β (x i) :=
          ⟨fun hev ↦ ⟨y i, hφ_y i, hev⟩, fun ⟨u, hux, hev⟩ ↦ by
            rwa [← hφ_inj (hux.trans (hφ_y i).symm)]⟩
        simp [heqv]
      rw [hcnt]
      exact hconic φ hφ_inj β hβ
    refine ⟨y, hy_inj, hline_y, hconic_y, fun hsol_y ↦ ?_⟩
    have hsol_ins : IsNSolvable 3 n m (fun i ↦ Fin.insertNth (2 : Fin 3) 0 (y i)) :=
      isNSolvable_insertNth_zero (by norm_num : 1 ≤ 2) (2 : Fin 3) m y hsol_y
    have hfun_eq : (fun i ↦ Fin.insertNth (2 : Fin 3) (0 : K) (y i)) = e.symm ∘ x :=
      funext hins
    rw [hfun_eq] at hsol_ins
    exact (isNSolvable_affineEquiv e.symm m x).mp hsol_ins
  · refine ⟨fun i ↦ (hne ⟨i⟩).elim, fun i ↦ (hne ⟨i⟩).elim, ?_, ?_, ?_⟩
    · intro L _
      rw [affineSubspaceCount_def, Finset.sum_eq_zero fun i _ ↦ (hne ⟨i⟩).elim]
      exact Nat.zero_le _
    · intro φ _ β _
      rw [planeCurveCount_def, Finset.sum_eq_zero fun i _ ↦ (hne ⟨i⟩).elim]
      exact Nat.zero_le _
    · intro _ Λ
      exact ⟨0, funext fun p ↦ (hne ⟨p.1⟩).elim⟩

private lemma isNSolvable_three_of_coordTwo_horace {n : ℕ} (hn : 1 ≤ n) {ι K : Type*} [Finite ι]
    [Field K] [CharZero K] [DecidableEq K] (m : ι → ℕ) (z : ι → (Fin 3 → K))
    (hsol_H : IsNSolvable 2 n (fun i : {i : ι // z i 2 = 0} ↦ m i.1)
      (fun i : {i : ι // z i 2 = 0} ↦ fun u : Fin 2 ↦ z i.1 u.castSucc))
    (hsol_res : IsNSolvable 3 (n - 1) (fun i ↦ if z i 2 = 0 then m i - 1 else m i) z) :
    IsNSolvable 3 n m z := by
  classical
  have := Fintype.ofFinite ι
  let ι_H := {i : ι // z i 2 = 0}
  let m_H : ι_H → ℕ := fun i ↦ m i.1
  let y_H : ι_H → (Fin 2 → K) := fun i u ↦ z i.1 u.castSucc
  let m' : ι → ℕ := fun i ↦ if z i 2 = 0 then m i - 1 else m i
  let K_tot := LinearMap.ker (hermiteEvalMap 3 n m z)
  let K_H := LinearMap.ker (hermiteEvalMap 2 n m_H y_H)
  let K' := LinearMap.ker (hermiteEvalMap 3 (n - 1) m' z)
  have hres_deg (p : restrictTotalDegree (Fin 3) K n) :
      coordSubst (2 : Fin 3) 0 p.1 ∈ restrictTotalDegree (Fin 2) K n := by
    rw [coordSubst_def]
    refine aeval_mem_restrictTotalDegree (fun r ↦ ?_) p.2
    refine Fin.succAboveCases (2 : Fin 3) ?_ (fun _ ↦ ?_) r
    · simp
    · simp [totalDegree_X]
  have hres_ker (p : K_tot) :
      (⟨coordSubst (2 : Fin 3) 0 p.1.1, hres_deg p.1⟩ : restrictTotalDegree (Fin 2) K n) ∈ K_H := by
    rw [LinearMap.mem_ker]
    ext ⟨i, β, hβ⟩
    rw [hermiteEvalMap_apply, Pi.zero_apply]
    dsimp only
    refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ β hβ
    have hp_ord : (m i.1 : ℕ∞) ≤ p.1.1.orderAt (z i.1) :=
      forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp fun α hα ↦ by
        have := congr_fun (LinearMap.mem_ker.mp p.2) ⟨i.1, α, hα⟩
        simpa [hermiteEvalMap_apply] using this
    let ins : Fin 3 → MvPolynomial (Fin 2) K :=
      Fin.insertNth (2 : Fin 3) (C (0 : K)) (X : Fin 2 → MvPolynomial (Fin 2) K)
    have hpt : (fun r : Fin 3 ↦ eval (y_H i) (ins r)) = z i.1 := by
      ext r
      refine Fin.succAboveCases (2 : Fin 3) ?_ (fun u ↦ ?_) r
      · simpa [ins] using (i.2).symm
      · dsimp only [ins]
        rw [Fin.insertNth_apply_succAbove, eval_X]
        have hsu : (2 : Fin 3).succAbove u = u.castSucc := congrFun Fin.succAbove_last u
        simp [hsu, y_H]
    refine hp_ord.trans ?_
    calc
      p.1.1.orderAt (z i.1) = p.1.1.orderAt (fun r ↦ eval (y_H i) (ins r)) := by rw [hpt]
      _ ≤ (coordSubst (2 : Fin 3) 0 p.1.1).orderAt (y_H i) := by
        rw [coordSubst_def]
        exact orderAt_le_orderAt_aeval ins (y_H i) p.1.1
  let Ψ : K_tot →ₗ[K] K_H :=
    { toFun := fun p ↦ ⟨⟨coordSubst (2 : Fin 3) 0 p.1.1, hres_deg p.1⟩, hres_ker p⟩
      map_add' := fun p₁ p₂ ↦ Subtype.ext (Subtype.ext (map_add _ _ _))
      map_smul' := fun c p ↦ Subtype.ext (Subtype.ext (by simp [smul_eq_C_mul])) }
  have hmul_deg (q : K') : X (2 : Fin 3) * q.1.1 ∈ restrictTotalDegree (Fin 3) K n := by
    rw [mem_restrictTotalDegree]
    have hq_le : q.1.1.totalDegree ≤ n - 1 := (mem_restrictTotalDegree _ _ _).mp q.1.2
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  have hmul_tot (q : K') :
      (⟨X (2 : Fin 3) * q.1.1, hmul_deg q⟩ : restrictTotalDegree (Fin 3) K n) ∈ K_tot := by
    rw [LinearMap.mem_ker]
    ext ⟨i, α, hα⟩
    rw [hermiteEvalMap_apply, Pi.zero_apply]
    refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ α hα
    change (m i : ℕ∞) ≤ (X (2 : Fin 3) * q.1.1).orderAt (z i)
    have hq_ord : (m' i : ℕ∞) ≤ q.1.1.orderAt (z i) :=
      forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp fun γ hγ ↦ by
        have := congr_fun (LinearMap.mem_ker.mp q.2) ⟨i, γ, hγ⟩
        simpa [hermiteEvalMap_apply] using this
    by_cases hz : z i 2 = 0
    · have hX_ord : (X (2 : Fin 3) : MvPolynomial (Fin 3) K).orderAt (z i) = 1 := by
        have hX_eq : (X (2 : Fin 3) : MvPolynomial (Fin 3) K) = X 2 - C (z i 2) := by simp [hz]
        rw [hX_eq]
        exact orderAt_X_sub_C (z i) 2
      have hm_le : (m i : ℕ∞) ≤ 1 + (m' i : ℕ∞) := by
        simp only [m', hz, ↓reduceIte]
        rcases m i with _ | d
        · simp
        · norm_cast; omega
      rw [orderAt_mul, hX_ord]
      exact hm_le.trans (add_le_add le_rfl hq_ord)
    · have hm'_eq : m' i = m i := by simp [m', hz]
      rw [orderAt_mul, ← hm'_eq]
      exact hq_ord.trans le_add_self
  have hmul_ker_Ψ (q : K') :
      (⟨⟨X (2 : Fin 3) * q.1.1, hmul_deg q⟩, hmul_tot q⟩ : K_tot) ∈ LinearMap.ker Ψ := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext; apply Subtype.ext
    change coordSubst (2 : Fin 3) 0 (X (2 : Fin 3) * q.1.1) = 0
    simp
  let Φ : K' →ₗ[K] LinearMap.ker Ψ :=
    { toFun := fun q ↦ ⟨⟨⟨X (2 : Fin 3) * q.1.1, hmul_deg q⟩, hmul_tot q⟩, hmul_ker_Ψ q⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (Subtype.ext (Subtype.ext (mul_add _ _ _)))
      map_smul' := fun c q ↦
        Subtype.ext (Subtype.ext (Subtype.ext (by simp [smul_eq_C_mul]; ring))) }
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      have hmul0 : X (2 : Fin 3) * q.1.1 = 0 :=
        congrArg (fun u : LinearMap.ker Ψ ↦ u.1.1.1) hq
      exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp hmul0).resolve_left (X_ne_zero 2)))
    · intro p
      have hcs0 : coordSubst (2 : Fin 3) 0 p.1.1.1 = 0 :=
        congrArg (fun u : K_H ↦ u.1.1) (LinearMap.mem_ker.mp p.2)
      have hdvd : (X (2 : Fin 3) - C (0 : K)) ∣ p.1.1.1 :=
        (coordSubst_eq_zero_iff_X_sub_C_dvd (2 : Fin 3) 0 p.1.1.1).mp hcs0
      rw [C_0, sub_zero] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hq_deg : q ∈ restrictTotalDegree (Fin 3) K (n - 1) := by
        rw [mem_restrictTotalDegree]
        by_cases hq0 : q = 0
        · simp [hq0]
        · have hp_le : p.1.1.1.totalDegree ≤ n := (mem_restrictTotalDegree _ _ _).mp p.1.1.2
          rw [hq, totalDegree_mul_of_isDomain (X_ne_zero 2) hq0, totalDegree_X] at hp_le
          omega
      have hq_ker : (⟨q, hq_deg⟩ : restrictTotalDegree (Fin 3) K (n - 1)) ∈ K' := by
        rw [LinearMap.mem_ker]
        ext ⟨i, γ, hγ⟩
        rw [hermiteEvalMap_apply, Pi.zero_apply]
        dsimp only
        refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ γ hγ
        have hp_ord : (m i : ℕ∞) ≤ p.1.1.1.orderAt (z i) :=
          forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp fun α hα ↦ by
            have := congr_fun (LinearMap.mem_ker.mp p.1.2) ⟨i, α, hα⟩
            simpa [hermiteEvalMap_apply] using this
        rw [hq, orderAt_mul] at hp_ord
        by_cases hz : z i 2 = 0
        · have hX_ord : (X (2 : Fin 3) : MvPolynomial (Fin 3) K).orderAt (z i) = 1 := by
            have hX_eq : (X (2 : Fin 3) : MvPolynomial (Fin 3) K) = X 2 - C (z i 2) := by
              simp [hz]
            rw [hX_eq]
            exact orderAt_X_sub_C (z i) 2
          rw [hX_ord] at hp_ord
          simp only [m', hz, ↓reduceIte]
          rcases hmi : m i with _ | d
          · simp
          · rw [hmi] at hp_ord
            simp only [Nat.add_sub_cancel]
            have h1 : (1 : ℕ∞) + d ≤ 1 + q.orderAt (z i) := by simpa [add_comm] using hp_ord
            exact (WithTop.add_le_add_iff_left (by simp : (1 : ℕ∞) ≠ ⊤)).mp h1
        · have hX0 : (X (2 : Fin 3) : MvPolynomial (Fin 3) K).orderAt (z i) = 0 :=
            orderAt_eq_zero_iff.mpr (by simpa using hz)
          rw [hX0, zero_add] at hp_ord
          simpa [m', hz] using hp_ord
      refine ⟨⟨⟨q, hq_deg⟩, hq_ker⟩, ?_⟩
      exact Subtype.ext (Subtype.ext (Subtype.ext hq.symm))
  have hker_Ψ_dim : Module.finrank K (LinearMap.ker Ψ) = Module.finrank K K' :=
    (LinearEquiv.ofBijective Φ hΦ_bij).symm.finrank_eq
  have hrng_Ψ_le : Module.finrank K (LinearMap.range Ψ) ≤ Module.finrank K K_H :=
    Submodule.finrank_le _
  have htot_le : Module.finrank K K_tot ≤ Module.finrank K K_H + Module.finrank K K' := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
    omega
  have hdim_KH : Module.finrank K K_H = (n + 2).choose 2 - schemeCard 2 m_H :=
    finrank_ker_hermiteEvalMap m_H y_H hsol_H
  have hdim_K' : Module.finrank K K' = (n - 1 + 3).choose 3 - schemeCard 3 m' :=
    finrank_ker_hermiteEvalMap m' z hsol_res
  have hcard_H_le : schemeCard 2 m_H ≤ (n + 2).choose 2 :=
    schemeCard_le_of_isNSolvable m_H y_H hsol_H
  have hcard_res_le : schemeCard 3 m' ≤ (n - 1 + 3).choose 3 :=
    schemeCard_le_of_isNSolvable m' z hsol_res
  have hcard_split : schemeCard 3 m = schemeCard 3 m' + schemeCard 2 m_H := by
    have hH_sum : schemeCard 2 m_H =
        ∑ i : ι, if z i 2 = 0 then pointParamCount 2 (m i) else 0 := by
      rw [schemeCard_def, ← Finset.sum_filter (p := fun i : ι ↦ z i 2 = 0),
        ← Finset.sum_coe_sort (Finset.univ.filter fun i : ι ↦ z i 2 = 0)]
      exact Fintype.sum_equiv
        { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
    rw [schemeCard_def, schemeCard_def, hH_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [m']
    split_ifs with hz
    · rcases m i with _ | d
      · simp
      · simpa using pointParamCount_succ_sub_self 3 d (by norm_num)
    · simp
  have hchoose_split : (n + 3).choose 3 = (n + 2).choose 2 + (n - 1 + 3).choose 3 := by
    have hn_eq : n - 1 + 3 = n + 2 := by omega
    rw [hn_eq, show n + 3 = (n + 2) + 1 by omega]
    exact Nat.choose_succ_succ (n + 2) 2
  have hrk_main := LinearMap.finrank_range_add_finrank_ker (hermiteEvalMap 3 n m z)
  rw [finrank_restrictTotalDegree_fin] at hrk_main
  have hrng_le : Module.finrank K (LinearMap.range (hermiteEvalMap 3 n m z)) ≤
      Module.finrank K (Param 3 m → K) := Submodule.finrank_le _
  have hparam_dim : Module.finrank K (Param 3 m → K) = schemeCard 3 m := by
    rw [Module.finrank_fintype_fun_eq_card, card_param]
  have hrng_eq : Module.finrank K (LinearMap.range (hermiteEvalMap 3 n m z)) =
      Module.finrank K (Param 3 m → K) := by
    change Module.finrank K (LinearMap.range (hermiteEvalMap 3 n m z)) + Module.finrank K K_tot =
      (n + 3).choose 3 at hrk_main
    omega
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrng_eq)

private lemma three_2n2_scheme_bounds {s n : ℕ} {K : Type*} [Field K]
    (m : Fin s → ℕ) (hpos : ∀ i, 1 ≤ m i) (hm : Antitone m)
    (hle : schemeCard 2 m ≤ (n + 2).choose 2) (hsum : ∑ i, m i = 2 * n + 2)
    (x : Fin s → (Fin 3 → K)) (hline : SatisfiesLineCond 3 n m x) :
    2 ≤ s ∧ 2 ≤ n ∧ ∀ i : Fin s, m i ≤ n - 1 := by
  classical
  have hs2 : 2 ≤ s := by
    by_contra hlt2
    rcases eq_or_ne s 0 with rfl | hs_ne0
    · simp at hsum
    · have hs0 : 0 < s := by omega
      obtain ⟨L, hL, ha, _⟩ :=
        exists_affineSubspace_line_through_two (by norm_num : 1 ≤ 3) (x ⟨0, hs0⟩) (x ⟨0, hs0⟩)
      have hcnt := hline L hL
      rw [affineSubspaceCount_def] at hcnt
      have huniv : (Finset.univ : Finset (Fin s)) = {⟨0, hs0⟩} := by
        ext i; simp [Fin.ext_iff]; omega
      have hsum_cnt : (∑ i : Fin s, if x i ∈ L then m i else 0) = m ⟨0, hs0⟩ := by
        simp [huniv, ha]
      have hsum_m : ∑ i : Fin s, m i = m ⟨0, hs0⟩ := by simp [huniv]
      omega
  have hs0 : 0 < s := by omega
  have hs1 : 1 < s := by omega
  have hm01 : m ⟨0, hs0⟩ + m ⟨1, hs1⟩ ≤ n + 1 := by
    obtain ⟨L, hL, ha, hb⟩ :=
      exists_affineSubspace_line_through_two (by norm_num : 1 ≤ 3) (x ⟨0, hs0⟩) (x ⟨1, hs1⟩)
    have hcnt := hline L hL
    rw [affineSubspaceCount_def] at hcnt
    have hs01 : ({⟨0, hs0⟩, ⟨1, hs1⟩} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
    have hsub := Finset.sum_le_sum_of_subset (f := fun i ↦ if x i ∈ L then m i else 0) hs01
    rw [Finset.sum_pair (by intro h; have := Fin.ext_iff.mp h; simp at this)] at hsub
    have hpair : m ⟨0, hs0⟩ + m ⟨1, hs1⟩ ≤ ∑ i : Fin s, if x i ∈ L then m i else 0 := by
      simpa [ha, hb] using hsub
    omega
  have hn2 : 2 ≤ n := by
    by_contra hltn2
    rcases hn_eq : n with _ | _ | _
    · have := hpos ⟨0, hs0⟩; have := hpos ⟨1, hs1⟩; omega
    · have hm_one : ∀ i : Fin s, m i = 1 := fun i ↦ by
        have hle0 := hm (show (⟨0, hs0⟩ : Fin s) ≤ i from Nat.zero_le i.1)
        have := hpos i; have := hpos ⟨1, hs1⟩; omega
      have hs_eq : s = 4 := by
        have hsum4 : ∑ _ : Fin s, (1 : ℕ) = 4 := by simpa [hm_one, hn_eq] using hsum
        simpa using hsum4
      have hcard4 : schemeCard 2 m = 4 := by simp [schemeCard_def, hm_one, hs_eq]
      have hchoose1 : (n + 2).choose 2 = 3 := by rw [hn_eq]; decide
      omega
    · omega
  have hm0_le : m ⟨0, hs0⟩ ≤ n - 1 := by
    by_contra hgt
    have := hpos ⟨1, hs1⟩
    have hm0_eq : m ⟨0, hs0⟩ = n := by omega
    have htail_one : ∀ i : Fin s, 1 ≤ i.1 → m i = 1 := fun i hi1 ↦ by
      have hle1 := hm (by omega : (⟨1, hs1⟩ : Fin s) ≤ i)
      have := hpos i; omega
    have hsplit : ∑ i : Fin s, m i = m ⟨0, hs0⟩ + ∑ i ∈ Finset.univ.erase ⟨0, hs0⟩, m i :=
      (Finset.add_sum_erase Finset.univ m (Finset.mem_univ ⟨0, hs0⟩)).symm
    have herase_sum : ∑ i ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), m i = s - 1 := by
      have hconst : ∑ i ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), m i =
          ∑ _ ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), (1 : ℕ) :=
        Finset.sum_congr rfl fun i hi ↦ htail_one i (by
          have hne : i.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
          omega)
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hs_eq : s = n + 3 := by omega
    have hcard_split : schemeCard 2 m =
        pointParamCount 2 (m ⟨0, hs0⟩) +
          ∑ i ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), pointParamCount 2 (m i) := by
      rw [schemeCard_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hs0⟩)]
    have herase_card :
        ∑ i ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), pointParamCount 2 (m i) = n + 2 := by
      have hconst : ∑ i ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), pointParamCount 2 (m i) =
          ∑ _ ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), (1 : ℕ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have h1 := htail_one i (by
            have hne : i.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
            omega)
          simp [h1]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    rw [hcard_split, hm0_eq, herase_card, pointParamCount_two, ← tri_eq_choose, tri_succ] at hle
    omega
  exact ⟨hs2, hn2, fun i ↦ (hm (show (⟨0, hs0⟩ : Fin s) ≤ i from Nat.zero_le i.1)).trans hm0_le⟩

private lemma collinear_pair_three {K : Type*} [Field K] (p q : Fin 3 → K) :
    Collinear K ({p, q} : Set (Fin 3 → K)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q -ᵥ p, fun z hz ↦ ?_⟩
  rcases hz with rfl | hzq
  · exact ⟨0, by simp⟩
  · rw [Set.mem_singleton_iff.mp hzq]
    exact ⟨1, by simp⟩

private lemma exists_triple_not_collinear_three {K : Type*} [Field K]
    {S : Set (Fin 3 → K)} (hnc : ¬ Collinear K S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ¬ Collinear K ({a, b, c} : Set (Fin 3 → K)) := by
  by_contra hall
  push Not at hall
  apply hnc
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact collinear_empty K (Fin 3 → K)
  · by_cases hsingle : ∀ p ∈ S, p = p₀
    · exact (collinear_singleton K p₀).subset fun p hp ↦ Set.mem_singleton_iff.mpr (hsingle p hp)
    · push Not at hsingle
      obtain ⟨p₁, hp₁, hp₁₀⟩ := hsingle
      have hsub : S ⊆ (line[K, p₀, p₁] : Set (Fin 3 → K)) := fun p hp ↦
        (hall p₀ hp₀ p₁ hp₁ p hp).mem_affineSpan_of_mem_of_ne
          (Set.mem_insert p₀ _) (Set.mem_insert_of_mem _ (Set.mem_insert p₁ _))
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton p))) hp₁₀.symm
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p₀, p₁ -ᵥ p₀, fun p hp ↦ ?_⟩
      have hp' : p -ᵥ p₀ ∈ (line[K, p₀, p₁]).direction :=
        AffineSubspace.vsub_mem_direction (hsub hp) (left_mem_affineSpan_pair K p₀ p₁)
      rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hp'
      obtain ⟨r, hr⟩ := hp'
      refine ⟨-r, ?_⟩
      rw [vadd_eq_add, vsub_eq_sub, neg_smul, ← smul_neg, neg_sub, ← vsub_eq_sub p₀ p₁, hr,
        vsub_eq_sub, sub_add_cancel]

private lemma plane_props_of_triple_not_collinear {s : ℕ} {K : Type*} [Field K]
    (x : Fin s → (Fin 3 → K)) (hncop : ¬ Coplanar K (Set.range x))
    (i₁ i₂ i₃ : Fin s) (habc : ¬ Collinear K ({x i₁, x i₂, x i₃} : Set (Fin 3 → K))) :
    Module.finrank K (affineSpan K ({x i₁, x i₂, x i₃} : Set (Fin 3 → K))).direction = 2 ∧
      ((affineSpan K ({x i₁, x i₂, x i₃} : Set (Fin 3 → K)) : Set (Fin 3 → K))).Nonempty ∧
      (∃ i_out : Fin s, x i_out ∉ affineSpan K ({x i₁, x i₂, x i₃} : Set (Fin 3 → K))) ∧
      3 ≤ ∑ i : Fin s,
        affineSubspaceDelta x (affineSpan K ({x i₁, x i₂, x i₃} : Set (Fin 3 → K))) i := by
  classical
  let H := affineSpan K ({x i₁, x i₂, x i₃} : Set (Fin 3 → K))
  have hind := affineIndependent_iff_not_collinear_set.mpr habc
  rw [affineIndependent_iff_linearIndependent_vsub K _ (0 : Fin 3)] at hind
  let idx : Fin 2 → {j : Fin 3 // j ≠ 0} := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
  have hli : LinearIndependent K ![x i₂ - x i₁, x i₃ - x i₁] := by
    convert hind.comp idx (fun a b h ↦ Fin.succ_inj.mp (congrArg Subtype.val h)) using 1
    ext j r; fin_cases j <;> rfl
  have hvec_eq : vectorSpan K ({x i₁, x i₂, x i₃} : Set (Fin 3 → K)) =
      Submodule.span K (Set.range ![x i₂ - x i₁, x i₃ - x i₁]) := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨p, hp, q, hq, rfl⟩
      have hp_mem : p - x i₁ ∈ Submodule.span K (Set.range ![x i₂ - x i₁, x i₃ - x i₁]) := by
        rcases hp with rfl | rfl | hp3
        · simp
        · exact Submodule.subset_span ⟨0, rfl⟩
        · rw [Set.mem_singleton_iff.mp hp3]; exact Submodule.subset_span ⟨1, rfl⟩
      have hq_mem : q - x i₁ ∈ Submodule.span K (Set.range ![x i₂ - x i₁, x i₃ - x i₁]) := by
        rcases hq with rfl | rfl | hq3
        · simp
        · exact Submodule.subset_span ⟨0, rfl⟩
        · rw [Set.mem_singleton_iff.mp hq3]; exact Submodule.subset_span ⟨1, rfl⟩
      change p -ᵥ q ∈ _
      rw [show p -ᵥ q = (p - x i₁) - (q - x i₁) by simp [vsub_eq_sub]]
      exact Submodule.sub_mem _ hp_mem hq_mem
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact vsub_mem_vectorSpan K (by simp) (by simp)
      · exact vsub_mem_vectorSpan K (by simp) (by simp)
  have hdim : Module.finrank K H.direction = 2 := by
    rw [direction_affineSpan, hvec_eq]
    simpa using finrank_span_eq_card hli
  have hne : (H : Set (Fin 3 → K)).Nonempty := ⟨x i₁, subset_affineSpan K _ (by simp)⟩
  have hout : ∃ i_out : Fin s, x i_out ∉ H := by
    by_contra hall
    push Not at hall
    apply hncop
    rw [Coplanar]
    have hdir : vectorSpan K (Set.range x) ≤ H.direction := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact AffineSubspace.vsub_mem_direction (hall a) (hall b)
    calc
      Module.rank K (vectorSpan K (Set.range x)) ≤ Module.rank K H.direction :=
        Submodule.rank_mono hdir
      _ = (Module.finrank K H.direction : Cardinal) := (Module.finrank_eq_rank K _).symm
      _ ≤ 2 := by rw [hdim]; norm_num
  have h12 : i₁ ≠ i₂ := fun h ↦ habc (by
    subst h
    refine (collinear_pair_three (x i₁) (x i₃)).subset ?_
    rintro _ (rfl | rfl | hp) <;> simp_all)
  have h13 : i₁ ≠ i₃ := fun h ↦ habc (by
    subst h
    refine (collinear_pair_three (x i₁) (x i₂)).subset ?_
    rintro _ (rfl | rfl | hp) <;> simp_all)
  have h23 : i₂ ≠ i₃ := fun h ↦ habc (by
    subst h
    refine (collinear_pair_three (x i₁) (x i₂)).subset ?_
    rintro _ (rfl | rfl | hp) <;> simp_all)
  have hcard3 : 3 ≤ ∑ i : Fin s, affineSubspaceDelta x H i := by
    have hsub : ({i₁, i₂, i₃} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := affineSubspaceDelta x H) hsub
    have h1H : x i₁ ∈ H := subset_affineSpan K _ (by simp)
    have h2H : x i₂ ∈ H := subset_affineSpan K _ (by simp)
    have h3H : x i₃ ∈ H := subset_affineSpan K _ (by simp)
    have hx1 : affineSubspaceDelta x H i₁ = 1 := by simp [affineSubspaceDelta_def, h1H]
    have hx2 : affineSubspaceDelta x H i₂ = 1 := by simp [affineSubspaceDelta_def, h2H]
    have hx3 : affineSubspaceDelta x H i₃ = 1 := by simp [affineSubspaceDelta_def, h3H]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton, hx1, hx2, hx3] at hle
    exact hle
  exact ⟨hdim, hne, hout, hcard3⟩

private lemma exists_horace_plane_three {s n : ℕ} (hn2 : 2 ≤ n) {K : Type*} [Field K]
    (m : Fin s → ℕ) (hpos : ∀ i, 1 ≤ m i) (hsum : ∑ i, m i = 2 * n + 2)
    (hm_max : ∀ i : Fin s, m i ≤ n - 1) (x : Fin s → (Fin 3 → K)) (hx : Function.Injective x)
    (hline : SatisfiesLineCond 3 n m x) (hncop : ¬ Coplanar K (Set.range x)) :
    ∃ H : AffineSubspace K (Fin 3 → K),
      Module.finrank K H.direction = 2 ∧
      (H : Set (Fin 3 → K)).Nonempty ∧
      (∃ i_out : Fin s, x i_out ∉ H) ∧
      3 ≤ ∑ i : Fin s, affineSubspaceDelta x H i ∧
      SatisfiesLineCond 3 (n - 1) (fun i ↦ m i - affineSubspaceDelta x H i) x := by
  classical
  by_cases hex_max : ∃ L₀ : AffineSubspace K (Fin 3 → K),
      Module.finrank K L₀.direction = 1 ∧ affineSubspaceCount m x L₀ = n + 1
  · obtain ⟨L₀, hL₀_dim, hL₀_cnt⟩ := hex_max
    let S₀ := Finset.univ.filter fun i : Fin s ↦ x i ∈ L₀
    have hS₀_ge2 : 2 ≤ S₀.card := by
      by_contra hlt2
      have hle1 : S₀.card ≤ 1 := by omega
      have hcnt_le : affineSubspaceCount m x L₀ ≤ (n - 1) * S₀.card := by
        rw [affineSubspaceCount_def, ← Finset.sum_filter]
        calc
          (∑ i ∈ S₀, m i) ≤ ∑ _ ∈ S₀, (n - 1) := Finset.sum_le_sum fun i _ ↦ hm_max i
          _ = (n - 1) * S₀.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hmul1 : (n - 1) * S₀.card ≤ (n - 1) * 1 := Nat.mul_le_mul_left _ hle1
      omega
    obtain ⟨U₀, hU₀_sub, hU₀2⟩ := Finset.exists_subset_card_eq hS₀_ge2
    obtain ⟨i₁, i₂, hi₁₂, hU₀_eq⟩ := Finset.card_eq_two.mp hU₀2
    rw [hU₀_eq] at hU₀_sub
    have hx₁_L₀ : x i₁ ∈ L₀ := (Finset.mem_filter.mp (hU₀_sub (by simp))).2
    have hx₂_L₀ : x i₂ ∈ L₀ := (Finset.mem_filter.mp (hU₀_sub (by simp))).2
    have hline_le_L₀ : line[K, x i₁, x i₂] ≤ L₀ := by
      rw [affineSpan_le]
      rintro _ (rfl | hp)
      · exact hx₁_L₀
      · rw [Set.mem_singleton_iff.mp hp]; exact hx₂_L₀
    have hL₀_eq : line[K, x i₁, x i₂] = L₀ := by
      have hdir_span : Module.finrank K (line[K, x i₁, x i₂]).direction = 1 := by
        rw [direction_affineSpan, vectorSpan_pair,
          finrank_span_singleton (vsub_ne_zero.mpr (hx.ne hi₁₂))]
      exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
        (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hline_le_L₀)
          (hdir_span.trans hL₀_dim.symm))
        ⟨x i₁, left_mem_affineSpan_pair K _ _⟩ hline_le_L₀
    have hex_i₃ : ∃ i₃ : Fin s, x i₃ ∉ L₀ := by
      by_contra hall
      push Not at hall
      have hcnt_all : affineSubspaceCount m x L₀ = ∑ i, m i := by
        rw [affineSubspaceCount_def]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [hall i]
      omega
    obtain ⟨i₃, hi₃_not⟩ := hex_i₃
    have habc : ¬ Collinear K ({x i₁, x i₂, x i₃} : Set (Fin 3 → K)) := fun hcol ↦
      hi₃_not (hL₀_eq ▸ hcol.mem_affineSpan_of_mem_of_ne
        (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (hx.ne hi₁₂))
    let H := affineSpan K ({x i₁, x i₂, x i₃} : Set (Fin 3 → K))
    obtain ⟨hdim, hne, hout, hcard3⟩ := plane_props_of_triple_not_collinear x hncop i₁ i₂ i₃ habc
    have hL₀_le_H : L₀ ≤ H := by
      rw [← hL₀_eq]
      exact affineSpan_mono K (by intro z hz; rcases hz with rfl | hz <;> simp_all)
    refine ⟨H, hdim, hne, hout, hcard3, fun L hL ↦ ?_⟩
    let m' : Fin s → ℕ := fun i ↦ m i - affineSubspaceDelta x H i
    by_contra hgt
    change ¬ affineSubspaceCount m' x L ≤ n - 1 + 1 at hgt
    have hge_n1 : n + 1 ≤ affineSubspaceCount m' x L := by omega
    have hmono : affineSubspaceCount m' x L ≤ affineSubspaceCount m x L := by
      rw [affineSubspaceCount_def, affineSubspaceCount_def]
      refine Finset.sum_le_sum fun i _ ↦ by dsimp only [m']; split_ifs <;> omega
    have hL_le := hline L hL
    have hL_cnt : affineSubspaceCount m x L = n + 1 := by omega
    have hdisj_LH : ∀ i : Fin s, x i ∈ L → x i ∉ H := fun i hiL hiH ↦ by
      have hstrict : affineSubspaceCount m' x L < affineSubspaceCount m x L := by
        rw [affineSubspaceCount_def, affineSubspaceCount_def]
        refine Finset.sum_lt_sum (fun j _ ↦ by dsimp only [m']; split_ifs <;> omega)
          ⟨i, Finset.mem_univ i, ?_⟩
        have := hpos i
        simp only [hiL, ↓reduceIte, m', affineSubspaceDelta_def, hiH]
        omega
      omega
    have hx₃_H : x i₃ ∈ H := subset_affineSpan K _ (by simp)
    have hpt_sum :
        (∑ i : Fin s, if x i ∈ L₀ then m i else 0) +
          (∑ i : Fin s, if i = i₃ then m i else 0) +
          (∑ i : Fin s, if x i ∈ L then m i else 0) ≤ ∑ i : Fin s, m i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases h1 : x i ∈ L₀
      · have hi_ne3 : i ≠ i₃ := fun h ↦ hi₃_not (h ▸ h1)
        have hi_notL : x i ∉ L := fun hL' ↦ hdisj_LH i hL' (hL₀_le_H h1)
        simp [h1, hi_ne3, hi_notL]
      · by_cases h2 : i = i₃
        · subst h2
          have hi_notL : x i ∉ L := fun hL' ↦ hdisj_LH i hL' hx₃_H
          simp [h1, hi_notL]
        · simp only [h1, h2, ↓reduceIte, zero_add]
          split_ifs <;> omega
    have hi₃_sum : (∑ i : Fin s, if i = i₃ then m i else 0) = m i₃ := by simp
    rw [← affineSubspaceCount_def m x L₀, ← affineSubspaceCount_def m x L, hi₃_sum, hL₀_cnt,
      hL_cnt, hsum] at hpt_sum
    have := hpos i₃
    omega
  · have hline_prev : SatisfiesLineCond 3 (n - 1) m x := fun L hL ↦ by
      have hle_n1 := hline L hL
      have hne_n1 : affineSubspaceCount m x L ≠ n + 1 := fun h ↦ hex_max ⟨L, hL, h⟩
      omega
    have hncol : ¬ Collinear K (Set.range x) := fun hc ↦ hncop hc.coplanar
    obtain ⟨_, ⟨i₁, rfl⟩, _, ⟨i₂, rfl⟩, _, ⟨i₃, rfl⟩, habc⟩ :=
      exists_triple_not_collinear_three hncol
    let H := affineSpan K ({x i₁, x i₂, x i₃} : Set (Fin 3 → K))
    obtain ⟨hdim, hne, hout, hcard3⟩ := plane_props_of_triple_not_collinear x hncop i₁ i₂ i₃ habc
    refine ⟨H, hdim, hne, hout, hcard3, fun L hL ↦ ?_⟩
    have hmono : affineSubspaceCount (fun i ↦ m i - affineSubspaceDelta x H i) x L ≤
        affineSubspaceCount m x L := by
      rw [affineSubspaceCount_def, affineSubspaceCount_def]
      refine Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
    exact hmono.trans (hline_prev L hL)

/-- **Planar Horace $n$-solvability in $\mathbb{K}^3$ for non-coplanar configurations**: for any
bivariate $(\le)$-scheme with positive non-increasing multiplicities summing to $2n + 2$, if an
injective configuration $x : \mathrm{Fin}\,s \to (\mathrm{Fin}\,3 \to \mathbb{K})$ over a
characteristic-zero field is not coplanar and satisfies the $l/(n+1)$-condition, then
$(\mathcal{N}, \mathcal{X})^3$ is $n$-solvable. -/
theorem isNSolvable_three_of_not_coplanar {s n : ℕ} {K : Type*} [Field K] [CharZero K]
    (m : Fin s → ℕ) (hpos : ∀ i, 1 ≤ m i) (hm : Antitone m)
    (hle : schemeCard 2 m ≤ (n + 2).choose 2) (hsum : ∑ i, m i = 2 * n + 2)
    (x : Fin s → (Fin 3 → K)) (hx : Function.Injective x) (hline : SatisfiesLineCond 3 n m x)
    (hncop : ¬ Coplanar K (Set.range x)) :
    IsNSolvable 3 n m x := by
  classical
  obtain ⟨_, hn2, hm_max⟩ := three_2n2_scheme_bounds m hpos hm hle hsum x hline
  obtain ⟨H, hH_dim, hH_ne, ⟨i_out, hi_out⟩, hH_card3, hline_res_x⟩ :=
    exists_horace_plane_three hn2 m hpos hsum hm_max x hx hline hncop
  obtain ⟨e, he_H⟩ := exists_affineEquiv_plane_coordTwo_zero H hH_dim hH_ne
  let z : Fin s → (Fin 3 → K) := e.symm ∘ x
  have hz_inj : Function.Injective z := e.symm.injective.comp hx
  have hz_iff (i : Fin s) : z i 2 = 0 ↔ x i ∈ H := (he_H (x i)).symm
  rw [← isNSolvable_affineEquiv e.symm m x]
  refine isNSolvable_three_of_coordTwo_horace (by omega : 1 ≤ n) m z ?_ ?_
  · let ι_H := {i : Fin s // z i 2 = 0}
    let m_H : ι_H → ℕ := fun i ↦ m i.1
    let y_H : ι_H → (Fin 2 → K) := fun i u ↦ z i.1 u.castSucc
    have hins (i : ι_H) : Fin.insertNth (2 : Fin 3) (0 : K) (y_H i) = z i.1 := by
      ext r; fin_cases r
      · rfl
      · rfl
      · simpa using (i.2).symm
    let ins_lin : (Fin 2 → K) →ₗ[K] (Fin 3 → K) :=
      { toFun := fun u ↦ Fin.insertNth (2 : Fin 3) 0 u
        map_add' := fun a b ↦ by
          ext r; refine Fin.succAboveCases (2 : Fin 3) ?_ (fun _ ↦ ?_) r <;> simp
        map_smul' := fun c a ↦ by
          ext r; refine Fin.succAboveCases (2 : Fin 3) ?_ (fun _ ↦ ?_) r <;> simp }
    let φ : (Fin 2 → K) →ᵃ[K] (Fin 3 → K) := e.toAffineMap.comp ins_lin.toAffineMap
    have hφ_inj : Function.Injective φ := e.injective.comp fun u v huv ↦ by
      ext j; fin_cases j
      · exact congrFun huv 0
      · exact congrFun huv 1
    have hφ_y (i : ι_H) : φ (y_H i) = x i.1 := by
      change e (Fin.insertNth (2 : Fin 3) 0 (y_H i)) = x i.1
      rw [hins i]
      exact e.apply_symm_apply (x i.1)
    have hy_H_inj : Function.Injective y_H := fun a b hab ↦
      Subtype.ext (hx (by rw [← hφ_y a, ← hφ_y b, hab]))
    have hsum_H : ∑ i : ι_H, m_H i ≤ 2 * n + 1 := by
      have hpart : ∑ i : ι_H, m_H i = ∑ i : Fin s, if z i 2 = 0 then m i else 0 := by
        rw [← Finset.sum_filter (p := fun i : Fin s ↦ z i 2 = 0),
          ← Finset.sum_coe_sort (Finset.univ.filter fun i : Fin s ↦ z i 2 = 0)]
        exact Fintype.sum_equiv
          { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
            invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
      have hlt_sum : (∑ i : Fin s, if z i 2 = 0 then m i else 0) < ∑ i : Fin s, m i := by
        refine Finset.sum_lt_sum (fun j _ ↦ by split_ifs <;> omega) ⟨i_out, Finset.mem_univ _, ?_⟩
        have hz_out : z i_out 2 ≠ 0 := mt (hz_iff i_out).mp hi_out
        have := hpos i_out
        simp [hz_out]; omega
      omega
    have hline_H : SatisfiesLineCond 2 n m_H y_H := by
      intro L₀ hL₀
      let L : AffineSubspace K (Fin 3 → K) := L₀.map φ
      have hφ_lin_inj : Function.Injective φ.linear := fun u v huv ↦ hφ_inj (by
        have h1 := φ.map_vadd 0 u
        have h2 := φ.map_vadd 0 v
        simp only [vadd_eq_add, add_zero] at h1 h2
        rw [h1, h2, huv])
      have hL_dim : Module.finrank K L.direction = 1 := by
        rw [AffineSubspace.map_direction]
        exact
          ((Submodule.equivMapOfInjective φ.linear hφ_lin_inj L₀.direction).symm.finrank_eq).trans
            hL₀
      have hle_cnt : affineSubspaceCount m_H y_H L₀ ≤ affineSubspaceCount m x L := by
        rw [affineSubspaceCount_def, affineSubspaceCount_def]
        have hpart : (∑ i : ι_H, if y_H i ∈ L₀ then m_H i else 0) =
            ∑ i : Fin s, if z i 2 = 0 then (if x i ∈ L then m i else 0) else 0 := by
          rw [← Finset.sum_filter (p := fun i : Fin s ↦ z i 2 = 0),
            ← Finset.sum_coe_sort (Finset.univ.filter fun i : Fin s ↦ z i 2 = 0)]
          refine Fintype.sum_equiv
            { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
              invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl } _ _ ?_
          rintro ⟨i, hi⟩
          have heqv : y_H ⟨i, hi⟩ ∈ L₀ ↔ x i ∈ L := by
            simp only [L, AffineSubspace.mem_map]
            exact ⟨fun hy ↦ ⟨y_H ⟨i, hi⟩, hy, hφ_y ⟨i, hi⟩⟩, fun ⟨u, hu, hux⟩ ↦ by
              rwa [hφ_inj (hux.trans (hφ_y ⟨i, hi⟩).symm)] at hu⟩
          simp [m_H, heqv]
        rw [hpart]
        exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
      exact hle_cnt.trans (hline L hL_dim)
    exact isNSolvable_two_of_satisfiesLineCond_of_sum_le m_H y_H hy_H_inj hsum_H hline_H
  · let m' : Fin s → ℕ := fun i ↦ if z i 2 = 0 then m i - 1 else m i
    have hm'_eq (i : Fin s) : m' i = m i - affineSubspaceDelta x H i := by
      simp only [m', affineSubspaceDelta_def, hz_iff i]
      split_ifs <;> rfl
    have hsum_res : ∑ i : Fin s, m' i ≤ 2 * (n - 1) + 1 := by
      have hrel :
          ∑ i : Fin s, m' i + ∑ i : Fin s, affineSubspaceDelta x H i = ∑ i : Fin s, m i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hm'_eq i, affineSubspaceDelta_def]
        have := hpos i
        split_ifs <;> omega
      omega
    have hline_res : SatisfiesLineCond 3 (n - 1) m' z := by
      intro L hL
      let L' : AffineSubspace K (Fin 3 → K) := L.map e.toAffineMap
      have hL'_dim : Module.finrank K L'.direction = 1 := by
        rw [AffineSubspace.map_direction]
        exact ((Submodule.equivMapOfInjective e.linear.toLinearMap e.linear.injective
          L.direction).symm.finrank_eq).trans hL
      have hcnt_eq : affineSubspaceCount m' z L =
          affineSubspaceCount (fun i ↦ m i - affineSubspaceDelta x H i) x L' := by
        rw [affineSubspaceCount_def, affineSubspaceCount_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have heqv : z i ∈ L ↔ x i ∈ L' := by
          simp only [L', AffineSubspace.mem_map]
          exact ⟨fun hz ↦ ⟨z i, hz, e.apply_symm_apply (x i)⟩, fun ⟨u, hu, hux⟩ ↦ by
            have hzu : u = z i := e.injective (hux.trans (e.apply_symm_apply (x i)).symm)
            rwa [← hzu]⟩
        simp [hm'_eq i, heqv]
      rw [hcnt_eq]
      exact hline_res_x L' hL'_dim
    exact (isNSolvable_iff_satisfiesLineCond_of_sum_le (by norm_num : 2 ≤ 3) m' z hz_inj
      hsum_res).mpr hline_res

end PlanarHoraceThree

end Papers.arxiv_2509_14359
