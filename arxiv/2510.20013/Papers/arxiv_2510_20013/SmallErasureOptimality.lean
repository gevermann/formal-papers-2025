module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, Xinyuan Xie,
   "Counterexample to majority optimality in NICD with erasures", arXiv:2510.20013,
   https://arxiv.org/abs/2510.20013. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_20013.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Small-Erasure Majority Optimality (Section 4)

Formalization of Section 4 of Ivanisvili and Xie (`arXiv:2510.20013`, `Version4-3.tex`,
lines 119--214), proving optimality of the majority function $\Maj_n$ for the NICD erasure
objective $\Phi_p(f) = \mathbb{E}_z[|f(z)|]$ in a neighborhood of $p = 0$ for each fixed odd
$n$, together with a counterexample to the paper's literal uniqueness statement $f \neq \Maj_n$
and the repaired characterization up to coordinate sign flips.

## Main declarations

- `Papers.arxiv_2510_20013.abs_erasureObj_sub_firstOrder_le`: Lemma 1,
  approximating $\Phi_p(f)$ by $p \sum_{i=1}^n |\widehat{f}(\{i\})|$ with quadratic error
  $((n - 1)\sqrt{n} + \binom{n}{2})p^2$.
- `Papers.arxiv_2510_20013.fourierCoeff_majorityBool_singleton_pos`,
  `Papers.arxiv_2510_20013.sum_levelOne_fourierCoeff_le_majorityBool`,
  `Papers.arxiv_2510_20013.sum_levelOne_fourierCoeff_eq_majorityBool_iff`,
  `Papers.arxiv_2510_20013.sum_levelOne_fourierCoeff_lt_majorityBool`,
  `Papers.arxiv_2510_20013.sum_abs_levelOne_fourierCoeff_le_majorityBool`,
  `Papers.arxiv_2510_20013.sum_abs_levelOne_fourierCoeff_eq_iff`: Lemma 2 (`\label{lemma2}`,
  O'Donnell Thm. 2.33) and its signed corollaries proved under standard Lean axioms.
- `Papers.arxiv_2510_20013.neg_majorityBool_counterexample`,
  `Papers.arxiv_2510_20013.not_strict_unique_literal`: refutation of the literal uniqueness
  clause $f \neq \Maj_n$ in the Section 4 Theorem using $-\Maj_n$.
- `Papers.arxiv_2510_20013.exists_threshold_majorityBool_optimal`,
  `Papers.arxiv_2510_20013.exists_threshold_majorityBool_eq_iff`,
  `Papers.arxiv_2510_20013.nonvacuity_smallErasureOptimality`: repaired Section 4 optimality
  and uniqueness theorems up to coordinate sign flips (`isSignedMajorityBool`), with
  intended-domain non-vacuity witnesses.

## Source correspondence

- `Version4-3.tex` (`arXiv:2510.20013`, Section 4,
  lines 119--214): Lemma 1, Lemma 2, and the Section 4
  small-$p$ optimality theorem.

## Formalization Notes

In the Section 4 Theorem (`Version4-3.tex`, lines 188--193), the uniqueness clause asserts
$\Phi_p(\Maj_n) > \Phi_p(f)$ for all unbiased $f \neq \Maj_n$. Because $\Phi_p$ is invariant under
negating $f$ and flipping individual input signs, $f = -\Maj_n$ is unbiased and satisfies
$f \neq \Maj_n$ and $\Phi_p(f) = \Phi_p(\Maj_n)$ for all $p$ and all odd $n$
(`neg_majorityBool_counterexample`, `not_strict_unique_literal`). The repaired statements
`exists_threshold_majorityBool_optimal` and `exists_threshold_majorityBool_eq_iff` assert strict
inequality outside the signed-majority family `isSignedMajorityBool n f`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_20013

open scoped BigOperators BooleanFunction
open BooleanFunction (antipodal cubeExpect cubeExpect_add cubeExpect_flipCoord cubeExpect_mono
  cubeExpect_neg cubeExpect_nonneg cubeExpect_smul cubeExpect_sub cubeExpect_sum
  flipCoord flipCoord_of_ne flipCoord_same fourierCoeff fourierCoeff_add
  fourierCoeff_empty fourierCoeff_neg fourierCoeff_smul fourierCoeff_sub
  fourierCoeff_walshChar fourierCoeff_zero IsBoolValued parseval walshChar walshChar_def)
open CommunicationComplexity (boolSign boolSign_bne boolSign_false boolSign_mul_self
  boolSign_not boolSign_true Hypercube xorEquiv xorVec xorVec_apply xorVec_cancel_left)

/-! ### Lemma 1: First-Order Approximation of $\Phi_p(f)$ -/

section LemmaOne

private def singleSign {n : ℕ} (i : Fin n) (b : Bool) : Fin n → SignType :=
  fun j ↦ if j = i then (if b then 1 else -1) else 0

private lemma erasureSupport_singleSign {n : ℕ} (i : Fin n) (b : Bool) :
    erasureSupport (singleSign i b) = {i} := by
  ext j
  rw [mem_erasureSupport_iff, Finset.mem_singleton]
  dsimp [singleSign]
  by_cases hji : j = i
  · subst hji
    cases b <;> simp
  · simp [hji]

private lemma singleSign_injective {n : ℕ} :
    Function.Injective (fun x : Fin n × Bool ↦ singleSign x.1 x.2) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hi : ({i₁} : Finset (Fin n)) = {i₂} := by
    have h' : singleSign i₁ b₁ = singleSign i₂ b₂ := h
    rw [← erasureSupport_singleSign i₁ b₁, ← erasureSupport_singleSign i₂ b₂, h']
  have hi_eq : i₁ = i₂ := Finset.singleton_injective hi
  subst hi_eq
  have heval := congrFun h i₁
  dsimp [singleSign] at heval
  simp only [↓reduceIte] at heval
  cases b₁ <;> cases b₂
  · rfl
  · simp at heval
  · simp at heval
  · rfl

private lemma exists_singleSign_of_card_eq_one {n : ℕ} {z : Fin n → SignType}
    (hz : (erasureSupport z).card = 1) :
    ∃ (i : Fin n) (b : Bool), z = singleSign i b := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hz
  have hzi : z i ≠ 0 := by
    rw [← mem_erasureSupport_iff, hi]
    exact Finset.mem_singleton_self i
  have hother : ∀ j : Fin n, j ≠ i → z j = 0 := by
    intro j hji
    by_contra hnz
    have hj : j ∈ erasureSupport z := mem_erasureSupport_iff.mpr hnz
    rw [hi, Finset.mem_singleton] at hj
    exact hji hj
  cases hcase : z i with
  | zero => exact absurd hcase hzi
  | pos =>
    refine ⟨i, true, funext fun j ↦ ?_⟩
    dsimp [singleSign]
    by_cases hji : j = i
    · subst hji
      simp [hcase]
    · simp [hji, hother j hji]
  | neg =>
    refine ⟨i, false, funext fun j ↦ ?_⟩
    dsimp [singleSign]
    by_cases hji : j = i
    · subst hji
      simp [hcase]
    · simp [hji, hother j hji]

private lemma singleSign_coe_eq_single {n : ℕ} (i : Fin n) (b : Bool) :
    (fun j : Fin n ↦ ((singleSign i b j : SignType) : ℝ)) =
      Pi.single i (if b then (1 : ℝ) else -1) := by
  ext j
  dsimp [singleSign]
  by_cases hji : j = i
  · subst hji
    cases b <;> simp
  · simp [hji]

private lemma sum_erasureObj_card_zero {n : ℕ} (p : ℝ) {f : Hypercube n → ℝ}
    (hfUnbiased : isUnbiased f) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → SignType ↦ (erasureSupport z).card = 0),
      erasureWeight p z * |multilinearExt f (fun i ↦ (z i : ℝ))|) = 0 := by
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  have hcard : (erasureSupport z).card = 0 := (Finset.mem_filter.mp hz).2
  have hsupp : erasureSupport z = ∅ := Finset.card_eq_zero.mp hcard
  have hvec : (fun i : Fin n ↦ (z i : ℝ)) = fun _ ↦ 0 := by
    ext i
    have hnot : i ∉ erasureSupport z := by
      rw [hsupp]
      exact Finset.notMem_empty i
    have hzi : z i = 0 := not_ne_iff.mp (mt mem_erasureSupport_iff.mpr hnot)
    simp [hzi]
  rw [hvec, multilinearExt_zero_vec, BooleanFunction.fourierCoeff_empty,
    isUnbiased_iff.mp hfUnbiased, abs_zero, mul_zero]

private lemma sum_erasureObj_card_one {n : ℕ} (p : ℝ) {f : Hypercube n → ℝ}
    (hfUnbiased : isUnbiased f) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → SignType ↦ (erasureSupport z).card = 1),
      erasureWeight p z * |multilinearExt f (fun i ↦ (z i : ℝ))|) =
      p * (1 - p) ^ (n - 1) * ∑ i : Fin n, |fourierCoeff f {i}| := by
  let S₁ : Finset (Fin n → SignType) :=
    Finset.univ.filter (fun z : Fin n → SignType ↦ (erasureSupport z).card = 1)
  have hbij :
      (∑ z ∈ S₁, erasureWeight p z * |multilinearExt f (fun i ↦ (z i : ℝ))|) =
        ∑ x : Fin n × Bool,
          erasureWeight p (singleSign x.1 x.2) *
            |multilinearExt f (fun i ↦ (singleSign x.1 x.2 i : ℝ))| := by
    refine (Finset.sum_bij (s := Finset.univ) (t := S₁)
      (fun x _ ↦ singleSign x.1 x.2) ?_ ?_ ?_ ?_).symm
    · intro x _
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [erasureSupport_singleSign, Finset.card_singleton]⟩
    · intro x₁ _ x₂ _ h
      exact singleSign_injective h
    · intro z hz
      obtain ⟨i, b, rfl⟩ := exists_singleSign_of_card_eq_one (Finset.mem_filter.mp hz).2
      exact ⟨(i, b), Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [hbij, Fintype.sum_prod_type]
  have hterm : ∀ (i : Fin n) (b : Bool),
      erasureWeight p (singleSign i b) *
        |multilinearExt f (fun j ↦ (singleSign i b j : ℝ))| =
        (p / 2) * (1 - p) ^ (n - 1) * |fourierCoeff f {i}| := by
    intro i b
    rw [erasureWeight_eq_pow, erasureSupport_singleSign, Finset.card_singleton,
      Fintype.card_fin, pow_one, singleSign_coe_eq_single, multilinearExt_single,
      BooleanFunction.fourierCoeff_empty, isUnbiased_iff.mp hfUnbiased, zero_add, abs_mul]
    have habs : |if b then (1 : ℝ) else -1| = 1 := by
      cases b <;> norm_num
    rw [habs, mul_one]
  simp_rw [hterm, Fintype.sum_bool]
  have hpair : ∀ i : Fin n,
      (p / 2) * (1 - p) ^ (n - 1) * |fourierCoeff f {i}| +
        (p / 2) * (1 - p) ^ (n - 1) * |fourierCoeff f {i}| =
        p * (1 - p) ^ (n - 1) * |fourierCoeff f {i}| := by
    intro i
    ring
  simp_rw [hpair, ← Finset.mul_sum]

private lemma sum_abs_levelOne_le_sqrt {n : ℕ} {f : Hypercube n → ℝ} (hfBool : IsBoolValued f) :
    (∑ i : Fin n, |fourierCoeff f {i}|) ≤ Real.sqrt n := by
  have hcs : (∑ i : Fin n, |fourierCoeff f {i}|) ^ 2 ≤
      (Finset.univ : Finset (Fin n)).card * ∑ i : Fin n, |fourierCoeff f {i}| ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.univ : Finset (Fin n)).card : ℝ) = n := by
    simp
  have hsq : (∑ i : Fin n, |fourierCoeff f {i}| ^ 2) = ∑ i : Fin n, fourierCoeff f {i} ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq_abs]
  have hparseval : (∑ i : Fin n, fourierCoeff f {i} ^ 2) ≤ 1 := by
    let emb : Fin n ↪ Finset (Fin n) := ⟨fun i ↦ {i}, Finset.singleton_injective⟩
    have hmap : (∑ i : Fin n, fourierCoeff f {i} ^ 2) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).map emb, fourierCoeff f S ^ 2 := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    refine (Finset.sum_le_univ_sum_of_nonneg fun S ↦ sq_nonneg _).trans_eq ?_
    rw [← parseval f, hfBool.cubeExpect_sq]
  have hle : (∑ i : Fin n, |fourierCoeff f {i}|) ^ 2 ≤ n := by
    calc
      (∑ i : Fin n, |fourierCoeff f {i}|) ^ 2
          ≤ (Finset.univ : Finset (Fin n)).card * ∑ i : Fin n, |fourierCoeff f {i}| ^ 2 := hcs
      _ = (n : ℝ) * ∑ i : Fin n, fourierCoeff f {i} ^ 2 := by rw [hcard, hsq]
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hparseval (Nat.cast_nonneg n)
      _ = n := mul_one _
  exact Real.le_sqrt_of_sq_le hle

private lemma sum_erasureWeight_subset_powersetTwo {n : ℕ} (p : ℝ)
    (P : Finset (Fin n)) (hP : P.card = 2) :
    (∑ z : Fin n → SignType, if P ⊆ erasureSupport z then erasureWeight p z else 0) = p ^ 2 := by
  let ind : Fin n → SignType → ℝ := fun i s ↦
    if i ∈ P then (if s ≠ 0 then erasureCoordWeight p s else 0) else erasureCoordWeight p s
  have hprod : ∀ z : Fin n → SignType,
      (if P ⊆ erasureSupport z then erasureWeight p z else 0) = ∏ i : Fin n, ind i (z i) := by
    intro z
    by_cases hsub : P ⊆ erasureSupport z
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsub h), erasureWeight_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [ind]
      by_cases hiP : i ∈ P
      · have hzi : z i ≠ 0 := mem_erasureSupport_iff.mp (hsub hiP)
        simp [hiP, hzi]
      · simp [hiP]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsub)]
      rw [Finset.not_subset] at hsub
      obtain ⟨i₀, hi₀P, hi₀n⟩ := hsub
      have hzi₀ : z i₀ = 0 := not_ne_iff.mp (mt mem_erasureSupport_iff.mpr hi₀n)
      have hind0 : ind i₀ (z i₀) = 0 := by
        dsimp [ind]
        simp [hi₀P, hzi₀]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) hind0).symm
  simp_rw [hprod]
  rw [← Fintype.prod_sum ind]
  have hcoord : ∀ i : Fin n, (∑ s : SignType, ind i s) = if i ∈ P then p else 1 := by
    intro i
    dsimp [ind]
    by_cases hiP : i ∈ P
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiP h), SignType.univ_eq,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [hiP, erasureCoordWeight_neg, erasureCoordWeight_pos]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hiP)]
      simp [hiP, sum_erasureCoordWeight]
  simp_rw [hcoord, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hP]

private lemma sum_erasureWeight_card_ge_two {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → SignType ↦ 2 ≤ (erasureSupport z).card),
      erasureWeight p z) ≤ (Nat.choose n 2 : ℝ) * p ^ 2 := by
  let S₂ : Finset (Fin n → SignType) :=
    Finset.univ.filter (fun z : Fin n → SignType ↦ 2 ≤ (erasureSupport z).card)
  have hle : ∀ z ∈ S₂, erasureWeight p z ≤
      ∑ P ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        if P ⊆ erasureSupport z then erasureWeight p z else 0 := by
    intro z hz
    have hcard : 2 ≤ (erasureSupport z).card := (Finset.mem_filter.mp hz).2
    obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hcard
    have hPmem : P ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P, hPcard⟩
    calc
      erasureWeight p z = if P ⊆ erasureSupport z then erasureWeight p z else 0 :=
        (ite_eq_left_iff.mpr (fun h ↦ absurd hPsub h)).symm
      _ ≤ ∑ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            if Q ⊆ erasureSupport z then erasureWeight p z else 0 := by
          refine Finset.single_le_sum
            (f := fun Q ↦ if Q ⊆ erasureSupport z then erasureWeight p z else 0)
            (fun Q _ ↦ ?_) hPmem
          split_ifs
          · exact erasureWeight_nonneg hp0 hp1 z
          · exact le_rfl
  calc
    ∑ z ∈ S₂, erasureWeight p z
        ≤ ∑ z ∈ S₂, ∑ P ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            if P ⊆ erasureSupport z then erasureWeight p z else 0 :=
          Finset.sum_le_sum hle
    _ ≤ ∑ z : Fin n → SignType, ∑ P ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          if P ⊆ erasureSupport z then erasureWeight p z else 0 := by
        refine Finset.sum_le_univ_sum_of_nonneg fun z ↦ Finset.sum_nonneg fun P _ ↦ ?_
        split_ifs
        · exact erasureWeight_nonneg hp0 hp1 z
        · exact le_rfl
    _ = ∑ P ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          ∑ z : Fin n → SignType, if P ⊆ erasureSupport z then erasureWeight p z else 0 :=
        Finset.sum_comm
    _ = ∑ P ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, p ^ 2 := by
        refine Finset.sum_congr rfl fun P hP ↦ ?_
        exact sum_erasureWeight_subset_powersetTwo p P (Finset.mem_powersetCard.mp hP).2
    _ = (Nat.choose n 2 : ℝ) * p ^ 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- First-order approximation of $\Phi_p(f)$: for any unbiased $\{\pm 1\}$-valued Boolean
function $f$ on $n$ variables and any $p \in [0, 1]$,
$$|\Phi_p(f) - p \sum_{i=1}^n |\widehat{f}(\{i\})|| \le
\bigl((n - 1)\sqrt{n} + \binom{n}{2}\bigr) p^2.$$ -/
theorem abs_erasureObj_sub_firstOrder_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Hypercube n → ℝ} (hfBool : IsBoolValued f) (hfUnbiased : isUnbiased f) :
    |erasureObj p f - p * (∑ i : Fin n, |fourierCoeff f {i}|)| ≤
      (((n : ℝ) - 1) * Real.sqrt n + (Nat.choose n 2 : ℝ)) * p ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have hconst : ∀ x : Hypercube 0, f x = f (fun i ↦ i.elim0) :=
      fun x ↦ congrArg f (funext fun i ↦ i.elim0)
    have hce : cubeExpect f = f (fun i ↦ i.elim0) := by
      rw [show f = fun _ ↦ f (fun i ↦ i.elim0) from funext hconst,
        BooleanFunction.cubeExpect_const]
    have h0 : cubeExpect f = 0 := isUnbiased_iff.mp hfUnbiased
    rcases hfBool (fun i ↦ i.elim0) with h1 | h1 <;> linarith
  · let g : (Fin n → SignType) → ℝ := fun z ↦
      erasureWeight p z * |multilinearExt f (fun i ↦ (z i : ℝ))|
    let S₀ : Finset (Fin n → SignType) :=
      Finset.univ.filter (fun z ↦ (erasureSupport z).card = 0)
    let S₁ : Finset (Fin n → SignType) :=
      Finset.univ.filter (fun z ↦ (erasureSupport z).card = 1)
    let S₂ : Finset (Fin n → SignType) :=
      Finset.univ.filter (fun z ↦ 2 ≤ (erasureSupport z).card)
    have hpart : erasureObj p f = (∑ z ∈ S₀, g z) + (∑ z ∈ S₁, g z) + (∑ z ∈ S₂, g z) := by
      rw [erasureObj_eq_pi_sum]
      have hdisj01 : Disjoint S₀ S₁ := by
        rw [Finset.disjoint_left]
        intro z hz0 hz1
        have h0 := (Finset.mem_filter.mp hz0).2
        have h1 := (Finset.mem_filter.mp hz1).2
        omega
      have hdisj012 : Disjoint (S₀ ∪ S₁) S₂ := by
        rw [Finset.disjoint_left]
        intro z hz01 hz2
        have h2 := (Finset.mem_filter.mp hz2).2
        rcases Finset.mem_union.mp hz01 with hz0 | hz1
        · have h0 := (Finset.mem_filter.mp hz0).2; omega
        · have h1 := (Finset.mem_filter.mp hz1).2; omega
      have huniv : S₀ ∪ S₁ ∪ S₂ = Finset.univ := by
        ext z
        simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro _; trivial
        · intro _; omega
      rw [← huniv, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
    have hS0 : (∑ z ∈ S₀, g z) = 0 := sum_erasureObj_card_zero p hfUnbiased
    have hS1 : (∑ z ∈ S₁, g z) = p * (1 - p) ^ (n - 1) * ∑ i : Fin n, |fourierCoeff f {i}| :=
      sum_erasureObj_card_one p hfUnbiased
    have hS2_nonneg : 0 ≤ ∑ z ∈ S₂, g z := by
      refine Finset.sum_nonneg fun z _ ↦ ?_
      exact mul_nonneg (erasureWeight_nonneg hp0 hp1 z) (abs_nonneg _)
    have hS2_le : (∑ z ∈ S₂, g z) ≤ (Nat.choose n 2 : ℝ) * p ^ 2 := by
      have hterm : ∀ z ∈ S₂, g z ≤ erasureWeight p z := by
        intro z _
        have hz_le : ∀ i : Fin n, |(z i : ℝ)| ≤ 1 := by
          intro i
          cases z i <;> norm_num
        have hml : |multilinearExt f (fun i ↦ (z i : ℝ))| ≤ 1 :=
          abs_multilinearExt_le_one_of_isBoolValued hfBool hz_le
        exact mul_le_of_le_one_right (erasureWeight_nonneg hp0 hp1 z) hml
      exact (Finset.sum_le_sum hterm).trans (sum_erasureWeight_card_ge_two hp0 hp1)
    have hbern : 1 - (1 - p) ^ (n - 1) ≤ ((n : ℝ) - 1) * p := by
      have h2 : (-2 : ℝ) ≤ -p := by linarith
      have hb := one_add_mul_le_pow h2 (n - 1)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
      rw [hcast, mul_neg] at hb
      simp_rw [← sub_eq_add_neg] at hb
      linarith
    have hpow_le : (1 - p) ^ (n - 1) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have hcoeff_bound : |p * (1 - p) ^ (n - 1) - p| ≤ ((n : ℝ) - 1) * p ^ 2 := by
      have hneg : p * (1 - p) ^ (n - 1) - p ≤ 0 := by
        nlinarith
      rw [abs_of_nonpos hneg]
      have hid : -(p * (1 - p) ^ (n - 1) - p) = p * (1 - (1 - p) ^ (n - 1)) := by ring
      rw [hid]
      calc
        p * (1 - (1 - p) ^ (n - 1)) ≤ p * (((n : ℝ) - 1) * p) :=
          mul_le_mul_of_nonneg_left hbern hp0
        _ = ((n : ℝ) - 1) * p ^ 2 := by ring
    have hL1 : (∑ i : Fin n, |fourierCoeff f {i}|) ≤ Real.sqrt n :=
      sum_abs_levelOne_le_sqrt hfBool
    have hL1_nonneg : 0 ≤ ∑ i : Fin n, |fourierCoeff f {i}| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hn1_nonneg : 0 ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hbound1 : |p * (1 - p) ^ (n - 1) * (∑ i : Fin n, |fourierCoeff f {i}|) -
        p * (∑ i : Fin n, |fourierCoeff f {i}|)| ≤ ((n : ℝ) - 1) * Real.sqrt n * p ^ 2 := by
      have hfac : p * (1 - p) ^ (n - 1) * (∑ i : Fin n, |fourierCoeff f {i}|) -
          p * (∑ i : Fin n, |fourierCoeff f {i}|) =
          (p * (1 - p) ^ (n - 1) - p) * (∑ i : Fin n, |fourierCoeff f {i}|) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hL1_nonneg]
      calc
        |p * (1 - p) ^ (n - 1) - p| * ∑ i : Fin n, |fourierCoeff f {i}|
            ≤ (((n : ℝ) - 1) * p ^ 2) * Real.sqrt n :=
              mul_le_mul hcoeff_bound hL1 hL1_nonneg (mul_nonneg hn1_nonneg (sq_nonneg p))
        _ = ((n : ℝ) - 1) * Real.sqrt n * p ^ 2 := by ring
    have hsplit : erasureObj p f - p * (∑ i : Fin n, |fourierCoeff f {i}|) =
        (p * (1 - p) ^ (n - 1) * (∑ i : Fin n, |fourierCoeff f {i}|) -
          p * (∑ i : Fin n, |fourierCoeff f {i}|)) + ∑ z ∈ S₂, g z := by
      rw [hpart, hS0, zero_add, hS1]
      ring
    rw [hsplit]
    calc
      |(p * (1 - p) ^ (n - 1) * (∑ i : Fin n, |fourierCoeff f {i}|) -
          p * (∑ i : Fin n, |fourierCoeff f {i}|)) + ∑ z ∈ S₂, g z|
          ≤ |p * (1 - p) ^ (n - 1) * (∑ i : Fin n, |fourierCoeff f {i}|) -
              p * (∑ i : Fin n, |fourierCoeff f {i}|)| + |∑ z ∈ S₂, g z| := abs_add_le _ _
      _ = |p * (1 - p) ^ (n - 1) * (∑ i : Fin n, |fourierCoeff f {i}|) -
              p * (∑ i : Fin n, |fourierCoeff f {i}|)| + ∑ z ∈ S₂, g z := by
          rw [abs_of_nonneg hS2_nonneg]
      _ ≤ ((n : ℝ) - 1) * Real.sqrt n * p ^ 2 + (Nat.choose n 2 : ℝ) * p ^ 2 :=
          add_le_add hbound1 hS2_le
      _ = (((n : ℝ) - 1) * Real.sqrt n + (Nat.choose n 2 : ℝ)) * p ^ 2 := by ring

end LemmaOne

/-! ### Lemma 2: Level-1 Fourier Weight Maximization by Majority -/

section LemmaTwo

private lemma sum_levelOne_fourierCoeff_eq_cubeExpect {n : ℕ} (f : Hypercube n → ℝ) :
    (∑ i : Fin n, fourierCoeff f {i}) =
      cubeExpect (fun x : Hypercube n ↦ f x * ∑ i : Fin n, boolSign (x i)) := by
  have hterm : ∀ i : Fin n,
      fourierCoeff f {i} = cubeExpect (fun x : Hypercube n ↦ f x * boolSign (x i)) := by
    intro i
    rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def]
    refine congrArg cubeExpect (funext fun x ↦ ?_)
    rw [BooleanFunction.walshChar_singleton]
  simp_rw [hterm, ← cubeExpect_sum]
  refine congrArg cubeExpect (funext fun x ↦ ?_)
  rw [Finset.mul_sum]

private lemma fourierCoeff_xorVec {n : ℕ} (ε : Hypercube n) (f : Hypercube n → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ f (xorVec ε x)) S = walshChar S ε * fourierCoeff f S := by
  rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
    ← BooleanFunction.cubeExpect_comp_equiv (xorEquiv ε)]
  have hfun : (fun x : Hypercube n ↦ f (xorVec ε (xorEquiv ε x)) * walshChar S (xorEquiv ε x)) =
      fun x ↦ walshChar S ε * (f x * walshChar S x) := by
    ext x
    rw [CommunicationComplexity.xorEquiv_apply, xorVec_cancel_left, walshChar_def, walshChar_def,
      walshChar_def]
    have hprod : (∏ i ∈ S, boolSign (xorVec ε x i)) =
        (∏ i ∈ S, boolSign (ε i)) * (∏ i ∈ S, boolSign (x i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [xorVec_apply, boolSign_bne]
    rw [hprod]
    ring
  rw [hfun, cubeExpect_smul, BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def]

private lemma fourierCoeff_xorVec_singleton {n : ℕ} (ε : Hypercube n) (f : Hypercube n → ℝ)
    (i : Fin n) :
    fourierCoeff (fun x ↦ f (xorVec ε x)) {i} = boolSign (ε i) * fourierCoeff f {i} := by
  rw [fourierCoeff_xorVec, BooleanFunction.walshChar_singleton]

private lemma sum_boolSign_flipCoord {n : ℕ} (i : Fin n) (x : Hypercube n) :
    (∑ j : Fin n, boolSign (flipCoord i x j)) =
      (∑ j : Fin n, boolSign (x j)) + (boolSign (!x i) - boolSign (x i)) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ boolSign (x j)) (Finset.mem_univ i),
    flipCoord_same]
  have hrest : (∑ j ∈ Finset.univ.erase i, boolSign (flipCoord i x j)) =
      ∑ j ∈ Finset.univ.erase i, boolSign (x j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [flipCoord_of_ne x (Finset.mem_erase.mp hj).1]
  rw [hrest]
  ring

/-- Positivity of level-1 Fourier coefficients of $\Maj_n$: for every odd $n$ and every
coordinate $i$, $\widehat{\Maj_n}(\{i\}) > 0$. -/
theorem fourierCoeff_majorityBool_singleton_pos {n : ℕ} (hn : Odd n) (i : Fin n) :
    0 < fourierCoeff (majorityBool n) {i} := by
  obtain ⟨k, rfl⟩ := hn
  have hce : fourierCoeff (majorityBool (2 * k + 1)) {i} =
      cubeExpect (fun x : Hypercube (2 * k + 1) ↦
        (majorityBool (2 * k + 1) x * boolSign (x i) +
          majorityBool (2 * k + 1) (flipCoord i x) * boolSign (!x i)) / 2) := by
    have h1 : fourierCoeff (majorityBool (2 * k + 1)) {i} =
        cubeExpect (fun x ↦ majorityBool (2 * k + 1) x * boolSign (x i)) := by
      rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def]
      refine congrArg cubeExpect (funext fun x ↦ ?_)
      rw [BooleanFunction.walshChar_singleton]
    have h2 : cubeExpect (fun x ↦ majorityBool (2 * k + 1) x * boolSign (x i)) =
        cubeExpect (fun x ↦
          majorityBool (2 * k + 1) (flipCoord i x) * boolSign (!x i)) := by
      rw [← cubeExpect_flipCoord i (fun x ↦ majorityBool (2 * k + 1) x * boolSign (x i))]
      refine congrArg cubeExpect (funext fun x ↦ ?_)
      rw [flipCoord_same]
    have h3 : (fun x : Hypercube (2 * k + 1) ↦
        (majorityBool (2 * k + 1) x * boolSign (x i) +
          majorityBool (2 * k + 1) (flipCoord i x) * boolSign (!x i)) / 2) =
        fun x ↦ (2⁻¹ : ℝ) * (majorityBool (2 * k + 1) x * boolSign (x i) +
          majorityBool (2 * k + 1) (flipCoord i x) * boolSign (!x i)) := by
      ext x; ring
    rw [h3, cubeExpect_smul, cubeExpect_add, ← h2, ← h1]
    ring
  let g : Hypercube (2 * k + 1) → ℝ := fun x ↦
    (majorityBool (2 * k + 1) x * boolSign (x i) +
      majorityBool (2 * k + 1) (flipCoord i x) * boolSign (!x i)) / 2
  have hnonneg : ∀ x : Hypercube (2 * k + 1), 0 ≤ g x := by
    intro x
    dsimp [g]
    have hsum := sum_boolSign_flipCoord i x
    cases hxi : x i
    · rw [hxi, boolSign_false, Bool.not_false, boolSign_true] at hsum
      rw [boolSign_false, Bool.not_false, boolSign_true]
      have hge : majorityBool (2 * k + 1) (flipCoord i x) ≤ majorityBool (2 * k + 1) x := by
        rw [majorityBool_def, majorityBool_def]
        split_ifs with h1 h2
        · exact le_rfl
        · linarith
        · norm_num
        · exact le_rfl
      linarith
    · rw [hxi, boolSign_true, Bool.not_true, boolSign_false] at hsum
      rw [boolSign_true, Bool.not_true, boolSign_false]
      have hge : majorityBool (2 * k + 1) x ≤ majorityBool (2 * k + 1) (flipCoord i x) := by
        rw [majorityBool_def, majorityBool_def]
        split_ifs with h1 h2
        · exact le_rfl
        · linarith
        · norm_num
        · exact le_rfl
      linarith
  have hcard : k ≤ (Finset.univ.erase i : Finset (Fin (2 * k + 1))).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcard
  let x₀ : Hypercube (2 * k + 1) := fun j ↦ decide (j ∈ A)
  have hiA : i ∉ A := fun hi ↦ (Finset.mem_erase.mp (hAsub hi)).1 rfl
  have hx₀i : x₀ i = false := by
    dsimp [x₀]
    simp [hiA]
  have hsum_erase : (∑ j ∈ Finset.univ.erase i, boolSign (x₀ j)) = 0 := by
    have hite : ∀ j ∈ Finset.univ.erase i, boolSign (x₀ j) = if j ∈ A then (-1 : ℝ) else 1 := by
      intro j _
      dsimp [x₀]
      by_cases hj : j ∈ A <;> simp [hj, boolSign_true, boolSign_false]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAsub, hAcard]
    have hfilt : (Finset.univ.erase i).filter (fun j ↦ j ∉ A) = (Finset.univ.erase i) \ A := by
      ext j
      simp [Finset.mem_sdiff]
    have hsdiff : ((Finset.univ.erase i) \ A).card = k := by
      rw [Finset.card_sdiff_of_subset hAsub, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, hAcard]
      omega
    rw [hfilt, hsdiff, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hsum_x₀ : (∑ j : Fin (2 * k + 1), boolSign (x₀ j)) = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hx₀i, boolSign_false,
      hsum_erase, add_zero]
  have hsum_flip : (∑ j : Fin (2 * k + 1), boolSign (flipCoord i x₀ j)) = -1 := by
    rw [sum_boolSign_flipCoord, hsum_x₀, hx₀i, boolSign_false, Bool.not_false, boolSign_true]
    ring
  have hmaj_x₀ : majorityBool (2 * k + 1) x₀ = 1 :=
    majorityBool_of_nonneg (by rw [hsum_x₀]; norm_num)
  have hmaj_flip : majorityBool (2 * k + 1) (flipCoord i x₀) = -1 :=
    majorityBool_of_neg (by rw [hsum_flip]; norm_num)
  have hgx₀ : g x₀ = 1 := by
    dsimp [g]
    rw [hmaj_x₀, hmaj_flip, hx₀i, boolSign_false, Bool.not_false, boolSign_true]
    norm_num
  rw [hce]
  have hge0 : 0 ≤ cubeExpect g := cubeExpect_nonneg hnonneg
  have hne0 : cubeExpect g ≠ 0 := by
    intro hz
    have hall0 := (BooleanFunction.cubeExpect_eq_zero_iff_of_nonneg hnonneg).mp hz x₀
    linarith [hgx₀]
  exact lt_of_le_of_ne hge0 (Ne.symm hne0)

/-- Nonnegativity of level-1 Fourier coefficients of $\Maj_n$ for odd $n$. -/
theorem fourierCoeff_majorityBool_singleton_nonneg {n : ℕ} (hn : Odd n) (i : Fin n) :
    0 ≤ fourierCoeff (majorityBool n) {i} :=
  (fourierCoeff_majorityBool_singleton_pos hn i).le

/-- For odd $n$, distinct sign vectors $\varepsilon \in \{\pm 1\}^n$ produce distinct signed
majority functions `signedMajorityBool n ε`. -/
theorem signedMajorityBool_injective {n : ℕ} (hn : Odd n) :
    Function.Injective (signedMajorityBool n) := by
  intro ε₁ ε₂ h
  ext i
  have hf : fourierCoeff (signedMajorityBool n ε₁) {i} =
      fourierCoeff (signedMajorityBool n ε₂) {i} := congrArg (fun f ↦ fourierCoeff f {i}) h
  rw [show signedMajorityBool n ε₁ = fun x ↦ majorityBool n (xorVec ε₁ x) from
      funext (signedMajorityBool_def n ε₁),
    show signedMajorityBool n ε₂ = fun x ↦ majorityBool n (xorVec ε₂ x) from
      funext (signedMajorityBool_def n ε₂)] at hf
  have h1 : fourierCoeff (fun x ↦ majorityBool n (xorVec ε₁ x)) {i} =
      boolSign (ε₁ i) * fourierCoeff (majorityBool n) {i} :=
    fourierCoeff_xorVec_singleton ε₁ (majorityBool n) i
  have h2 : fourierCoeff (fun x ↦ majorityBool n (xorVec ε₂ x)) {i} =
      boolSign (ε₂ i) * fourierCoeff (majorityBool n) {i} :=
    fourierCoeff_xorVec_singleton ε₂ (majorityBool n) i
  rw [h1, h2] at hf
  have hpos : fourierCoeff (majorityBool n) {i} ≠ 0 :=
    (fourierCoeff_majorityBool_singleton_pos hn i).ne'
  have hsign := mul_right_cancel₀ hpos hf
  cases hε₁ : ε₁ i <;> cases hε₂ : ε₂ i
  · rfl
  · rw [hε₁, hε₂, boolSign_false, boolSign_true] at hsign
    norm_num at hsign
  · rw [hε₁, hε₂, boolSign_true, boolSign_false] at hsign
    norm_num at hsign
  · rfl

/-- Level-1 Fourier weight upper bound (O'Donnell, Analysis of Boolean Functions, Theorem 2.33):
for any $\{\pm 1\}$-valued Boolean function $f$,
$\sum_{i=1}^n \widehat{f}(\{i\}) \le \sum_{i=1}^n \widehat{\Maj_n}(\{i\})$. -/
theorem sum_levelOne_fourierCoeff_le_majorityBool {n : ℕ}
    {f : Hypercube n → ℝ} (hfBool : IsBoolValued f) :
    (∑ i : Fin n, fourierCoeff f {i}) ≤ ∑ i : Fin n, fourierCoeff (majorityBool n) {i} := by
  rw [sum_levelOne_fourierCoeff_eq_cubeExpect f,
    sum_levelOne_fourierCoeff_eq_cubeExpect (majorityBool n)]
  refine cubeExpect_mono fun x ↦ ?_
  rw [majorityBool_mul_sum_boolSign]
  rcases hfBool x with hfx | hfx
  · rw [hfx, one_mul]
    exact le_abs_self _
  · rw [hfx, neg_one_mul]
    exact neg_le_abs _

/-- Equality characterization for level-1 Fourier weight (O'Donnell, Analysis of Boolean
Functions, Theorem 2.33): for odd $n$ and any $\{\pm 1\}$-valued Boolean function $f$,
$\sum_{i=1}^n \widehat{f}(\{i\}) = \sum_{i=1}^n \widehat{\Maj_n}(\{i\})$ if and only if
$f = \Maj_n$. -/
theorem sum_levelOne_fourierCoeff_eq_majorityBool_iff {n : ℕ} (hn : Odd n)
    {f : Hypercube n → ℝ} (hfBool : IsBoolValued f) :
    ((∑ i : Fin n, fourierCoeff f {i}) = ∑ i : Fin n, fourierCoeff (majorityBool n) {i}) ↔
      f = majorityBool n := by
  constructor
  · intro heq
    rw [sum_levelOne_fourierCoeff_eq_cubeExpect f,
      sum_levelOne_fourierCoeff_eq_cubeExpect (majorityBool n)] at heq
    let diff : Hypercube n → ℝ := fun x ↦
      majorityBool n x * (∑ i : Fin n, boolSign (x i)) - f x * (∑ i : Fin n, boolSign (x i))
    have hdiff_nonneg : ∀ x : Hypercube n, 0 ≤ diff x := by
      intro x
      dsimp [diff]
      rw [majorityBool_mul_sum_boolSign]
      rcases hfBool x with hfx | hfx
      · rw [hfx, one_mul]
        linarith [le_abs_self (∑ i : Fin n, boolSign (x i))]
      · rw [hfx, neg_one_mul]
        linarith [neg_le_abs (∑ i : Fin n, boolSign (x i))]
    have hdiff_exp : cubeExpect diff = 0 := by
      dsimp [diff]
      rw [cubeExpect_sub, heq, sub_self]
    have hdiff_zero := (BooleanFunction.cubeExpect_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_exp
    ext x
    have hx := hdiff_zero x
    dsimp [diff] at hx
    have hfac : (majorityBool n x - f x) * (∑ i : Fin n, boolSign (x i)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with hsub | hsum
    · linarith
    · exact absurd hsum (sum_boolSign_ne_zero_of_odd hn x)
  · rintro rfl
    rfl

/-- Strict level-1 Fourier weight inequality (O'Donnell, Analysis of Boolean Functions,
Theorem 2.33): for odd $n$ and any $\{\pm 1\}$-valued Boolean function $f \ne \Maj_n$,
$\sum_{i=1}^n \widehat{f}(\{i\}) < \sum_{i=1}^n \widehat{\Maj_n}(\{i\})$. -/
theorem sum_levelOne_fourierCoeff_lt_majorityBool {n : ℕ} (hn : Odd n)
    {f : Hypercube n → ℝ} (hfBool : IsBoolValued f) (hne : f ≠ majorityBool n) :
    (∑ i : Fin n, fourierCoeff f {i}) < ∑ i : Fin n, fourierCoeff (majorityBool n) {i} :=
  lt_of_le_of_ne (sum_levelOne_fourierCoeff_le_majorityBool hfBool)
    (mt (sum_levelOne_fourierCoeff_eq_majorityBool_iff hn hfBool).mp hne)

/-- Signed level-1 Fourier weight bound: for any $\{\pm 1\}$-valued Boolean function $f$,
$\sum_{i=1}^n |\widehat{f}(\{i\})| \le \sum_{i=1}^n \widehat{\Maj_n}(\{i\})$. -/
theorem sum_abs_levelOne_fourierCoeff_le_majorityBool {n : ℕ}
    {f : Hypercube n → ℝ} (hfBool : IsBoolValued f) :
    (∑ i : Fin n, |fourierCoeff f {i}|) ≤ ∑ i : Fin n, fourierCoeff (majorityBool n) {i} := by
  let ε : Hypercube n := fun i ↦ decide (fourierCoeff f {i} < 0)
  let g : Hypercube n → ℝ := fun x ↦ f (xorVec ε x)
  have hgBool : IsBoolValued g := fun x ↦ hfBool (xorVec ε x)
  have hsum : (∑ i : Fin n, |fourierCoeff f {i}|) = ∑ i : Fin n, fourierCoeff g {i} := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [g, ε]
    rw [fourierCoeff_xorVec_singleton]
    by_cases hneg : fourierCoeff f {i} < 0
    · simp [hneg, boolSign_true, abs_of_neg hneg]
    · have hnonneg : 0 ≤ fourierCoeff f {i} := not_lt.mp hneg
      simp [hneg, boolSign_false, abs_of_nonneg hnonneg]
  rw [hsum]
  exact sum_levelOne_fourierCoeff_le_majorityBool hgBool

/-- Signed level-1 Fourier weight equality characterization: for odd $n$ and any
$\{\pm 1\}$-valued Boolean function $f$,
$\sum_{i=1}^n |\widehat{f}(\{i\})| = \sum_{i=1}^n \widehat{\Maj_n}(\{i\})$ if and only if
$f$ is a signed majority function (`isSignedMajorityBool n f`). -/
theorem sum_abs_levelOne_fourierCoeff_eq_iff {n : ℕ} (hn : Odd n)
    {f : Hypercube n → ℝ} (hfBool : IsBoolValued f) :
    ((∑ i : Fin n, |fourierCoeff f {i}|) = ∑ i : Fin n, fourierCoeff (majorityBool n) {i}) ↔
      isSignedMajorityBool n f := by
  constructor
  · intro heq
    let ε : Hypercube n := fun i ↦ decide (fourierCoeff f {i} < 0)
    let g : Hypercube n → ℝ := fun x ↦ f (xorVec ε x)
    have hgBool : IsBoolValued g := fun x ↦ hfBool (xorVec ε x)
    have hsum : (∑ i : Fin n, |fourierCoeff f {i}|) = ∑ i : Fin n, fourierCoeff g {i} := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [g, ε]
      rw [fourierCoeff_xorVec_singleton]
      by_cases hneg : fourierCoeff f {i} < 0
      · simp [hneg, boolSign_true, abs_of_neg hneg]
      · have hnonneg : 0 ≤ fourierCoeff f {i} := not_lt.mp hneg
        simp [hneg, boolSign_false, abs_of_nonneg hnonneg]
    rw [hsum] at heq
    have hgmaj : g = majorityBool n :=
      (sum_levelOne_fourierCoeff_eq_majorityBool_iff hn hgBool).mp heq
    refine isSignedMajorityBool_iff.mpr ⟨ε, funext fun x ↦ ?_⟩
    rw [signedMajorityBool_def]
    calc
      f x = g (xorVec ε x) := by dsimp [g]; rw [xorVec_cancel_left]
      _ = majorityBool n (xorVec ε x) := congrFun hgmaj (xorVec ε x)
  · intro hsm
    obtain ⟨ε, rfl⟩ := isSignedMajorityBool_iff.mp hsm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heval : (signedMajorityBool n ε) = fun x ↦ majorityBool n (xorVec ε x) := by
      ext x; rw [signedMajorityBool_def]
    rw [heval, fourierCoeff_xorVec_singleton, abs_mul,
      abs_of_nonneg (fourierCoeff_majorityBool_singleton_nonneg hn i)]
    cases ε i <;> simp [boolSign_false, boolSign_true]

end LemmaTwo

/-! ### Section 4 Theorem: Literal Counterexample and Sharp Repair -/

section MainTheorem

/-- Counterexample witnessing that for every odd $n$ and every $p \in \mathbb{R}$, the negated
majority $-\Maj_n$ is unbiased and $\{\pm 1\}$-valued, satisfies $-\Maj_n \ne \Maj_n$, and yet
attains the exact same erasure objective $\Phi_p(-\Maj_n) = \Phi_p(\Maj_n)$. -/
theorem neg_majorityBool_counterexample {n : ℕ} (hn : Odd n) (p : ℝ) :
    IsBoolValued (fun x ↦ -majorityBool n x) ∧
      isUnbiased (fun x ↦ -majorityBool n x) ∧
      (fun x ↦ -majorityBool n x) ≠ majorityBool n ∧
      erasureObj p (fun x ↦ -majorityBool n x) = erasureObj p (majorityBool n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BooleanFunction.isBoolValued_iff]
    intro x
    rcases isBoolValued_majorityBool n x with h1 | h1
    · right; linarith
    · left; linarith
  · exact isUnbiased_neg (isUnbiased_majorityBool_of_odd hn)
  · intro heq
    let x₀ : Hypercube n := fun _ ↦ false
    have hx₀ := congrFun heq x₀
    rcases isBoolValued_majorityBool n x₀ with h1 | h1 <;> linarith
  · exact erasureObj_neg p (majorityBool n)

/-- Refutation of literal uniqueness ($f \ne \Maj_n$) for small-$p$ optimality of $\Maj_n$: for
every odd $n$, no threshold $p_0 > 0$ forces $\Phi_p(f) < \Phi_p(\Maj_n)$ for all unbiased
$\{\pm 1\}$-valued $f \ne \Maj_n$ and $p \in (0, p_0)$. -/
theorem not_strict_unique_literal {n : ℕ} (hn : Odd n) :
    ¬ ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p ∈ Set.Ioo (0 : ℝ) p₀,
      ∀ f : Hypercube n → ℝ, IsBoolValued f → isUnbiased f → f ≠ majorityBool n →
        erasureObj p f < erasureObj p (majorityBool n) := by
  rintro ⟨p₀, hp₀, h⟩
  have hp : p₀ / 2 ∈ Set.Ioo (0 : ℝ) p₀ := ⟨by linarith, by linarith⟩
  obtain ⟨hfBool, hfUnbiased, hne, heq⟩ := neg_majorityBool_counterexample hn (p₀ / 2)
  have hlt := h (p₀ / 2) hp (fun x ↦ -majorityBool n x) hfBool hfUnbiased hne
  linarith

/-- Small-$p$ optimality of majority: for each fixed odd $n$, there exists $p_0 > 0$ such that
for all $p \in (0, p_0)$ and every unbiased $\{\pm 1\}$-valued Boolean function $f$,
$\Phi_p(f) \le \Phi_p(\Maj_n)$, with strict inequality whenever $f$ is not a signed majority
function (`¬ isSignedMajorityBool n f`). -/
theorem exists_threshold_majorityBool_optimal {n : ℕ} (hn : Odd n) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p ∈ Set.Ioo (0 : ℝ) p₀,
      ∀ f : Hypercube n → ℝ, IsBoolValued f → isUnbiased f →
        erasureObj p f ≤ erasureObj p (majorityBool n) ∧
          (¬ isSignedMajorityBool n f → erasureObj p f < erasureObj p (majorityBool n)) := by
  classical
  let B : Finset (Hypercube n → Bool) :=
    Finset.univ.filter fun b ↦
      isUnbiased (fun x ↦ boolSign (b x)) ∧ ¬ isSignedMajorityBool n (fun x ↦ boolSign (b x))
  by_cases hB : B.Nonempty
  · let gap : (Hypercube n → Bool) → ℝ := fun b ↦
      (∑ i : Fin n, fourierCoeff (majorityBool n) {i}) -
        ∑ i : Fin n, |fourierCoeff (fun x ↦ boolSign (b x)) {i}|
    have hgap_pos : ∀ b ∈ B, 0 < gap b := by
      intro b hb
      have hmem := (Finset.mem_filter.mp hb).2
      have hbBool : IsBoolValued (fun x ↦ boolSign (b x)) := by
        rw [BooleanFunction.isBoolValued_iff]
        intro x
        exact CommunicationComplexity.boolSign_eq_one_or_neg_one (b x)
      have hle := sum_abs_levelOne_fourierCoeff_le_majorityBool hbBool
      have hne : (∑ i : Fin n, |fourierCoeff (fun x ↦ boolSign (b x)) {i}|) ≠
          ∑ i : Fin n, fourierCoeff (majorityBool n) {i} := by
        intro heq
        exact hmem.2 ((sum_abs_levelOne_fourierCoeff_eq_iff hn hbBool).mp heq)
      dsimp [gap]
      exact lt_of_le_of_ne (sub_nonneg.mpr hle) (sub_ne_zero.mpr hne.symm).symm
    let δ : ℝ := B.inf' hB gap
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hB).mpr hgap_pos
    let C : ℝ := ((n : ℝ) - 1) * Real.sqrt n + (Nat.choose n 2 : ℝ)
    have hn_pos : 1 ≤ n := Odd.pos hn
    have hC_nonneg : 0 ≤ C := by
      dsimp [C]
      have h1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        linarith
      positivity
    let C' : ℝ := C + 1
    have hC'_pos : 0 < C' := by dsimp [C']; linarith
    refine ⟨min (δ / (4 * C')) 1, lt_min (div_pos hδ_pos (by positivity)) zero_lt_one, ?_⟩
    intro p hp f hfBool hfUnbiased
    have hp0 : 0 < p := hp.1
    have hp_lt_min : p < min (δ / (4 * C')) 1 := hp.2
    have hp1 : p ≤ 1 := (hp_lt_min.trans_le (min_le_right _ _)).le
    have hp_lt_div : p < δ / (4 * C') := hp_lt_min.trans_le (min_le_left _ _)
    by_cases hsm : isSignedMajorityBool n f
    · obtain ⟨ε, rfl⟩ := isSignedMajorityBool_iff.mp hsm
      refine ⟨(erasureObj_signedMajorityBool p ε).le, fun hnot ↦ absurd hsm hnot⟩
    · have hlt : erasureObj p f < erasureObj p (majorityBool n) := by
        let b : Hypercube n → Bool := fun x ↦ decide (f x = -1)
        have hbf : (fun x ↦ boolSign (b x)) = f := by
          ext x
          dsimp [b]
          rcases hfBool x with h1 | h1
          · rw [h1]; norm_num [boolSign_false]
          · rw [h1]; simp [boolSign_true]
        have hbmem : b ∈ B := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_, ?_⟩
          · rwa [hbf]
          · rwa [hbf]
        have hδ_le : δ ≤ gap b := Finset.inf'_le gap hbmem
        rw [show gap b = (∑ i : Fin n, fourierCoeff (majorityBool n) {i}) -
            ∑ i : Fin n, |fourierCoeff f {i}| by dsimp [gap]; rw [hbf]] at hδ_le
        have hL1maj : (∑ i : Fin n, |fourierCoeff (majorityBool n) {i}|) =
            ∑ i : Fin n, fourierCoeff (majorityBool n) {i} := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact abs_of_nonneg (fourierCoeff_majorityBool_singleton_nonneg hn i)
        have hmaj_err := abs_erasureObj_sub_firstOrder_le hp0.le hp1
          (isBoolValued_majorityBool n) (isUnbiased_majorityBool_of_odd hn)
        rw [hL1maj] at hmaj_err
        have hf_err := abs_erasureObj_sub_firstOrder_le hp0.le hp1 hfBool hfUnbiased
        have hmaj_lb : p * (∑ i : Fin n, fourierCoeff (majorityBool n) {i}) - C * p ^ 2 ≤
            erasureObj p (majorityBool n) := by
          have h := (abs_le.mp hmaj_err).1
          dsimp [C]
          linarith
        have hf_ub : erasureObj p f ≤ p * (∑ i : Fin n, |fourierCoeff f {i}|) + C * p ^ 2 := by
          have h := (abs_le.mp hf_err).2
          dsimp [C]
          linarith
        have h4Cp : p * (4 * C') < δ := (lt_div_iff₀ (by positivity)).mp hp_lt_div
        have h2Cp : 2 * C * p < δ / 2 := by
          dsimp [C'] at h4Cp
          nlinarith
        have hgap_mul : p * δ ≤ p * ((∑ i : Fin n, fourierCoeff (majorityBool n) {i}) -
            ∑ i : Fin n, |fourierCoeff f {i}|) :=
          mul_le_mul_of_nonneg_left hδ_le hp0.le
        have hdiff_gt : 0 < erasureObj p (majorityBool n) - erasureObj p f := by
          calc
            0 < p * (δ / 2) := mul_pos hp0 (half_pos hδ_pos)
            _ = p * δ - (δ / 2) * p := by ring
            _ < p * δ - 2 * C * p ^ 2 := by nlinarith
            _ ≤ p * ((∑ i : Fin n, fourierCoeff (majorityBool n) {i}) -
                  ∑ i : Fin n, |fourierCoeff f {i}|) - 2 * C * p ^ 2 := by linarith
            _ = (p * (∑ i : Fin n, fourierCoeff (majorityBool n) {i}) - C * p ^ 2) -
                  (p * (∑ i : Fin n, |fourierCoeff f {i}|) + C * p ^ 2) := by ring
            _ ≤ erasureObj p (majorityBool n) - erasureObj p f := by linarith
        linarith
      exact ⟨hlt.le, fun _ ↦ hlt⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    refine ⟨1, zero_lt_one, fun p _ f hfBool hfUnbiased ↦ ?_⟩
    by_cases hsm : isSignedMajorityBool n f
    · obtain ⟨ε, rfl⟩ := isSignedMajorityBool_iff.mp hsm
      exact ⟨(erasureObj_signedMajorityBool p ε).le, fun hnot ↦ absurd hsm hnot⟩
    · exfalso
      let b : Hypercube n → Bool := fun x ↦ decide (f x = -1)
      have hbf : (fun x ↦ boolSign (b x)) = f := by
        ext x
        dsimp [b]
        rcases hfBool x with h1 | h1
        · rw [h1]; norm_num [boolSign_false]
        · rw [h1]; simp [boolSign_true]
      have hbmem : b ∈ B := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_, ?_⟩
        · rwa [hbf]
        · rwa [hbf]
      rw [hB] at hbmem
      exact Finset.notMem_empty b hbmem

/-- Equality characterization for small-$p$ optimality of $\Maj_n$: for each fixed odd $n$,
there exists $p_0 > 0$ such that for all $p \in (0, p_0)$ and every unbiased $\{\pm 1\}$-valued
Boolean function $f$, $\Phi_p(f) \le \Phi_p(\Maj_n)$ holds and $\Phi_p(f) = \Phi_p(\Maj_n)$
if and only if $f$ is a signed majority function. -/
theorem exists_threshold_majorityBool_eq_iff {n : ℕ} (hn : Odd n) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p ∈ Set.Ioo (0 : ℝ) p₀,
      ∀ f : Hypercube n → ℝ, IsBoolValued f → isUnbiased f →
        erasureObj p f ≤ erasureObj p (majorityBool n) ∧
          (erasureObj p f = erasureObj p (majorityBool n) ↔ isSignedMajorityBool n f) := by
  obtain ⟨p₀, hp₀, hopt⟩ := exists_threshold_majorityBool_optimal hn
  refine ⟨p₀, hp₀, fun p hp f hfBool hfUnbiased ↦ ?_⟩
  obtain ⟨hle, hlt⟩ := hopt p hp f hfBool hfUnbiased
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hsm ↦ ?_⟩⟩
  · by_contra hnot
    exact (hlt hnot).ne heq
  · obtain ⟨ε, rfl⟩ := isSignedMajorityBool_iff.mp hsm
    exact erasureObj_signedMajorityBool p ε

/-- Non-vacuity witnesses on $n = 3$: `-majorityBool 3` is an unbiased Boolean function distinct
from `majorityBool 3` that is a signed majority, while the dictator `fun x ↦ boolSign (x 0)`
is an unbiased Boolean function that is not a signed majority. -/
theorem nonvacuity_smallErasureOptimality :
    (IsBoolValued (fun x : Hypercube 3 ↦ -majorityBool 3 x) ∧
      isUnbiased (fun x : Hypercube 3 ↦ -majorityBool 3 x) ∧
      (fun x : Hypercube 3 ↦ -majorityBool 3 x) ≠ majorityBool 3 ∧
      isSignedMajorityBool 3 (fun x : Hypercube 3 ↦ -majorityBool 3 x)) ∧
    (IsBoolValued (fun x : Hypercube 3 ↦ boolSign (x 0)) ∧
      isUnbiased (fun x : Hypercube 3 ↦ boolSign (x 0)) ∧
      ¬ isSignedMajorityBool 3 (fun x : Hypercube 3 ↦ boolSign (x 0))) := by
  have hn3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hneg := neg_majorityBool_counterexample hn3 0
  refine ⟨⟨hneg.1, hneg.2.1, hneg.2.2.1, isSignedMajorityBool_neg_majorityBool hn3⟩, ?_⟩
  refine ⟨fun x ↦ CommunicationComplexity.boolSign_eq_one_or_neg_one (x 0), ?_, ?_⟩
  · refine isUnbiased_of_antipodal_neg fun x ↦ ?_
    simp [BooleanFunction.antipodal_apply, boolSign_not]
  · intro h
    obtain ⟨ε, heq⟩ := isSignedMajorityBool_iff.mp h
    let x : Hypercube 3 := fun i ↦ if i = 0 then ε 0 else if i = 1 then !ε 1 else ε 2
    let z : Hypercube 3 := fun i ↦ if i = 0 then ε 0 else !ε i
    have hx_val : boolSign (x 0) = boolSign (ε 0) := rfl
    have hz_val : boolSign (z 0) = boolSign (ε 0) := rfl
    have hx_maj : signedMajorityBool 3 ε x = 1 := by
      rw [signedMajorityBool_def]
      refine majorityBool_of_nonneg ?_
      rw [Fin.sum_univ_three]
      have h0 : xorVec ε x 0 = false := by rw [xorVec_apply]; dsimp [x]; cases ε 0 <;> simp
      have h1 : xorVec ε x 1 = true := by rw [xorVec_apply]; dsimp [x]; cases ε 1 <;> simp
      have h2 : xorVec ε x 2 = false := by rw [xorVec_apply]; dsimp [x]; cases ε 2 <;> simp
      rw [h0, h1, h2, boolSign_false, boolSign_true]
      norm_num
    have hz_maj : signedMajorityBool 3 ε z = -1 := by
      rw [signedMajorityBool_def]
      refine majorityBool_of_neg ?_
      rw [Fin.sum_univ_three]
      have h0 : xorVec ε z 0 = false := by rw [xorVec_apply]; dsimp [z]; cases ε 0 <;> simp
      have h1 : xorVec ε z 1 = true := by rw [xorVec_apply]; dsimp [z]; cases ε 1 <;> simp
      have h2 : xorVec ε z 2 = true := by rw [xorVec_apply]; dsimp [z]; cases ε 2 <;> simp
      rw [h0, h1, h2, boolSign_false, boolSign_true]
      norm_num
    have h1 := congrFun heq x
    have h2 := congrFun heq z
    rw [hx_val, hx_maj] at h1
    rw [hz_val, hz_maj] at h2
    linarith

end MainTheorem

end Papers.arxiv_2510_20013
