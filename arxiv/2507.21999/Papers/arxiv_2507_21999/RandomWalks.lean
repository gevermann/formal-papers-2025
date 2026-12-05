module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heorhii Zhylinskyi, "Random braids and
   random walks on finite groups", arXiv:2507.21999v1, https://arxiv.org/abs/2507.21999v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Papers.arxiv_2507_21999.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Topology.Algebra.Monoid

/-!
# Random Walks on Finite Presented Groups

This module formalizes Section 3 of H. M. Zhylinskyi, *Random braids and random walks on finite
groups* (`arXiv:2507.21999`), under standard Lean axioms:

* **Theorem 3.1 (`thm-limit`)**: Convergence in distribution of a doubly stochastic Cayley random
  walk `RW(G, P)` on a finite presented group `G = ⟨S | R⟩` (`isPrimitive_of_hasOddRelator`,
  `tendsto_pow_uniform_of_hasOddRelator`, `thm_limit_odd_relator`,
  `tendsto_pow_even_of_allEvenRelators`, `tendsto_pow_odd_of_allEvenRelators`,
  `thm_limit_even_relators_even`, `thm_limit_even_relators_odd`).
* **Corollary 3.1 (`cor-main`)**: Limiting expectations `E[f(X_n)]`, `E[f(X_{2n})]`, and
  `E[f(X_{2n+1})]` (`cor_main_odd_relator`, `cor_main_even_relators_even`,
  `cor_main_even_relators_odd`, `tendsto_of_even_and_odd`).
* **Proposition 3.1 (`prp-cyclic`)**: Exact word length and limiting expected word length for
  cyclic groups `ℤ_m` according to `m mod 4` (`cyclicPresentation`,
  `wordLength_cyclicPresentation`, `prp_cyclic_mod4_odd`, `prp_cyclic_mod4_two`,
  `prp_cyclic_mod4_zero`, `avg_wordLength_cyclic`).
* **Proposition 3.2 (`prp-prod`)**: Direct product presentations, additivity of word length, and
  limiting expected word length on `G₁ × G₂` (`prodPresentation`, `wordLength_prodPresentation`,
  `prp_prod`).
* **Corollary 3.2 (`cor-abelian`)**: Limiting expected word length on `ℤ_{n₁} × ⋯ × ℤ_{n_k}` with
  `k ≥ 2` and `n_i ≥ 1` (in particular `n_i > 1`) (`piCyclicPresentation`,
  `wordLength_piCyclicPresentation`, `cor_abelian`).
-/

namespace Papers.arxiv_2507_21999

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology

/-! ## Helper lemmas on nonnegative matrices and Cayley walks -/

section MatrixWalkHelpers

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma pow_nonneg_of_nonneg {A : Matrix α α ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ (n : ℕ) (i j : α), 0 ≤ (A ^ n) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | n + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg_of_nonneg hA n i k) (hA k j)

private lemma pow_add_ge_mul {A : Matrix α α ℝ} (hA : ∀ i j, 0 ≤ A i j) (m n : ℕ) (a b c : α) :
    (A ^ m) a b * (A ^ n) b c ≤ (A ^ (m + n)) a c := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun k => (A ^ m) a k * (A ^ n) k c)
    (fun k _ => mul_nonneg (pow_nonneg_of_nonneg hA m a k) (pow_nonneg_of_nonneg hA n k c))
    (Finset.mem_univ b)

private lemma tendsto_pow_uniform_of_isPrimitive_doublyStochastic [Nonempty α]
    {A : Matrix α α ℝ} (hA_ds : A ∈ doublyStochastic ℝ α) (hA_prim : A.IsPrimitive) (a b : α) :
    Tendsto (fun n => (A ^ n) a b) atTop (𝓝 ((Fintype.card α : ℝ)⁻¹)) := by
  set v : α → ℝ := fun _ => 1
  set w : α → ℝ := fun _ => (Fintype.card α : ℝ)⁻¹
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hAv : A *ᵥ v = (1 : ℝ) • v := by
    ext i; simp only [mulVec, dotProduct, v, mul_one, Pi.smul_apply, smul_eq_mul]
    exact sum_row_of_mem_doublyStochastic hA_ds i
  have hAw : Aᵀ *ᵥ w = (1 : ℝ) • w := by
    ext j; simp only [mulVec, dotProduct, transpose_apply, w, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hA_ds j, one_mul]
  have hwv : w ⬝ᵥ v = 1 := by
    simp only [dotProduct, w, v, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  obtain ⟨ρ, hρ, C, _, hexp, _⟩ :=
    hA_prim.exists_norm_pow_sub_vecMulVec_le zero_lt_one (fun _ => zero_lt_one) hAv hAw hwv
  have hlim0 : Tendsto (fun k : ℕ => C * ρ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul C
  have hsub0 : Tendsto (fun k : ℕ => (A ^ k) a b - (Fintype.card α : ℝ)⁻¹) atTop (𝓝 0) :=
    squeeze_zero_norm' (by
      filter_upwards [eventually_ge_atTop 1] with k hk
      simpa only [inv_one, one_smul, vecMulVec_apply, v, w, one_mul, Real.norm_eq_abs]
        using (hexp k hk).2 a b) hlim0
  simpa only [sub_add_cancel, zero_add] using
    hsub0.add (tendsto_const_nhds (x := (Fintype.card α : ℝ)⁻¹))

end MatrixWalkHelpers

private lemma presentedGroup_mk_eq_one {S : Type*} {R : Set (FreeGroup S)} {r : FreeGroup S}
    (hr : r ∈ R) : PresentedGroup.mk R r = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hr)

private lemma presentedGroup_hom_ext {S H : Type*} [Group H] {R : Set (FreeGroup S)}
    {f g : PresentedGroup R →* H}
    (h : ∀ s : S, f (PresentedGroup.of s) = g (PresentedGroup.of s)) : f = g := by
  have hcomp : f.comp (PresentedGroup.mk R) = g.comp (PresentedGroup.mk R) :=
    FreeGroup.ext_hom _ _ fun s => h s
  exact MonoidHom.ext fun y => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective R y
    exact DFunLike.congr_fun hcomp w

private lemma zmod2_add_one_eq_zero_iff (z : ZMod 2) : z + 1 = 0 ↔ z ≠ 0 := by
  have h : z = 0 ∨ z = 1 := by
    rcases z with ⟨_ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hn (Nat.not_lt.mpr (Nat.le_add_left 2 n))
  rcases h with rfl | rfl <;> decide

/-- Extract doubly stochasticity from `GroupPresentation.IsCayleyWalkMatrix`. -/
lemma isCayleyWalkMatrix_mem_doublyStochastic {S G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {R : Set (FreeGroup S)} {gp : GroupPresentation R G} {P : Matrix G G ℝ}
    (hP : gp.IsCayleyWalkMatrix P) : P ∈ doublyStochastic ℝ G :=
  ((gp.isCayleyWalkMatrix_iff P).mp hP).1

/-- Extract the positivity characterization from `GroupPresentation.IsCayleyWalkMatrix`. -/
lemma isCayleyWalkMatrix_pos_iff {S G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {R : Set (FreeGroup S)} {gp : GroupPresentation R G} {P : Matrix G G ℝ}
    (hP : gp.IsCayleyWalkMatrix P) (a b : G) : 0 < P a b ↔ gp.cayleyAdj a b :=
  ((gp.isCayleyWalkMatrix_iff P).mp hP).2 a b

private lemma pow_pos_of_evalWord {S G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {R : Set (FreeGroup S)} {gp : GroupPresentation R G} {P : Matrix G G ℝ}
    (hP : gp.IsCayleyWalkMatrix P) (L : List (S × Bool)) (a : G) :
    0 < (P ^ L.length) a (a * gp.evalWord L) := by
  have hnn : ∀ x y, 0 ≤ P x y := fun _ _ =>
    nonneg_of_mem_doublyStochastic (isCayleyWalkMatrix_mem_doublyStochastic hP)
  induction L generalizing a with
  | nil => simp
  | cons p L ih =>
    rcases p with ⟨s, b⟩
    have hstep : ∃ a', gp.cayleyAdj a a' ∧ a * gp.evalWord ((s, b) :: L) = a' * gp.evalWord L := by
      cases b with
      | true =>
        exact ⟨a * gp.gen s, (gp.cayleyAdj_iff _ _).mpr ⟨s, Or.inl rfl⟩,
          by rw [gp.evalWord_cons_true, mul_assoc]⟩
      | false =>
        exact ⟨a * (gp.gen s)⁻¹, (gp.cayleyAdj_iff _ _).mpr ⟨s, Or.inr rfl⟩,
          by rw [gp.evalWord_cons_false, mul_assoc]⟩
    rcases hstep with ⟨a', hadj, heq⟩
    have h1 : 0 < P a a' := (isCayleyWalkMatrix_pos_iff hP a a').mpr hadj
    rw [heq, List.length_cons, add_comm]
    calc (0 : ℝ) < (P ^ 1) a a' * (P ^ L.length) a' (a' * gp.evalWord L) := by
          rw [pow_one]; exact mul_pos h1 (ih a')
      _ ≤ (P ^ (1 + L.length)) a (a' * gp.evalWord L) :=
          pow_add_ge_mul hnn 1 L.length a a' (a' * gp.evalWord L)

private lemma pow_two_mul_diag_pos {S G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {R : Set (FreeGroup S)} {gp : GroupPresentation R G} {P : Matrix G G ℝ}
    (hP : gp.IsCayleyWalkMatrix P) (s₀ : S) (a : G) : ∀ t : ℕ, 0 < (P ^ (2 * t)) a a
  | 0 => by simp
  | t + 1 => by
    have hnn : ∀ x y, 0 ≤ P x y := fun _ _ =>
      nonneg_of_mem_doublyStochastic (isCayleyWalkMatrix_mem_doublyStochastic hP)
    have h2 : 0 < (P ^ 2) a a := by
      have h := pow_pos_of_evalWord hP [(s₀, true), (s₀, false)] a
      have hev : gp.evalWord [(s₀, true), (s₀, false)] = 1 := by
        simp [gp.evalWord_cons_true, gp.evalWord_cons_false]
      simpa [hev] using h
    rw [Nat.mul_succ]
    exact lt_of_lt_of_le (mul_pos (pow_two_mul_diag_pos hP s₀ a t) h2)
      (pow_add_ge_mul hnn (2 * t) 2 a a a)

private lemma nonempty_gen_of_isCayleyWalkMatrix {S G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {R : Set (FreeGroup S)} {gp : GroupPresentation R G} {P : Matrix G G ℝ}
    (hP : gp.IsCayleyWalkMatrix P) : Nonempty S := by
  have hsum : ∑ b : G, P 1 b = 1 :=
    sum_row_of_mem_doublyStochastic (isCayleyWalkMatrix_mem_doublyStochastic hP) 1
  have hex : ∃ b : G, 0 < P 1 b := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos (s := (Finset.univ : Finset G)) fun b _ => hall b]
  obtain ⟨b, hb⟩ := hex
  obtain ⟨s, _⟩ := (gp.cayleyAdj_iff 1 b).mp ((isCayleyWalkMatrix_pos_iff hP 1 b).mp hb)
  exact ⟨s⟩

private lemma sum_filter_even_odd_eq_half {S G : Type*} [Group G] [Fintype G]
    {R : Set (FreeGroup S)} (gp : GroupPresentation R G)
    (hEven : GroupPresentation.AllEvenRelators R) (f : G → ℝ) (s : S)
    (hinv : ∀ g : G, f (g * gp.gen s) = f g) :
    (2 : ℝ) * (∑ g ∈ Finset.univ.filter fun g => Even (gp.wordLength g), f g) = ∑ g : G, f g ∧
    (2 : ℝ) * (∑ g ∈ Finset.univ.filter fun g => Odd (gp.wordLength g), f g) = ∑ g : G, f g := by
  have hflip : ∀ g : G, Even (gp.wordLength (g * gp.gen s)) ↔ Odd (gp.wordLength g) := by
    intro g
    rw [gp.even_wordLength_iff_lengthParity_eq_one hEven,
      gp.odd_wordLength_iff_lengthParity_ne_one hEven, map_mul, gp.lengthParity_gen hEven s]
    exact zmod2_add_one_eq_zero_iff (Multiplicative.toAdd (gp.lengthParity hEven g))
  have heq : ∑ g ∈ Finset.univ.filter fun g => Even (gp.wordLength g), f g =
      ∑ g ∈ Finset.univ.filter fun g => Odd (gp.wordLength g), f g := by
    refine Finset.sum_bij (fun g _ => g * gp.gen s) ?_ (fun _ _ _ _ h => mul_right_cancel h) ?_
      (fun g _ => (hinv g).symm)
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [← Nat.not_even_iff_odd, hflip, Nat.not_odd_iff_even]; exact hg
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨g * (gp.gen s)⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := hflip (g * (gp.gen s)⁻¹)
      have hmul : g * (gp.gen s)⁻¹ * gp.gen s = g := by group
      rw [hmul, ← Nat.not_even_iff_odd] at h
      exact not_not.mp fun hne => (Nat.not_even_iff_odd.mpr hg) (h.mpr hne)
  have hpart : (∑ g ∈ Finset.univ.filter fun g => Even (gp.wordLength g), f g) +
      (∑ g ∈ Finset.univ.filter fun g => Odd (gp.wordLength g), f g) = ∑ g : G, f g := by
    have hodd : Finset.univ.filter (fun g : G => Odd (gp.wordLength g)) =
        Finset.univ.filter (fun g : G => ¬ Even (gp.wordLength g)) := by
      ext g; simp [Nat.not_even_iff_odd]
    rw [hodd]; exact Finset.sum_filter_add_sum_filter_not Finset.univ _ _
  constructor <;> linarith

/-! ## Theorem 3.1: Limiting distribution of doubly stochastic Cayley random walks -/

section Theorem31

variable {S G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {R : Set (FreeGroup S)} {gp : GroupPresentation R G} {P : Matrix G G ℝ}

/-- If a finite presented group has an odd-length relator, then every doubly stochastic Cayley
random walk transition matrix `P` is primitive. -/
theorem isPrimitive_of_hasOddRelator (hP : gp.IsCayleyWalkMatrix P)
    (hOdd : GroupPresentation.HasOddRelator R) : P.IsPrimitive := by
  have hnn : ∀ a b : G, 0 ≤ P a b := fun _ _ =>
    nonneg_of_mem_doublyStochastic (isCayleyWalkMatrix_mem_doublyStochastic hP)
  obtain ⟨r, hrR, hrPar⟩ := (GroupPresentation.hasOddRelator_iff R).mp hOdd
  obtain ⟨L_r, hLr⟩ := Quot.exists_rep r
  have hr_eq : FreeGroup.mk L_r = r := hLr
  rw [← hr_eq] at hrR hrPar
  have hL_odd : Odd L_r.length := by
    rw [GroupPresentation.freeWordParity_mk] at hrPar
    rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even]
    intro h0; apply hrPar
    change Multiplicative.ofAdd (L_r.length : ZMod 2) = Multiplicative.ofAdd (0 : ZMod 2)
    rw [h0]
  have hL_eval : gp.evalWord L_r = 1 := by
    rw [gp.evalWord_def, gp.freeHom_apply, presentedGroup_mk_eq_one hrR, map_one]
  obtain ⟨s₀⟩ := nonempty_gen_of_isCayleyWalkMatrix hP
  set m := L_r.length
  have hm_pos : 0 < m := by rcases hL_odd with ⟨k, hk⟩; omega
  have hdiag_ge : ∀ (a : G) (k : ℕ), m ≤ k → 0 < (P ^ k) a a := by
    intro a k hk
    by_cases hev : Even k
    · rcases hev with ⟨t, ht⟩
      rw [show k = 2 * t by omega]; exact pow_two_mul_diag_pos hP s₀ a t
    · obtain ⟨t, ht⟩ : ∃ t, k - m = 2 * t := by
        rcases hL_odd with ⟨a', _⟩
        rcases Nat.not_even_iff_odd.mp hev with ⟨b', _⟩
        exact ⟨b' - a', by omega⟩
      have hm_diag : 0 < (P ^ m) a a := by simpa [hL_eval] using pow_pos_of_evalWord hP L_r a
      have hrem_diag : 0 < (P ^ (k - m)) a a := by rw [ht]; exact pow_two_mul_diag_pos hP s₀ a t
      rw [← Nat.add_sub_of_le hk]
      exact lt_of_lt_of_le (mul_pos hm_diag hrem_diag) (pow_add_ge_mul hnn m (k - m) a a a)
  set D : ℕ := Finset.univ.sup gp.wordLength
  refine ⟨hnn, D + m, Nat.add_pos_right D hm_pos, fun a b => ?_⟩
  obtain ⟨L, hL_len, hL_eval'⟩ := gp.exists_word_of_wordLength (a⁻¹ * b)
  have hL_le : L.length ≤ D := hL_len ▸ Finset.le_sup (f := gp.wordLength) (Finset.mem_univ _)
  have hwalk : 0 < (P ^ L.length) a b := by simpa [hL_eval'] using pow_pos_of_evalWord hP L a
  have htail : 0 < (P ^ (D + m - L.length)) b b := hdiag_ge b (D + m - L.length) (by omega)
  rw [← show L.length + (D + m - L.length) = D + m by omega]
  exact lt_of_lt_of_le (mul_pos hwalk htail) (pow_add_ge_mul hnn L.length (D + m - L.length) a b b)

/-- Matrix-power form of Theorem 3.1 in the odd-relator case: `(P^n)_{a,b} → 1 / |G|`. -/
theorem tendsto_pow_uniform_of_hasOddRelator (hP : gp.IsCayleyWalkMatrix P)
    (hOdd : GroupPresentation.HasOddRelator R) (a b : G) :
    Tendsto (fun n => (P ^ n) a b) atTop (𝓝 ((Fintype.card G : ℝ)⁻¹)) :=
  tendsto_pow_uniform_of_isPrimitive_doublyStochastic
    (isCayleyWalkMatrix_mem_doublyStochastic hP) (isPrimitive_of_hasOddRelator hP hOdd) a b

/-- **Theorem 3.1 (odd-relator case)**: If a finite presented group has an odd-length relator, then
a doubly stochastic Cayley random walk converges in distribution to the uniform distribution on
`G`. -/
theorem thm_limit_odd_relator [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (hP : gp.IsCayleyWalkMatrix P) (hOdd : GroupPresentation.HasOddRelator R) (g : G) :
    Tendsto
      (fun n =>
        (GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)
          {ω : ℕ → G | ω n = g}).toReal)
      atTop (𝓝 ((Fintype.card G : ℝ)⁻¹)) := by
  simp_rw [GroupPresentation.rwMeasure_eval_singleton]
  exact tendsto_pow_uniform_of_hasOddRelator hP hOdd 1 g

private lemma parity_of_pow_ne_zero (hP : gp.IsCayleyWalkMatrix P)
    (hEven : GroupPresentation.AllEvenRelators R) :
    ∀ (n : ℕ) (a b : G), (P ^ n) a b ≠ 0 →
      gp.lengthParity hEven b = gp.lengthParity hEven a * Multiplicative.ofAdd (n : ZMod 2)
  | 0, a, b, hne => by
    have hab : a = b := by by_contra h; exact hne (by simp [h])
    subst hab; simp
  | n + 1, a, b, hne => by
    rw [pow_succ, Matrix.mul_apply] at hne
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hnn : 0 ≤ P c b :=
      nonneg_of_mem_doublyStochastic (isCayleyWalkMatrix_mem_doublyStochastic hP)
    have hc2_pos : 0 < P c b := lt_of_le_of_ne hnn (right_ne_zero_of_mul hc).symm
    obtain ⟨s, hs | hs⟩ :=
      (gp.cayleyAdj_iff c b).mp ((isCayleyWalkMatrix_pos_iff hP c b).mp hc2_pos)
    · have ih := parity_of_pow_ne_zero hP hEven n a c (left_ne_zero_of_mul hc)
      rw [hs, map_mul, gp.lengthParity_gen hEven s, ih, mul_assoc, ← ofAdd_add]
      congr 2; push_cast; rfl
    · have ih := parity_of_pow_ne_zero hP hEven n a c (left_ne_zero_of_mul hc)
      have hinv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) := by
        decide
      rw [hs, map_mul, map_inv, gp.lengthParity_gen hEven s, hinv, ih, mul_assoc, ← ofAdd_add]
      congr 2; push_cast; rfl

private lemma pow_two_mul_eq_zero_of_odd (hP : gp.IsCayleyWalkMatrix P)
    (hEven : GroupPresentation.AllEvenRelators R) (n : ℕ) {a b : G}
    (ha : Even (gp.wordLength a)) (hb : Odd (gp.wordLength b)) : (P ^ (2 * n)) a b = 0 := by
  by_contra hne
  have hpar := parity_of_pow_ne_zero hP hEven (2 * n) a b hne
  rw [(gp.even_wordLength_iff_lengthParity_eq_one hEven a).mp ha,
    ZMod.natCast_eq_zero_iff_even.mpr (even_two_mul n), one_mul] at hpar
  exact (gp.odd_wordLength_iff_lengthParity_ne_one hEven b).mp hb hpar

private lemma pow_two_mul_add_one_eq_zero_of_even (hP : gp.IsCayleyWalkMatrix P)
    (hEven : GroupPresentation.AllEvenRelators R) (n : ℕ) {a b : G}
    (ha : Even (gp.wordLength a)) (hb : Even (gp.wordLength b)) : (P ^ (2 * n + 1)) a b = 0 := by
  by_contra hne
  have hpar := parity_of_pow_ne_zero hP hEven (2 * n + 1) a b hne
  have hodd : ((2 * n + 1 : ℕ) : ZMod 2) = 1 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2, zero_mul, zero_add]
  rw [(gp.even_wordLength_iff_lengthParity_eq_one hEven a).mp ha,
    (gp.even_wordLength_iff_lengthParity_eq_one hEven b).mp hb, hodd, one_mul] at hpar
  exact (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2)) hpar

/-- Matrix-power form of Theorem 3.1 in the all-even-relators case (even steps). -/
theorem tendsto_pow_even_of_allEvenRelators (hP : gp.IsCayleyWalkMatrix P)
    (hEven : GroupPresentation.AllEvenRelators R) (g : G) :
    Tendsto (fun n => (P ^ (2 * n)) 1 g) atTop
      (𝓝 (if Even (gp.wordLength g) then 2 / (Fintype.card G : ℝ) else 0)) := by
  by_cases hg : Even (gp.wordLength g)
  · simp only [hg, ↓reduceIte]
    obtain ⟨s₀⟩ := nonempty_gen_of_isCayleyWalkMatrix hP
    have hnn : ∀ a b : G, 0 ≤ P a b := fun _ _ =>
      nonneg_of_mem_doublyStochastic (isCayleyWalkMatrix_mem_doublyStochastic hP)
    let Gev := {x : G // Even (gp.wordLength x)}
    have : Nonempty Gev := ⟨⟨1, by simp⟩⟩
    let Q : Matrix Gev Gev ℝ := fun x y => (P ^ 2) x.1 y.1
    have hP2_ds : P ^ 2 ∈ doublyStochastic ℝ G :=
      Submonoid.pow_mem (doublyStochastic ℝ G) (isCayleyWalkMatrix_mem_doublyStochastic hP) 2
    have hsum_ev : ∀ (f : G → ℝ), (∀ x : G, Odd (gp.wordLength x) → f x = 0) →
        ∑ x : Gev, f x.1 = ∑ x : G, f x := fun f hf => by
      rw [← Finset.sum_subtype (Finset.univ.filter fun x : G => Even (gp.wordLength x))
        (by intro x; simp), Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by
        split_ifs with hx
        · rfl
        · exact (hf x (Nat.not_even_iff_odd.mp hx)).symm
    have hQ_pow : ∀ (n : ℕ) (x y : Gev), (Q ^ n) x y = (P ^ (2 * n)) x.1 y.1 := by
      intro n; induction n with
      | zero =>
        intro x y; by_cases h : x = y
        · subst h; simp
        · simp [h, show x.1 ≠ y.1 from fun h1 => h (Subtype.ext h1)]
      | succ n ih =>
        intro x y
        rw [pow_succ, Matrix.mul_apply, Nat.mul_succ, pow_add, Matrix.mul_apply]
        simp_rw [ih]
        exact hsum_ev (fun c => (P ^ (2 * n)) x.1 c * (P ^ 2) c y.1) fun c hc => by
          rw [pow_two_mul_eq_zero_of_odd hP hEven n x.2 hc, zero_mul]
    have hQ_ds : Q ∈ doublyStochastic ℝ Gev := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun x y => pow_nonneg_of_nonneg hnn 2 x.1 y.1, fun x => ?_, fun y => ?_⟩
      · exact (hsum_ev (fun b => (P ^ 2) x.1 b) fun b hb => by
          simpa using pow_two_mul_eq_zero_of_odd hP hEven 1 x.2 hb).trans
            (sum_row_of_mem_doublyStochastic hP2_ds x.1)
      · exact (hsum_ev (fun a => (P ^ 2) a y.1) fun a ha => by
          by_contra hne
          have hpar := parity_of_pow_ne_zero hP hEven 2 a y.1 hne
          have h20 : ((2 : ℕ) : ZMod 2) = 0 := by decide
          rw [(gp.even_wordLength_iff_lengthParity_eq_one hEven y.1).mp y.2, h20] at hpar
          exact (gp.odd_wordLength_iff_lengthParity_ne_one hEven a).mp ha
            (by simpa using hpar.symm)).trans (sum_col_of_mem_doublyStochastic hP2_ds y.1)
    have hQ_nn : ∀ x y : Gev, 0 ≤ Q x y := fun x y => pow_nonneg_of_nonneg hnn 2 x.1 y.1
    have hQ_prim : Q.IsPrimitive := by
      set D : ℕ := Finset.univ.sup gp.wordLength
      refine ⟨hQ_nn, D + 1, Nat.succ_pos D, fun x y => ?_⟩
      obtain ⟨L, hL_len, hL_eval⟩ := gp.exists_word_of_wordLength (x.1⁻¹ * y.1)
      have hL_ev : Even L.length := by
        rw [← ZMod.natCast_eq_zero_iff_even]
        have hpar : gp.lengthParity hEven (x.1⁻¹ * y.1) = 1 := by
          rw [map_mul, map_inv, (gp.even_wordLength_iff_lengthParity_eq_one hEven x.1).mp x.2,
            (gp.even_wordLength_iff_lengthParity_eq_one hEven y.1).mp y.2]; simp
        rw [← hL_eval, gp.lengthParity_evalWord hEven L] at hpar
        exact Multiplicative.ofAdd.injective hpar
      rcases hL_ev with ⟨d, hd⟩
      have hle : L.length ≤ D := hL_len ▸ Finset.le_sup (f := gp.wordLength) (Finset.mem_univ _)
      have hQd : 0 < (Q ^ d) x y := by
        rw [hQ_pow]
        simpa [show L.length = 2 * d by omega, hL_eval] using pow_pos_of_evalWord hP L x.1
      have hQdiag : 0 < (Q ^ (D + 1 - d)) y y := by
        rw [hQ_pow]; exact pow_two_mul_diag_pos hP s₀ y.1 (D + 1 - d)
      rw [← show d + (D + 1 - d) = D + 1 by omega]
      exact lt_of_lt_of_le (mul_pos hQd hQdiag) (pow_add_ge_mul hQ_nn d (D + 1 - d) x y y)
    have hlim := tendsto_pow_uniform_of_isPrimitive_doublyStochastic hQ_ds hQ_prim
      ⟨1, by simp⟩ ⟨g, hg⟩
    simp_rw [hQ_pow] at hlim
    have hcard_ev : (2 : ℝ) * (Fintype.card Gev : ℝ) = (Fintype.card G : ℝ) := by
      have h := (sum_filter_even_odd_eq_half gp hEven (fun _ => (1 : ℝ)) s₀ (fun _ => rfl)).1
      simpa [Gev, Fintype.card_subtype] using h
    have hGpos : (Fintype.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    have hGevpos : (Fintype.card Gev : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    have hcard_eq : (Fintype.card Gev : ℝ)⁻¹ = 2 / (Fintype.card G : ℝ) := by field_simp; linarith
    simpa only [hcard_eq] using hlim
  · simp only [hg, ↓reduceIte]
    have hzero : ∀ n : ℕ, (P ^ (2 * n)) 1 g = 0 := fun n =>
      pow_two_mul_eq_zero_of_odd hP hEven n (by simp) (Nat.not_even_iff_odd.mp hg)
    simp_rw [hzero]; exact tendsto_const_nhds

/-- Matrix-power form of Theorem 3.1 in the all-even-relators case (odd steps). -/
theorem tendsto_pow_odd_of_allEvenRelators (hP : gp.IsCayleyWalkMatrix P)
    (hEven : GroupPresentation.AllEvenRelators R) (g : G) :
    Tendsto (fun n => (P ^ (2 * n + 1)) 1 g) atTop
      (𝓝 (if Odd (gp.wordLength g) then 2 / (Fintype.card G : ℝ) else 0)) := by
  by_cases hg : Odd (gp.wordLength g)
  · simp only [hg, ↓reduceIte]
    simp_rw [pow_succ, Matrix.mul_apply]
    have hterm : ∀ a : G,
        Tendsto (fun n => (P ^ (2 * n)) 1 a * P a g) atTop
          (𝓝 ((2 / (Fintype.card G : ℝ)) * P a g)) := by
      intro a; by_cases ha : Even (gp.wordLength a)
      · simpa only [ha, ↓reduceIte] using
          (tendsto_pow_even_of_allEvenRelators hP hEven a).mul_const (P a g)
      · have hPag : P a g = 0 := by
          by_contra hne
          have hpar := parity_of_pow_ne_zero hP hEven 1 a g (by simpa using hne)
          have ha' : gp.lengthParity hEven a ≠ 1 :=
            (gp.odd_wordLength_iff_lengthParity_ne_one hEven a).mp (Nat.not_even_iff_odd.mp ha)
          have h1 : gp.lengthParity hEven a * Multiplicative.ofAdd ((1 : ℕ) : ZMod 2) = 1 :=
            (zmod2_add_one_eq_zero_iff (Multiplicative.toAdd (gp.lengthParity hEven a))).mpr ha'
          rw [h1] at hpar
          exact (gp.odd_wordLength_iff_lengthParity_ne_one hEven g).mp hg hpar
        simp [hPag]
    have hsum := tendsto_finsetSum (Finset.univ : Finset G) fun a _ => hterm a
    have hcol : ∑ a : G, (2 / (Fintype.card G : ℝ)) * P a g = 2 / (Fintype.card G : ℝ) := by
      rw [← Finset.mul_sum,
        sum_col_of_mem_doublyStochastic (isCayleyWalkMatrix_mem_doublyStochastic hP) g, mul_one]
    rwa [hcol] at hsum
  · simp only [hg, ↓reduceIte]
    have hzero : ∀ n : ℕ, (P ^ (2 * n + 1)) 1 g = 0 := fun n =>
      pow_two_mul_add_one_eq_zero_of_even hP hEven n (by simp) (Nat.not_odd_iff_even.mp hg)
    simp_rw [hzero]; exact tendsto_const_nhds

/-- **Theorem 3.1 (all-even-relators case, even steps)**: When all relators have even length,
`X_{2n}` converges in distribution to the uniform distribution on even-length elements. -/
theorem thm_limit_even_relators_even [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (hP : gp.IsCayleyWalkMatrix P) (hEven : GroupPresentation.AllEvenRelators R) (g : G) :
    Tendsto (fun n => (GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)
        {ω : ℕ → G | ω (2 * n) = g}).toReal)
      atTop (𝓝 (if Even (gp.wordLength g) then 2 / (Fintype.card G : ℝ) else 0)) := by
  simp_rw [GroupPresentation.rwMeasure_eval_singleton]
  exact tendsto_pow_even_of_allEvenRelators hP hEven g

/-- **Theorem 3.1 (all-even-relators case, odd steps)**: When all relators have even length,
`X_{2n+1}` converges in distribution to the uniform distribution on odd-length elements. -/
theorem thm_limit_even_relators_odd [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (hP : gp.IsCayleyWalkMatrix P) (hEven : GroupPresentation.AllEvenRelators R) (g : G) :
    Tendsto (fun n => (GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)
        {ω : ℕ → G | ω (2 * n + 1) = g}).toReal)
      atTop (𝓝 (if Odd (gp.wordLength g) then 2 / (Fintype.card G : ℝ) else 0)) := by
  simp_rw [GroupPresentation.rwMeasure_eval_singleton]
  exact tendsto_pow_odd_of_allEvenRelators hP hEven g

end Theorem31

/-! ## Corollary 3.1: Limiting expectations of functions along Cayley random walks -/

section Corollary31

variable {S G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable [MeasurableSpace G] [DiscreteMeasurableSpace G]
variable {R : Set (FreeGroup S)} {gp : GroupPresentation R G} {P : Matrix G G ℝ}

/-- **Corollary 3.1 (odd-relator case)**: For any observable `f : G → ℝ`, `E[f(X_n)]` converges
to the uniform average `|G|⁻¹ * ∑ g, f g`. -/
theorem cor_main_odd_relator (hP : gp.IsCayleyWalkMatrix P)
    (hOdd : GroupPresentation.HasOddRelator R) (f : G → ℝ) :
    Tendsto (fun n => ∫ ω, f (ω n) ∂(GroupPresentation.rwMeasure
        (isCayleyWalkMatrix_mem_doublyStochastic hP)))
      atTop (𝓝 ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, f g)) := by
  simp_rw [GroupPresentation.rwExpectation_eq_sum]
  have h := tendsto_finsetSum (Finset.univ : Finset G) fun g _ =>
    (tendsto_pow_uniform_of_hasOddRelator hP hOdd 1 g).mul_const (f g)
  rwa [← Finset.mul_sum] at h

/-- **Corollary 3.1 (all-even-relators case, even steps)**: For any observable `f : G → ℝ`,
`E[f(X_{2n})]` converges to `(2 / |G|) * ∑_{Even ℓ(g)} f g`. -/
theorem cor_main_even_relators_even (hP : gp.IsCayleyWalkMatrix P)
    (hEven : GroupPresentation.AllEvenRelators R) (f : G → ℝ) :
    Tendsto (fun n => ∫ ω, f (ω (2 * n)) ∂(GroupPresentation.rwMeasure
        (isCayleyWalkMatrix_mem_doublyStochastic hP)))
      atTop (𝓝 ((2 / (Fintype.card G : ℝ)) *
        ∑ g ∈ Finset.univ.filter (fun g : G => Even (gp.wordLength g)), f g)) := by
  simp_rw [GroupPresentation.rwExpectation_eq_sum]
  have h := tendsto_finsetSum (Finset.univ : Finset G) fun g _ =>
    (tendsto_pow_even_of_allEvenRelators hP hEven g).mul_const (f g)
  rwa [show ∑ g : G, (if Even (gp.wordLength g) then 2 / (Fintype.card G : ℝ) else 0) * f g =
      (2 / (Fintype.card G : ℝ)) *
        ∑ g ∈ Finset.univ.filter (fun g : G => Even (gp.wordLength g)), f g by
    rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun g _ => by split_ifs <;> ring] at h

/-- **Corollary 3.1 (all-even-relators case, odd steps)**: For any observable `f : G → ℝ`,
`E[f(X_{2n+1})]` converges to `(2 / |G|) * ∑_{Odd ℓ(g)} f g`. -/
theorem cor_main_even_relators_odd (hP : gp.IsCayleyWalkMatrix P)
    (hEven : GroupPresentation.AllEvenRelators R) (f : G → ℝ) :
    Tendsto (fun n => ∫ ω, f (ω (2 * n + 1)) ∂(GroupPresentation.rwMeasure
        (isCayleyWalkMatrix_mem_doublyStochastic hP)))
      atTop (𝓝 ((2 / (Fintype.card G : ℝ)) *
        ∑ g ∈ Finset.univ.filter (fun g : G => Odd (gp.wordLength g)), f g)) := by
  simp_rw [GroupPresentation.rwExpectation_eq_sum]
  have h := tendsto_finsetSum (Finset.univ : Finset G) fun g _ =>
    (tendsto_pow_odd_of_allEvenRelators hP hEven g).mul_const (f g)
  rwa [show ∑ g : G, (if Odd (gp.wordLength g) then 2 / (Fintype.card G : ℝ) else 0) * f g =
      (2 / (Fintype.card G : ℝ)) *
        ∑ g ∈ Finset.univ.filter (fun g : G => Odd (gp.wordLength g)), f g by
    rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun g _ => by split_ifs <;> ring] at h

/-- If both the even-indexed and odd-indexed subsequences converge to `L`, then the full sequence
converges to `L`. -/
theorem tendsto_of_even_and_odd {α : Type*} [TopologicalSpace α] {u : ℕ → α} {L : α}
    (h0 : Tendsto (fun n => u (2 * n)) atTop (𝓝 L))
    (h1 : Tendsto (fun n => u (2 * n + 1)) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) := by
  rw [Filter.tendsto_atTop'] at h0 h1 ⊢
  intro s hs
  obtain ⟨N₀, hN₀⟩ := h0 s hs
  obtain ⟨N₁, hN₁⟩ := h1 s hs
  refine ⟨2 * max N₀ N₁, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show n = 2 * k by omega]; exact hN₀ k (by omega)
  · rw [hk]; exact hN₁ k (by omega)

private lemma tendsto_expectation_of_even_odd_half (hP : gp.IsCayleyWalkMatrix P) (f : G → ℝ)
    {L : ℝ} (havg : (Fintype.card G : ℝ)⁻¹ * ∑ g : G, f g = L)
    (hHalf : GroupPresentation.AllEvenRelators R →
      (2 : ℝ) * (∑ g ∈ Finset.univ.filter fun g => Even (gp.wordLength g), f g) = ∑ g : G, f g ∧
      (2 : ℝ) * (∑ g ∈ Finset.univ.filter fun g => Odd (gp.wordLength g), f g) = ∑ g : G, f g) :
    Tendsto (fun n => ∫ ω, f (ω n) ∂(GroupPresentation.rwMeasure
      (isCayleyWalkMatrix_mem_doublyStochastic hP))) atTop (𝓝 L) := by
  rcases GroupPresentation.allEvenRelators_or_hasOddRelator R with hEven | hOdd
  · obtain ⟨hev, hodd⟩ := hHalf hEven
    refine tendsto_of_even_and_odd ?_ ?_
    · have hlim := cor_main_even_relators_even hP hEven f
      rwa [show (2 / (Fintype.card G : ℝ)) * _ = L by
        rw [div_mul_eq_mul_div, hev, div_eq_inv_mul, havg]] at hlim
    · have hlim := cor_main_even_relators_odd hP hEven f
      rwa [show (2 / (Fintype.card G : ℝ)) * _ = L by
        rw [div_mul_eq_mul_div, hodd, div_eq_inv_mul, havg]] at hlim
  · exact havg ▸ cor_main_odd_relator hP hOdd f

end Corollary31

/-! ## Proposition 3.1: Random walks on cyclic groups `ℤ_m` -/

section Proposition31

/-- The standard single-relator set `{x^m}` for the cyclic group of order `m`. -/
def cyclicRelators (m : ℕ) : Set (FreeGroup Unit) := {FreeGroup.of () ^ m}

lemma cyclicRelators_def (m : ℕ) : cyclicRelators m = {FreeGroup.of () ^ m} := by rfl

private lemma pow_mod_eq_of_pow_eq_one {H : Type*} [Group H] {x : H} {m : ℕ} (hx : x ^ m = 1)
    (k : ℕ) : x ^ (k % m) = x ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

/-- The standard presentation `ℤ_m ≃* ⟨x | x^m = 1⟩` of the cyclic group of order `m`. -/
noncomputable def cyclicPresentation (m : ℕ) [NeZero m] :
    GroupPresentation (cyclicRelators m) (Multiplicative (ZMod m)) :=
  let g₀ : PresentedGroup (cyclicRelators m) := PresentedGroup.of ()
  have hg₀ : g₀ ^ m = 1 := presentedGroup_mk_eq_one (Set.mem_singleton _)
  let toFun : Multiplicative (ZMod m) →* PresentedGroup (cyclicRelators m) :=
    { toFun := fun a => g₀ ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b => by
        change g₀ ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          g₀ ^ (Multiplicative.toAdd a).val * g₀ ^ (Multiplicative.toAdd b).val
        rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one hg₀, pow_add] }
  let invFun : PresentedGroup (cyclicRelators m) →* Multiplicative (ZMod m) :=
    PresentedGroup.toGroup (f := fun _ : Unit => Multiplicative.ofAdd (1 : ZMod m)) fun r hr => by
      rcases Set.mem_singleton_iff.mp hr with rfl
      rw [map_pow, FreeGroup.lift_apply_of]
      change Multiplicative.ofAdd (m • (1 : ZMod m)) = Multiplicative.ofAdd (0 : ZMod m); simp
  ⟨{ toFun := toFun, invFun := invFun, map_mul' := toFun.map_mul
     left_inv := fun a => by
       change invFun (g₀ ^ (Multiplicative.toAdd a).val) = a
       rw [map_pow, PresentedGroup.toGroup.of (h := _)]
       change Multiplicative.ofAdd ((Multiplicative.toAdd a).val • (1 : ZMod m)) = a
       rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
     right_inv := fun y => DFunLike.congr_fun (presentedGroup_hom_ext fun _ => by
       change toFun (invFun g₀) = g₀; rw [PresentedGroup.toGroup.of (h := _)]
       change g₀ ^ (1 : ZMod m).val = g₀
       have h1 : (1 : ZMod m).val = 1 % m := by simpa using (ZMod.val_natCast (n := m) 1)
       rw [h1, pow_mod_eq_of_pow_eq_one hg₀, pow_one] : toFun.comp invFun = MonoidHom.id _) y }⟩

@[simp]
lemma cyclicPresentation_gen (m : ℕ) [NeZero m] :
    (cyclicPresentation m).gen () = Multiplicative.ofAdd (1 : ZMod m) := by
  simp only [GroupPresentation.gen_def, GroupPresentation.freeHom_apply, cyclicPresentation,
    MulEquiv.symm_mk, Equiv.symm_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  exact PresentedGroup.toGroup.of (h := _)

private def signedCount : List (Unit × Bool) → ℤ
  | [] => 0
  | (_, true) :: L => signedCount L + 1
  | (_, false) :: L => signedCount L - 1

private lemma signedCount_abs_le (L : List (Unit × Bool)) :
    -(L.length : ℤ) ≤ signedCount L ∧ signedCount L ≤ (L.length : ℤ) := by
  induction L with
  | nil => simp [signedCount]
  | cons p L ih =>
    rcases p with ⟨⟨⟩, b⟩
    cases b <;> simp only [signedCount, List.length_cons, Nat.cast_succ] <;> omega

private lemma evalWord_cyclicPresentation_eq (m : ℕ) [NeZero m] (L : List (Unit × Bool)) :
    (cyclicPresentation m).evalWord L = Multiplicative.ofAdd (signedCount L : ZMod m) := by
  induction L with
  | nil => simp [signedCount]
  | cons p L ih =>
    rcases p with ⟨⟨⟩, b⟩
    cases b with
    | true =>
      rw [GroupPresentation.evalWord_cons_true, cyclicPresentation_gen, ih]
      simp only [signedCount, Int.cast_add, Int.cast_one, ← ofAdd_add, add_comm]
    | false =>
      rw [GroupPresentation.evalWord_cons_false, cyclicPresentation_gen, ih]
      simp only [signedCount, Int.cast_sub, Int.cast_one]
      change Multiplicative.ofAdd (-(1 : ZMod m)) * Multiplicative.ofAdd (signedCount L : ZMod m) =
        Multiplicative.ofAdd ((signedCount L : ZMod m) - 1)
      rw [← ofAdd_add, neg_add_eq_sub]

/-- Word length in the cyclic group `ℤ_m` is `min x.val (m - x.val)`. -/
theorem wordLength_cyclicPresentation (m : ℕ) [NeZero m] (x : ZMod m) :
    (cyclicPresentation m).wordLength (Multiplicative.ofAdd x) = min x.val (m - x.val) := by
  apply le_antisymm
  · apply le_min
    · have haux : ∀ k : ℕ, (cyclicPresentation m).evalWord (List.replicate k ((), true)) =
          Multiplicative.ofAdd (k : ZMod m) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.replicate_succ, GroupPresentation.evalWord_cons_true, cyclicPresentation_gen,
            ih, ← ofAdd_add]; congr 1; push_cast; ring
      have hev : (cyclicPresentation m).evalWord (List.replicate x.val ((), true)) =
          Multiplicative.ofAdd x := by rw [haux x.val, ZMod.natCast_zmod_val]
      simpa [List.length_replicate] using (cyclicPresentation m).wordLength_le_of_evalWord hev
    · have haux : ∀ k : ℕ, (cyclicPresentation m).evalWord (List.replicate k ((), false)) =
          Multiplicative.ofAdd (-(k : ZMod m)) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.replicate_succ, GroupPresentation.evalWord_cons_false, cyclicPresentation_gen,
            ih]
          change Multiplicative.ofAdd (-(1 : ZMod m)) * Multiplicative.ofAdd (-(k : ZMod m)) = _
          rw [← ofAdd_add]; congr 1; push_cast; ring
      have hev : (cyclicPresentation m).evalWord (List.replicate (m - x.val) ((), false)) =
          Multiplicative.ofAdd x := by
        rw [haux (m - x.val)]; congr 1
        rw [Nat.cast_sub (le_of_lt (ZMod.val_lt x)), ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
      simpa [List.length_replicate] using (cyclicPresentation m).wordLength_le_of_evalWord hev
  · obtain ⟨L, hL_len, hL_eval⟩ :=
      (cyclicPresentation m).exists_word_of_wordLength (Multiplicative.ofAdd x)
    rw [← hL_len]
    by_contra hlt; push Not at hlt
    have hlt1 : L.length < x.val := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt2 : L.length < m - x.val := lt_of_lt_of_le hlt (min_le_right _ _)
    have hxlt : x.val < m := ZMod.val_lt x
    have habs := signedCount_abs_le L
    have hcast : (signedCount L : ZMod m) = x :=
      Multiplicative.ofAdd.injective (by rw [← evalWord_cyclicPresentation_eq m L, hL_eval])
    have hdvd : (m : ℤ) ∣ (x.val : ℤ) - signedCount L :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by
        rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hcast, sub_self])
    have hle_m : (m : ℤ) ≤ (x.val : ℤ) - signedCount L := Int.le_of_dvd (by omega) hdvd
    omega

/-- `cyclicRelators m` has an odd relator iff `m` is odd. -/
theorem hasOddRelator_cyclicRelators_iff (m : ℕ) :
    GroupPresentation.HasOddRelator (cyclicRelators m) ↔ Odd m := by
  rw [GroupPresentation.hasOddRelator_iff, cyclicRelators_def]
  simp only [Set.mem_singleton_iff, exists_eq_left, map_pow, GroupPresentation.freeWordParity_of]
  rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even]
  change Multiplicative.ofAdd (m • (1 : ZMod 2)) ≠ Multiplicative.ofAdd (0 : ZMod 2) ↔ _
  simp

/-- `cyclicRelators m` has all even relators iff `m` is even. -/
theorem allEvenRelators_cyclicRelators_iff (m : ℕ) :
    GroupPresentation.AllEvenRelators (cyclicRelators m) ↔ Even m := by
  rw [← GroupPresentation.not_hasOddRelator_iff, hasOddRelator_cyclicRelators_iff,
    Nat.not_odd_iff_even]

private lemma sum_range_min_odd (q : ℕ) :
    ∑ k ∈ Finset.range (2 * q + 1), min k (2 * q + 1 - k) = q * (q + 1) := by
  rw [show 2 * q + 1 = (q + 1) + q by omega, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range (q + 1), min k (q + 1 + q - k) = ∑ k ∈ Finset.range (q + 1), k :=
    Finset.sum_congr rfl fun k hk => min_eq_left (by rw [Finset.mem_range] at hk; omega)
  have h2 : ∑ j ∈ Finset.range q, min (q + 1 + j) (q + 1 + q - (q + 1 + j)) =
      ∑ j ∈ Finset.range q, (q - j) :=
    Finset.sum_congr rfl fun j hj => by
      rw [Finset.mem_range] at hj; rw [min_eq_right (by omega)]; omega
  have h3 : ∑ j ∈ Finset.range q, (q - j) = ∑ j ∈ Finset.range (q + 1), j := by
    have href : ∑ j ∈ Finset.range q, (q - j) = ∑ j ∈ Finset.range q, (j + 1) :=
      (Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; omega).trans
        (Finset.sum_range_reflect (fun j => j + 1) q)
    rw [href, Finset.sum_range_succ']; simp
  rw [h1, h2, h3, ← mul_two, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]; ring

private lemma sum_range_min_even (q : ℕ) :
    ∑ k ∈ Finset.range (2 * q), min k (2 * q - k) = q ^ 2 := by
  rw [show 2 * q = q + q by omega, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range q, min k (q + q - k) = ∑ k ∈ Finset.range q, k :=
    Finset.sum_congr rfl fun k hk => min_eq_left (by rw [Finset.mem_range] at hk; omega)
  have h2 : ∑ j ∈ Finset.range q, min (q + j) (q + q - (q + j)) =
      ∑ j ∈ Finset.range q, (q - j) :=
    Finset.sum_congr rfl fun j hj => by
      rw [Finset.mem_range] at hj; rw [min_eq_right (by omega)]; omega
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hconst : ∑ k ∈ Finset.range q, (k + (q - k)) = ∑ _k ∈ Finset.range q, q :=
    Finset.sum_congr rfl fun k hk => by rw [Finset.mem_range] at hk; omega
  rw [hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, sq]

private lemma sum_range_min_filter_even (r : ℕ) :
    ∑ k ∈ (Finset.range (2 * r)).filter (fun k => Even (min k (2 * r - k))), min k (2 * r - k) =
      2 * ∑ j ∈ Finset.range r, min j (r - j) := by
  have hev_iff : ∀ k < 2 * r, Even (min k (2 * r - k)) → Even k := by
    intro k hk h
    rcases le_or_gt k r with hle | hgt
    · simpa [min_eq_left (by omega : k ≤ 2 * r - k)] using h
    · rw [min_eq_right (by omega : 2 * r - k ≤ k)] at h
      rcases h with ⟨t, ht⟩; exact ⟨r - t, by omega⟩
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    rcases hev_iff k₁ hk₁.1 hk₁.2 with ⟨t₁, _⟩; rcases hev_iff k₂ hk₂.1 hk₂.2 with ⟨t₂, _⟩; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨2 * j, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [show min (2 * j) (2 * r - 2 * j) = 2 * min j (r - j) by omega]; exact even_two_mul _
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    rcases hev_iff k hk.1 hk.2 with ⟨t, _⟩; omega

private lemma sum_wordLength_cyclic_filter (m : ℕ) [NeZero m] (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ g ∈ Finset.univ.filter (fun g : Multiplicative (ZMod m) =>
        Q ((cyclicPresentation m).wordLength g)),
        ((cyclicPresentation m).wordLength g : ℝ) =
      (∑ k ∈ (Finset.range m).filter (fun k => Q (min k (m - k))), min k (m - k) : ℕ) := by
  push_cast
  refine Finset.sum_bij (fun g _ => (Multiplicative.toAdd g).val) ?_
    (fun _ _ _ _ h => Multiplicative.toAdd.injective (ZMod.val_injective m h)) ?_ fun g _ => by
      have h := wordLength_cyclicPresentation m (Multiplicative.toAdd g)
      rw [ofAdd_toAdd] at h; exact_mod_cast h
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hg ⊢
    have h := wordLength_cyclicPresentation m (Multiplicative.toAdd g)
    rw [ofAdd_toAdd] at h; exact ⟨ZMod.val_lt _, h ▸ hg⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨Multiplicative.ofAdd (k : ZMod m), ?_, ZMod.val_natCast_of_lt hk.1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [wordLength_cyclicPresentation, ZMod.val_natCast_of_lt hk.1]; exact hk.2

private lemma sum_wordLength_cyclic (m : ℕ) [NeZero m] :
    ∑ g : Multiplicative (ZMod m), ((cyclicPresentation m).wordLength g : ℝ) =
      (∑ k ∈ Finset.range m, min k (m - k) : ℕ) := by
  simpa using sum_wordLength_cyclic_filter m (fun _ => True)

private lemma sum_wordLength_cyclic_filter_odd (m : ℕ) [NeZero m] :
    ∑ g ∈ Finset.univ.filter (fun g : Multiplicative (ZMod m) =>
        Odd ((cyclicPresentation m).wordLength g)), ((cyclicPresentation m).wordLength g : ℝ) =
      (∑ g : Multiplicative (ZMod m), ((cyclicPresentation m).wordLength g : ℝ)) -
      ∑ g ∈ Finset.univ.filter (fun g : Multiplicative (ZMod m) =>
        Even ((cyclicPresentation m).wordLength g)), ((cyclicPresentation m).wordLength g : ℝ) := by
  have hodd : Finset.univ.filter (fun g : Multiplicative (ZMod m) =>
        Odd ((cyclicPresentation m).wordLength g)) =
      Finset.univ.filter (fun g => ¬ Even ((cyclicPresentation m).wordLength g)) := by
    ext g; simp [Nat.not_even_iff_odd]
  rw [hodd]
  linarith [Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Multiplicative (ZMod m)))
    (fun g => Even ((cyclicPresentation m).wordLength g))
    (fun g => ((cyclicPresentation m).wordLength g : ℝ))]

/-- Overall average word length in the cyclic group `ℤ_m`. -/
theorem avg_wordLength_cyclic (m : ℕ) [NeZero m] :
    (∑ g : Multiplicative (ZMod m), ((cyclicPresentation m).wordLength g : ℝ)) / (m : ℝ) =
      if Odd m then (m : ℝ) / 4 - 1 / (4 * (m : ℝ)) else (m : ℝ) / 4 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [sum_wordLength_cyclic m]
  by_cases hodd : Odd m
  · simp only [hodd, ↓reduceIte]
    rcases hodd with ⟨q, rfl⟩; rw [sum_range_min_odd q]; push_cast; field_simp; ring
  · simp only [hodd, ↓reduceIte]
    rcases Nat.not_odd_iff_even.mp hodd with ⟨q, hq⟩
    have hm : m = 2 * q := by omega
    subst hm; rw [sum_range_min_even q]; push_cast; field_simp; ring

/-- **Proposition 3.1 (`m ≡ 1, 3 mod 4`)**: Limiting expected word length on `ℤ_m` for odd `m`. -/
theorem prp_cyclic_mod4_odd (m : ℕ) [NeZero m] (hm : m % 4 = 1 ∨ m % 4 = 3)
    [MeasurableSpace (Multiplicative (ZMod m))]
    [DiscreteMeasurableSpace (Multiplicative (ZMod m))]
    {P : Matrix (Multiplicative (ZMod m)) (Multiplicative (ZMod m)) ℝ}
    (hP : (cyclicPresentation m).IsCayleyWalkMatrix P) :
    Tendsto
      (fun n => ∫ ω, ((cyclicPresentation m).wordLength (ω n) : ℝ) ∂(GroupPresentation.rwMeasure
        (isCayleyWalkMatrix_mem_doublyStochastic hP)))
      atTop (𝓝 ((m : ℝ) / 4 - 1 / (4 * (m : ℝ)))) := by
  have hodd : Odd m := by rcases hm with h | h <;> exact ⟨m / 2, by omega⟩
  have hlim := cor_main_odd_relator hP ((hasOddRelator_cyclicRelators_iff m).mpr hodd)
    (fun g => ((cyclicPresentation m).wordLength g : ℝ))
  have hcard : (Fintype.card (Multiplicative (ZMod m)) : ℝ) = (m : ℝ) := by simp [ZMod.card]
  have havg := avg_wordLength_cyclic m
  simp only [hodd, ↓reduceIte] at havg
  rwa [hcard, ← div_eq_inv_mul, havg] at hlim

/-- **Proposition 3.1 (`m ≡ 2 mod 4`)**: Limiting expected word lengths on `ℤ_m` at even and odd
steps. -/
theorem prp_cyclic_mod4_two (m : ℕ) [NeZero m] (hm : m % 4 = 2)
    [MeasurableSpace (Multiplicative (ZMod m))]
    [DiscreteMeasurableSpace (Multiplicative (ZMod m))]
    {P : Matrix (Multiplicative (ZMod m)) (Multiplicative (ZMod m)) ℝ}
    (hP : (cyclicPresentation m).IsCayleyWalkMatrix P) :
    Tendsto
      (fun n => ∫ ω, ((cyclicPresentation m).wordLength (ω (2 * n)) : ℝ)
        ∂(GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)))
      atTop (𝓝 ((m : ℝ) / 4 - 1 / (m : ℝ))) ∧
    Tendsto
      (fun n => ∫ ω, ((cyclicPresentation m).wordLength (ω (2 * n + 1)) : ℝ)
        ∂(GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)))
      atTop (𝓝 ((m : ℝ) / 4 + 1 / (m : ℝ))) := by
  set q := m / 4
  have hq : m = 2 * (2 * q + 1) := by omega
  have hEvenRel : GroupPresentation.AllEvenRelators (cyclicRelators m) :=
    (allEvenRelators_cyclicRelators_iff m).mpr ⟨2 * q + 1, by omega⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hcard : (Fintype.card (Multiplicative (ZMod m)) : ℝ) = (m : ℝ) := by simp [ZMod.card]
  have hev : ∑ g ∈ Finset.univ.filter (fun g : Multiplicative (ZMod m) =>
      Even ((cyclicPresentation m).wordLength g)), ((cyclicPresentation m).wordLength g : ℝ) =
      (2 * (q * (q + 1)) : ℕ) := by
    rw [sum_wordLength_cyclic_filter m Even]; congr 1
    rw [hq, sum_range_min_filter_even (2 * q + 1), sum_range_min_odd q]
  have htot : ∑ g : Multiplicative (ZMod m), ((cyclicPresentation m).wordLength g : ℝ) =
      ((2 * q + 1) ^ 2 : ℕ) := by
    rw [sum_wordLength_cyclic m]; congr 1; rw [hq, sum_range_min_even (2 * q + 1)]
  have hm_real : (m : ℝ) = 4 * (q : ℝ) + 2 := by exact_mod_cast (show m = 4 * q + 2 by omega)
  refine ⟨?_, ?_⟩
  · have hlim := cor_main_even_relators_even hP hEvenRel
      (fun g => ((cyclicPresentation m).wordLength g : ℝ))
    rw [hcard, hev] at hlim
    rwa [show (2 / (m : ℝ)) * ((2 * (q * (q + 1)) : ℕ) : ℝ) = (m : ℝ) / 4 - 1 / (m : ℝ) by
      push_cast; rw [hm_real]; field_simp; ring] at hlim
  · have hlim := cor_main_even_relators_odd hP hEvenRel
      (fun g => ((cyclicPresentation m).wordLength g : ℝ))
    rw [hcard, sum_wordLength_cyclic_filter_odd m, htot, hev] at hlim
    rwa [show (2 / (m : ℝ)) * ((((2 * q + 1) ^ 2 : ℕ) : ℝ) - ((2 * (q * (q + 1)) : ℕ) : ℝ)) =
      (m : ℝ) / 4 + 1 / (m : ℝ) by push_cast; rw [hm_real]; field_simp; ring] at hlim

/-- **Proposition 3.1 (`m ≡ 0 mod 4`)**: Limiting expected word length on `ℤ_m` when `4 ∣ m`. -/
theorem prp_cyclic_mod4_zero (m : ℕ) [NeZero m] (hm : m % 4 = 0)
    [MeasurableSpace (Multiplicative (ZMod m))]
    [DiscreteMeasurableSpace (Multiplicative (ZMod m))]
    {P : Matrix (Multiplicative (ZMod m)) (Multiplicative (ZMod m)) ℝ}
    (hP : (cyclicPresentation m).IsCayleyWalkMatrix P) :
    Tendsto
      (fun n => ∫ ω, ((cyclicPresentation m).wordLength (ω n) : ℝ) ∂(GroupPresentation.rwMeasure
        (isCayleyWalkMatrix_mem_doublyStochastic hP)))
      atTop (𝓝 ((m : ℝ) / 4)) := by
  set q := m / 4
  have hq : m = 2 * (2 * q) := by omega
  have hEvenRel : GroupPresentation.AllEvenRelators (cyclicRelators m) :=
    (allEvenRelators_cyclicRelators_iff m).mpr ⟨2 * q, by omega⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hcard : (Fintype.card (Multiplicative (ZMod m)) : ℝ) = (m : ℝ) := by simp [ZMod.card]
  have hev : ∑ g ∈ Finset.univ.filter (fun g : Multiplicative (ZMod m) =>
      Even ((cyclicPresentation m).wordLength g)), ((cyclicPresentation m).wordLength g : ℝ) =
      (2 * q ^ 2 : ℕ) := by
    rw [sum_wordLength_cyclic_filter m Even]; congr 1
    rw [hq, sum_range_min_filter_even (2 * q), sum_range_min_even q]
  have htot : ∑ g : Multiplicative (ZMod m), ((cyclicPresentation m).wordLength g : ℝ) =
      ((2 * q) ^ 2 : ℕ) := by
    rw [sum_wordLength_cyclic m]; congr 1; rw [hq, sum_range_min_even (2 * q)]
  have hm_real : (m : ℝ) = 4 * (q : ℝ) := by exact_mod_cast (show m = 4 * q by omega)
  refine tendsto_of_even_and_odd ?_ ?_
  · have hlim := cor_main_even_relators_even hP hEvenRel
      (fun g => ((cyclicPresentation m).wordLength g : ℝ))
    rw [hcard, hev] at hlim
    rwa [show (2 / (m : ℝ)) * ((2 * q ^ 2 : ℕ) : ℝ) = (m : ℝ) / 4 by
      push_cast; rw [hm_real]; field_simp; ring] at hlim
  · have hlim := cor_main_even_relators_odd hP hEvenRel
      (fun g => ((cyclicPresentation m).wordLength g : ℝ))
    rw [hcard, sum_wordLength_cyclic_filter_odd m, htot, hev] at hlim
    rwa [show (2 / (m : ℝ)) * ((((2 * q) ^ 2 : ℕ) : ℝ) - ((2 * q ^ 2 : ℕ) : ℝ)) =
      (m : ℝ) / 4 by push_cast; rw [hm_real]; field_simp; ring] at hlim

end Proposition31

/-! ## Proposition 3.2: Direct products of presented groups -/

section Proposition32

/-- The standard relator set for the direct product `G₁ × G₂` of two presented groups:
the embedded relators from `R₁` and `R₂` together with all commutators `[s₁, s₂]`. -/
def prodRelators {S₁ S₂ : Type*} (R₁ : Set (FreeGroup S₁)) (R₂ : Set (FreeGroup S₂)) :
    Set (FreeGroup (S₁ ⊕ S₂)) :=
  FreeGroup.map Sum.inl '' R₁ ∪ FreeGroup.map Sum.inr '' R₂ ∪
    {w | ∃ (s₁ : S₁) (s₂ : S₂),
      w = FreeGroup.of (Sum.inl s₁) * FreeGroup.of (Sum.inr s₂) *
        (FreeGroup.of (Sum.inl s₁))⁻¹ * (FreeGroup.of (Sum.inr s₂))⁻¹}

lemma prodRelators_def {S₁ S₂ : Type*} (R₁ : Set (FreeGroup S₁)) (R₂ : Set (FreeGroup S₂)) :
    prodRelators R₁ R₂ = FreeGroup.map Sum.inl '' R₁ ∪ FreeGroup.map Sum.inr '' R₂ ∪
      {w | ∃ (s₁ : S₁) (s₂ : S₂),
        w = FreeGroup.of (Sum.inl s₁) * FreeGroup.of (Sum.inr s₂) *
          (FreeGroup.of (Sum.inl s₁))⁻¹ * (FreeGroup.of (Sum.inr s₂))⁻¹} := by rfl

private lemma commute_of_commutator_eq_one {H : Type*} [Group H] {a b : H}
    (h : a * b * a⁻¹ * b⁻¹ = 1) : Commute a b := by
  have h1 : a * b * a⁻¹ = b := by
    calc a * b * a⁻¹ = a * b * a⁻¹ * b⁻¹ * b := by group
      _ = b := by rw [h, one_mul]
  calc a * b = a * b * a⁻¹ * a := by group
    _ = b * a := by rw [h1]

/-- The standard presentation of `G₁ × G₂` from presentations of `G₁` and `G₂`. -/
def prodPresentation {S₁ S₂ G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {R₁ : Set (FreeGroup S₁)} {R₂ : Set (FreeGroup S₂)}
    (gp₁ : GroupPresentation R₁ G₁) (gp₂ : GroupPresentation R₂ G₂) :
    GroupPresentation (prodRelators R₁ R₂) (G₁ × G₂) :=
  let PG := PresentedGroup (prodRelators R₁ R₂)
  let inlPG : PresentedGroup R₁ →* PG :=
    PresentedGroup.toGroup (f := fun s₁ => (PresentedGroup.of (Sum.inl s₁) : PG)) fun r₁ hr₁ => by
      rw [show FreeGroup.lift (fun s₁ => (PresentedGroup.of (Sum.inl s₁) : PG)) =
          (PresentedGroup.mk (prodRelators R₁ R₂)).comp (FreeGroup.map Sum.inl) from
        FreeGroup.ext_hom _ _ fun _ => by simp [PresentedGroup.of], MonoidHom.comp_apply]
      exact presentedGroup_mk_eq_one (Or.inl (Or.inl ⟨r₁, hr₁, rfl⟩))
  let inrPG : PresentedGroup R₂ →* PG :=
    PresentedGroup.toGroup (f := fun s₂ => (PresentedGroup.of (Sum.inr s₂) : PG)) fun r₂ hr₂ => by
      rw [show FreeGroup.lift (fun s₂ => (PresentedGroup.of (Sum.inr s₂) : PG)) =
          (PresentedGroup.mk (prodRelators R₁ R₂)).comp (FreeGroup.map Sum.inr) from
        FreeGroup.ext_hom _ _ fun _ => by simp [PresentedGroup.of], MonoidHom.comp_apply]
      exact presentedGroup_mk_eq_one (Or.inl (Or.inr ⟨r₂, hr₂, rfl⟩))
  let inlHom : G₁ →* PG := inlPG.comp gp₁.mulEquiv.toMonoidHom
  let inrHom : G₂ →* PG := inrPG.comp gp₂.mulEquiv.toMonoidHom
  have hinl_gen : ∀ s₁ : S₁, inlHom (gp₁.gen s₁) = PresentedGroup.of (Sum.inl s₁) := fun s₁ => by
    simp only [inlHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, GroupPresentation.gen_def,
      GroupPresentation.freeHom_apply, MulEquiv.apply_symm_apply]
    exact PresentedGroup.toGroup.of (h := _)
  have hinr_gen : ∀ s₂ : S₂, inrHom (gp₂.gen s₂) = PresentedGroup.of (Sum.inr s₂) := fun s₂ => by
    simp only [inrHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, GroupPresentation.gen_def,
      GroupPresentation.freeHom_apply, MulEquiv.apply_symm_apply]
    exact PresentedGroup.toGroup.of (h := _)
  have hcomm_gen : ∀ (s₁ : S₁) (s₂ : S₂),
      Commute (inlHom (gp₁.gen s₁)) (inrHom (gp₂.gen s₂)) := fun s₁ s₂ => by
    rw [hinl_gen, hinr_gen]
    exact commute_of_commutator_eq_one (presentedGroup_mk_eq_one (Or.inr ⟨s₁, s₂, rfl⟩))
  have hcomm : ∀ (g₁ : G₁) (g₂ : G₂), Commute (inlHom g₁) (inrHom g₂) := fun g₁ g₂ => by
    obtain ⟨L₁, rfl⟩ := gp₁.evalWord_surjective g₁
    obtain ⟨L₂, rfl⟩ := gp₂.evalWord_surjective g₂
    induction L₁ with
    | nil => rw [gp₁.evalWord_nil, map_one]; exact Commute.one_left _
    | cons p L₁ ih₁ =>
      rcases p with ⟨s₁, b₁⟩
      have hsingle : Commute (inlHom (gp₁.gen s₁)) (inrHom (gp₂.evalWord L₂)) := by
        clear ih₁; induction L₂ with
        | nil => rw [gp₂.evalWord_nil, map_one]; exact Commute.one_right _
        | cons q L₂ ih₂ =>
          rcases q with ⟨s₂, b₂⟩
          cases b₂ with
          | true => rw [gp₂.evalWord_cons_true, map_mul]; exact (hcomm_gen s₁ s₂).mul_right ih₂
          | false =>
            rw [gp₂.evalWord_cons_false, map_mul, map_inv]
            exact (hcomm_gen s₁ s₂).inv_right.mul_right ih₂
      cases b₁ with
      | true => rw [gp₁.evalWord_cons_true, map_mul]; exact hsingle.mul_left ih₁
      | false =>
        rw [gp₁.evalWord_cons_false, map_mul, map_inv]; exact hsingle.inv_left.mul_left ih₁
  let toFun : G₁ × G₂ →* PG :=
    { toFun := fun g => inlHom g.1 * inrHom g.2
      map_one' := by simp
      map_mul' := fun g g' => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        calc inlHom g.1 * inlHom g'.1 * (inrHom g.2 * inrHom g'.2)
            = inlHom g.1 * (inlHom g'.1 * inrHom g.2) * inrHom g'.2 := by group
          _ = inlHom g.1 * (inrHom g.2 * inlHom g'.1) * inrHom g'.2 := by rw [(hcomm g'.1 g.2).eq]
          _ = inlHom g.1 * inrHom g.2 * (inlHom g'.1 * inrHom g'.2) := by group }
  let fGen : S₁ ⊕ S₂ → G₁ × G₂ := Sum.elim (fun s₁ => (gp₁.gen s₁, 1)) (fun s₂ => (1, gp₂.gen s₂))
  let invFun : PG →* G₁ × G₂ :=
    PresentedGroup.toGroup (f := fGen) fun r hr => by
      rcases hr with (⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩) | ⟨s₁, s₂, rfl⟩
      · have h := DFunLike.congr_fun
          (FreeGroup.ext_hom ((FreeGroup.lift fGen).comp (FreeGroup.map Sum.inl))
            ((MonoidHom.inl G₁ G₂).comp gp₁.freeHom) fun _ => by
              simp [fGen, GroupPresentation.gen_def]) r₁
        simp only [MonoidHom.comp_apply, MonoidHom.inl_apply] at h
        rw [h, gp₁.freeHom_apply, presentedGroup_mk_eq_one hr₁, map_one]; rfl
      · have h := DFunLike.congr_fun
          (FreeGroup.ext_hom ((FreeGroup.lift fGen).comp (FreeGroup.map Sum.inr))
            ((MonoidHom.inr G₁ G₂).comp gp₂.freeHom) fun _ => by
              simp [fGen, GroupPresentation.gen_def]) r₂
        simp only [MonoidHom.comp_apply, MonoidHom.inr_apply] at h
        rw [h, gp₂.freeHom_apply, presentedGroup_mk_eq_one hr₂, map_one]; rfl
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, fGen, Sum.elim_inl, Sum.elim_inr]
        ext <;> simp
  ⟨{ toFun := toFun
     invFun := invFun
     left_inv := fun g => by
       have h1 : invFun.comp inlPG = (MonoidHom.inl G₁ G₂).comp gp₁.mulEquiv.symm.toMonoidHom :=
         presentedGroup_hom_ext fun s₁ => by
           simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.inl_apply]
           rw [PresentedGroup.toGroup.of (h := _), PresentedGroup.toGroup.of (h := _)]
           simp only [fGen, Sum.elim_inl, gp₁.gen_def, gp₁.freeHom_apply]; rfl
       have h2 : invFun.comp inrPG = (MonoidHom.inr G₁ G₂).comp gp₂.mulEquiv.symm.toMonoidHom :=
         presentedGroup_hom_ext fun s₂ => by
           simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.inr_apply]
           rw [PresentedGroup.toGroup.of (h := _), PresentedGroup.toGroup.of (h := _)]
           simp only [fGen, Sum.elim_inr, gp₂.gen_def, gp₂.freeHom_apply]; rfl
       change invFun (inlPG (gp₁.mulEquiv g.1) * inrPG (gp₂.mulEquiv g.2)) = g
       rw [map_mul]
       have hg1 := DFunLike.congr_fun h1 (gp₁.mulEquiv g.1)
       have hg2 := DFunLike.congr_fun h2 (gp₂.mulEquiv g.2)
       simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
         MonoidHom.inl_apply, MonoidHom.inr_apply] at hg1 hg2
       rw [hg1, hg2]; ext <;> simp
     right_inv := fun y => DFunLike.congr_fun (presentedGroup_hom_ext fun s => by
       cases s with
       | inl s₁ =>
         simp only [MonoidHom.comp_apply]; rw [PresentedGroup.toGroup.of (h := _)]
         change inlHom (gp₁.gen s₁) * inrHom 1 = PresentedGroup.of (Sum.inl s₁)
         rw [hinl_gen, map_one, mul_one]
       | inr s₂ =>
         simp only [MonoidHom.comp_apply]; rw [PresentedGroup.toGroup.of (h := _)]
         change inlHom 1 * inrHom (gp₂.gen s₂) = PresentedGroup.of (Sum.inr s₂)
         rw [hinr_gen, map_one, one_mul] : toFun.comp invFun = MonoidHom.id _) y
     map_mul' := toFun.map_mul }⟩

@[simp]
lemma prodPresentation_gen_inl {S₁ S₂ G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {R₁ : Set (FreeGroup S₁)} {R₂ : Set (FreeGroup S₂)}
    (gp₁ : GroupPresentation R₁ G₁) (gp₂ : GroupPresentation R₂ G₂) (s₁ : S₁) :
    (prodPresentation gp₁ gp₂).gen (Sum.inl s₁) = (gp₁.gen s₁, 1) := by
  simp only [GroupPresentation.gen_def, GroupPresentation.freeHom_apply, prodPresentation,
    MulEquiv.symm_mk, Equiv.symm_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  exact PresentedGroup.toGroup.of (h := _)

@[simp]
lemma prodPresentation_gen_inr {S₁ S₂ G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {R₁ : Set (FreeGroup S₁)} {R₂ : Set (FreeGroup S₂)}
    (gp₁ : GroupPresentation R₁ G₁) (gp₂ : GroupPresentation R₂ G₂) (s₂ : S₂) :
    (prodPresentation gp₁ gp₂).gen (Sum.inr s₂) = (1, gp₂.gen s₂) := by
  simp only [GroupPresentation.gen_def, GroupPresentation.freeHom_apply, prodPresentation,
    MulEquiv.symm_mk, Equiv.symm_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  exact PresentedGroup.toGroup.of (h := _)

/-- Word length in `G₁ × G₂` is additive: `ℓ_{G₁ × G₂}(g₁, g₂) = ℓ_{G₁}(g₁) + ℓ_{G₂}(g₂)`. -/
theorem wordLength_prodPresentation {S₁ S₂ G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {R₁ : Set (FreeGroup S₁)} {R₂ : Set (FreeGroup S₂)}
    (gp₁ : GroupPresentation R₁ G₁) (gp₂ : GroupPresentation R₂ G₂) (g₁ : G₁) (g₂ : G₂) :
    (prodPresentation gp₁ gp₂).wordLength (g₁, g₂) = gp₁.wordLength g₁ + gp₂.wordLength g₂ := by
  apply le_antisymm
  · obtain ⟨L₁, hlen₁, heval₁⟩ := gp₁.exists_word_of_wordLength g₁
    obtain ⟨L₂, hlen₂, heval₂⟩ := gp₂.exists_word_of_wordLength g₂
    have hev₁ : ∀ L : List (S₁ × Bool),
        (prodPresentation gp₁ gp₂).evalWord (L.map fun p => (Sum.inl p.1, p.2)) =
          (gp₁.evalWord L, 1) := fun L => by
      induction L with
      | nil => simp; rfl
      | cons p L ih => rcases p with ⟨s, b⟩; cases b <;> simp [prodPresentation_gen_inl, ih]
    have hev₂ : ∀ L : List (S₂ × Bool),
        (prodPresentation gp₁ gp₂).evalWord (L.map fun p => (Sum.inr p.1, p.2)) =
          (1, gp₂.evalWord L) := fun L => by
      induction L with
      | nil => simp; rfl
      | cons p L ih => rcases p with ⟨s, b⟩; cases b <;> simp [prodPresentation_gen_inr, ih]
    set L := (L₁.map fun p => (Sum.inl p.1, p.2)) ++ (L₂.map fun p => (Sum.inr p.1, p.2))
    have hev : (prodPresentation gp₁ gp₂).evalWord L = (g₁, g₂) := by
      rw [GroupPresentation.evalWord_append, hev₁, hev₂, heval₁, heval₂]; ext <;> simp
    calc (prodPresentation gp₁ gp₂).wordLength (g₁, g₂)
        ≤ L.length := (prodPresentation gp₁ gp₂).wordLength_le_of_evalWord hev
      _ = gp₁.wordLength g₁ + gp₂.wordLength g₂ := by simp [L, hlen₁, hlen₂]
  · obtain ⟨L, hlen, heval⟩ := (prodPresentation gp₁ gp₂).exists_word_of_wordLength (g₁, g₂)
    have hsplit : ∀ L : List ((S₁ ⊕ S₂) × Bool),
        ∃ (L₁ : List (S₁ × Bool)) (L₂ : List (S₂ × Bool)),
          L₁.length + L₂.length = L.length ∧
          gp₁.evalWord L₁ = ((prodPresentation gp₁ gp₂).evalWord L).1 ∧
          gp₂.evalWord L₂ = ((prodPresentation gp₁ gp₂).evalWord L).2 := fun L => by
      induction L with
      | nil => exact ⟨[], [], by simp, by simp, by simp⟩
      | cons p L ih =>
        rcases ih with ⟨L₁, L₂, hlen', h1, h2⟩
        rcases p with ⟨s | s, b⟩
        · exact ⟨(s, b) :: L₁, L₂, by simp; omega,
            by cases b <;> simp [prodPresentation_gen_inl, h1],
            by cases b <;> simp [prodPresentation_gen_inl, h2]⟩
        · exact ⟨L₁, (s, b) :: L₂, by simp; omega,
            by cases b <;> simp [prodPresentation_gen_inr, h1],
            by cases b <;> simp [prodPresentation_gen_inr, h2]⟩
    obtain ⟨L₁, L₂, hsum, h1, h2⟩ := hsplit L
    rw [heval] at h1 h2
    calc gp₁.wordLength g₁ + gp₂.wordLength g₂
        ≤ L₁.length + L₂.length :=
          add_le_add (gp₁.wordLength_le_of_evalWord h1) (gp₂.wordLength_le_of_evalWord h2)
      _ = (prodPresentation gp₁ gp₂).wordLength (g₁, g₂) := by rw [hsum, hlen]

/-- The product presentation has all even relators iff both factor presentations do. -/
theorem allEvenRelators_prodRelators_iff {S₁ S₂ : Type*}
    (R₁ : Set (FreeGroup S₁)) (R₂ : Set (FreeGroup S₂)) :
    GroupPresentation.AllEvenRelators (prodRelators R₁ R₂) ↔
      GroupPresentation.AllEvenRelators R₁ ∧ GroupPresentation.AllEvenRelators R₂ := by
  have hinl : (GroupPresentation.freeWordParity (S₁ ⊕ S₂)).comp (FreeGroup.map Sum.inl) =
      GroupPresentation.freeWordParity S₁ := FreeGroup.ext_hom _ _ fun _ => by simp
  have hinr : (GroupPresentation.freeWordParity (S₁ ⊕ S₂)).comp (FreeGroup.map Sum.inr) =
      GroupPresentation.freeWordParity S₂ := FreeGroup.ext_hom _ _ fun _ => by simp
  rw [GroupPresentation.allEvenRelators_iff, GroupPresentation.allEvenRelators_iff,
    GroupPresentation.allEvenRelators_iff, prodRelators_def]
  constructor
  · intro h
    refine ⟨fun r₁ hr₁ => ?_, fun r₂ hr₂ => ?_⟩
    · rw [← DFunLike.congr_fun hinl r₁, MonoidHom.comp_apply]
      exact h _ (Or.inl (Or.inl ⟨r₁, hr₁, rfl⟩))
    · rw [← DFunLike.congr_fun hinr r₂, MonoidHom.comp_apply]
      exact h _ (Or.inl (Or.inr ⟨r₂, hr₂, rfl⟩))
  · rintro ⟨h₁, h₂⟩ r hr
    rcases hr with (⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩) | ⟨s₁, s₂, rfl⟩
    · simpa [← DFunLike.congr_fun hinl r₁] using h₁ r₁ hr₁
    · simpa [← DFunLike.congr_fun hinr r₂] using h₂ r₂ hr₂
    · simp

/-- **Proposition 3.2**: For nontrivial finite groups `G₁, G₂` and any doubly stochastic Cayley
random walk on `G₁ × G₂`, the limiting expected word length equals the sum of the average word
lengths in `G₁` and `G₂`. -/
theorem prp_prod {S₁ S₂ G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂]
    [Nontrivial G₁] [Nontrivial G₂]
    [MeasurableSpace (G₁ × G₂)] [DiscreteMeasurableSpace (G₁ × G₂)]
    {R₁ : Set (FreeGroup S₁)} {R₂ : Set (FreeGroup S₂)}
    (gp₁ : GroupPresentation R₁ G₁) (gp₂ : GroupPresentation R₂ G₂)
    {P : Matrix (G₁ × G₂) (G₁ × G₂) ℝ}
    (hP : (prodPresentation gp₁ gp₂).IsCayleyWalkMatrix P) :
    Tendsto
      (fun n => ∫ ω, ((prodPresentation gp₁ gp₂).wordLength (ω n) : ℝ)
        ∂(GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)))
      atTop
      (𝓝 ((∑ g₁ : G₁, (gp₁.wordLength g₁ : ℝ)) / (Fintype.card G₁ : ℝ) +
          (∑ g₂ : G₂, (gp₂.wordLength g₂ : ℝ)) / (Fintype.card G₂ : ℝ))) := by
  have h1_ne : (Fintype.card G₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have h2_ne : (Fintype.card G₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  refine tendsto_expectation_of_even_odd_half hP
    (fun g => ((prodPresentation gp₁ gp₂).wordLength g : ℝ)) ?_ fun hEven => ?_
  · rw [Fintype.sum_prod_type]
    simp_rw [wordLength_prodPresentation, Nat.cast_add, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      Fintype.card_prod, Nat.cast_mul]
    field_simp
  · obtain ⟨s₁⟩ := gp₁.nonempty_gen_of_nontrivial
    obtain ⟨s₂⟩ := gp₂.nonempty_gen_of_nontrivial
    have h₁ := sum_filter_even_odd_eq_half (prodPresentation gp₁ gp₂) hEven
      (fun g : G₁ × G₂ => (gp₁.wordLength g.1 : ℝ)) (Sum.inr s₂) fun g => by
        rw [prodPresentation_gen_inr, Prod.fst_mul, mul_one]
    have h₂ := sum_filter_even_odd_eq_half (prodPresentation gp₁ gp₂) hEven
      (fun g : G₁ × G₂ => (gp₂.wordLength g.2 : ℝ)) (Sum.inl s₁) fun g => by
        rw [prodPresentation_gen_inl, Prod.snd_mul, mul_one]
    have hsplit : ∀ s : Finset (G₁ × G₂),
        ∑ g ∈ s, ((prodPresentation gp₁ gp₂).wordLength g : ℝ) =
          (∑ g ∈ s, (gp₁.wordLength g.1 : ℝ)) + (∑ g ∈ s, (gp₂.wordLength g.2 : ℝ)) := fun s => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => by rw [wordLength_prodPresentation, Nat.cast_add]
    exact ⟨by rw [hsplit, hsplit]; linarith [h₁.1, h₂.1],
      by rw [hsplit, hsplit]; linarith [h₁.2, h₂.2]⟩

end Proposition32

/-! ## Corollary 3.2: Finite abelian groups `ℤ_{n₁} × ⋯ × ℤ_{n_k}` -/

section Corollary32

/-- The standard relator set for `ℤ_{n₁} × ⋯ × ℤ_{n_k}`: generator order relators `x_i^{n_i}`
together with pairwise commutators `[x_i, x_j]` for `i ≠ j`. -/
def piCyclicRelators (k : ℕ) (n : Fin k → ℕ) : Set (FreeGroup (Fin k)) :=
  {w | ∃ i : Fin k, w = FreeGroup.of i ^ n i} ∪
    {w | ∃ (i j : Fin k), i ≠ j ∧
      w = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹}

lemma piCyclicRelators_def (k : ℕ) (n : Fin k → ℕ) :
    piCyclicRelators k n =
      {w | ∃ i : Fin k, w = FreeGroup.of i ^ n i} ∪
      {w | ∃ (i j : Fin k), i ≠ j ∧
        w = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹} := by rfl

private lemma list_prod_map_mul_of_commute {α H : Type*} [Monoid H] {a b : α → H}
    (hcomm : ∀ x y, Commute (a x) (b y)) (l : List α) :
    (l.map fun i => a i * b i).prod = (l.map a).prod * (l.map b).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have hcp : Commute (b x) (l.map a).prod := by
      clear ih; induction l with
      | nil => simp [Commute.one_right]
      | cons y l ih2 =>
        simp only [List.map_cons, List.prod_cons]; exact (hcomm y x).symm.mul_right ih2
    calc a x * b x * ((l.map a).prod * (l.map b).prod)
        = a x * (b x * (l.map a).prod) * (l.map b).prod := by simp [mul_assoc]
      _ = a x * ((l.map a).prod * b x) * (l.map b).prod := by rw [hcp.eq]
      _ = a x * (l.map a).prod * (b x * (l.map b).prod) := by simp [mul_assoc]

private lemma list_prod_map_eq_single {α H : Type*} [Monoid H]
    {f : α → H} {j : α} {l : List α} (hnodup : l.Nodup) (hj : j ∈ l)
    (hzero : ∀ i ∈ l, i ≠ j → f i = 1) : (l.map f).prod = f j := by
  classical
  induction l with
  | nil => simp at hj
  | cons x l ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.prod_cons]
    by_cases hxj : x = j
    · subst hxj
      have hrest : (l.map f).prod = 1 := List.prod_eq_one fun y hy => by
        rcases List.mem_map.mp hy with ⟨i, hi, rfl⟩
        exact hzero i (List.mem_cons_of_mem x hi) fun h => hnodup.1 (h ▸ hi)
      rw [hrest, mul_one]
    · rw [hzero x (List.mem_cons_self ..) hxj, one_mul]
      exact ih hnodup.2 ((List.mem_cons.mp hj).resolve_left (Ne.symm hxj))
        fun i hi hij => hzero i (List.mem_cons_of_mem x hi) hij

private lemma pi_list_prod_mulSingle {k : ℕ} {G : Fin k → Type*} [∀ i, Group (G i)]
    (x : ∀ t, G t) : ((List.finRange k).map fun i => Pi.mulSingle i (x i)).prod = x := by
  funext j
  have hev : ∀ l : List (Fin k),
      ((l.map fun i => Pi.mulSingle i (x i)).prod) j =
        (l.map fun i => (Pi.mulSingle i (x i) : ∀ t, G t) j).prod := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [hev]
  exact (list_prod_map_eq_single (List.nodup_finRange k) (List.mem_finRange j)
    (fun i _ hij => Pi.mulSingle_eq_of_ne (Ne.symm hij) _)).trans (Pi.mulSingle_eq_same j _)

/-- The standard presentation of `∀ i : Fin k, Multiplicative (ZMod (n i))`. -/
noncomputable def piCyclicPresentation (k : ℕ) (n : Fin k → ℕ) [∀ i, NeZero (n i)] :
    GroupPresentation (piCyclicRelators k n) (∀ i : Fin k, Multiplicative (ZMod (n i))) :=
  let PG := PresentedGroup (piCyclicRelators k n)
  let g : Fin k → PG := fun i => PresentedGroup.of i
  have hg_pow : ∀ i : Fin k, g i ^ n i = 1 := fun i => presentedGroup_mk_eq_one (Or.inl ⟨i, rfl⟩)
  have hg_comm : ∀ i j : Fin k, Commute (g i) (g j) := fun i j => by
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · exact commute_of_commutator_eq_one (presentedGroup_mk_eq_one (Or.inr ⟨i, j, hij, rfl⟩))
  let toFun : (∀ i : Fin k, Multiplicative (ZMod (n i))) →* PG :=
    { toFun := fun x =>
        ((List.finRange k).map fun i => g i ^ (Multiplicative.toAdd (x i)).val).prod
      map_one' := List.prod_eq_one fun y hy => by rcases List.mem_map.mp hy with ⟨i, _, rfl⟩; simp
      map_mul' := fun x y => by
        have hterm : ∀ i : Fin k, g i ^ (Multiplicative.toAdd ((x * y) i)).val =
            g i ^ (Multiplicative.toAdd (x i)).val * g i ^ (Multiplicative.toAdd (y i)).val :=
          fun i => by
            change g i ^ (Multiplicative.toAdd (x i) + Multiplicative.toAdd (y i)).val = _
            rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one (hg_pow i), pow_add]
        simp_rw [hterm]
        exact list_prod_map_mul_of_commute
          (fun i j => ((hg_comm i j).pow_left _).pow_right _) (List.finRange k) }
  let invFun : PG →* (∀ i : Fin k, Multiplicative (ZMod (n i))) :=
    PresentedGroup.toGroup
      (f := fun i : Fin k => Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))))
      fun r hr => by
        rcases hr with ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩
        · rw [map_pow, FreeGroup.lift_apply_of]; funext t
          by_cases hti : t = i
          · subst hti; simp only [Pi.pow_apply, Pi.mulSingle_eq_same, Pi.one_apply]
            change Multiplicative.ofAdd ((n t) • (1 : ZMod (n t))) =
              Multiplicative.ofAdd (0 : ZMod (n t)); simp
          · simp [Pi.pow_apply, Pi.mulSingle_eq_of_ne hti]
        · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]; funext t
          simp only [Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
          rw [mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]
  ⟨{ toFun := toFun
     invFun := invFun
     left_inv := fun x => by
       change invFun ((List.finRange k).map fun i =>
         g i ^ (Multiplicative.toAdd (x i)).val).prod = x
       rw [map_list_prod, List.map_map]
       have hitem : ∀ i : Fin k,
           invFun (g i ^ (Multiplicative.toAdd (x i)).val) = Pi.mulSingle i (x i) := fun i => by
         rw [map_pow, PresentedGroup.toGroup.of (h := _)]; funext t
         by_cases hti : t = i
         · subst hti; simp only [Pi.pow_apply, Pi.mulSingle_eq_same]
           change Multiplicative.ofAdd ((Multiplicative.toAdd (x t)).val • (1 : ZMod (n t))) = x t
           rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
         · simp [Pi.pow_apply, Pi.mulSingle_eq_of_ne hti]
       rw [show ((List.finRange k).map
             (⇑invFun ∘ fun i => g i ^ (Multiplicative.toAdd (x i)).val)) =
           ((List.finRange k).map fun i => Pi.mulSingle i (x i)) from
         List.map_congr_left fun i _ => hitem i]
       exact pi_list_prod_mulSingle x
     right_inv := fun y => DFunLike.congr_fun (presentedGroup_hom_ext fun j => by
       change toFun (invFun (g j)) = g j
       rw [PresentedGroup.toGroup.of (h := _)]
       change ((List.finRange k).map fun i =>
         g i ^ (Multiplicative.toAdd
           ((Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod (n j))) :
             ∀ t, Multiplicative (ZMod (n t))) i)).val).prod = g j
       rw [list_prod_map_eq_single (List.nodup_finRange k) (List.mem_finRange j)]
       · simp only [Pi.mulSingle_eq_same, toAdd_ofAdd]
         have h1 : (1 : ZMod (n j)).val = 1 % n j := by simpa using (ZMod.val_natCast (n := n j) 1)
         rw [h1, pow_mod_eq_of_pow_eq_one (hg_pow j), pow_one]
       · intro i _ hij; simp [Pi.mulSingle_eq_of_ne hij] :
       toFun.comp invFun = MonoidHom.id _) y
     map_mul' := toFun.map_mul }⟩

@[simp]
lemma piCyclicPresentation_gen (k : ℕ) (n : Fin k → ℕ) [∀ i, NeZero (n i)] (i : Fin k) :
    (piCyclicPresentation k n).gen i = Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))) := by
  simp only [GroupPresentation.gen_def, GroupPresentation.freeHom_apply, piCyclicPresentation,
    MulEquiv.symm_mk, Equiv.symm_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  exact PresentedGroup.toGroup.of (h := _)

/-- Word length in `ℤ_{n₁} × ⋯ × ℤ_{n_k}` is the sum of the coordinate word lengths. -/
theorem wordLength_piCyclicPresentation (k : ℕ) (n : Fin k → ℕ) [∀ i, NeZero (n i)]
    (x : ∀ i : Fin k, Multiplicative (ZMod (n i))) :
    (piCyclicPresentation k n).wordLength x =
      ∑ i : Fin k, (cyclicPresentation (n i)).wordLength (x i) := by
  apply le_antisymm
  · choose L hL_len hL_eval using
      fun i : Fin k => (cyclicPresentation (n i)).exists_word_of_wordLength (x i)
    have hcoord : ∀ (i : Fin k) (W : List (Unit × Bool)),
        (piCyclicPresentation k n).evalWord (W.map fun p => (i, p.2)) =
          Pi.mulSingle i ((cyclicPresentation (n i)).evalWord W) := fun i W => by
      induction W with
      | nil => simp
      | cons p W ih =>
        rcases p with ⟨⟨⟩, b⟩
        cases b <;> (
          simp only [List.map_cons, GroupPresentation.evalWord_cons_true,
            GroupPresentation.evalWord_cons_false, piCyclicPresentation_gen,
            cyclicPresentation_gen, ih]
          funext t; by_cases hti : t = i
          · subst hti; simp
          · simp [Pi.mulSingle_eq_of_ne hti])
    set W : List (Fin k × Bool) := (List.finRange k).flatMap fun i => (L i).map fun p => (i, p.2)
    have hW_eval : (piCyclicPresentation k n).evalWord W = x := by
      have hflat : ∀ l : List (Fin k),
          (piCyclicPresentation k n).evalWord (l.flatMap fun i => (L i).map fun p => (i, p.2)) =
            (l.map fun i => Pi.mulSingle i (x i)).prod := fun l => by
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.flatMap_cons, GroupPresentation.evalWord_append, hcoord, hL_eval, ih,
            List.map_cons, List.prod_cons]
      rw [hflat]; exact pi_list_prod_mulSingle x
    have hW_len : W.length = ∑ i : Fin k, (cyclicPresentation (n i)).wordLength (x i) := by
      have hlen_list : ∀ l : List (Fin k),
          (l.flatMap fun i => (L i).map fun p => (i, p.2)).length =
            (l.map fun i => (cyclicPresentation (n i)).wordLength (x i)).sum := fun l => by
        induction l with
        | nil => simp
        | cons a l ih => simp [List.flatMap_cons, List.length_append, List.length_map, hL_len, ih]
      rw [hlen_list, ← Fin.sum_univ_def]
    exact hW_len ▸ (piCyclicPresentation k n).wordLength_le_of_evalWord hW_eval
  · obtain ⟨W, hW_len, hW_eval⟩ := (piCyclicPresentation k n).exists_word_of_wordLength x
    let proj : Fin k → List (Fin k × Bool) → List (Unit × Bool) := fun i L =>
      L.filterMap fun p => if p.1 = i then some ((), p.2) else none
    have hproj_eval : ∀ (W : List (Fin k × Bool)) (i : Fin k),
        (cyclicPresentation (n i)).evalWord (proj i W) =
          ((piCyclicPresentation k n).evalWord W) i := fun W i => by
      induction W with
      | nil => simp [proj]
      | cons p W ih =>
        rcases p with ⟨j, b⟩
        by_cases hji : j = i
        · subst hji; cases b <;> simp [proj, ih, piCyclicPresentation_gen, cyclicPresentation_gen]
        · cases b <;> simp [proj, hji, ih, piCyclicPresentation_gen]
    have hproj_len : ∀ W : List (Fin k × Bool), ∑ i : Fin k, (proj i W).length = W.length := by
      intro W; induction W with
      | nil => simp [proj]
      | cons p W ih =>
        rcases p with ⟨j, b⟩
        have hstep : ∀ i : Fin k,
            (proj i ((j, b) :: W)).length = (proj i W).length + if j = i then 1 else 0 :=
          fun i => by by_cases hji : j = i <;> simp [proj, hji]
        simp_rw [hstep, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]; simp
    calc ∑ i : Fin k, (cyclicPresentation (n i)).wordLength (x i)
        ≤ ∑ i : Fin k, (proj i W).length := Finset.sum_le_sum fun i _ =>
          (cyclicPresentation (n i)).wordLength_le_of_evalWord (by rw [hproj_eval W i, hW_eval])
      _ = (piCyclicPresentation k n).wordLength x := by rw [hproj_len W, hW_len]

private lemma avg_wordLength_piCyclic (k : ℕ) (n : Fin k → ℕ) [∀ i, NeZero (n i)] :
    (Fintype.card (∀ i : Fin k, Multiplicative (ZMod (n i))) : ℝ)⁻¹ *
      ∑ x : ∀ i : Fin k, Multiplicative (ZMod (n i)),
        ((piCyclicPresentation k n).wordLength x : ℝ) =
      (∑ i : Fin k, (n i : ℝ) / 4) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => Odd (n i)),
          (1 : ℝ) / (4 * (n i : ℝ)) := by
  rw [← div_eq_inv_mul]
  simp_rw [wordLength_piCyclicPresentation, Nat.cast_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  have hterm : ∀ i : Fin k,
      (∑ x : ∀ j : Fin k, Multiplicative (ZMod (n j)),
          ((cyclicPresentation (n i)).wordLength (x i) : ℝ)) /
        (Fintype.card (∀ j : Fin k, Multiplicative (ZMod (n j))) : ℝ) =
        (n i : ℝ) / 4 - if Odd (n i) then (1 : ℝ) / (4 * (n i : ℝ)) else 0 := by
    intro i
    let G := fun j : Fin k => Multiplicative (ZMod (n j))
    let e := Equiv.piSplitAt i G
    have hsum_coord : (∑ x : ∀ j : Fin k, G j, ((cyclicPresentation (n i)).wordLength (x i) : ℝ)) =
        (∑ y : G i, ((cyclicPresentation (n i)).wordLength y : ℝ)) *
          (Fintype.card (∀ j : {j : Fin k // j ≠ i}, G j.1) : ℝ) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      simp only [e, Equiv.piSplitAt_symm_apply, ↓reduceDIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rw [← Finset.mul_sum, mul_comm]
    have hcard_split : (Fintype.card (∀ j : Fin k, G j) : ℝ) =
        (n i : ℝ) * (Fintype.card (∀ j : {j : Fin k // j ≠ i}, G j.1) : ℝ) := by
      have h := Fintype.card_congr e
      rw [Fintype.card_prod, show Fintype.card (G i) = n i by simp [G, ZMod.card]] at h
      exact_mod_cast h
    have hrest_ne : (Fintype.card (∀ j : {j : Fin k // j ≠ i}, G j.1) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [hsum_coord, hcard_split, mul_div_mul_right _ _ hrest_ne, avg_wordLength_cyclic (n i)]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_filter]

/-- **Corollary 3.2**: For a finite abelian group `ℤ_{n₁} × ⋯ × ℤ_{n_k}` with `k ≥ 2` and
`n_i ≥ 1` (in particular `n_i > 1`), the limiting expected word length of any doubly stochastic
Cayley random walk is `∑_{i=1}^k n_i / 4 - ∑_{2 ∤ n_i} 1 / (4 n_i)`. -/
theorem cor_abelian (k : ℕ) (n : Fin k → ℕ) (hk : 2 ≤ k) [∀ i, NeZero (n i)]
    [MeasurableSpace (∀ i, Multiplicative (ZMod (n i)))]
    [DiscreteMeasurableSpace (∀ i, Multiplicative (ZMod (n i)))]
    {P : Matrix (∀ i, Multiplicative (ZMod (n i))) (∀ i, Multiplicative (ZMod (n i))) ℝ}
    (hP : (piCyclicPresentation k n).IsCayleyWalkMatrix P) :
    Tendsto (fun m => ∫ ω, ((piCyclicPresentation k n).wordLength (ω m) : ℝ)
        ∂(GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)))
      atTop (𝓝 ((∑ i : Fin k, (n i : ℝ) / 4) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => Odd (n i)), (1 : ℝ) / (4 * (n i : ℝ)))) := by
  let G := ∀ i : Fin k, Multiplicative (ZMod (n i))
  refine tendsto_expectation_of_even_odd_half hP
    (fun x => ((piCyclicPresentation k n).wordLength x : ℝ)) (avg_wordLength_piCyclic k n)
    fun hEven => ?_
  have hcoord : ∀ i : Fin k,
      (2 : ℝ) * (∑ x ∈ Finset.univ.filter (fun x : G =>
          Even ((piCyclicPresentation k n).wordLength x)),
          ((cyclicPresentation (n i)).wordLength (x i) : ℝ)) =
        ∑ x : G, ((cyclicPresentation (n i)).wordLength (x i) : ℝ) ∧
      (2 : ℝ) * (∑ x ∈ Finset.univ.filter (fun x : G =>
          Odd ((piCyclicPresentation k n).wordLength x)),
          ((cyclicPresentation (n i)).wordLength (x i) : ℝ)) =
        ∑ x : G, ((cyclicPresentation (n i)).wordLength (x i) : ℝ) := fun i => by
    have hi : i.1 < k := i.2
    obtain ⟨j, hji⟩ : ∃ j : Fin k, j ≠ i := by
      by_cases h0 : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    exact sum_filter_even_odd_eq_half (piCyclicPresentation k n) hEven
      (fun x : G => ((cyclicPresentation (n i)).wordLength (x i) : ℝ)) j fun x => by
        rw [piCyclicPresentation_gen]; simp [Pi.mulSingle_eq_of_ne (Ne.symm hji)]
  have hsplit : ∀ s : Finset G, ∑ x ∈ s, ((piCyclicPresentation k n).wordLength x : ℝ) =
      ∑ i : Fin k, ∑ x ∈ s, ((cyclicPresentation (n i)).wordLength (x i) : ℝ) := fun s => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by rw [wordLength_piCyclicPresentation, Nat.cast_sum]
  exact ⟨by rw [hsplit, hsplit, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (hcoord i).1,
    by rw [hsplit, hsplit, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (hcoord i).2⟩

end Corollary32

end

end Papers.arxiv_2507_21999
