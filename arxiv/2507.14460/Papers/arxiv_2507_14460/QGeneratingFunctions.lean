module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "A Continuous Analogue for
   Young Diagrams", arXiv:2507.14460 (v1), https://arxiv.org/abs/2507.14460v1. Original paper
   copyright (c) 2025 Rafael Díaz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2507_14460.LatticeAndDirectedPaths
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import TauCeti.Data.Finset.Inversions

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# $q$- and $\ln(q)$-Generating Functions and Rational Coefficients $d_{n, l}$

This module formalizes Section 7 (first half) of Rafael Díaz, *A Continuous Analogue for Young
Diagrams* (`arXiv:2507.14460v1`, `cafd.tex`, lines 771–857) in Lean 4 with standard Lean axioms:

- **Weighted, $q$-, and $z$-cardinality (`cafd.tex`, lines 773–799)**: `weightedCard`, `qCard`,
  `qCard_eq_sum_fiber`, $[n]_q$ (`qCard_range_id`, `one_sub_mul_qCard_range_id`),
  $|(S_n, \mathrm{inv})|_q = [n]_q!$ (`permInversions`, `qCard_perm_inversions`), infinite sums
  $|l\mathbb{N}|_q / |\mathbb{N}|_q = 1/[l]_q$ (`infiniteQCardNat`, `infiniteQCardMulNat`,
  `infiniteQCardMulNat_div_infiniteQCardNat`), and `zCard` (`hasSum_zCard`, `zCard_zero`,
  `zCard_range_eq_div`, `hasSum_power_sum_range`).
- **Example 20 (`cafd.tex`, lines 801–816)**: `ydQCard`, `ydQCard_eq_sum_area`, base case
  `ydQCard_one`, recursion `ydQCard_succ`, `ydZCard`, and `hasSum_ydZCard`.
- **Compact-domain $z$-volume (`cafd.tex`, lines 821–829)**: `domainZVolume`, `domainZVolume_def`,
  `domainZVolume_zero`, `domainZVolume_le_of_nonneg`, and `hasSum_domainZVolume`.
- **Lemma 21 (`\label{l8}`, `cafd.tex`, lines 839–850; proof lines 852–857)**: `dCoeff`,
  `dCoeff_one_left`, `dCoeff_succ_left`, `dCoeff_zero_right`, `dCoeff_eq_sum_piAntidiag`, and
  `dCoeff_le_choose`.
-/

@[expose] public section

namespace Papers.arxiv_2507_14460

open MeasureTheory Set
open scoped Topology Interval

/-! ### Weighted, $q$-, and $z$-Cardinality of Graded Finite Sets -/

/-- Weighted cardinality $|(X, w)|_A = \sum_{i \in X} w(i)$ in a commutative additive monoid
`A`. -/
def weightedCard {α A : Type*} [AddCommMonoid A] (s : Finset α) (w : α → A) : A :=
  ∑ i ∈ s, w i

/-- The $q$-cardinality $|(X, w)|_q = \sum_{i \in X} q^{w(i)}$ of an $\mathbb{N}$-graded finite
set in a semiring `R`. -/
def qCard {α R : Type*} [Semiring R] (s : Finset α) (w : α → ℕ) (q : R) : R :=
  ∑ i ∈ s, q ^ w i

theorem qCard_def {α R : Type*} [Semiring R] (s : Finset α) (w : α → ℕ) (q : R) :
    qCard s w q = ∑ i ∈ s, q ^ w i := rfl

/-- Fiber decomposition $|(X, w)|_q = \sum_{n=0}^N |w^{-1}(n)| q^n$ when $w(i) \le N$ on `s`. -/
theorem qCard_eq_sum_fiber {α R : Type*} [Semiring R]
    (s : Finset α) (w : α → ℕ) (q : R) (N : ℕ) (hN : ∀ i ∈ s, w i ≤ N) :
    qCard s w q =
      ∑ n ∈ Finset.range (N + 1), ((s.filter (fun i ↦ w i = n)).card : R) * q ^ n := by
  classical
  rw [qCard_def, ← Finset.sum_fiberwise_of_maps_to
    (g := w) (t := Finset.range (N + 1))
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hN i hi)))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hconst : ∑ i ∈ s.filter (fun i ↦ w i = n), q ^ w i =
      ∑ _ ∈ s.filter (fun i ↦ w i = n), q ^ n :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

/-- The $q$-cardinality of $\{0, \dots, n - 1\}$ with identity grading is $[n]_q$. -/
theorem qCard_range_id (n : ℕ) {R : Type*} [Semiring R] (q : R) :
    qCard (Finset.range n) id q = QAnalogue.qInt q n := rfl

/-- Telescoping identity $(1 - q) |\{0, \dots, n - 1\}|_q = 1 - q^n$ in any ring `R`. -/
theorem one_sub_mul_qCard_range_id (n : ℕ) {R : Type*} [Ring R] (q : R) :
    (1 - q) * qCard (Finset.range n) id q = 1 - q ^ n :=
  QAnalogue.one_sub_mul_qInt q n

/-- Number of inversions $\mathrm{inv}(\sigma)$ of a permutation $\sigma \in S_n$. -/
def permInversions (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.inversions σ).card

private def predFin {n : ℕ} (i m : Fin (n + 1)) (hm : m ≠ i) : Fin n :=
  if h : m.val < i.val then ⟨m.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt)⟩
  else ⟨m.val - 1, by
    have hne : m.val ≠ i.val := fun heq ↦ hm (Fin.ext heq)
    have hm_lt : m.val < n + 1 := m.isLt
    have hi_lt : i.val < n + 1 := i.isLt
    omega⟩

private lemma predFin_congr {n : ℕ} {i₁ i₂ m₁ m₂ : Fin (n + 1)} (hi : i₁ = i₂) (hm : m₁ = m₂)
    (h₁ : m₁ ≠ i₁) (h₂ : m₂ ≠ i₂) :
    predFin i₁ m₁ h₁ = predFin i₂ m₂ h₂ := by
  subst hi; subst hm; rfl

private lemma predFin_succAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    predFin i (i.succAbove j) (Fin.succAbove_ne i j) = j := by
  dsimp only [predFin, Fin.succAbove]
  split_ifs with h1 h2 h3
  · ext; simp
  · simp only [Fin.lt_def, Fin.val_castSucc] at h1 h2; omega
  · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h3; omega
  · ext; simp

private lemma succAbove_predFin {n : ℕ} {i m : Fin (n + 1)} (hm : m ≠ i) :
    i.succAbove (predFin i m hm) = m := by
  have hval_ne : m.val ≠ i.val := fun h ↦ hm (Fin.ext h)
  dsimp only [predFin, Fin.succAbove]
  split_ifs with h1 h2 h3
  · ext; simp
  · simp only [Fin.lt_def, Fin.val_castSucc] at h2; omega
  · simp only [Fin.lt_def, Fin.val_castSucc] at h3; omega
  · ext; simp; omega

private def insertLastPerm {n : ℕ} (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun k := Fin.lastCases i (fun j ↦ i.succAbove (τ j)) k
  invFun m :=
    if hm : m = i then Fin.last n
    else (τ.symm (predFin i m hm)).castSucc
  left_inv k := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp
    · simp [Fin.succAbove_ne, predFin_succAbove]
  right_inv m := by
    by_cases hm : m = i
    · subst hm; simp
    · simp [hm, succAbove_predFin hm]

private lemma insertLastPerm_last {n : ℕ} (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    insertLastPerm i τ (Fin.last n) = i := by
  simp [insertLastPerm]

private lemma insertLastPerm_castSucc {n : ℕ} (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (j : Fin n) :
    insertLastPerm i τ j.castSucc = i.succAbove (τ j) := by
  simp [insertLastPerm]

private def permSplitLastEquiv (n : ℕ) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := insertLastPerm p.1 p.2
  invFun σ :=
    (σ (Fin.last n),
      { toFun := fun j ↦ predFin (σ (Fin.last n)) (σ j.castSucc)
          (fun h ↦ Fin.castSucc_ne_last j (σ.injective h))
        invFun := fun j ↦ (σ.symm ((σ (Fin.last n)).succAbove j)).castPred (by
          intro h
          have heq := congrArg σ h
          simp only [Equiv.apply_symm_apply] at heq
          exact Fin.succAbove_ne (σ (Fin.last n)) j heq)
        left_inv := fun j ↦ by
          dsimp only
          have hne_val : σ j.castSucc ≠ σ (Fin.last n) :=
            fun h ↦ Fin.castSucc_ne_last j (σ.injective h)
          apply Fin.castSucc_inj.mp
          rw [Fin.castSucc_castPred, succAbove_predFin hne_val, Equiv.symm_apply_apply]
        right_inv := fun j ↦ by
          dsimp only
          have hne : σ.symm ((σ (Fin.last n)).succAbove j) ≠ Fin.last n := by
            intro h
            have heq := congrArg σ h
            simp only [Equiv.apply_symm_apply] at heq
            exact Fin.succAbove_ne (σ (Fin.last n)) j heq
          have hcast : ((σ.symm ((σ (Fin.last n)).succAbove j)).castPred hne).castSucc =
              σ.symm ((σ (Fin.last n)).succAbove j) := Fin.castSucc_castPred _ _
          have happly : σ (((σ.symm ((σ (Fin.last n)).succAbove j)).castPred hne).castSucc) =
              (σ (Fin.last n)).succAbove j :=
            (congrArg σ hcast).trans (Equiv.apply_symm_apply σ _)
          rw [predFin_congr rfl happly _ (Fin.succAbove_ne (σ (Fin.last n)) j),
            predFin_succAbove] })
  left_inv p := by
    rcases p with ⟨i, τ⟩
    apply Prod.ext
    · exact insertLastPerm_last i τ
    · ext j
      dsimp only [Equiv.coe_fn_mk]
      rw [predFin_congr (insertLastPerm_last i τ) (insertLastPerm_castSucc i τ j) _
        (Fin.succAbove_ne i (τ j)), predFin_succAbove]
  right_inv σ := by
    ext k
    dsimp only [Equiv.coe_fn_mk]
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · exact Fin.ext_iff.mp (insertLastPerm_last _ _)
    · rw [insertLastPerm_castSucc]
      dsimp only [Equiv.coe_fn_mk]
      have hne_val : σ j.castSucc ≠ σ (Fin.last n) :=
        fun h ↦ Fin.castSucc_ne_last j (σ.injective h)
      exact Fin.ext_iff.mp (succAbove_predFin hne_val)

private lemma permInversions_insertLastPerm {n : ℕ} (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    permInversions (n + 1) (insertLastPerm i τ) = (n - i.val) + permInversions n τ := by
  classical
  unfold permInversions
  let S_old : Finset (Fin (n + 1) × Fin (n + 1)) :=
    (Finset.univ.inversions τ).image (fun p ↦ (p.1.castSucc, p.2.castSucc))
  let S_last : Finset (Fin (n + 1) × Fin (n + 1)) :=
    (Finset.univ.filter (fun j : Fin n ↦ i ≤ i.succAbove (τ j))).image
      (fun j ↦ (j.castSucc, Fin.last n))
  have hunion : Finset.univ.inversions (insertLastPerm i τ) = S_old ∪ S_last := by
    ext ⟨a, b⟩
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · simp [Finset.mem_inversions, S_old, S_last]
    · simp [Finset.mem_inversions, S_old, S_last, Fin.castSucc_ne_last,
        not_lt_of_gt (Fin.castSucc_lt_last b')]
    · simp only [Finset.mem_inversions, Finset.mem_univ, true_and, and_true,
        Fin.castSucc_lt_last, insertLastPerm_last, insertLastPerm_castSucc, Finset.mem_union,
        S_old, S_last, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq,
        Fin.castSucc_ne_last, and_false, exists_false, false_or]
      exact ⟨fun h ↦ ⟨a', h.le, rfl⟩,
        fun ⟨j, hj, ha⟩ ↦ lt_of_le_of_ne ((Fin.castSucc_inj.mp ha) ▸ hj)
          (Fin.succAbove_ne i (τ a')).symm⟩
    · simp only [Finset.mem_inversions, Finset.mem_univ, true_and, Fin.castSucc_lt_castSucc_iff,
        insertLastPerm_castSucc, Fin.succAbove_lt_succAbove_iff,
        Finset.mem_union, S_old, S_last, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨hab, hτ⟩
        exact Or.inl ⟨(a', b'), ⟨hab, hτ⟩, rfl⟩
      · rintro (⟨⟨x, y⟩, ⟨hxy, hτ⟩, hpair⟩ | ⟨j, _, hpair⟩)
        · have hx : x = a' := Fin.castSucc_inj.mp (Prod.mk.inj hpair).1
          have hy : y = b' := Fin.castSucc_inj.mp (Prod.mk.inj hpair).2
          subst hx; subst hy; exact ⟨hxy, hτ⟩
        · exact absurd (Prod.mk.inj hpair).2.symm (Fin.castSucc_ne_last b')
  have hdisj : Disjoint S_old S_last := by
    rw [Finset.disjoint_left]
    rintro _ hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, _, hlast⟩
    exact Fin.castSucc_ne_last p.2 (Prod.mk.inj hlast).2.symm
  have hcard_old : S_old.card = (Finset.univ.inversions τ).card :=
    Finset.card_image_of_injective _ fun p₁ p₂ h ↦ by
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
      exact Prod.ext h.1 h.2
  have hcard_last : S_last.card = n - i.val := by
    rw [Finset.card_image_of_injective _ fun j₁ j₂ h ↦
      Fin.castSucc_inj.mp (Prod.mk.inj h).1]
    have hbij : (Finset.univ.filter (fun j : Fin n ↦ i ≤ i.succAbove (τ j))).card =
        (Finset.univ.filter (fun m : Fin n ↦ i ≤ i.succAbove m)).card := by
      refine Finset.card_bij (fun j _ ↦ τ j) ?_ ?_ ?_
      · intro j hj; simpa using hj
      · intro j₁ _ j₂ _ h; exact τ.injective h
      · intro m hm; exact ⟨τ.symm m, by simpa using hm, by simp⟩
    rw [hbij]
    have hiff : ∀ m : Fin n, i ≤ i.succAbove m ↔ i.val ≤ m.val := by
      intro m
      dsimp only [Fin.succAbove]
      split_ifs with hlt
      · simp only [Fin.le_iff_val_le_val, Fin.val_castSucc]
      · simp only [Fin.lt_def, Fin.le_iff_val_le_val, Fin.val_castSucc,
          Fin.val_succ] at hlt ⊢; omega
    simp_rw [hiff]
    have hset : Finset.univ.filter (fun m : Fin n ↦ i.val ≤ m.val) =
        (Finset.Ico i.val n).attach.image (fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
      exact ⟨fun h ↦ ⟨m.val, ⟨h, m.isLt⟩, Fin.ext rfl⟩,
        fun ⟨v, ⟨hv1, _⟩, hmv⟩ ↦ by subst hmv; exact hv1⟩
    rw [hset, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Ico]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_old, hcard_last, add_comm]

/-- $|(S_n, \mathrm{inv})|_q = \sum_{\sigma \in S_n} q^{\mathrm{inv}(\sigma)} = [n]_q!$. -/
theorem qCard_perm_inversions (n : ℕ) {R : Type*} [CommSemiring R] (q : R) :
    qCard (Finset.univ : Finset (Equiv.Perm (Fin n))) (permInversions n) q =
      QAnalogue.qFactorial q n := by
  induction n with
  | zero =>
    rw [qCard_def, QAnalogue.qFactorial_zero]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext σ; simp [Subsingleton.elim σ 1]
    rw [huniv, Finset.sum_singleton]
    have hinv0 : permInversions 0 (1 : Equiv.Perm (Fin 0)) = 0 := by
      simp [permInversions]
    rw [hinv0, pow_zero]
  | succ n ih =>
    rw [qCard_def, QAnalogue.qFactorial_succ, mul_comm]
    rw [← Equiv.sum_comp (permSplitLastEquiv n)]
    simp_rw [Fintype.sum_prod_type, permSplitLastEquiv, Equiv.coe_fn_mk,
      permInversions_insertLastPerm, pow_add, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    change qCard Finset.univ (fun i : Fin (n + 1) ↦ n - i.val) q *
      qCard (Finset.univ : Finset (Equiv.Perm (Fin n))) (permInversions n) q = _
    rw [ih]
    congr 1
    rw [qCard_def, QAnalogue.qInt_def, ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_bijective (fun i : Fin (n + 1) ↦ i.rev) Fin.rev_bijective _ _ ?_
    intro i
    simp [Fin.val_rev]

/-- Infinite $q$-cardinality $|\mathbb{N}|_q = \sum_{n=0}^\infty q^n$ for $|q| < 1$. -/
noncomputable def infiniteQCardNat (q : ℝ) : ℝ :=
  ∑' n : ℕ, q ^ n

/-- Infinite $q$-cardinality $|l\mathbb{N}|_q = \sum_{n=0}^\infty q^{ln}$ for $|q| < 1$. -/
noncomputable def infiniteQCardMulNat (l : ℕ) (q : ℝ) : ℝ :=
  ∑' n : ℕ, q ^ (l * n)

/-- For $l \ge 1$ and $|q| < 1$, $|l\mathbb{N}|_q / |\mathbb{N}|_q = 1 / [l]_q$. -/
theorem infiniteQCardMulNat_div_infiniteQCardNat {l : ℕ} (hl : 1 ≤ l) {q : ℝ} (hq : |q| < 1) :
    infiniteQCardMulNat l q / infiniteQCardNat q = (QAnalogue.qInt q l)⁻¹ := by
  have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs] using hq
  have hql_lt : |q ^ l| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (by omega)
  have hql_norm : ‖q ^ l‖ < 1 := by simpa [Real.norm_eq_abs] using hql_lt
  have h1 : infiniteQCardNat q = (1 - q)⁻¹ := by
    simpa [infiniteQCardNat] using (hasSum_geometric_of_norm_lt_one hq_norm).tsum_eq
  have h2 : infiniteQCardMulNat l q = (1 - q ^ l)⁻¹ := by
    have hpow : (fun n : ℕ ↦ q ^ (l * n)) = fun n : ℕ ↦ (q ^ l) ^ n := by
      ext n; rw [pow_mul]
    rw [infiniteQCardMulNat, hpow]
    exact (hasSum_geometric_of_norm_lt_one hql_norm).tsum_eq
  have h1q_ne : 1 - q ≠ 0 := by
    have := (abs_lt.mp hq).2; linarith
  have h1ql_ne : 1 - q ^ l ≠ 0 := by
    have := (abs_lt.mp hql_lt).2; linarith
  have hqint : (1 - q) * QAnalogue.qInt q l = 1 - q ^ l := QAnalogue.one_sub_mul_qInt q l
  have hqint_ne : QAnalogue.qInt q l ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hqint; exact h1ql_ne hqint.symm
  rw [h1, h2]
  field_simp
  linarith

/-- The $z$-cardinality $|(X, w)|_z = \sum_{i \in X} e^{-w(i)z}$ of an $\mathbb{N}$-graded
finite set. -/
noncomputable def zCard {α : Type*} (s : Finset α) (w : α → ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ s, Real.exp (-(w i : ℝ) * z)

/-- Taylor series expansion $|(X, w)|_z = \sum_{k=0}^\infty \left(\sum_{i \in X} w(i)^k\right)
\frac{(-z)^k}{k!}$. -/
theorem hasSum_zCard {α : Type*} (s : Finset α) (w : α → ℕ) (z : ℝ) :
    HasSum (fun k : ℕ ↦ (∑ i ∈ s, (w i : ℝ) ^ k) * (-z) ^ k / (k.factorial : ℝ))
      (zCard s w z) := by
  have hterm : ∀ i ∈ s,
      HasSum (fun k : ℕ ↦ ((w i : ℝ) ^ k * (-z) ^ k) / (k.factorial : ℝ))
        (Real.exp (-(w i : ℝ) * z)) := by
    intro i _
    have h : HasSum (fun k : ℕ ↦ (-(w i : ℝ) * z) ^ k / (k.factorial : ℝ))
        (Real.exp (-(w i : ℝ) * z)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial (-(w i : ℝ) * z)).hasSum
    refine h.congr_fun fun k ↦ ?_
    have hpow : (-(w i : ℝ) * z) ^ k = (w i : ℝ) ^ k * (-z) ^ k := by
      rw [show -(w i : ℝ) * z = (w i : ℝ) * (-z) by ring, mul_pow]
    rw [hpow]
  have hsum := hasSum_sum hterm
  refine hsum.congr_fun fun k ↦ ?_
  simp_rw [← Finset.sum_div, ← Finset.sum_mul]

/-- At $z = 0$, $z$-cardinality specializes to ordinary cardinality $|(X, w)|_0 = |X|$. -/
theorem zCard_zero {α : Type*} (s : Finset α) (w : α → ℕ) :
    zCard s w 0 = s.card := by
  simp [zCard]

/-- Closed form $|\{0, \dots, n - 1\}|_z = \frac{1 - e^{-zn}}{1 - e^{-z}}$ for $z \ne 0$. -/
theorem zCard_range_eq_div (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    zCard (Finset.range n) id z = (1 - Real.exp (-z * n)) / (1 - Real.exp (-z)) := by
  have h1 : zCard (Finset.range n) id z = qCard (Finset.range n) id (Real.exp (-z)) := by
    rw [zCard, qCard_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_nat_mul]
    simp [mul_comm]
  have h2 := one_sub_mul_qCard_range_id n (Real.exp (-z))
  have hne : 1 - Real.exp (-z) ≠ 0 := by
    intro h0
    have hexp1 : Real.exp (-z) = 1 := by linarith
    have hlog := congrArg Real.log hexp1
    simp only [Real.log_exp, Real.log_one, neg_eq_zero] at hlog
    exact hz hlog
  have hpow : Real.exp (-z) ^ n = Real.exp (-z * n) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h1]
  rw [hpow] at h2
  have hneg : -z * (n : ℝ) = -(z * (n : ℝ)) := by ring
  rw [hneg] at h2 ⊢
  field_simp
  linarith

/-- Power-sum generating function $\sum_{k=0}^\infty \left(\sum_{i=0}^{n-1} i^k\right)
\frac{(-z)^k}{k!} = \frac{1 - e^{-zn}}{1 - e^{-z}}$ for $z \ne 0$. -/
theorem hasSum_power_sum_range (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ ↦ (∑ i ∈ Finset.range n, (i : ℝ) ^ k) * (-z) ^ k / (k.factorial : ℝ))
      ((1 - Real.exp (-z * n)) / (1 - Real.exp (-z))) := by
  rw [← zCard_range_eq_div n hz]
  exact hasSum_zCard (Finset.range n) id z

/-! ### $q$- and $z$-Cardinality of Young Diagrams $\mathrm{Y}(m, n)$ -/

/-- The $q$-cardinality $|\mathrm{Y}(m, n)|_q = \sum_{\lambda \in \mathrm{Y}(m, n)}
q^{\mathrm{area}(\lambda)}$. -/
def ydQCard (m n : ℕ) {R : Type*} [Semiring R] (q : R) : R :=
  qCard (youngDiagramsOfShape m n) YoungDiagram.card q

/-- Decomposition $|\mathrm{Y}(m, n)|_q = \sum_{a = m + n - 1}^{mn} |\mathrm{Y}(m, n, a)| q^a$. -/
theorem ydQCard_eq_sum_area {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {R : Type*} [Semiring R] (q : R) :
    ydQCard m n q =
      ∑ a ∈ Finset.Icc (m + n - 1) (n * m),
        ((youngDiagramsOfShapeArea m n a).card : R) * q ^ a := by
  classical
  have hfib := qCard_eq_sum_fiber (youngDiagramsOfShape m n) YoungDiagram.card q (n * m)
    (fun μ hμ ↦ (card_bounds_of_mem_youngDiagramsOfShape hm hn hμ).2)
  rw [ydQCard, hfib]
  have hzero : ∀ a ∈ Finset.range (n * m + 1), a ∉ Finset.Icc (m + n - 1) (n * m) →
      (((youngDiagramsOfShape m n).filter (fun μ ↦ μ.card = a)).card : R) * q ^ a = 0 := by
    intro a ha hnot
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Icc] at hnot
    have hlt : a < m + n - 1 := by omega
    have hemp : (youngDiagramsOfShape m n).filter (fun μ ↦ μ.card = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro μ hμ hcard
      have hge := (card_bounds_of_mem_youngDiagramsOfShape hm hn hμ).1
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
  rw [← Finset.sum_subset (fun a ha ↦ by
    rw [Finset.mem_Icc] at ha; exact Finset.mem_range.mpr (by omega)) hzero]
  rfl

private def singleRowDiagram (m : ℕ) : YoungDiagram where
  cells := (Finset.range m).image (fun j ↦ (0, j))
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hc
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hc ⊢
    rcases hc with ⟨j, hj_lt, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨j₁, by omega, Prod.ext (by dsimp at hi; omega) rfl⟩

private lemma mem_cells_singleRowDiagram (m : ℕ) (c : ℕ × ℕ) :
    c ∈ (singleRowDiagram m).cells ↔ c.1 = 0 ∧ c.2 < m := by
  simp only [singleRowDiagram, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, hpair⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
    exact ⟨h1.symm, h2 ▸ hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨c.2, h2, Prod.ext h1.symm rfl⟩

private lemma singleRowDiagram_rowLen_zero (m : ℕ) : (singleRowDiagram m).rowLen 0 = m := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hmem : (0, m) ∈ (singleRowDiagram m).cells := by
      rw [YoungDiagram.mem_cells]
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hgt
    rw [mem_cells_singleRowDiagram] at hmem; omega
  · by_cases hm : m = 0
    · simp [hm]
    · have hmem : (0, m - 1) ∈ singleRowDiagram m := by
        rw [← YoungDiagram.mem_cells, mem_cells_singleRowDiagram]
        exact ⟨rfl, by omega⟩
      have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega

private lemma singleRowDiagram_colLen_zero {m : ℕ} (hm : 1 ≤ m) :
    (singleRowDiagram m).colLen 0 = 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hmem : (1, 0) ∈ (singleRowDiagram m).cells := by
      rw [YoungDiagram.mem_cells]
      exact YoungDiagram.mem_iff_lt_colLen.mpr hgt
    rw [mem_cells_singleRowDiagram] at hmem; omega
  · rw [Nat.succ_le_iff, ← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_cells,
      mem_cells_singleRowDiagram]
    exact ⟨rfl, by omega⟩

private lemma singleRowDiagram_card (m : ℕ) : (singleRowDiagram m).card = m := by
  rw [YoungDiagram.card, singleRowDiagram,
    Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).2), Finset.card_range]

/-- Base case $|\mathrm{Y}(m, 1)|_q = q^m$ for $m \ge 1$. -/
theorem ydQCard_one {m : ℕ} (hm : 1 ≤ m) {R : Type*} [Semiring R] (q : R) :
    ydQCard m 1 q = q ^ m := by
  have huniv : youngDiagramsOfShape m 1 = {singleRowDiagram m} := by
    ext μ
    rw [mem_youngDiagramsOfShape, Finset.mem_singleton]
    refine ⟨fun ⟨hrow, hcol⟩ ↦ ?_, fun h ↦ h ▸
      ⟨singleRowDiagram_rowLen_zero m, singleRowDiagram_colLen_zero hm⟩⟩
    apply YoungDiagram.ext
    ext ⟨i, j⟩
    rw [mem_cells_singleRowDiagram]
    cases i with
    | zero => simp [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow]
    | succ i =>
      refine ⟨fun hmem ↦ ?_, fun h ↦ by omega⟩
      rw [YoungDiagram.mem_cells] at hmem
      have hlt := YoungDiagram.mem_iff_lt_colLen.mp
        (μ.up_left_mem le_rfl (Nat.zero_le j) hmem)
      omega
  rw [ydQCard, qCard_def, huniv, Finset.sum_singleton, singleRowDiagram_card]

private def prependRowDiagram (m : ℕ) (μ : YoungDiagram) (hm : μ.rowLen 0 ≤ m) :
    YoungDiagram where
  cells := ((Finset.range m).image (fun j ↦ (0, j))) ∪ (μ.cells.image (fun p ↦ (p.1 + 1, p.2)))
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hc
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      YoungDiagram.mem_cells] at hc ⊢
    rcases hc with ⟨j, hj_lt, hpair⟩ | ⟨⟨r, c⟩, hmem, hpair⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      left; exact ⟨j₁, by omega, Prod.ext (by dsimp at hi; omega) rfl⟩
    · have hr : r + 1 = i₂ := (Prod.mk.inj hpair).1
      have hc_eq : c = j₂ := (Prod.mk.inj hpair).2
      cases i₁ with
      | zero =>
        left
        have hc_lt : c < m := (YoungDiagram.mem_iff_lt_rowLen.mp
          (μ.up_left_mem (Nat.zero_le r) le_rfl hmem)).trans_le hm
        exact ⟨j₁, by omega, rfl⟩
      | succ i₁' =>
        right
        exact ⟨(i₁', j₁), μ.up_left_mem (by omega) (by omega) hmem, rfl⟩

private lemma mem_cells_prependRowDiagram (m : ℕ) (μ : YoungDiagram) (hm : μ.rowLen 0 ≤ m)
    (p : ℕ × ℕ) :
    p ∈ (prependRowDiagram m μ hm).cells ↔
      (p.1 = 0 ∧ p.2 < m) ∨ (1 ≤ p.1 ∧ (p.1 - 1, p.2) ∈ μ.cells) := by
  simp only [prependRowDiagram, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨j, hj, hpair⟩ | ⟨⟨r, c⟩, hmem, hpair⟩)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
      left; exact ⟨h1.symm, h2 ▸ hj⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
      right; refine ⟨by omega, ?_⟩
      have hr : p.1 - 1 = r := by omega
      have hc : p.2 = c := h2.symm
      rw [hr, hc]; exact hmem
  · rintro (⟨h1, h2⟩ | ⟨h1, hmem⟩)
    · left; exact ⟨p.2, h2, Prod.ext h1.symm rfl⟩
    · right; exact ⟨(p.1 - 1, p.2), hmem, Prod.ext (by omega) rfl⟩

private def dropFirstRowDiagram (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.filterMap (fun p ↦ if p.1 = 0 then none else some (p.1 - 1, p.2))
    (fun a b c ha hb ↦ by
      split_ifs at ha hb with ha0 hb0
      · cases ha
      · cases ha
      · cases hb
      · injection ha with ha'
        injection hb with hb'
        have h := ha'.trans hb'.symm
        exact Prod.ext (by have := (Prod.mk.inj h).1; omega) (Prod.mk.inj h).2)
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filterMap, YoungDiagram.mem_cells] at hc ⊢
    rcases hc with ⟨⟨r, c⟩, hmem, hif⟩
    split_ifs at hif with hr0
    simp only [Option.some.injEq] at hif
    have hr : r - 1 = i₂ := (Prod.mk.inj hif).1
    have hc_eq : c = j₂ := (Prod.mk.inj hif).2
    refine ⟨(i₁ + 1, j₁), μ.up_left_mem (by omega) (by omega) hmem, ?_⟩
    simp

private lemma mem_cells_dropFirstRowDiagram (μ : YoungDiagram) (p : ℕ × ℕ) :
    p ∈ (dropFirstRowDiagram μ).cells ↔ (p.1 + 1, p.2) ∈ μ.cells := by
  simp only [dropFirstRowDiagram, Finset.mem_filterMap]
  constructor
  · rintro ⟨⟨r, c⟩, hmem, hif⟩
    split_ifs at hif with hr0
    simp only [Option.some.injEq] at hif
    have hr : p.1 + 1 = r := by have := (Prod.mk.inj hif).1; omega
    have hc : p.2 = c := (Prod.mk.inj hif).2.symm
    rw [hr, hc]; exact hmem
  · intro hmem
    exact ⟨(p.1 + 1, p.2), hmem, by simp⟩

private lemma dropFirstRowDiagram_rowLen (μ : YoungDiagram) (i : ℕ) :
    (dropFirstRowDiagram μ).rowLen i = μ.rowLen (i + 1) := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hmem : (i, μ.rowLen (i + 1)) ∈ (dropFirstRowDiagram μ).cells := by
      rw [YoungDiagram.mem_cells]
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hgt
    rw [mem_cells_dropFirstRowDiagram, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen] at hmem
    dsimp only at hmem
    omega
  · by_cases h0 : μ.rowLen (i + 1) = 0
    · simp [h0]
    · have hmem : (i, μ.rowLen (i + 1) - 1) ∈ dropFirstRowDiagram μ := by
        rw [← YoungDiagram.mem_cells, mem_cells_dropFirstRowDiagram, YoungDiagram.mem_cells]
        dsimp only
        exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega

private lemma prependRowDiagram_rowLen_zero (m : ℕ) (μ : YoungDiagram) (hm : μ.rowLen 0 ≤ m) :
    (prependRowDiagram m μ hm).rowLen 0 = m := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hmem : (0, m) ∈ (prependRowDiagram m μ hm).cells := by
      rw [YoungDiagram.mem_cells]
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hgt
    rw [mem_cells_prependRowDiagram] at hmem; omega
  · by_cases hm0 : m = 0
    · simp [hm0]
    · have hmem : (0, m - 1) ∈ prependRowDiagram m μ hm := by
        rw [← YoungDiagram.mem_cells, mem_cells_prependRowDiagram]
        exact Or.inl ⟨rfl, by omega⟩
      have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega

private lemma prependRowDiagram_rowLen_succ (m : ℕ) (μ : YoungDiagram)
    (hm : μ.rowLen 0 ≤ m) (i : ℕ) :
    (prependRowDiagram m μ hm).rowLen (i + 1) = μ.rowLen i := by
  have hdrop : dropFirstRowDiagram (prependRowDiagram m μ hm) = μ := by
    apply YoungDiagram.ext
    ext ⟨r, c⟩
    rw [mem_cells_dropFirstRowDiagram, mem_cells_prependRowDiagram]
    simp
  have hrow := congrArg (fun ν : YoungDiagram ↦ ν.rowLen i) hdrop
  rwa [dropFirstRowDiagram_rowLen] at hrow

private lemma prependRowDiagram_colLen_zero {m n : ℕ} (hm : 1 ≤ m) {μ : YoungDiagram}
    (hrow : μ.rowLen 0 ≤ m) (hcol : μ.colLen 0 = n) :
    (prependRowDiagram m μ hrow).colLen 0 = n + 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hmem : (n + 1, 0) ∈ (prependRowDiagram m μ hrow).cells := by
      rw [YoungDiagram.mem_cells]
      exact YoungDiagram.mem_iff_lt_colLen.mpr hgt
    rw [mem_cells_prependRowDiagram, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
      hcol] at hmem
    omega
  · by_cases hn : n = 0
    · subst hn
      rw [Nat.succ_le_iff, ← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_cells,
        mem_cells_prependRowDiagram]
      exact Or.inl ⟨rfl, by omega⟩
    · rw [Nat.succ_le_iff, ← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_cells,
        mem_cells_prependRowDiagram, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, hcol]
      exact Or.inr ⟨by omega, by omega⟩

private lemma prependRowDiagram_card (m : ℕ) (μ : YoungDiagram) (hm : μ.rowLen 0 ≤ m) :
    (prependRowDiagram m μ hm).card = m + μ.card := by
  rw [YoungDiagram.card, prependRowDiagram]
  have hdisj : Disjoint ((Finset.range m).image (fun j ↦ (0, j)))
      (μ.cells.image (fun p ↦ (p.1 + 1, p.2))) := by
    rw [Finset.disjoint_left]
    rintro _ hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨p, _, h1⟩
    exact absurd (Prod.mk.inj h1).1 (by omega)
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).2), Finset.card_range,
    Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2)]

/-- Recursion $|\mathrm{Y}(m, n + 1)|_q = q^m \sum_{l=1}^m |\mathrm{Y}(l, n)|_q$ for
$m, n \ge 1$. -/
theorem ydQCard_succ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {R : Type*} [CommSemiring R] (q : R) :
    ydQCard m (n + 1) q = q ^ m * ∑ l ∈ Finset.Icc 1 m, ydQCard l n q := by
  rw [ydQCard, qCard_def]
  have hfiber : ∀ μ ∈ youngDiagramsOfShape m (n + 1), μ.rowLen 1 ∈ Finset.Icc 1 m := by
    intro μ hμ
    obtain ⟨hrow, hcol⟩ := mem_youngDiagramsOfShape.mp hμ
    rw [Finset.mem_Icc]
    refine ⟨?_, (μ.rowLen_anti 0 1 (Nat.zero_le 1)).trans hrow.le⟩
    rw [Nat.succ_le_iff, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen, hcol]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rcases Finset.mem_Icc.mp hl with ⟨hl1, hlm⟩
  rw [ydQCard, qCard_def, Finset.mul_sum]
  refine Finset.sum_bij (fun μ _ ↦ dropFirstRowDiagram μ) ?_ ?_ ?_ ?_
  · intro μ hμ
    rcases Finset.mem_filter.mp hμ with ⟨hshape, hrow1⟩
    obtain ⟨_, hcol0⟩ := mem_youngDiagramsOfShape.mp hshape
    rw [mem_youngDiagramsOfShape, dropFirstRowDiagram_rowLen, hrow1]
    refine ⟨rfl, le_antisymm ?_ ?_⟩
    · by_contra hgt
      push Not at hgt
      have hmem : (n, 0) ∈ (dropFirstRowDiagram μ).cells := by
        rw [YoungDiagram.mem_cells]
        exact YoungDiagram.mem_iff_lt_colLen.mpr hgt
      rw [mem_cells_dropFirstRowDiagram, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
        hcol0] at hmem
      omega
    · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hk, Nat.succ_le_iff, ← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_cells,
        mem_cells_dropFirstRowDiagram, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
        hcol0]
      omega
  · intro μ₁ hμ₁ μ₂ hμ₂ hdrop
    rcases Finset.mem_filter.mp hμ₁ with ⟨hshape₁, _⟩
    rcases Finset.mem_filter.mp hμ₂ with ⟨hshape₂, _⟩
    obtain ⟨hrow₁, _⟩ := mem_youngDiagramsOfShape.mp hshape₁
    obtain ⟨hrow₂, _⟩ := mem_youngDiagramsOfShape.mp hshape₂
    apply YoungDiagram.ext
    ext ⟨i, j⟩
    cases i with
    | zero => simp [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow₁, hrow₂]
    | succ i =>
      rw [← mem_cells_dropFirstRowDiagram μ₁ (i, j),
        ← mem_cells_dropFirstRowDiagram μ₂ (i, j), hdrop]
  · intro ν hν
    obtain ⟨hrowν, hcolν⟩ := mem_youngDiagramsOfShape.mp hν
    have hm_le : ν.rowLen 0 ≤ m := hrowν.le.trans hlm
    refine ⟨prependRowDiagram m ν hm_le,
      Finset.mem_filter.mpr ⟨mem_youngDiagramsOfShape.mpr
        ⟨prependRowDiagram_rowLen_zero m ν hm_le, prependRowDiagram_colLen_zero hm hm_le hcolν⟩,
        by rw [prependRowDiagram_rowLen_succ, hrowν]⟩, ?_⟩
    apply YoungDiagram.ext
    ext ⟨r, c⟩
    rw [mem_cells_dropFirstRowDiagram, mem_cells_prependRowDiagram]
    simp
  · intro μ hμ
    rcases Finset.mem_filter.mp hμ with ⟨hshape, _⟩
    obtain ⟨hrow0, _⟩ := mem_youngDiagramsOfShape.mp hshape
    have hdrop_le : (dropFirstRowDiagram μ).rowLen 0 ≤ m := by
      rw [dropFirstRowDiagram_rowLen]
      exact (μ.rowLen_anti 0 1 (Nat.zero_le 1)).trans hrow0.le
    have hpre_eq : prependRowDiagram m (dropFirstRowDiagram μ) hdrop_le = μ := by
      apply YoungDiagram.ext
      ext ⟨r, c⟩
      rw [mem_cells_prependRowDiagram, mem_cells_dropFirstRowDiagram]
      cases r with
      | zero => simp [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow0]
      | succ r => simp
    have hcard : μ.card = m + (dropFirstRowDiagram μ).card := by
      conv_lhs => rw [← hpre_eq]
      exact prependRowDiagram_card m (dropFirstRowDiagram μ) hdrop_le
    rw [hcard, pow_add]

/-- The $z$-cardinality $|\mathrm{Y}(m, n)|_z = \sum_{\lambda \in \mathrm{Y}(m, n)}
e^{-\mathrm{area}(\lambda)z}$. -/
noncomputable def ydZCard (m n : ℕ) (z : ℝ) : ℝ :=
  zCard (youngDiagramsOfShape m n) YoungDiagram.card z

/-- Power-series expansion of $|\mathrm{Y}(m, n)|_z$ as the EGF of area power sums. -/
theorem hasSum_ydZCard (m n : ℕ) (z : ℝ) :
    HasSum (fun k : ℕ ↦ (∑ μ ∈ youngDiagramsOfShape m n, (μ.card : ℝ) ^ k) * (-z) ^ k /
      (k.factorial : ℝ)) (ydZCard m n z) :=
  hasSum_zCard (youngDiagramsOfShape m n) YoungDiagram.card z

/-! ### Compact-Domain $z$-Volume -/

/-- The $z$-volume $\mathrm{vol}_z(S) = \int_S e^{-zf(x)}\,d\mu(x)$ on a measurable domain `S`. -/
noncomputable def domainZVolume {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (S : Set E) (f : E → ℝ) (z : ℝ) : ℝ :=
  ∫ x in S, Real.exp (-z * f x) ∂μ

theorem domainZVolume_def {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (S : Set E) (f : E → ℝ) (z : ℝ) :
    domainZVolume μ S f z = ∫ x in S, Real.exp (-z * f x) ∂μ := rfl

/-- At $z = 0$, $\mathrm{vol}_0(S) = \mathrm{vol}(S)$. -/
theorem domainZVolume_zero {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (S : Set E) (f : E → ℝ) :
    domainZVolume μ S f 0 = μ.real S := by
  simp [domainZVolume, Measure.real]

/-- Monotonicity $\mathrm{vol}_z(S) \le \mathrm{vol}(S)$ for $z \ge 0$ and $f \ge 0$ on `S`. -/
theorem domainZVolume_le_of_nonneg {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {S : Set E} (hS : MeasurableSet S) (hfin : μ S ≠ ⊤) {f : E → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x ∈ S, 0 ≤ f x) {z : ℝ} (hz : 0 ≤ z) :
    domainZVolume μ S f z ≤ μ.real S := by
  have hint1 : IntegrableOn (fun x ↦ Real.exp (-z * f x)) S μ := by
    refine Integrable.mono' (g := fun _ ↦ (1 : ℝ))
      (integrableOn_const (hs := hfin))
      ((hf_meas.const_mul (-z)).exp.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [hf_nonneg x hx]
  have hint2 : IntegrableOn (fun _ : E ↦ (1 : ℝ)) S μ := integrableOn_const (hs := hfin)
  calc
    domainZVolume μ S f z ≤ ∫ _ in S, (1 : ℝ) ∂μ := by
      refine setIntegral_mono_on hint1 hint2 hS fun x hx ↦ ?_
      rw [Real.exp_le_one_iff]
      nlinarith [hf_nonneg x hx]
    _ = μ.real S := by simp [Measure.real]

/-- Power-series expansion
$\mathrm{vol}_z(S) = \sum_{k=0}^\infty \left(\int_S f(x)^k\,d\mu(x)\right)
\frac{(-z)^k}{k!}$ for any bounded measurable function $f$ on a finite-measure set `S`. -/
theorem hasSum_domainZVolume {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {S : Set E} (hS : MeasurableSet S) (hfin : μ S ≠ ⊤) {f : E → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (_hC : 0 ≤ C) (hf_bound : ∀ x ∈ S, |f x| ≤ C) (z : ℝ) :
    HasSum (fun k : ℕ ↦ (∫ x in S, f x ^ k ∂μ) * (-z) ^ k / (k.factorial : ℝ))
      (domainZVolume μ S f z) := by
  let F : ℕ → E → ℝ := fun k x ↦ f x ^ k * (-z) ^ k / (k.factorial : ℝ)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (μ.restrict S) := fun k ↦
    (((hf_meas.pow_const k).mul_const ((-z) ^ k)).div_const _).aestronglyMeasurable
  have hbound : ∀ k : ℕ, ∀ᵐ x ∂(μ.restrict S), ‖F k x‖ ≤ (C * |z|) ^ k / (k.factorial : ℝ) := by
    intro k
    filter_upwards [ae_restrict_mem hS] with x hx
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_neg,
      abs_of_pos (show 0 < (k.factorial : ℝ) from Nat.cast_pos.mpr (Nat.factorial_pos k)),
      ← mul_pow]
    gcongr
    exact hf_bound x hx
  have hsum_bound : Summable (fun k : ℕ ↦ (C * |z|) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (C * |z|)
  have h_ae : ∀ᵐ x ∂(μ.restrict S), HasSum (fun k ↦ F k x) (Real.exp (-z * f x)) := by
    filter_upwards with x
    have h : HasSum (fun k : ℕ ↦ (-z * f x) ^ k / (k.factorial : ℝ)) (Real.exp (-z * f x)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial (-z * f x)).hasSum
    refine h.congr_fun fun k ↦ ?_
    dsimp only [F]
    have hpow : (-z * f x) ^ k = f x ^ k * (-z) ^ k := by
      rw [show -z * f x = f x * (-z) by ring, mul_pow]
    rw [hpow]
  have hint := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ (C * |z|) ^ k / (k.factorial : ℝ)) hF_meas hbound
    (Filter.Eventually.of_forall fun _ ↦ hsum_bound)
    (integrableOn_const (hs := hfin) (C := ∑' n : ℕ, (C * |z|) ^ n / (n.factorial : ℝ))) h_ae
  refine hint.congr_fun fun k ↦ ?_
  dsimp only [F]
  rw [MeasureTheory.integral_div, MeasureTheory.integral_mul_const]

/-! ### Rational Numbers $d_{n, l}$ -/

/-- The rational numbers $d_{n, l}$ ($n \ge 1, l \ge 0$) defined recursively by $d_{1, l} =
\frac{1}{l + 1}$ and $d_{n+1, l} = \frac{1}{n + l + 1} \sum_{i=0}^l d_{n, i}$. -/
def dCoeff : ℕ → ℕ → ℚ
  | 0, _ => 0
  | 1, l => 1 / ((l + 1 : ℕ) : ℚ)
  | n + 2, l => (1 / ((n + l + 2 : ℕ) : ℚ)) * ∑ i ∈ Finset.range (l + 1), dCoeff (n + 1) i

@[simp]
theorem dCoeff_one_left (l : ℕ) : dCoeff 1 l = 1 / ((l + 1 : ℕ) : ℚ) := rfl

theorem dCoeff_succ_left {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    dCoeff (n + 1) l = (1 / ((n + l + 1 : ℕ) : ℚ)) * ∑ i ∈ Finset.range (l + 1), dCoeff n i := by
  cases n with
  | zero => omega
  | succ m =>
    have hidx : m + l + 2 = m + 1 + l + 1 := by omega
    simp [dCoeff, hidx]

@[simp]
theorem dCoeff_zero_right {n : ℕ} (hn : 1 ≤ n) : dCoeff n 0 = 1 / (n.factorial : ℚ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [dCoeff_succ_left (by omega), Finset.range_one, Finset.sum_singleton, ih (by omega)]
      have hfac : (((m + 2).factorial : ℕ) : ℚ) =
          ((m + 2 : ℕ) : ℚ) * ((m + 1).factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ (m + 1)
      rw [hfac, add_zero, one_div_mul_one_div]

private lemma piAntidiag_univ_one_eq (l : ℕ) :
    Finset.piAntidiag (Finset.univ : Finset (Fin 1)) l = {fun _ ↦ l} := by
  ext c
  simp only [Finset.mem_piAntidiag, Fin.sum_univ_one, Finset.mem_univ, implies_true, and_true,
    Finset.mem_singleton, funext_iff, Fin.forall_fin_one]

private lemma piAntidiag_univ_snoc_sum {n l : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin (n + 1) → ℕ) → α) :
    ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) l, f c =
      ∑ i ∈ Finset.range (l + 1),
        ∑ c' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) i, f (Fin.snoc c' (l - i)) := by
  let splitFn : (Fin (n + 1) → ℕ) → ℕ := fun c ↦ ∑ j : Fin n, c j.castSucc
  have hmaps : ∀ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) l,
      splitFn c ∈ Finset.range (l + 1) := by
    intro c hc
    rw [Finset.mem_piAntidiag] at hc
    rw [Finset.mem_range, Nat.lt_succ_iff, ← hc.1, Fin.sum_univ_castSucc]
    exact Nat.le_add_right _ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine Finset.sum_bij (fun c _ ↦ Fin.init c) ?_ ?_ ?_ ?_
  · intro c hc
    rcases Finset.mem_filter.mp hc with ⟨_, hsum⟩
    rw [Finset.mem_piAntidiag]
    exact ⟨hsum, fun j _ ↦ Finset.mem_univ j⟩
  · intro c₁ hc₁ c₂ hc₂ hinit
    rcases Finset.mem_filter.mp hc₁ with ⟨hc₁_mem, hsum₁⟩
    rcases Finset.mem_filter.mp hc₂ with ⟨hc₂_mem, hsum₂⟩
    have htot₁ := (Finset.mem_piAntidiag.mp hc₁_mem).1
    have htot₂ := (Finset.mem_piAntidiag.mp hc₂_mem).1
    rw [Fin.sum_univ_castSucc] at htot₁ htot₂
    have hlast₁ : c₁ (Fin.last n) = l - i := by dsimp [splitFn] at hsum₁; omega
    have hlast₂ : c₂ (Fin.last n) = l - i := by dsimp [splitFn] at hsum₂; omega
    rw [← Fin.snoc_init_self c₁, ← Fin.snoc_init_self c₂, hinit, hlast₁, hlast₂]
  · intro c' hc'
    rw [Finset.mem_piAntidiag] at hc'
    refine ⟨Fin.snoc c' (l - i), Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun j _ ↦
      Finset.mem_univ j⟩, ?_⟩, Fin.init_snoc _ _⟩
    · rw [Fin.sum_univ_castSucc]; simp [hc'.1]; omega
    · simp [splitFn, hc'.1]
  · intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc_mem, hsum⟩
    have htot := (Finset.mem_piAntidiag.mp hc_mem).1
    rw [Fin.sum_univ_castSucc] at htot
    have hlast : c (Fin.last n) = l - i := by dsimp [splitFn] at hsum; omega
    conv_lhs => rw [← Fin.snoc_init_self c, hlast]

private lemma card_piAntidiag_univ_eq_choose {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin n)) l).card = (l + n - 1).choose (n - 1) := by
  induction n generalizing l with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [piAntidiag_univ_one_eq, Finset.card_singleton]
      simp
    | succ m =>
      have hcard : (Finset.piAntidiag (Finset.univ : Finset (Fin (m + 2))) l).card =
          ∑ _ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m + 2))) l, (1 : ℕ) := by simp
      rw [hcard, piAntidiag_univ_snoc_sum]
      simp_rw [Finset.sum_const, smul_eq_mul, mul_one, ih (by omega)]
      have hcongr : ∑ x ∈ Finset.range (l + 1), (x + (m + 1) - 1).choose (m + 1 - 1) =
          ∑ x ∈ Finset.range (l + 1), (x + m).choose m := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have h1 : x + (m + 1) - 1 = x + m := by omega
        have h2 : m + 1 - 1 = m := by omega
        rw [h1, h2]
      have hidx : l + (m + 2) - 1 = l + m + 1 := by omega
      have hidx2 : m + 2 - 1 = m + 1 := by omega
      rw [hcongr, hidx, hidx2, ← Nat.sum_range_add_choose]

/-- Closed-form composition sum $d_{n, l} = \sum_{l_1 + \dots + l_n = l}
\frac{1}{\prod_{i=1}^n (|l|_i + i)}$ for $n \ge 1$. -/
theorem dCoeff_eq_sum_piAntidiag {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    dCoeff n l =
      ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) l,
        1 / ((∏ i : Fin n,
          ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), c j) + i.val + 1)) : ℚ) := by
  induction n generalizing l with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [dCoeff_one_left, piAntidiag_univ_one_eq, Finset.sum_singleton]
      simp
    | succ m =>
      rw [dCoeff_succ_left (by omega), piAntidiag_univ_snoc_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih (by omega) i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' hc' ↦ ?_
      have hc'_sum : ∑ x : Fin (m + 1), c' x = i := (Finset.mem_piAntidiag.mp hc').1
      have hlast_fac : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ j ≤ Fin.last (m + 1)),
          Fin.snoc c' (l - i) j) + (Fin.last (m + 1)).val + 1 = m + 1 + l + 1 := by
        have hall :
            Finset.univ.filter (fun j : Fin (m + 2) ↦ j ≤ Fin.last (m + 1)) = Finset.univ := by
          ext j; simp [Fin.le_last]
        rw [hall, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last, hc'_sum]
        omega
      have hinit_fac : ∀ r : Fin (m + 1),
          (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ j ≤ r.castSucc),
            Fin.snoc c' (l - i) j) + r.castSucc.val + 1 =
          (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≤ r), c' j) + r.val + 1 := by
        intro r
        have hsum_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ j ≤ r.castSucc),
            Fin.snoc c' (l - i) j) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≤ r), c' j := by
          refine Finset.sum_bij (fun j hj ↦ j.castPred (by
            have hle := (Finset.mem_filter.mp hj).2
            intro hlast
            rw [hlast] at hle
            exact not_le_of_gt (Fin.castSucc_lt_last r) hle)) ?_ ?_ ?_ ?_
          · intro j hj
            have hle := (Finset.mem_filter.mp hj).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [← Fin.castSucc_le_castSucc_iff, Fin.castSucc_castPred]
            exact hle
          · intro j₁ hj₁ j₂ hj₂ h
            have h1 := congrArg Fin.castSucc h
            simpa [Fin.castSucc_castPred] using h1
          · intro j hj
            rw [Finset.mem_filter] at hj
            refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.castSucc_le_castSucc_iff.mpr hj.2⟩, Fin.castPred_castSucc _⟩
          · intro j hj
            have hne : j ≠ Fin.last (m + 1) := by
              have hle := (Finset.mem_filter.mp hj).2
              intro hlast
              rw [hlast] at hle
              exact not_le_of_gt (Fin.castSucc_lt_last r) hle
            have hcast : (j.castPred hne).castSucc = j := Fin.castSucc_castPred j hne
            exact (congrArg (Fin.snoc c' (l - i)) hcast.symm).trans (Fin.snoc_castSucc _ _ _)
        rw [hsum_eq, Fin.val_castSucc]
      have hprod_rhs :
          (∏ r : Fin (m + 2),
            ((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ j ≤ r),
              Fin.snoc c' (l - i) j) + r.val + 1)) =
          (∏ r : Fin (m + 1),
            ((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≤ r), c' j) + r.val + 1)) *
            (m + 1 + l + 1) := by
        rw [Fin.prod_univ_castSucc, hlast_fac]
        congr 1
        exact Finset.prod_congr rfl fun r _ ↦ hinit_fac r
      have hprod_rhs_rat := congrArg (Nat.cast : ℕ → ℚ) hprod_rhs
      simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hprod_rhs_rat
      rw [hprod_rhs_rat, one_div_mul_one_div, mul_comm]
      push_cast
      rfl

private lemma prod_fin_succ_eq_factorial (n : ℕ) :
    (∏ i : Fin n, (i.val + 1)) = n.factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, mul_comm]

/-- Upper bound $d_{n, l} \le \frac{1}{n!} \binom{l + n - 1}{n - 1}$ for $n \ge 1$. -/
theorem dCoeff_le_choose {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    dCoeff n l ≤ (1 / (n.factorial : ℚ)) * ((l + n - 1).choose (n - 1) : ℚ) := by
  rw [dCoeff_eq_sum_piAntidiag hn l]
  have hterm : ∀ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) l,
      (1 / ((∏ i : Fin n,
        ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), c j) + i.val + 1)) : ℚ)) ≤
        1 / (n.factorial : ℚ) := by
    intro c _
    have hnat_le : n.factorial ≤
        ∏ i : Fin n, ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), c j) + i.val + 1) := by
      rw [← prod_fin_succ_eq_factorial n]
      exact Finset.prod_le_prod fun i _ ↦ Nat.le_add_left _ _
    have hle_prod := Nat.cast_le (α := ℚ).mpr hnat_le
    simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one] at hle_prod
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos n)) hle_prod
  calc
    (∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) l,
        1 / ((∏ i : Fin n,
          ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), c j) + i.val + 1)) : ℚ))
      ≤ ∑ _ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) l, (1 / (n.factorial : ℚ)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.piAntidiag (Finset.univ : Finset (Fin n)) l).card : ℚ) *
          (1 / (n.factorial : ℚ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (1 / (n.factorial : ℚ)) * ((l + n - 1).choose (n - 1) : ℚ) := by
        rw [card_piAntidiag_univ_eq_choose hn l, mul_comm]

end Papers.arxiv_2507_14460
