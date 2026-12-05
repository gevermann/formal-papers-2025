module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leah Hoogstra, Katherine Slyman, Bjorn
   Sandstede, "Quantitative metrics for trait and identity distributions", arXiv:2509.14237
   (v1), https://arxiv.org/abs/2509.14237. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2509_14237.Metrics

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Form Representation, Bounds, and Anti-Correlation (Theorem 1)

Formalizes Theorem 1 and its supporting identities from Section 2
(`sec:definitions`), Section 3 (`sec:bounds_results`), and Section 4 (`sec:proofs`) of Hoogstra,
Slyman, and Sandstede (`arXiv:2509.14237v1`):
- the exact affine relation $\mathcal{S} = (1 - \frac{1}{N}) \mathcal{S}_N + \frac{1}{N}$
  between Shared Identity with and without replacement (`\eqref{e:EYN}`);
- the quadratic form $\mathcal{S}(p) = \frac{1}{2} p^{\mathsf{T}} Q p$, row sums of $Q$, and
  Euclidean gradients $\nabla \mathcal{D}(p)$ and $\nabla \mathcal{S}(p)$;
- the upper and lower linear bounds $1 - \frac{C - 1}{C}\mathcal{D} \le \mathcal{S} \le
  1 - \frac{C - 1}{T C}\mathcal{D}$ (`main_thm`(i)), the uniform lower bound
  $\mathcal{S}_{\min} \le \mathcal{S}$ (`main_thm`(ii)), and the gradient anti-correlation
  inequality $\langle \nabla \mathcal{D}, \nabla \mathcal{S} \rangle \le
  -\frac{4C}{C - 1}\mathcal{S}_{\min} < 0$ (`main_thm`(iii));
- containment of $(\mathcal{D}(p), \mathcal{S}(p))$ in the admissible polygon $\mathcal{R}$ and
  specializations to the single-trait case $T = 1$ and the case-study parameter regimes.

## Main declarations

- `Papers.arxiv_2509_14237.sharedIdentityMatrix`: the symmetric positive semidefinite matrix
  $Q_{k, \ell} = \frac{2}{T}\sum_{t=1}^T \mathbf{1}_{k_t = \ell_t}$.
- `Papers.arxiv_2509_14237.sharedIdentity_eq_sampleSharedIdentity`: exact bridge
  $\mathcal{S}(Z_\#\mu) = (1 - \frac{1}{N})\mathcal{S}_N(Z) + \frac{1}{N}$.
- `Papers.arxiv_2509_14237.hasGradientAt_intersectionalDiversityVec` and
  `Papers.arxiv_2509_14237.hasGradientAt_sharedIdentityVec`: Euclidean gradients of $\mathcal{D}$
  and $\mathcal{S}$.
- `Papers.arxiv_2509_14237.main_thm`: full formalization of Theorem 1.
- `Papers.arxiv_2509_14237.admissiblePolygonR`: the admissible polygonal region $\mathcal{R}$.

## Source correspondence

- `manuscript.tex`, Section 2 (`sec:definitions`, Theorem
  `main_thm`, definition of $\mathcal{R}$), Section 3 (`sec:bounds_results`), and Section 4
  (`sec:proofs`, Equations `e:EYN`, `e:Sinfty`, `e:PYT`).

## Formalization Notes

In `manuscript.tex` (Section 4, proof of Theorem 1(iii)), the
intermediate inequality $-\frac{2C}{C-1}\langle p, Qp\rangle \le -\frac{2C}{C-1}\lambda_1 |p|^2$
is inverted because $\lambda_1 = 2C\mathcal{S}_{\min}$ is the largest eigenvalue of $Q$; the
claimed conclusion $\langle \nabla \mathcal{D}(p), \nabla \mathcal{S}(p) \rangle \le
-\frac{4C}{C-1}\mathcal{S}_{\min} < 0$ holds unconditionally via
$\langle p, Qp \rangle = 2\mathcal{S}(p) \ge 2\mathcal{S}_{\min}$ (see
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2509_14237

open scoped BigOperators InnerProductSpace
open Finset

/-! ### Relationship Between $\mathcal{S}$ and $\mathcal{S}_N$ (`\eqref{e:EYN}`) -/

lemma sum_distinctPairs_sharedTraitCount {G : Type*} [Fintype G] [DecidableEq G]
    {T : ℕ} {v : Fin T → ℕ} (Z : G → AggregateIdentity v) :
    ∑ ij ∈ distinctPairs G, (sharedTraitCount Z ij.1 ij.2 : ℝ) =
      ((Fintype.card G : ℝ) ^ 2) * ((T : ℝ) * sharedIdentity v (empiricalDist Z)) -
        (Fintype.card G : ℝ) * (T : ℝ) := by
  have hdiag_set : Finset.univ.image (fun i : G ↦ (i, i)) ⊆ (Finset.univ : Finset (G × G)) :=
    Finset.subset_univ _
  have hsdiff : distinctPairs G = Finset.univ \ Finset.univ.image (fun i : G ↦ (i, i)) := by
    ext ⟨i, j⟩
    simp [mem_distinctPairs, eq_comm]
  have hpart := Finset.sum_sdiff_eq_sub hdiag_set
    (f := fun ij : G × G ↦ (sharedTraitCount Z ij.1 ij.2 : ℝ))
  rw [← hsdiff] at hpart
  have hdiag_sum : ∑ ij ∈ Finset.univ.image (fun i : G ↦ (i, i)),
      (sharedTraitCount Z ij.1 ij.2 : ℝ) = (Fintype.card G : ℝ) * (T : ℝ) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    simp [sharedTraitCount_self]
  have hall_sum : ∑ ij : G × G, (sharedTraitCount Z ij.1 ij.2 : ℝ) =
      ((Fintype.card G : ℝ) ^ 2) * ((T : ℝ) * sharedIdentity v (empiricalDist Z)) := by
    by_cases hT : T = 0
    · subst hT
      simp [sharedTraitCount_def, sharedIdentity_def]
    · have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
      have hsq : ∑ t : Fin T, ∑ w : Fin (v t), (traitMarginal v (empiricalDist Z) t w) ^ 2 =
          ((∑ ij : G × G, (sharedTraitCount Z ij.1 ij.2 : ℝ)) / ((Fintype.card G : ℝ) ^ 2)) := by
        simp only [traitMarginal_empiricalDist, mul_pow, ← Finset.mul_sum]
        have hcount : ∑ t : Fin T, ∑ w : Fin (v t), (#{j : G | Z j t = w} : ℝ) ^ 2 =
            ∑ ij : G × G, (sharedTraitCount Z ij.1 ij.2 : ℝ) := by
          simp_rw [sharedTraitCount_eq_sum_indicator]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [sq, Fintype.sum_prod_type]
          dsimp only
          simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
            Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
        rw [hcount]
        by_cases hN : (Fintype.card G : ℝ) = 0
        · have hcard0 : Fintype.card G = 0 := Nat.cast_eq_zero.mp hN
          have : IsEmpty G := Fintype.card_eq_zero_iff.mp hcard0
          simp
        · field_simp
      rw [sharedIdentity_def, hsq]
      by_cases hN : (Fintype.card G : ℝ) = 0
      · have hcard0 : Fintype.card G = 0 := Nat.cast_eq_zero.mp hN
        have : IsEmpty G := Fintype.card_eq_zero_iff.mp hcard0
        simp
      · field_simp
  rw [hpart, hall_sum, hdiag_sum]

/-- Equation `\eqref{e:EYN}`:
$\mathcal{S}_N = \frac{N}{N - 1}\mathcal{S}(Z_\#\mu) - \frac{1}{N - 1}$ for $N \ge 2$ and
$T \ge 1$. -/
theorem sampleSharedIdentity_eq_sharedIdentity {G : Type*} [Fintype G] [DecidableEq G]
    (hN : 2 ≤ Fintype.card G) {T : ℕ} (hT : 0 < T) {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) :
    sampleSharedIdentity Z =
      ((Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)) *
        sharedIdentity v (empiricalDist Z) - 1 / ((Fintype.card G : ℝ) - 1) := by
  rw [sampleSharedIdentity_def, sum_distinctPairs_sharedTraitCount]
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  have hN1 : (1 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card G)
  have hNne : (Fintype.card G : ℝ) ≠ 0 := by linarith
  have hNsub : (Fintype.card G : ℝ) - 1 ≠ 0 := by linarith
  have hcast : ((Fintype.card G * (Fintype.card G - 1) : ℕ) : ℝ) =
      (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  field_simp

/-- Exact affine relation in Theorem 1:
$\mathcal{S}(Z_\#\mu) = \left(1 - \frac{1}{N}\right)\mathcal{S}_N(Z) + \frac{1}{N}$. -/
theorem sharedIdentity_eq_sampleSharedIdentity {G : Type*} [Fintype G] [DecidableEq G]
    (hN : 2 ≤ Fintype.card G) {T : ℕ} (hT : 0 < T) {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) :
    sharedIdentity v (empiricalDist Z) =
      (1 - 1 / (Fintype.card G : ℝ)) * sampleSharedIdentity Z + 1 / (Fintype.card G : ℝ) := by
  rw [sampleSharedIdentity_eq_sharedIdentity hN hT Z]
  have hN1 : (1 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card G)
  have hNne : (Fintype.card G : ℝ) ≠ 0 := by linarith
  have hNsub : (Fintype.card G : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Two-sided estimate equivalence in Theorem 1:
$a \le \mathcal{S}(Z_\#\mu) \le b \iff \frac{a N - 1}{N - 1} \le \mathcal{S}_N(Z) \le
\frac{b N - 1}{N - 1}$. -/
theorem sampleSharedIdentity_bounds_iff {G : Type*} [Fintype G] [DecidableEq G]
    (hN : 2 ≤ Fintype.card G) {T : ℕ} (hT : 0 < T) {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) (a b : ℝ) :
    (a ≤ sharedIdentity v (empiricalDist Z) ∧ sharedIdentity v (empiricalDist Z) ≤ b) ↔
      ((a * (Fintype.card G : ℝ) - 1) / ((Fintype.card G : ℝ) - 1) ≤ sampleSharedIdentity Z ∧
        sampleSharedIdentity Z ≤ (b * (Fintype.card G : ℝ) - 1) / ((Fintype.card G : ℝ) - 1)) := by
  rw [sampleSharedIdentity_eq_sharedIdentity hN hT Z]
  have hN1 : (1 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card G)
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by linarith
  have hsub : 0 < (Fintype.card G : ℝ) - 1 := by linarith
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · rw [le_sub_iff_add_le, ← add_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hsub]
      nlinarith
    · rw [sub_le_iff_le_add, ← add_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hsub]
      nlinarith
  · rintro ⟨ha, hb⟩
    rw [le_sub_iff_add_le, ← add_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hsub] at ha
    rw [sub_le_iff_le_add, ← add_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hsub] at hb
    exact ⟨by nlinarith, by nlinarith⟩

/-! ### Quadratic Form Matrix $Q$ and Euclidean Gradients -/

/-- Symmetric positive semidefinite matrix $Q_{k, \ell} = \frac{2}{T}\sum_{t=1}^T
\mathbf{1}_{k_t = \ell_t}$ representing $\mathcal{S}(p) = \frac{1}{2} p^{\mathsf{T}} Q p$. -/
noncomputable def sharedIdentityMatrix {T : ℕ} (v : Fin T → ℕ) :
    Matrix (AggregateIdentity v) (AggregateIdentity v) ℝ :=
  Matrix.of fun k l ↦ (2 / (T : ℝ)) * ∑ t : Fin T, if k t = l t then (1 : ℝ) else 0

lemma sharedIdentityMatrix_apply {T : ℕ} (v : Fin T → ℕ) (k l : AggregateIdentity v) :
    sharedIdentityMatrix v k l =
      (2 / (T : ℝ)) * ∑ t : Fin T, if k t = l t then (1 : ℝ) else 0 := rfl

lemma sharedIdentityMatrix_symm {T : ℕ} (v : Fin T → ℕ) :
    (sharedIdentityMatrix v).IsSymm := by
  ext k l
  simp [sharedIdentityMatrix_apply, eq_comm]

lemma sharedIdentityMatrix_nonneg {T : ℕ} (v : Fin T → ℕ) (k l : AggregateIdentity v) :
    0 ≤ sharedIdentityMatrix v k l := by
  rw [sharedIdentityMatrix_apply]
  refine mul_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg T)) ?_
  refine Finset.sum_nonneg fun t _ ↦ ?_
  split_ifs <;> norm_num

/-- Quadratic form identity $\sum_{k, \ell} u_k Q_{k, \ell} u_\ell =
2 \mathcal{S}(u)$ for any vector $u \in \mathbb{R}^{\boldsymbol{\mathcal{C}}}$. -/
lemma quadForm_sharedIdentityMatrix_eq_two_mul_sharedIdentity {T : ℕ} (v : Fin T → ℕ)
    (u : AggregateIdentity v → ℝ) :
    ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
      u k * sharedIdentityMatrix v k l * u l = 2 * sharedIdentity v u := by
  simp only [sharedIdentityMatrix_apply, sharedIdentity_def, traitMarginal_def]
  have h1 : ∀ (k l : AggregateIdentity v),
      u k * ((2 / (T : ℝ)) * ∑ t : Fin T, if k t = l t then (1 : ℝ) else 0) * u l =
      (2 / (T : ℝ)) * ∑ t : Fin T, ∑ w : Fin (v t),
        (if k t = w then u k else 0) * (if l t = w then u l else 0) := by
    intro k l
    have htw : (∑ t : Fin T, if k t = l t then (1 : ℝ) else 0) =
        ∑ t : Fin T, ∑ w : Fin (v t),
          (if k t = w then (1 : ℝ) else 0) * (if l t = w then 1 else 0) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_eq_single (k t)]
      · by_cases hkl : k t = l t
        · simp [hkl]
        · have hlk : l t ≠ k t := Ne.symm hkl
          simp [hkl, hlk]
      · intro w _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [htw]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hk : k t = w <;> by_cases hl : l t = w <;> simp [hk, hl]
    ring
  simp_rw [h1]
  have hswap : ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
      (2 / (T : ℝ)) * ∑ t : Fin T, ∑ w : Fin (v t),
        (if k t = w then u k else 0) * (if l t = w then u l else 0) =
      (2 / (T : ℝ)) * ∑ t : Fin T, ∑ w : Fin (v t),
        (∑ c : AggregateIdentity v with c t = w, u c) ^ 2 := by
    have hfactor : ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
        (2 / (T : ℝ)) * ∑ t : Fin T, ∑ w : Fin (v t),
          (if k t = w then u k else 0) * (if l t = w then u l else 0) =
        (2 / (T : ℝ)) * ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          ∑ t : Fin T, ∑ w : Fin (v t),
            (if k t = w then u k else 0) * (if l t = w then u l else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hfactor]
    refine congrArg ((2 / (T : ℝ)) * ·) ?_
    have hswap_t : ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
        ∑ t : Fin T, ∑ w : Fin (v t),
          (if k t = w then u k else 0) * (if l t = w then u l else 0) =
        ∑ t : Fin T, ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          ∑ w : Fin (v t),
            (if k t = w then u k else 0) * (if l t = w then u l else 0) := by
      have h1 : ∀ k : AggregateIdentity v,
          ∑ l : AggregateIdentity v, ∑ t : Fin T, ∑ w : Fin (v t),
            (if k t = w then u k else 0) * (if l t = w then u l else 0) =
          ∑ t : Fin T, ∑ l : AggregateIdentity v, ∑ w : Fin (v t),
            (if k t = w then u k else 0) * (if l t = w then u l else 0) :=
        fun k ↦ Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    have hswap_w : ∀ t : Fin T, ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
        ∑ w : Fin (v t),
          (if k t = w then u k else 0) * (if l t = w then u l else 0) =
        ∑ w : Fin (v t), ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          (if k t = w then u k else 0) * (if l t = w then u l else 0) := by
      intro t
      have h1 : ∀ k : AggregateIdentity v,
          ∑ l : AggregateIdentity v, ∑ w : Fin (v t),
            (if k t = w then u k else 0) * (if l t = w then u l else 0) =
          ∑ w : Fin (v t), ∑ l : AggregateIdentity v,
            (if k t = w then u k else 0) * (if l t = w then u l else 0) :=
        fun k ↦ Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hswap_t]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hswap_w t]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [sq, Finset.sum_filter, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hswap]
  ring

/-- Positive semidefiniteness of $Q$: $u^{\mathsf{T}} Q u \ge 0$ for every vector $u$. -/
lemma quadForm_sharedIdentityMatrix_nonneg {T : ℕ} (v : Fin T → ℕ)
    (u : AggregateIdentity v → ℝ) :
    0 ≤ ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
      u k * sharedIdentityMatrix v k l * u l := by
  rw [quadForm_sharedIdentityMatrix_eq_two_mul_sharedIdentity]
  exact mul_nonneg zero_le_two (sharedIdentity_nonneg v u)

/-- Row sum identity for $Q$: for every $k \in \boldsymbol{\mathcal{C}}$,
$\sum_{\ell \in \boldsymbol{\mathcal{C}}} Q_{k, \ell} =
\frac{2 C}{T} \sum_{t=1}^T \frac{1}{v_t} = 2 C \mathcal{S}_{\min}$. -/
lemma sum_sharedIdentityMatrix_row {T : ℕ} {v : Fin T → ℕ} (hv : ∀ t, 0 < v t)
    (k : AggregateIdentity v) :
    ∑ l : AggregateIdentity v, sharedIdentityMatrix v k l =
      2 * (numAggregateIdentities v : ℝ) * sharedIdentityMin v := by
  simp only [sharedIdentityMatrix_apply, sharedIdentityMin_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hfiber : ∀ t : Fin T,
      (∑ l : AggregateIdentity v, if k t = l t then (1 : ℝ) else 0) =
        (numAggregateIdentities v : ℝ) * (1 / (v t : ℝ)) := by
    intro t
    have hcard_eq : ∀ w : Fin (v t),
        #{l : AggregateIdentity v | l t = w} = #{l : AggregateIdentity v | l t = k t} := by
      intro w
      refine Finset.card_bij (fun l _ ↦ Function.update l t (k t)) ?_ ?_ ?_
      · intro l _
        simp
      · intro l₁ hl₁ l₂ hl₂ hupd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
        funext s
        by_cases hst : s = t
        · subst hst; exact hl₁.trans hl₂.symm
        · have h := congr_fun hupd s
          simpa [Function.update_of_ne hst] using h
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        refine ⟨Function.update l t w, ?_, ?_⟩
        · simp
        · ext s
          by_cases hst : s = t
          · subst hst; simp [hl]
          · simp [Function.update_of_ne hst]
    have htot : (v t) * #{l : AggregateIdentity v | l t = k t} = numAggregateIdentities v := by
      calc (v t) * #{l : AggregateIdentity v | l t = k t}
          = ∑ _w : Fin (v t), #{l : AggregateIdentity v | l t = k t} := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = ∑ w : Fin (v t), #{l : AggregateIdentity v | l t = w} := by
              refine Finset.sum_congr rfl fun w _ ↦ (hcard_eq w).symm
        _ = Fintype.card (AggregateIdentity v) := by
              rw [← Finset.card_biUnion]
              · congr 1; ext l; simp
              · intro w₁ _ w₂ _ hne
                rw [Function.onFun, Finset.disjoint_left]
                intro l hl₁ hl₂
                rw [Finset.mem_filter] at hl₁ hl₂
                exact hne (hl₁.2.symm.trans hl₂.2)
        _ = numAggregateIdentities v := card_aggregateIdentity v
    have hsum_card : (∑ l : AggregateIdentity v, if k t = l t then (1 : ℝ) else 0) =
        (#{l : AggregateIdentity v | l t = k t} : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases h : k t = l t <;> simp [h, eq_comm]
    rw [hsum_card]
    have hvt : (v t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hv t))
    have htotR : (v t : ℝ) * (#{l : AggregateIdentity v | l t = k t} : ℝ) =
        (numAggregateIdentities v : ℝ) := by exact_mod_cast htot
    field_simp
    linarith
  simp_rw [hfiber, ← Finset.mul_sum]
  ring

/-- Euclidean vector view of Intersecting Diversity $\mathcal{D}$ on
$\mathbb{R}^{\boldsymbol{\mathcal{C}}}$. -/
noncomputable def intersectionalDiversityVec {T : ℕ} (v : Fin T → ℕ)
    (x : EuclideanSpace ℝ (AggregateIdentity v)) : ℝ :=
  intersectionalDiversity v x.ofLp

lemma intersectionalDiversityVec_apply {T : ℕ} (v : Fin T → ℕ)
    (x : EuclideanSpace ℝ (AggregateIdentity v)) :
    intersectionalDiversityVec v x = intersectionalDiversity v x.ofLp := rfl

/-- Euclidean vector view of Shared Identity $\mathcal{S}$ on
$\mathbb{R}^{\boldsymbol{\mathcal{C}}}$. -/
noncomputable def sharedIdentityVec {T : ℕ} (v : Fin T → ℕ)
    (x : EuclideanSpace ℝ (AggregateIdentity v)) : ℝ :=
  sharedIdentity v x.ofLp

lemma sharedIdentityVec_apply {T : ℕ} (v : Fin T → ℕ)
    (x : EuclideanSpace ℝ (AggregateIdentity v)) :
    sharedIdentityVec v x = sharedIdentity v x.ofLp := rfl

/-- Linear operator $x \mapsto Q x$ on $\mathbb{R}^{\boldsymbol{\mathcal{C}}}$. -/
noncomputable def sharedIdentityOp {T : ℕ} (v : Fin T → ℕ)
    (x : EuclideanSpace ℝ (AggregateIdentity v)) :
    EuclideanSpace ℝ (AggregateIdentity v) :=
  WithLp.toLp 2 (fun k ↦ ∑ l : AggregateIdentity v, sharedIdentityMatrix v k l * x.ofLp l)

lemma sharedIdentityOp_apply {T : ℕ} (v : Fin T → ℕ)
    (x : EuclideanSpace ℝ (AggregateIdentity v)) :
    sharedIdentityOp v x =
      WithLp.toLp 2
        (fun k ↦ ∑ l : AggregateIdentity v, sharedIdentityMatrix v k l * x.ofLp l) := rfl

/-- Exact Euclidean gradient of Intersecting Diversity:
$\nabla \mathcal{D}(x) = -\frac{2 C}{C - 1} x$. -/
theorem hasGradientAt_intersectionalDiversityVec {T : ℕ} (v : Fin T → ℕ)
    (x : EuclideanSpace ℝ (AggregateIdentity v)) :
    HasGradientAt (intersectionalDiversityVec v)
      ((-2 * (numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) • x) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  set α : ℝ := (numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)
  have hdiff : ∀ h : EuclideanSpace ℝ (AggregateIdentity v),
      intersectionalDiversityVec v (x + h) - intersectionalDiversityVec v x -
        ⟪(-2 * (numAggregateIdentities v : ℝ) /
          ((numAggregateIdentities v : ℝ) - 1)) • x, h⟫_ℝ =
      -α * ‖h‖ ^ 2 := by
    intro h
    simp only [intersectionalDiversityVec, intersectionalDiversity_def, PiLp.inner_apply,
      EuclideanSpace.norm_sq_eq, PiLp.add_apply, PiLp.smul_apply, RCLike.inner_apply,
      conj_trivial, smul_eq_mul, Real.norm_eq_abs, sq_abs, α]
    have hsub :
        ((numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
            (1 - ∑ c : AggregateIdentity v, (x.ofLp c + h.ofLp c) ^ 2) -
          ((numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
            (1 - ∑ c : AggregateIdentity v, x.ofLp c ^ 2) =
        ∑ c : AggregateIdentity v,
          ((numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
            (x.ofLp c ^ 2 - (x.ofLp c + h.ofLp c) ^ 2) := by
      rw [← mul_sub, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  simp_rw [hdiff]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / (|α| + 1), div_pos hc (by positivity), fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  rw [norm_mul, norm_neg, Real.norm_of_nonneg (sq_nonneg _), sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
  have h1 : |α| * ‖h‖ ≤ |α| * (c / (|α| + 1)) :=
    mul_le_mul_of_nonneg_left (le_of_lt hh) (abs_nonneg α)
  have h2 : |α| * (c / (|α| + 1)) ≤ c := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < |α| + 1)]
    nlinarith [abs_nonneg α]
  exact h1.trans h2

theorem gradient_intersectionalDiversityVec {T : ℕ} (v : Fin T → ℕ)
    (x : EuclideanSpace ℝ (AggregateIdentity v)) :
    gradient (intersectionalDiversityVec v) x =
      (-2 * (numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) • x :=
  (hasGradientAt_intersectionalDiversityVec v x).gradient

/-- Exact Euclidean gradient of Shared Identity: $\nabla \mathcal{S}(x) = Q x$. -/
theorem hasGradientAt_sharedIdentityVec {T : ℕ} (v : Fin T → ℕ)
    (x : EuclideanSpace ℝ (AggregateIdentity v)) :
    HasGradientAt (sharedIdentityVec v) (sharedIdentityOp v x) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hdiff : ∀ h : EuclideanSpace ℝ (AggregateIdentity v),
      sharedIdentityVec v (x + h) - sharedIdentityVec v x - ⟪sharedIdentityOp v x, h⟫_ℝ =
        sharedIdentity v h.ofLp := by
    intro h
    have hSxh : 2 * sharedIdentityVec v (x + h) =
        ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          (x.ofLp k + h.ofLp k) * sharedIdentityMatrix v k l * (x.ofLp l + h.ofLp l) := by
      simpa [sharedIdentityVec] using
        (quadForm_sharedIdentityMatrix_eq_two_mul_sharedIdentity v (x + h).ofLp).symm
    have hSx : 2 * sharedIdentityVec v x =
        ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          x.ofLp k * sharedIdentityMatrix v k l * x.ofLp l := by
      simpa [sharedIdentityVec] using
        (quadForm_sharedIdentityMatrix_eq_two_mul_sharedIdentity v x.ofLp).symm
    have hSh : 2 * sharedIdentity v h.ofLp =
        ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          h.ofLp k * sharedIdentityMatrix v k l * h.ofLp l :=
      (quadForm_sharedIdentityMatrix_eq_two_mul_sharedIdentity v h.ofLp).symm
    have hcross : ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
        h.ofLp k * sharedIdentityMatrix v k l * x.ofLp l =
        ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          x.ofLp k * sharedIdentityMatrix v k l * h.ofLp l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hsym : sharedIdentityMatrix v l k = sharedIdentityMatrix v k l :=
        congr_fun (congr_fun (sharedIdentityMatrix_symm v) k) l
      rw [hsym]
      ring
    have hinner : ⟪sharedIdentityOp v x, h⟫_ℝ =
        ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          h.ofLp k * sharedIdentityMatrix v k l * x.ofLp l := by
      simp only [sharedIdentityOp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hexp : ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
        (x.ofLp k + h.ofLp k) * sharedIdentityMatrix v k l * (x.ofLp l + h.ofLp l) =
        (∑ k, ∑ l, x.ofLp k * sharedIdentityMatrix v k l * x.ofLp l) +
        (∑ k, ∑ l, x.ofLp k * sharedIdentityMatrix v k l * h.ofLp l) +
        (∑ k, ∑ l, h.ofLp k * sharedIdentityMatrix v k l * x.ofLp l) +
        (∑ k, ∑ l, h.ofLp k * sharedIdentityMatrix v k l * h.ofLp l) := by
      simp only [add_mul, mul_add, Finset.sum_add_distrib]
      ring
    linarith
  simp_rw [hdiff]
  have hbound : ∀ h : EuclideanSpace ℝ (AggregateIdentity v),
      ‖sharedIdentity v h.ofLp‖ ≤
        (numAggregateIdentities v : ℝ) * ‖h‖ ^ 2 := by
    intro h
    have hnonneg : 0 ≤ sharedIdentity v h.ofLp := sharedIdentity_nonneg v h.ofLp
    rw [Real.norm_of_nonneg hnonneg, sharedIdentity_def]
    by_cases hT : T = 0
    · subst hT
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      have hterm : ∀ t : Fin T, ∑ w : Fin (v t), (traitMarginal v h.ofLp t w) ^ 2 ≤
          (numAggregateIdentities v : ℝ) * ‖h‖ ^ 2 := by
        intro t
        have hstep1 : ∑ w : Fin (v t), (traitMarginal v h.ofLp t w) ^ 2 ≤
            ∑ w : Fin (v t), (#{c : AggregateIdentity v | c t = w} : ℝ) *
              ∑ c : AggregateIdentity v with c t = w, (h.ofLp c) ^ 2 := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          rw [traitMarginal_def]
          exact sq_sum_le_card_mul_sum_sq
        have hstep2 : ∑ w : Fin (v t), (#{c : AggregateIdentity v | c t = w} : ℝ) *
            ∑ c : AggregateIdentity v with c t = w, (h.ofLp c) ^ 2 ≤
            ∑ w : Fin (v t), (numAggregateIdentities v : ℝ) *
              ∑ c : AggregateIdentity v with c t = w, (h.ofLp c) ^ 2 := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hle : #{c : AggregateIdentity v | c t = w} ≤ numAggregateIdentities v := by
            rw [← card_aggregateIdentity]
            exact Finset.card_filter_le _ _
          exact_mod_cast hle
        have hstep3 : ∑ w : Fin (v t),
            ∑ c : AggregateIdentity v with c t = w, (h.ofLp c) ^ 2 = ‖h‖ ^ 2 := by
          have hfib : ∑ w : Fin (v t),
              ∑ c : AggregateIdentity v with c t = w, (h.ofLp c) ^ 2 =
              ∑ c : AggregateIdentity v, (h.ofLp c) ^ 2 :=
            Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := fun c : AggregateIdentity v ↦ c t) (fun _ _ ↦ Finset.mem_univ _)
              (fun c : AggregateIdentity v ↦ h.ofLp c ^ 2)
          rw [hfib, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp [Real.norm_eq_abs, sq_abs]
        calc ∑ w : Fin (v t), (traitMarginal v h.ofLp t w) ^ 2
            ≤ ∑ w : Fin (v t), (numAggregateIdentities v : ℝ) *
                ∑ c : AggregateIdentity v with c t = w, (h.ofLp c) ^ 2 := hstep1.trans hstep2
          _ = (numAggregateIdentities v : ℝ) *
                ∑ w : Fin (v t), ∑ c : AggregateIdentity v with c t = w, (h.ofLp c) ^ 2 := by
              rw [← Finset.mul_sum]
          _ = (numAggregateIdentities v : ℝ) * ‖h‖ ^ 2 := by rw [hstep3]
      calc (1 / (T : ℝ)) * ∑ t : Fin T, ∑ w : Fin (v t), (traitMarginal v h.ofLp t w) ^ 2
          ≤ (1 / (T : ℝ)) * ∑ _t : Fin T, (numAggregateIdentities v : ℝ) * ‖h‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hterm t) ?_
            exact one_div_nonneg.mpr (Nat.cast_nonneg T)
        _ = (numAggregateIdentities v : ℝ) * ‖h‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
            field_simp
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  let M : ℝ := (numAggregateIdentities v : ℝ)
  refine ⟨c / (M + 1), div_pos hc (by positivity), fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  calc ‖sharedIdentity v h.ofLp‖
      ≤ M * ‖h‖ ^ 2 := hbound h
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        have h1 : M * ‖h‖ ≤ M * (c / (M + 1)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hh) (Nat.cast_nonneg _)
        have h2 : M * (c / (M + 1)) ≤ c := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < M + 1)]
          nlinarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg _]
        exact h1.trans h2

theorem gradient_sharedIdentityVec {T : ℕ} (v : Fin T → ℕ)
    (x : EuclideanSpace ℝ (AggregateIdentity v)) :
    gradient (sharedIdentityVec v) x = sharedIdentityOp v x :=
  (hasGradientAt_sharedIdentityVec v x).gradient

/-- Exact inner product of Euclidean gradients:
$\langle \nabla \mathcal{D}(x), \nabla \mathcal{S}(x) \rangle =
-\frac{4 C}{C - 1} \mathcal{S}(x)$. -/
theorem inner_gradient_intersectionalDiversity_sharedIdentity {T : ℕ} (v : Fin T → ℕ)
    (x : EuclideanSpace ℝ (AggregateIdentity v)) :
    ⟪gradient (intersectionalDiversityVec v) x, gradient (sharedIdentityVec v) x⟫_ℝ =
      (-4 * (numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
        sharedIdentity v x.ofLp := by
  rw [gradient_intersectionalDiversityVec, gradient_sharedIdentityVec, inner_smul_left]
  simp only [PiLp.inner_apply, sharedIdentityOp, RCLike.inner_apply, conj_trivial]
  have hquad : ∑ k : AggregateIdentity v,
      (∑ l : AggregateIdentity v, sharedIdentityMatrix v k l * x.ofLp l) * x.ofLp k =
      2 * sharedIdentity v x.ofLp := by
    have h := quadForm_sharedIdentityMatrix_eq_two_mul_sharedIdentity v x.ofLp
    have hreord : ∀ k : AggregateIdentity v,
        (∑ l : AggregateIdentity v, sharedIdentityMatrix v k l * x.ofLp l) * x.ofLp k =
          ∑ l : AggregateIdentity v, x.ofLp k * sharedIdentityMatrix v k l * x.ofLp l := by
      intro k
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hreord]
    exact h
  rw [hquad]
  ring

/-! ### Theorem 1 and Admissible Polygon $\mathcal{R}$ -/

/-- Theorem 1(i) lower bound: $1 - \frac{C - 1}{C} \mathcal{D}(p) \le \mathcal{S}(p)$. -/
theorem main_thm_part1_lower {T : ℕ} {v : Fin T → ℕ} {p : AggregateIdentity v → ℝ}
    (hT : 0 < T) (hC : 1 < numAggregateIdentities v) (hp : ProbabilityTheory.IsProbDist p) :
    1 - ((numAggregateIdentities v : ℝ) - 1) / (numAggregateIdentities v : ℝ) *
      intersectionalDiversity v p ≤ sharedIdentity v p := by
  have hC1 : (1 : ℝ) < (numAggregateIdentities v : ℝ) := by exact_mod_cast hC
  have hCne : (numAggregateIdentities v : ℝ) ≠ 0 := by linarith
  have hCsub : (numAggregateIdentities v : ℝ) - 1 ≠ 0 := by linarith
  have hD : 1 - ((numAggregateIdentities v : ℝ) - 1) / (numAggregateIdentities v : ℝ) *
      intersectionalDiversity v p = ∑ c : AggregateIdentity v, p c ^ 2 := by
    rw [intersectionalDiversity_def]
    field_simp
    ring
  rw [hD, sharedIdentity_def]
  have htrait : ∀ t : Fin T,
      ∑ c : AggregateIdentity v, p c ^ 2 ≤
        ∑ w : Fin (v t), (traitMarginal v p t w) ^ 2 := by
    intro t
    have hfib : ∑ c : AggregateIdentity v, p c ^ 2 =
        ∑ w : Fin (v t), ∑ c : AggregateIdentity v with c t = w, p c ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : AggregateIdentity v ↦ c t)
        (fun _ _ ↦ Finset.mem_univ _)]
    rw [hfib]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [traitMarginal_def]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun c _ ↦ hp.nonneg c
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  calc ∑ c : AggregateIdentity v, p c ^ 2
      = (1 / (T : ℝ)) * ∑ _t : Fin T, ∑ c : AggregateIdentity v, p c ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    _ ≤ (1 / (T : ℝ)) * ∑ t : Fin T, ∑ w : Fin (v t), (traitMarginal v p t w) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ htrait t)
          (one_div_nonneg.mpr (Nat.cast_nonneg T))

/-- Theorem 1(i) upper bound:
$\mathcal{S}(p) \le 1 - \frac{C - 1}{T C} \mathcal{D}(p)$. -/
theorem main_thm_part1_upper {T : ℕ} {v : Fin T → ℕ} {p : AggregateIdentity v → ℝ}
    (hT : 0 < T) (hC : 1 < numAggregateIdentities v) (hp : ProbabilityTheory.IsProbDist p) :
    sharedIdentity v p ≤
      1 - ((numAggregateIdentities v : ℝ) - 1) / ((T : ℝ) * (numAggregateIdentities v : ℝ)) *
        intersectionalDiversity v p := by
  have hC1 : (1 : ℝ) < (numAggregateIdentities v : ℝ) := by exact_mod_cast hC
  have hCne : (numAggregateIdentities v : ℝ) ≠ 0 := by linarith
  have hCsub : (numAggregateIdentities v : ℝ) - 1 ≠ 0 := by linarith
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  have hD : 1 - ((numAggregateIdentities v : ℝ) - 1) /
      ((T : ℝ) * (numAggregateIdentities v : ℝ)) * intersectionalDiversity v p =
      1 - (1 / (T : ℝ)) * (1 - ∑ c : AggregateIdentity v, p c ^ 2) := by
    rw [intersectionalDiversity_def]
    field_simp
  rw [hD, sharedIdentity_def]
  have hunion : 1 - ∑ c : AggregateIdentity v, p c ^ 2 ≤
      ∑ t : Fin T, (1 - ∑ w : Fin (v t), (traitMarginal v p t w) ^ 2) := by
    have h1 : (1 : ℝ) - ∑ c : AggregateIdentity v, p c ^ 2 =
        ∑ c₁ : AggregateIdentity v, ∑ c₂ : AggregateIdentity v,
          if c₁ ≠ c₂ then p c₁ * p c₂ else 0 := by
      have htot : (1 : ℝ) =
          ∑ c₁ : AggregateIdentity v, ∑ c₂ : AggregateIdentity v, p c₁ * p c₂ := by
        rw [← Finset.sum_mul_sum, hp.sum_eq_one, mul_one]
      have hdiag : ∑ c : AggregateIdentity v, p c ^ 2 =
          ∑ c₁ : AggregateIdentity v, ∑ c₂ : AggregateIdentity v,
            if c₁ = c₂ then p c₁ * p c₂ else 0 := by
        refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
        rw [Finset.sum_eq_single c₁]
        · simp [sq]
        · intro c₂ _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [htot, hdiag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
      by_cases h : c₁ = c₂ <;> simp [h]
    have h2 : ∀ t : Fin T,
        1 - ∑ w : Fin (v t), (traitMarginal v p t w) ^ 2 =
          ∑ c₁ : AggregateIdentity v, ∑ c₂ : AggregateIdentity v,
            if c₁ t ≠ c₂ t then p c₁ * p c₂ else 0 := by
      intro t
      have htot : (1 : ℝ) =
          ∑ c₁ : AggregateIdentity v, ∑ c₂ : AggregateIdentity v, p c₁ * p c₂ := by
        rw [← Finset.sum_mul_sum, hp.sum_eq_one, mul_one]
      have hsame : ∑ w : Fin (v t), (traitMarginal v p t w) ^ 2 =
          ∑ c₁ : AggregateIdentity v, ∑ c₂ : AggregateIdentity v,
            if c₁ t = c₂ t then p c₁ * p c₂ else 0 := by
        simp only [traitMarginal_def, sq, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
        rw [Finset.sum_eq_single (c₁ t)]
        · by_cases h : c₁ t = c₂ t
          · simp [h, mul_comm]
          · have h' : c₂ t ≠ c₁ t := Ne.symm h
            simp [h, h']
        · intro w _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [htot, hsame, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
      by_cases h : c₁ t = c₂ t <;> simp [h]
    rw [h1]
    simp_rw [h2]
    have hswap1 : ∑ t : Fin T, ∑ c₁ : AggregateIdentity v, ∑ c₂ : AggregateIdentity v,
        (if c₁ t ≠ c₂ t then p c₁ * p c₂ else 0) =
        ∑ c₁ : AggregateIdentity v, ∑ t : Fin T, ∑ c₂ : AggregateIdentity v,
          (if c₁ t ≠ c₂ t then p c₁ * p c₂ else 0) :=
      Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_le_sum fun c₁ _ ↦ ?_
    have hswap2 : ∑ t : Fin T, ∑ c₂ : AggregateIdentity v,
        (if c₁ t ≠ c₂ t then p c₁ * p c₂ else 0) =
        ∑ c₂ : AggregateIdentity v, ∑ t : Fin T,
          (if c₁ t ≠ c₂ t then p c₁ * p c₂ else 0) :=
      Finset.sum_comm
    rw [hswap2]
    refine Finset.sum_le_sum fun c₂ _ ↦ ?_
    by_cases hne : c₁ = c₂
    · subst hne; simp
    · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      have hex : ∃ t : Fin T, c₁ t ≠ c₂ t := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      rcases hex with ⟨t₀, ht₀⟩
      have hpos : 0 ≤ p c₁ * p c₂ := mul_nonneg (hp.nonneg c₁) (hp.nonneg c₂)
      calc p c₁ * p c₂
          = if c₁ t₀ ≠ c₂ t₀ then p c₁ * p c₂ else 0 := by simp [ht₀]
        _ ≤ ∑ t : Fin T, if c₁ t ≠ c₂ t then p c₁ * p c₂ else 0 :=
            Finset.single_le_sum (f := fun t : Fin T ↦ if c₁ t ≠ c₂ t then p c₁ * p c₂ else 0)
              (fun t _ ↦ by split_ifs <;> [exact hpos; exact le_rfl]) (Finset.mem_univ t₀)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hunion
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hdiv : (1 - ∑ c : AggregateIdentity v, p c ^ 2) / (T : ℝ) ≤
      ((T : ℝ) - ∑ t : Fin T, ∑ w : Fin (v t), (traitMarginal v p t w) ^ 2) / (T : ℝ) :=
    div_le_div_of_nonneg_right hunion (le_of_lt hTpos)
  rw [one_div_mul_eq_div, one_div_mul_eq_div]
  have hsplit : ((T : ℝ) - ∑ t : Fin T, ∑ w : Fin (v t), (traitMarginal v p t w) ^ 2) / (T : ℝ) =
      1 - (∑ t : Fin T, ∑ w : Fin (v t), (traitMarginal v p t w) ^ 2) / (T : ℝ) := by
    field_simp
  rw [hsplit] at hdiv
  linarith

/-- Theorem 1(ii): $\mathcal{S}_{\min} := \frac{1}{T}\sum_{t=1}^T \frac{1}{v_t} \le
\mathcal{S}(p)$, proved via the orthogonal decomposition
$p = \frac{1}{C} e + \left(p - \frac{1}{C} e\right)$ and positive semidefiniteness of $Q$. -/
theorem main_thm_part2 {T : ℕ} {v : Fin T → ℕ} {p : AggregateIdentity v → ℝ}
    (hv : ∀ t, 0 < v t) (hp : ProbabilityTheory.IsProbDist p) :
    sharedIdentityMin v ≤ sharedIdentity v p := by
  have hCpos : (0 : ℝ) < (numAggregateIdentities v : ℝ) :=
    Nat.cast_pos.mpr (numAggregateIdentities_pos hv)
  have hCne : (numAggregateIdentities v : ℝ) ≠ 0 := ne_of_gt hCpos
  let C : ℝ := (numAggregateIdentities v : ℝ)
  let d : AggregateIdentity v → ℝ := fun c ↦ p c - 1 / C
  have hd_sum : ∑ c : AggregateIdentity v, d c = 0 := by
    simp only [d, Finset.sum_sub_distrib, hp.sum_eq_one, Finset.sum_const, Finset.card_univ,
      card_aggregateIdentity, nsmul_eq_mul]
    change 1 - C * (1 / C) = 0
    have hCne' : C ≠ 0 := hCne
    field_simp
    ring
  have hp_eq : ∀ c : AggregateIdentity v, p c = (1 / C) + d c := by
    intro c; simp [d]
  have hquad_decomp : ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
      p k * sharedIdentityMatrix v k l * p l =
      (1 / C) ^ 2 * (∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
        sharedIdentityMatrix v k l) +
      ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
        d k * sharedIdentityMatrix v k l * d l := by
    have hcross1 : ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
        (1 / C) * sharedIdentityMatrix v k l * d l = 0 := by
      rw [Finset.sum_comm]
      have hterm : ∀ l : AggregateIdentity v,
          ∑ k : AggregateIdentity v, (1 / C) * sharedIdentityMatrix v k l * d l =
            (2 * sharedIdentityMin v) * d l := by
        intro l
        have hcol : ∑ k : AggregateIdentity v, sharedIdentityMatrix v k l =
            2 * C * sharedIdentityMin v := by
          simpa [C, sharedIdentityMatrix_apply, eq_comm] using sum_sharedIdentityMatrix_row hv l
        have hCne' : C ≠ 0 := hCne
        calc ∑ k : AggregateIdentity v, (1 / C) * sharedIdentityMatrix v k l * d l
            = ((1 / C) * d l) * ∑ k : AggregateIdentity v, sharedIdentityMatrix v k l := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ((1 / C) * d l) * (2 * C * sharedIdentityMin v) := by rw [hcol]
          _ = (2 * sharedIdentityMin v) * d l := by field_simp
      simp_rw [hterm, ← Finset.mul_sum, hd_sum, mul_zero]
    have hcross2 : ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
        d k * sharedIdentityMatrix v k l * (1 / C) = 0 := by
      have hterm : ∀ k : AggregateIdentity v,
          ∑ l : AggregateIdentity v, d k * sharedIdentityMatrix v k l * (1 / C) =
            (2 * sharedIdentityMin v) * d k := by
        intro k
        have hCne' : C ≠ 0 := hCne
        calc ∑ l : AggregateIdentity v, d k * sharedIdentityMatrix v k l * (1 / C)
            = ((1 / C) * d k) * ∑ l : AggregateIdentity v, sharedIdentityMatrix v k l := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
          _ = ((1 / C) * d k) * (2 * C * sharedIdentityMin v) := by
                rw [sum_sharedIdentityMatrix_row hv k]
          _ = (2 * sharedIdentityMin v) * d k := by field_simp
      simp_rw [hterm, ← Finset.mul_sum, hd_sum, mul_zero]
    have hexpand : ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          ((1 / C) + d k) * sharedIdentityMatrix v k l * ((1 / C) + d l) =
        ((1 / C) ^ 2 * (∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
            sharedIdentityMatrix v k l)) +
        (∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
            (1 / C) * sharedIdentityMatrix v k l * d l) +
        (∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
            d k * sharedIdentityMatrix v k l * (1 / C)) +
        (∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
            d k * sharedIdentityMatrix v k l * d l) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    calc ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          p k * sharedIdentityMatrix v k l * p l
        = ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
            ((1 / C) + d k) * sharedIdentityMatrix v k l * ((1 / C) + d l) := by
            simp_rw [hp_eq]
      _ = (1 / C) ^ 2 * (∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
            sharedIdentityMatrix v k l) +
          ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
            d k * sharedIdentityMatrix v k l * d l := by
            rw [hexpand, hcross1, hcross2]; ring
  have hconst : (1 / C) ^ 2 * (∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
      sharedIdentityMatrix v k l) = 2 * sharedIdentityMin v := by
    simp_rw [sum_sharedIdentityMatrix_row hv]
    rw [Finset.sum_const, Finset.card_univ, card_aggregateIdentity, nsmul_eq_mul]
    change (1 / C) ^ 2 * (C * (2 * C * sharedIdentityMin v)) = 2 * sharedIdentityMin v
    have hCne' : C ≠ 0 := hCne
    field_simp
  have h2S : 2 * sharedIdentity v p =
      2 * sharedIdentityMin v +
        ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          d k * sharedIdentityMatrix v k l * d l := by
    rw [← quadForm_sharedIdentityMatrix_eq_two_mul_sharedIdentity, hquad_decomp, hconst]
  have hpsd : 0 ≤ ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
      d k * sharedIdentityMatrix v k l * d l :=
    quadForm_sharedIdentityMatrix_nonneg v d
  linarith

/-- Theorem 1(iii): $\langle \nabla \mathcal{D}(x), \nabla \mathcal{S}(x) \rangle \le
-\frac{4 C}{C - 1} \mathcal{S}_{\min} < 0$ for every probability distribution
$x \in \mathbb{R}^{\boldsymbol{\mathcal{C}}}$. -/
theorem main_thm_part3 {T : ℕ} {v : Fin T → ℕ}
    (hT : 0 < T) (hv : ∀ t, 0 < v t) (hC : 1 < numAggregateIdentities v)
    (x : EuclideanSpace ℝ (AggregateIdentity v)) (hx : ProbabilityTheory.IsProbDist x.ofLp) :
    ⟪gradient (intersectionalDiversityVec v) x, gradient (sharedIdentityVec v) x⟫_ℝ ≤
      (-4 * (numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
        sharedIdentityMin v ∧
    (-4 * (numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
      sharedIdentityMin v < 0 := by
  have hC1 : (1 : ℝ) < (numAggregateIdentities v : ℝ) := by exact_mod_cast hC
  have hCpos : (0 : ℝ) < (numAggregateIdentities v : ℝ) := by linarith
  have hsub : 0 < (numAggregateIdentities v : ℝ) - 1 := by linarith
  have hSmin_pos : 0 < sharedIdentityMin v := sharedIdentityMin_pos hT hv
  have hS_ge : sharedIdentityMin v ≤ sharedIdentity v x.ofLp := main_thm_part2 hv hx
  have hneg_factor :
      -4 * (numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hsub
  refine ⟨?_, mul_neg_of_neg_of_pos hneg_factor hSmin_pos⟩
  rw [inner_gradient_intersectionalDiversity_sharedIdentity]
  exact mul_le_mul_of_nonpos_left hS_ge (le_of_lt hneg_factor)

/-- Single-trait specialization in Theorem 1: when $T = 1$,
$\mathcal{S}(p) = 1 - \frac{C - 1}{C} \mathcal{D}(p)$. -/
theorem main_thm_single_trait {v : Fin 1 → ℕ} {p : AggregateIdentity v → ℝ}
    (hC : 1 < numAggregateIdentities v) (hp : ProbabilityTheory.IsProbDist p) :
    sharedIdentity v p =
      1 - ((numAggregateIdentities v : ℝ) - 1) / (numAggregateIdentities v : ℝ) *
        intersectionalDiversity v p := by
  have hlo := main_thm_part1_lower (T := 1) Nat.one_pos hC hp
  have hhi := main_thm_part1_upper (T := 1) Nat.one_pos hC hp
  simp only [Nat.cast_one, one_mul] at hhi
  linarith

/-- **Theorem 1**: Complete formalization of the bounds, anti-correlation,
single-trait identity, and finite-sample bridge for $\mathcal{D}$, $\mathcal{S}$, and
$\mathcal{S}_N$. -/
theorem main_thm {G : Type*} [Fintype G] [DecidableEq G]
    (hN : 2 ≤ Fintype.card G) {T : ℕ} (hT : 0 < T) {v : Fin T → ℕ} (hv : ∀ t, 0 < v t)
    (hC : 1 < numAggregateIdentities v) (Z : G → AggregateIdentity v) :
    let p := empiricalDist Z
    let x : EuclideanSpace ℝ (AggregateIdentity v) := WithLp.toLp 2 p
    (1 - ((numAggregateIdentities v : ℝ) - 1) / (numAggregateIdentities v : ℝ) *
        intersectionalDiversity v p ≤ sharedIdentity v p ∧
      sharedIdentity v p ≤
        1 - ((numAggregateIdentities v : ℝ) - 1) / ((T : ℝ) * (numAggregateIdentities v : ℝ)) *
          intersectionalDiversity v p) ∧
    sharedIdentityMin v ≤ sharedIdentity v p ∧
    (⟪gradient (intersectionalDiversityVec v) x, gradient (sharedIdentityVec v) x⟫_ℝ ≤
        (-4 * (numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
          sharedIdentityMin v ∧
      (-4 * (numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
        sharedIdentityMin v < 0) ∧
    sharedIdentity v p =
      (1 - 1 / (Fintype.card G : ℝ)) * sampleSharedIdentity Z + 1 / (Fintype.card G : ℝ) := by
  have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hp : ProbabilityTheory.IsProbDist (empiricalDist Z) := isProbDist_empiricalDist Z
  exact ⟨⟨main_thm_part1_lower hT hC hp, main_thm_part1_upper hT hC hp⟩,
    main_thm_part2 hv hp,
    main_thm_part3 hT hv hC (WithLp.toLp 2 (empiricalDist Z)) hp,
    sharedIdentity_eq_sampleSharedIdentity hN hT Z⟩

/-- The admissible polygonal region $\mathcal{R} \subseteq [0, 1]^2$ defined in Section 2:
$$\mathcal{R} := \left\{(x_1, x_2) \in [0, 1]^2 :
  \frac{C - 1}{T C} x_1 \le 1 - x_2 \le \frac{C - 1}{C} x_1,\;
  x_2 \ge \frac{1}{T} \sum_{t=1}^T \frac{1}{v_t}\right\}.$$ -/
noncomputable def admissiblePolygonR {T : ℕ} (v : Fin T → ℕ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ |
    q.1 ∈ Set.Icc 0 1 ∧ q.2 ∈ Set.Icc 0 1 ∧
    (((numAggregateIdentities v : ℝ) - 1) / ((T : ℝ) * (numAggregateIdentities v : ℝ))) * q.1 ≤
      1 - q.2 ∧
    1 - q.2 ≤
      (((numAggregateIdentities v : ℝ) - 1) / (numAggregateIdentities v : ℝ)) * q.1 ∧
    sharedIdentityMin v ≤ q.2}

lemma mem_admissiblePolygonR_iff {T : ℕ} (v : Fin T → ℕ) (q : ℝ × ℝ) :
    q ∈ admissiblePolygonR v ↔
      q.1 ∈ Set.Icc 0 1 ∧ q.2 ∈ Set.Icc 0 1 ∧
      (((numAggregateIdentities v : ℝ) - 1) / ((T : ℝ) * (numAggregateIdentities v : ℝ))) * q.1 ≤
        1 - q.2 ∧
      1 - q.2 ≤
        (((numAggregateIdentities v : ℝ) - 1) / (numAggregateIdentities v : ℝ)) * q.1 ∧
      sharedIdentityMin v ≤ q.2 := Iff.rfl

/-- Every probability distribution $p$ on $\boldsymbol{\mathcal{C}}$ produces a pair
$(\mathcal{D}(p), \mathcal{S}(p)) \in \mathcal{R}$. -/
theorem mem_admissiblePolygonR {T : ℕ} {v : Fin T → ℕ} {p : AggregateIdentity v → ℝ}
    (hT : 0 < T) (hv : ∀ t, 0 < v t) (hC : 1 < numAggregateIdentities v)
    (hp : ProbabilityTheory.IsProbDist p) :
    (intersectionalDiversity v p, sharedIdentity v p) ∈ admissiblePolygonR v := by
  have hD0 : 0 ≤ intersectionalDiversity v p := intersectionalDiversity_nonneg hC hp
  have hD1 : intersectionalDiversity v p ≤ 1 := intersectionalDiversity_le_one hC hp
  have hS0 : 0 ≤ sharedIdentity v p := sharedIdentity_nonneg v p
  have hS1 : sharedIdentity v p ≤ 1 := sharedIdentity_le_one hT hp
  have hlo : 1 - ((numAggregateIdentities v : ℝ) - 1) / (numAggregateIdentities v : ℝ) *
      intersectionalDiversity v p ≤ sharedIdentity v p := main_thm_part1_lower hT hC hp
  have hhi : sharedIdentity v p ≤
      1 - ((numAggregateIdentities v : ℝ) - 1) / ((T : ℝ) * (numAggregateIdentities v : ℝ)) *
        intersectionalDiversity v p := main_thm_part1_upper hT hC hp
  have hmin : sharedIdentityMin v ≤ sharedIdentity v p := main_thm_part2 hv hp
  refine ⟨⟨hD0, hD1⟩, ⟨hS0, hS1⟩, ?_, ?_, hmin⟩ <;> linarith

/-- Sharp upper Rayleigh-quotient bound for $Q$: $\lambda_1 = 2 C \mathcal{S}_{\min}$ is the
largest eigenvalue of $Q$, so $u^{\mathsf{T}} Q u \le \lambda_1 |u|^2$ (with the opposite inequality
to the inverted intermediate step in Section 4 of `arXiv:2509.14237v1`). -/
theorem quadForm_sharedIdentityMatrix_le_eigMax {T : ℕ} {v : Fin T → ℕ} (hv : ∀ t, 0 < v t)
    (u : AggregateIdentity v → ℝ) :
    ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
      u k * sharedIdentityMatrix v k l * u l ≤
    (2 * (numAggregateIdentities v : ℝ) * sharedIdentityMin v) *
      ∑ c : AggregateIdentity v, u c ^ 2 := by
  have hpt : ∀ k l : AggregateIdentity v,
      u k * sharedIdentityMatrix v k l * u l ≤
        (1 / 2 : ℝ) * sharedIdentityMatrix v k l * (u k ^ 2 + u l ^ 2) := by
    intro k l
    have hQ := sharedIdentityMatrix_nonneg v k l
    have hsq := two_mul_le_add_sq (u k) (u l)
    nlinarith
  have hsum1 : ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
      (1 / 2 : ℝ) * sharedIdentityMatrix v k l * u k ^ 2 =
      ((numAggregateIdentities v : ℝ) * sharedIdentityMin v) *
        ∑ k : AggregateIdentity v, u k ^ 2 := by
    have h1 : ∀ k : AggregateIdentity v,
        ∑ l : AggregateIdentity v, (1 / 2 : ℝ) * sharedIdentityMatrix v k l * u k ^ 2 =
          ((numAggregateIdentities v : ℝ) * sharedIdentityMin v) * u k ^ 2 := by
      intro k
      calc ∑ l : AggregateIdentity v, (1 / 2 : ℝ) * sharedIdentityMatrix v k l * u k ^ 2
          = ((1 / 2 : ℝ) * u k ^ 2) *
              ∑ l : AggregateIdentity v, sharedIdentityMatrix v k l := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ((1 / 2 : ℝ) * u k ^ 2) *
              (2 * (numAggregateIdentities v : ℝ) * sharedIdentityMin v) := by
              rw [sum_sharedIdentityMatrix_row hv k]
        _ = ((numAggregateIdentities v : ℝ) * sharedIdentityMin v) * u k ^ 2 := by ring
    simp_rw [h1, ← Finset.mul_sum]
  have hsum2 : ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
      (1 / 2 : ℝ) * sharedIdentityMatrix v k l * u l ^ 2 =
      ((numAggregateIdentities v : ℝ) * sharedIdentityMin v) *
        ∑ l : AggregateIdentity v, u l ^ 2 := by
    rw [Finset.sum_comm]
    have h2 : ∀ l : AggregateIdentity v,
        ∑ k : AggregateIdentity v, (1 / 2 : ℝ) * sharedIdentityMatrix v k l * u l ^ 2 =
          ((numAggregateIdentities v : ℝ) * sharedIdentityMin v) * u l ^ 2 := by
      intro l
      have hsym : ∑ k : AggregateIdentity v, sharedIdentityMatrix v k l =
          2 * (numAggregateIdentities v : ℝ) * sharedIdentityMin v := by
        simpa [sharedIdentityMatrix_apply, eq_comm] using sum_sharedIdentityMatrix_row hv l
      calc ∑ k : AggregateIdentity v, (1 / 2 : ℝ) * sharedIdentityMatrix v k l * u l ^ 2
          = ((1 / 2 : ℝ) * u l ^ 2) *
              ∑ k : AggregateIdentity v, sharedIdentityMatrix v k l := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ((1 / 2 : ℝ) * u l ^ 2) *
              (2 * (numAggregateIdentities v : ℝ) * sharedIdentityMin v) := by rw [hsym]
        _ = ((numAggregateIdentities v : ℝ) * sharedIdentityMin v) * u l ^ 2 := by ring
    simp_rw [h2, ← Finset.mul_sum]
  calc ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
        u k * sharedIdentityMatrix v k l * u l
      ≤ ∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          (1 / 2 : ℝ) * sharedIdentityMatrix v k l * (u k ^ 2 + u l ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hpt k l
    _ = (∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          (1 / 2 : ℝ) * sharedIdentityMatrix v k l * u k ^ 2) +
        (∑ k : AggregateIdentity v, ∑ l : AggregateIdentity v,
          (1 / 2 : ℝ) * sharedIdentityMatrix v k l * u l ^ 2) := by
        simp only [mul_add, Finset.sum_add_distrib]
    _ = (2 * (numAggregateIdentities v : ℝ) * sharedIdentityMin v) *
          ∑ c : AggregateIdentity v, u c ^ 2 := by
        rw [hsum1, hsum2]; ring

/-- Counterexample on a genuine probability distribution ($T = 2$, $v = (2, 2)$, Dirac mass
$p = \delta_{(0,0)}$) refuting the intermediate inequality
$-\frac{2C}{C-1}\langle p, Qp\rangle \le -\frac{2C}{C-1}\lambda_1 |p|^2$ in Section 4
(`sec:proofs`) of `arXiv:2509.14237v1`: here $-\frac{16}{3} > -\frac{32}{3}$. -/
theorem counterexample_main_thm_part3_intermediate :
    let v : Fin 2 → ℕ := ![2, 2]
    let c₀ : AggregateIdentity v := fun t ↦ ⟨0, by fin_cases t <;> decide⟩
    let p : AggregateIdentity v → ℝ := Pi.single c₀ 1
    let x : EuclideanSpace ℝ (AggregateIdentity v) := WithLp.toLp 2 p
    ProbabilityTheory.IsProbDist p ∧
    (-2 * (numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
      (2 * (numAggregateIdentities v : ℝ) * sharedIdentityMin v) *
      (∑ c : AggregateIdentity v, p c ^ 2) <
    ⟪gradient (intersectionalDiversityVec v) x, gradient (sharedIdentityVec v) x⟫_ℝ := by
  intro v c₀ p x
  have hp : ProbabilityTheory.IsProbDist p := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun c ↦ ?_, ?_⟩
    · by_cases hc : c = c₀ <;> simp [p, hc]
    · simp [p]
  have hCval : (numAggregateIdentities v : ℝ) = 4 := by
    rw [numAggregateIdentities_def]
    norm_num [v, Fin.prod_univ_two]
  have hSminval : sharedIdentityMin v = 1 / 2 := by
    rw [sharedIdentityMin_def]
    norm_num [v, Fin.sum_univ_two]
  have hSval : sharedIdentity v p = 1 := sharedIdentity_pi_single Nat.two_pos c₀
  have hsumsq : ∑ c : AggregateIdentity v, p c ^ 2 = 1 := by
    simp [p, Pi.single_apply]
  refine ⟨hp, ?_⟩
  rw [inner_gradient_intersectionalDiversity_sharedIdentity]
  change (-2 * (numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
      (2 * (numAggregateIdentities v : ℝ) * sharedIdentityMin v) *
      (∑ c : AggregateIdentity v, p c ^ 2) <
    (-4 * (numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
      sharedIdentity v p
  rw [hCval, hSminval, hSval, hsumsq]
  norm_num

/-- Case study parameter specialization (`sec:bounds_results`, Figure `fig:M_bounds`):
for the movie dataset ($T = 2$, $v = (2, 6)$, $C = 12$, $N = 10$),
$\mathcal{S} = \frac{9}{10} \mathcal{S}_{10} + \frac{1}{10}$, $\mathcal{S}_{\min} = \frac{1}{3}$,
and $1 - \frac{11}{12} \mathcal{D} \le \mathcal{S} \le 1 - \frac{11}{24} \mathcal{D}$. -/
theorem movie_bounds_corollary (Z : Fin 10 → AggregateIdentity ![2, 6]) :
    let p := empiricalDist Z
    sharedIdentity ![2, 6] p = (9 / 10 : ℝ) * sampleSharedIdentity Z + 1 / 10 ∧
    (1 / 3 : ℝ) ≤ sharedIdentity ![2, 6] p ∧
    1 - (11 / 12 : ℝ) * intersectionalDiversity ![2, 6] p ≤ sharedIdentity ![2, 6] p ∧
    sharedIdentity ![2, 6] p ≤ 1 - (11 / 24 : ℝ) * intersectionalDiversity ![2, 6] p := by
  have hN : 2 ≤ Fintype.card (Fin 10) := by simp
  have hv : ∀ t : Fin 2, 0 < (![2, 6] : Fin 2 → ℕ) t := by
    intro t; fin_cases t <;> decide
  have hC : 1 < numAggregateIdentities ![2, 6] := by
    rw [numAggregateIdentities_def]
    simp [Fin.prod_univ_two]
  have hp : ProbabilityTheory.IsProbDist (empiricalDist Z) := isProbDist_empiricalDist Z
  have hbridge := sharedIdentity_eq_sampleSharedIdentity hN Nat.two_pos Z
  have hmin := main_thm_part2 hv hp
  have hlo := main_thm_part1_lower Nat.two_pos hC hp
  have hhi := main_thm_part1_upper Nat.two_pos hC hp
  have hCval : (numAggregateIdentities ![2, 6] : ℝ) = 12 := by
    rw [numAggregateIdentities_def]
    norm_num [Fin.prod_univ_two]
  have hSminval : sharedIdentityMin ![2, 6] = 1 / 3 := by
    rw [sharedIdentityMin_def]
    norm_num [Fin.sum_univ_two]
  rw [hSminval] at hmin
  rw [hCval] at hlo hhi
  simp only [Fintype.card_fin] at hbridge
  refine ⟨?_, hmin, ?_, ?_⟩
  · linarith
  · linarith
  · norm_num at hhi ⊢; linarith

/-- Case study parameter specialization (`sec:bounds_results`, Figure `fig:S_bounds`):
for the Survivor two-trait dataset ($T = 2$, $v = (3, 6)$, $C = 18$),
$\mathcal{S}_{\min} = \frac{1}{4}$ and
$1 - \frac{17}{18} \mathcal{D} \le \mathcal{S} \le 1 - \frac{17}{36} \mathcal{D}$. -/
theorem survivor_bounds_corollary {p : AggregateIdentity ![3, 6] → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    (1 / 4 : ℝ) ≤ sharedIdentity ![3, 6] p ∧
    1 - (17 / 18 : ℝ) * intersectionalDiversity ![3, 6] p ≤ sharedIdentity ![3, 6] p ∧
    sharedIdentity ![3, 6] p ≤ 1 - (17 / 36 : ℝ) * intersectionalDiversity ![3, 6] p := by
  have hv : ∀ t : Fin 2, 0 < (![3, 6] : Fin 2 → ℕ) t := by
    intro t; fin_cases t <;> decide
  have hC : 1 < numAggregateIdentities ![3, 6] := by
    rw [numAggregateIdentities_def]
    simp [Fin.prod_univ_two]
  have hmin := main_thm_part2 hv hp
  have hlo := main_thm_part1_lower Nat.two_pos hC hp
  have hhi := main_thm_part1_upper Nat.two_pos hC hp
  have hCval : (numAggregateIdentities ![3, 6] : ℝ) = 18 := by
    rw [numAggregateIdentities_def]
    norm_num [Fin.prod_univ_two]
  have hSminval : sharedIdentityMin ![3, 6] = 1 / 4 := by
    rw [sharedIdentityMin_def]
    norm_num [Fin.sum_univ_two]
  rw [hSminval] at hmin
  rw [hCval] at hlo hhi
  refine ⟨hmin, ?_, ?_⟩
  · linarith
  · norm_num at hhi ⊢; linarith

end Papers.arxiv_2509_14237
