module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, Shahriyar Roshan-Zamir, "On
   the algebraic properties of the Böröczky configuration", arXiv:2510.17029,
   https://arxiv.org/abs/2510.17029. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2510.17029/README.md.
-/

public import Papers.arxiv_2510_17029.ElliptifiedIsotypic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symbolic-Power Containment Failure for the Elliptified Böröczky Ideal

This module formalizes the main algebraic theorem of Section 5 (`main.tex:762–766`) and Appendix A
(`main.tex:834–841`) of `arXiv:2510.17029`: for the homogeneous defining ideal $I_{E6}$ of the $48$
triple intersection points $\mathcal{B}_{E6}$ of the Elliptified Böröczky line arrangement
$\mathcal{L}$ over any characteristic-zero field $K$ containing roots $s^3 + 2 = 0$ and
$t^2 + t + 1 = 0$ (and in particular over $\mathbb{Q}(s, t)$ and $\mathbb{C}$), the degree-$18$
product $F_{E6}$ of the $18$ unique lines of $\mathcal{L}$ lies in the third symbolic power
$I_{E6}^{(3)}$ but not in $I_{E6}^2$, whence $I_{E6}^{(3)} \not\subseteq I_{E6}^2$.

Building on the $S_3$-isotypic decomposition and degree $\le 7$ vanishing proved in
`ElliptifiedIsotypic`, this module:

1. Constructs the three cyclic degree-$8$ generators $g_0, g_1, g_2 \in (I_{E6})_8$ (`e6Gen0`,
   `e6Gen8`) and matches them against the modulo-$31$ full-rank dimension bounds to determine the
   exact spans of $(I_{E6})_8$, $(I_{E6})_9$, and $(I_{E6})_{10}$ (`e6Ideal_deg8_eq_span`,
   `e6Ideal_deg9_eq_span`, `e6Ideal_deg10_eq_span`), whence $(I_{E6}^2)_{18} \subseteq
   R_2 \cdot \mathrm{span}_K \{g_i g_j\}$.
2. Shows that the alternating projector $P_{\mathrm{alt}}$ maps $R_2 \cdot \mathrm{span}_K
   \{g_i g_j\}$ into $\mathrm{span}_K \{A_1, A_2, A_3, A_4\}$ while satisfying
   $P_{\mathrm{alt}}(F_{E6}) = 6 F_{E6}$.
3. Applies the $5 \times 5$ nonsingularity certificate on $(A_1, A_2, A_3, A_4, F_{E6})$ to prove
   $F_{E6} \notin I_{E6}^2$ (`e6LineProd_not_mem_sq`) and $I_{E6}^{(3)} \not\subseteq I_{E6}^2$
   (`e6Ideal_minimalSymbolicPow_three_not_le_sq`), together with their instantiations over
   $\mathbb{Q}(s, t)$ and $\mathbb{C}$.

All results are proved under standard Lean axioms.

## Main declarations

* `e6Gen0`, `e6Gen0_def`, `e6Gen8`, `e6Gen8_zero`, `e6Gen8_one`, `e6Gen8_two`.
* `e6Ideal_deg8_eq_span`, `e6Ideal_deg9_eq_span`, `e6Ideal_deg10_eq_span`.
* `e6LineProd_not_mem_sq`, `e6Ideal_minimalSymbolicPow_three_not_le_sq`.
* `e6LineProd_sub_not_mem_sq`, `e6Ideal_sub_minimalSymbolicPow_three_not_le_sq`,
  `e6LineProd_complex_not_mem_sq`, `e6Ideal_complex_minimalSymbolicPow_three_not_le_sq`.

## Source correspondence

Corresponds to Section 5 (`main.tex:762–766`) and Appendix A (`main.tex:834–841`) of
`main.tex` (`arXiv:2510.17029`).
-/

public section

namespace Papers.arxiv_2510_17029

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. The three degree-$8$ generators $g_0, g_1, g_2$ and exact spans in degrees $8, 9, 10$ -/

/-- The primary degree-$8$ generator $g_0 \in (I_{E6})_8$. -/
noncomputable def e6Gen0 {K : Type*} [Field K] (s t : K) : MvPolynomial (Fin 3) K :=
  (X 1 ^ 3 - X 2 ^ 3) *
    (C 4 * X 0 ^ 5 - C (7 * s ^ 2 * t) * X 0 ^ 3 * X 1 * X 2 + X 0 ^ 2 * (X 1 ^ 3 + X 2 ^ 3) +
      C (6 * (s + s * t)) * X 0 * X 1 ^ 2 * X 2 ^ 2 -
      C (s ^ 2 * t) * X 1 * X 2 * (X 1 ^ 3 + X 2 ^ 3))

lemma e6Gen0_def {K : Type*} [Field K] (s t : K) :
    e6Gen0 s t =
      (X 1 ^ 3 - X 2 ^ 3) *
        (C 4 * X 0 ^ 5 - C (7 * s ^ 2 * t) * X 0 ^ 3 * X 1 * X 2 +
          X 0 ^ 2 * (X 1 ^ 3 + X 2 ^ 3) +
          C (6 * (s + s * t)) * X 0 * X 1 ^ 2 * X 2 ^ 2 -
          C (s ^ 2 * t) * X 1 * X 2 * (X 1 ^ 3 + X 2 ^ 3)) := by
  unfold e6Gen0; rfl

/-- The three cyclic degree-$8$ generators $g_0, g_1, g_2 \in (I_{E6})_8$. -/
noncomputable def e6Gen8 {K : Type*} [Field K] (s t : K) (j : Fin 3) : MvPolynomial (Fin 3) K :=
  match j.val with
  | 0 => e6Gen0 s t
  | 1 => s3Act cycPerm (e6Gen0 s t)
  | _ => s3Act (cycPerm * cycPerm) (e6Gen0 s t)

lemma e6Gen8_zero {K : Type*} [Field K] (s t : K) :
    e6Gen8 s t 0 = e6Gen0 s t := by unfold e6Gen8; rfl

lemma e6Gen8_one {K : Type*} [Field K] (s t : K) :
    e6Gen8 s t 1 = s3Act cycPerm (e6Gen0 s t) := by unfold e6Gen8; rfl

lemma e6Gen8_two {K : Type*} [Field K] (s t : K) :
    e6Gen8 s t 2 = s3Act (cycPerm * cycPerm) (e6Gen0 s t) := by unfold e6Gen8; rfl

private lemma isHomogeneous_e6Gen0 {K : Type*} [Field K] (s t : K) :
    (e6Gen0 s t).IsHomogeneous 8 := by
  rw [e6Gen0_def]
  have h3 : (X 1 ^ 3 - X 2 ^ 3 : MvPolynomial (Fin 3) K).IsHomogeneous 3 :=
    (isHomogeneous_X_pow 1 3).sub (isHomogeneous_X_pow 2 3)
  have h3' : (X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) K).IsHomogeneous 3 :=
    (isHomogeneous_X_pow 1 3).add (isHomogeneous_X_pow 2 3)
  have ht1 : (C (4 : K) * X 0 ^ 5 : MvPolynomial (Fin 3) K).IsHomogeneous 5 :=
    (isHomogeneous_X_pow 0 5).C_mul _
  have ht2 :
      (C (7 * s ^ 2 * t) * X 0 ^ 3 * X 1 * X 2 : MvPolynomial (Fin 3) K).IsHomogeneous 5 := by
    have := (((isHomogeneous_X_pow (R := K) (0 : Fin 3) 3).C_mul (7 * s ^ 2 * t)).mul
      (isHomogeneous_X K (1 : Fin 3))).mul (isHomogeneous_X K (2 : Fin 3))
    simpa using this
  have ht3 : (X 0 ^ 2 * (X 1 ^ 3 + X 2 ^ 3) : MvPolynomial (Fin 3) K).IsHomogeneous 5 :=
    (isHomogeneous_X_pow (0 : Fin 3) 2).mul h3'
  have ht4 :
      (C (6 * (s + s * t)) * X 0 * X 1 ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) K).IsHomogeneous 5 := by
    have := (((isHomogeneous_X K (0 : Fin 3)).C_mul (6 * (s + s * t))).mul
      (isHomogeneous_X_pow (R := K) (1 : Fin 3) 2)).mul
        (isHomogeneous_X_pow (R := K) (2 : Fin 3) 2)
    simpa using this
  have ht5 :
      (C (s ^ 2 * t) * X 1 * X 2 * (X 1 ^ 3 + X 2 ^ 3) :
        MvPolynomial (Fin 3) K).IsHomogeneous 5 := by
    have := (((isHomogeneous_X K (1 : Fin 3)).C_mul (s ^ 2 * t)).mul
      (isHomogeneous_X K (2 : Fin 3))).mul h3'
    simpa using this
  exact h3.mul ((((ht1.sub ht2).add ht3).add ht4).sub ht5)

private lemma isHomogeneous_e6Gen8 {K : Type*} [Field K] (s t : K) (j : Fin 3) :
    (e6Gen8 s t j).IsHomogeneous 8 := by
  fin_cases j
  · exact isHomogeneous_e6Gen0 s t
  · exact isHomogeneous_s3Act _ (isHomogeneous_e6Gen0 s t)
  · exact isHomogeneous_s3Act _ (isHomogeneous_e6Gen0 s t)

private lemma e6Lift_s2Int {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    e6Lift hs ht s2Int = s ^ 2 := by
  change e6Lift hs ht (sInt ^ 2) = s ^ 2
  rw [map_pow, e6Lift_sInt]

private lemma eval_e6Gen0_liftVec {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (v : Fin 3 → E6Int) :
    eval (liftVec hs ht v) (e6Gen0 s t) = e6Lift hs ht (evalG0E6 v) := by
  simp only [e6Gen0_def, evalG0E6_def, map_mul, map_sub, map_add, map_pow, map_ofNat,
    eval_C, eval_X, liftVec_apply, e6Lift_sInt, e6Lift_tInt, e6Lift_s2Int]

private lemma eval_e6Gen8_liftVec {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (j : Fin 3) (v : Fin 3 → E6Int) :
    eval (liftVec hs ht v) (e6Gen8 s t j) = e6Lift hs ht (evalGE6 j v) := by
  fin_cases j
  · change eval (liftVec hs ht v) (e6Gen8 s t 0) = e6Lift hs ht (evalGE6 0 v)
    rw [e6Gen8_zero, evalGE6_zero]
    exact eval_e6Gen0_liftVec hs ht v
  · change eval (liftVec hs ht v) (s3Act cycPerm (e6Gen0 s t)) =
      e6Lift hs ht (evalGE6 1 v)
    rw [eval_s3Act_liftVec, eval_e6Gen0_liftVec, evalGE6_one]
  · change eval (liftVec hs ht v) (s3Act (cycPerm * cycPerm) (e6Gen0 s t)) =
      e6Lift hs ht (evalGE6 2 v)
    rw [eval_s3Act_liftVec, eval_e6Gen0_liftVec, evalGE6_two]

private lemma e6Gen8_mem_e6Ideal {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (j : Fin 3) :
    e6Gen8 s t j ∈ e6Ideal hs ht := by
  have hg0 : e6Gen0 s t ∈ e6Ideal hs ht := by
    rw [mem_e6Ideal_iff_of_isHomogeneous hs ht (isHomogeneous_e6Gen0 s t)]
    intro r
    rw [eval_e6Gen0_liftVec, evalG0E6_tripleRaw_eq_zero r, map_zero]
  fin_cases j
  · exact hg0
  · exact s3Act_mem_e6Ideal hs ht cycPerm (isHomogeneous_e6Gen0 s t) hg0
  · exact s3Act_mem_e6Ideal hs ht (cycPerm * cycPerm) (isHomogeneous_e6Gen0 s t) hg0

private noncomputable def basis18 {K : Type*} [Field K] (s t : K) (k : Fin 18) :
    MvPolynomial (Fin 3) K :=
  e6MonPoly K (eval18Mon2 ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩) *
    e6Gen8 s t ⟨k.val / 6, by omega⟩

private lemma eval18Mon2_deg (k : Fin 6) :
    (eval18Mon2 k).1 + (eval18Mon2 k).2.1 + (eval18Mon2 k).2.2 = 2 := by
  fin_cases k <;> simp [eval18Mon2_apply]

private lemma isHomogeneous_basis18 {K : Type*} [Field K] (s t : K) (k : Fin 18) :
    (basis18 s t k).IsHomogeneous 10 := by
  have hm := isHomogeneous_e6MonPoly K (eval18Mon2 ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩)
  rw [eval18Mon2_deg] at hm
  exact hm.mul (isHomogeneous_e6Gen8 s t _)

private lemma basis18_mem_e6Ideal {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (k : Fin 18) :
    basis18 s t k ∈ e6Ideal hs ht :=
  Ideal.mul_mem_left _ _ (e6Gen8_mem_e6Ideal hs ht _)

private lemma linearIndependent_basis18 {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    LinearIndependent K (basis18 s t) := by
  rcases exists_eval18_det_ne_zero hs ht with ⟨pts, hdet⟩
  refine linearIndependent_of_eval_det_ne_zero (fun i ↦ liftVec hs ht (pts i)) (basis18 s t) ?_
  have heq :
      (Matrix.of fun i k ↦ eval (liftVec hs ht (pts i)) (basis18 s t k)) =
        Matrix.of fun i (k : Fin 18) ↦
          e6Lift hs ht (evalMonE6 (pts i) (eval18Mon2 ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩) *
            evalGE6 ⟨k.val / 6, by omega⟩ (pts i)) := by
    ext i k
    simp only [Matrix.of_apply, basis18, map_mul, eval_e6MonPoly_liftVec, eval_e6Gen8_liftVec]
  rwa [heq]

private lemma submodule_eq_span_of_linIndep_of_finrank_le {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ} {W : Submodule K V} [FiniteDimensional K W]
    (hfin : Module.finrank K W ≤ n) {f : Fin n → V} (hf_mem : ∀ k, f k ∈ W)
    (hf_li : LinearIndependent K f) :
    W = Submodule.span K (Set.range f) := by
  let U : Submodule K W := Submodule.span K (Set.range fun k ↦ (⟨f k, hf_mem k⟩ : W))
  have hli' : LinearIndependent K (fun k ↦ (⟨f k, hf_mem k⟩ : W)) :=
    hf_li.of_comp W.subtype
  have hU_card : Module.finrank K U = n := by
    rw [finrank_span_eq_card hli', Fintype.card_fin]
  have hU_top : U = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le U) (hfin.trans hU_card.ge))
  refine le_antisymm ?_ (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hf_mem k))
  intro x hx
  have hxU : (⟨x, hx⟩ : W) ∈ U := hU_top ▸ Submodule.mem_top
  have hmap := Submodule.apply_mem_span_image_of_mem_span W.subtype hxU
  rw [← Set.range_comp] at hmap
  exact hmap

/-- The degree-$10$ piece $(I_{E6})_{10}$ is spanned by the $18$ products $m \cdot g_j$ where $m$
ranges over the $6$ degree-$2$ monomials and $j \in \mathrm{Fin}\,3$. -/
theorem e6Ideal_deg10_eq_span {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    (e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 10 =
      Submodule.span K (Set.range fun p : Fin 6 × Fin 3 ↦
        e6MonPoly K (eval18Mon2 p.1) * e6Gen8 s t p.2) := by
  have h10 := finrank_e6Ideal_deg_le hs ht 10 14 8 22 12 4 16
    symTriples_card_10.le altTriples_card_10.le wpTriples_card_10.le
    (exists_deg10Sym_det_ne_zero hs ht) (exists_deg10Alt_det_ne_zero hs ht)
    (exists_deg10Wp_det_ne_zero hs ht)
  have : FiniteDimensional K
      (↥((e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 10)) :=
    h10.1
  have hfin : Module.finrank K
      (↥((e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 10)) ≤
        18 := by omega
  have heq := submodule_eq_span_of_linIndep_of_finrank_le hfin
    (fun k ↦ ⟨basis18_mem_e6Ideal hs ht k, isHomogeneous_basis18 s t k⟩)
    (linearIndependent_basis18 hs ht)
  rw [heq]
  congr 1
  ext p
  simp only [Set.mem_range, basis18]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(⟨k.val % 6, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 6, by omega⟩), rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨⟨6 * b.val + a.val, by omega⟩, ?_⟩
    have hmod : (6 * b.val + a.val) % 6 = a.val := by omega
    have hdiv : (6 * b.val + a.val) / 6 = b.val := by omega
    simp [hmod, hdiv]

/-- The degree-$9$ piece $(I_{E6})_9$ is spanned by the $9$ products $x_i g_j$. -/
theorem e6Ideal_deg9_eq_span {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    (e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 9 =
      Submodule.span K (Set.range fun p : Fin 3 × Fin 3 ↦ X p.1 * e6Gen8 s t p.2) := by
  have h9 := finrank_e6Ideal_deg_le hs ht 9 12 7 18 11 5 15
    symTriples_card_9.le altTriples_card_9.le wpTriples_card_9.le
    (exists_deg9Sym_det_ne_zero hs ht) (exists_deg9Alt_det_ne_zero hs ht)
    (exists_deg9Wp_det_ne_zero hs ht)
  have : FiniteDimensional K
      (↥((e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 9)) :=
    h9.1
  let f9 : Fin 9 → MvPolynomial (Fin 3) K :=
    fun k ↦ X ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩ * e6Gen8 s t ⟨k.val / 3, by omega⟩
  have hf9_li : LinearIndependent K f9 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : ∑ k : Fin 9, c k • (X (0 : Fin 3) * f9 k) = 0 := by
      have h0 := congr_arg (fun p ↦ X (0 : Fin 3) * p) hc
      simpa [Finset.mul_sum, mul_smul_comm] using h0
    let embFun : Fin 9 → Fin 18 := fun k ↦ ⟨6 * (k.val / 3) + k.val % 3, by omega⟩
    have hemb_inj : Function.Injective embFun := fun a b hab ↦ by
      have hv := congr_arg Fin.val hab
      dsimp only [embFun] at hv
      exact Fin.ext (by omega)
    have hmatch (k : Fin 9) : X (0 : Fin 3) * f9 k = basis18 s t (embFun k) := by
      dsimp only [f9, basis18, embFun]
      have hdiv : (6 * (k.val / 3) + k.val % 3) / 6 = k.val / 3 := by omega
      have hmod : (6 * (k.val / 3) + k.val % 3) % 6 = k.val % 3 := by omega
      have hfin1 : (⟨(6 * (k.val / 3) + k.val % 3) / 6, by omega⟩ : Fin 3) =
          ⟨k.val / 3, by omega⟩ := Fin.ext hdiv
      rw [hfin1, ← mul_assoc]
      congr 1
      have hk3 : k.val % 3 = 0 ∨ k.val % 3 = 1 ∨ k.val % 3 = 2 := by omega
      rcases hk3 with h0 | h1 | h2
      · simp [h0, eval18Mon2_apply, e6MonPoly_apply, sq]
      · simp [h1, eval18Mon2_apply, e6MonPoly_apply]
      · simp [h2, eval18Mon2_apply, e6MonPoly_apply]
    simp_rw [hmatch] at hmul
    have hli_comp := (linearIndependent_basis18 hs ht).comp embFun hemb_inj
    exact Fintype.linearIndependent_iff.mp hli_comp c hmul
  have hfin : Module.finrank K
      (↥((e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 9)) ≤
        9 := by omega
  have heq := submodule_eq_span_of_linIndep_of_finrank_le hfin
    (fun k ↦ ⟨Ideal.mul_mem_left _ _ (e6Gen8_mem_e6Ideal hs ht _), by
      have := (isHomogeneous_X K ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩).mul
        (isHomogeneous_e6Gen8 s t ⟨k.val / 3, by omega⟩)
      simpa using this⟩)
    hf9_li
  rw [heq]
  congr 1
  ext p
  simp only [Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(⟨k.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 3, by omega⟩), rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨⟨3 * b.val + a.val, by omega⟩, ?_⟩
    have hmod : (3 * b.val + a.val) % 3 = a.val := by omega
    have hdiv : (3 * b.val + a.val) / 3 = b.val := by omega
    simp [hmod, hdiv]

/-- The degree-$8$ piece $(I_{E6})_8$ is spanned by the $3$ generators $g_0, g_1, g_2$. -/
theorem e6Ideal_deg8_eq_span {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    (e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 8 =
      Submodule.span K (Set.range (e6Gen8 s t)) := by
  have h8 := finrank_e6Ideal_deg_le hs ht 8 10 5 15 10 4 14
    symTriples_card_8.le altTriples_card_8.le wpTriples_card_8.le
    (exists_deg8Sym_det_ne_zero hs ht) (exists_deg8Alt_det_ne_zero hs ht)
    (exists_deg8Wp_det_ne_zero hs ht)
  have : FiniteDimensional K
      (↥((e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 8)) :=
    h8.1
  have hf8_li : LinearIndependent K (e6Gen8 s t) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : ∑ j : Fin 3, c j • (X (0 : Fin 3) ^ 2 * e6Gen8 s t j) = 0 := by
      have h0 := congr_arg (fun p ↦ X (0 : Fin 3) ^ 2 * p) hc
      simpa [Finset.mul_sum, mul_smul_comm] using h0
    let embFun : Fin 3 → Fin 18 := fun j ↦ ⟨6 * j.val, by omega⟩
    have hemb_inj : Function.Injective embFun := fun a b hab ↦ by
      have hv := congr_arg Fin.val hab
      dsimp only [embFun] at hv
      exact Fin.ext (by omega)
    have hmatch (j : Fin 3) : X (0 : Fin 3) ^ 2 * e6Gen8 s t j = basis18 s t (embFun j) := by
      dsimp only [basis18, embFun]
      have hmod : (6 * j.val) % 6 = 0 := by omega
      have hdiv : (6 * j.val) / 6 = j.val := by omega
      have hfin1 : (⟨(6 * j.val) / 6, by omega⟩ : Fin 3) = j := Fin.ext hdiv
      have hfin0 : (⟨(6 * j.val) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 0 := Fin.ext hmod
      rw [hfin1, hfin0]
      simp [eval18Mon2_apply, e6MonPoly_apply]
    simp_rw [hmatch] at hmul
    have hli_comp := (linearIndependent_basis18 hs ht).comp embFun hemb_inj
    exact Fintype.linearIndependent_iff.mp hli_comp c hmul
  have hfin : Module.finrank K
      (↥((e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 8)) ≤
        3 := by omega
  exact submodule_eq_span_of_linIndep_of_finrank_le hfin
    (fun j ↦ ⟨e6Gen8_mem_e6Ideal hs ht j, isHomogeneous_e6Gen8 s t j⟩) hf8_li

private lemma X_mul_X_eq_e6MonPoly (K : Type*) [CommRing K] (a b : Fin 3) :
    ∃ m : Fin 6, (X a * X b : MvPolynomial (Fin 3) K) = e6MonPoly K (eval18Mon2 m) := by
  fin_cases a <;> fin_cases b
  · exact ⟨0, by simp [eval18Mon2_apply, e6MonPoly_apply, sq]⟩
  · exact ⟨1, by simp [eval18Mon2_apply, e6MonPoly_apply]⟩
  · exact ⟨2, by simp [eval18Mon2_apply, e6MonPoly_apply]⟩
  · exact ⟨1, by simp [eval18Mon2_apply, e6MonPoly_apply]; ring⟩
  · exact ⟨3, by simp [eval18Mon2_apply, e6MonPoly_apply, sq]⟩
  · exact ⟨4, by simp [eval18Mon2_apply, e6MonPoly_apply]⟩
  · exact ⟨2, by simp [eval18Mon2_apply, e6MonPoly_apply]; ring⟩
  · exact ⟨4, by simp [eval18Mon2_apply, e6MonPoly_apply]; ring⟩
  · exact ⟨5, by simp [eval18Mon2_apply, e6MonPoly_apply, sq]⟩

private lemma mem_e6Ideal_sq_deg18_span {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) {F : MvPolynomial (Fin 3) K}
    (hF_hom : F.IsHomogeneous 18) (hF_mem : F ∈ (e6Ideal hs ht) ^ 2) :
    F ∈ Submodule.span K (Set.range fun p : Fin 6 × Fin 3 × Fin 3 ↦
      e6MonPoly K (eval18Mon2 p.1) * e6Gen8 s t p.2.1 * e6Gen8 s t p.2.2) := by
  let T : Submodule K (MvPolynomial (Fin 3) K) :=
    Submodule.span K (Set.range fun p : Fin 6 × Fin 3 × Fin 3 ↦
      e6MonPoly K (eval18Mon2 p.1) * e6Gen8 s t p.2.1 * e6Gen8 s t p.2.2)
  have hmul_8_10 : ∀ p q,
      p ∈ (e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 8 →
      q ∈ (e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 10 →
      p * q ∈ T := by
    intro p q hp hq
    rw [e6Ideal_deg8_eq_span hs ht] at hp
    rw [e6Ideal_deg10_eq_span hs ht] at hq
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hp
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx) hq
    rintro _ ⟨⟨m, j⟩, rfl⟩
    have heq : e6Gen8 s t i * (e6MonPoly K (eval18Mon2 m) * e6Gen8 s t j) =
        e6MonPoly K (eval18Mon2 m) * e6Gen8 s t i * e6Gen8 s t j := by ring
    rw [heq]
    exact Submodule.subset_span ⟨(m, i, j), rfl⟩
  have hmul_9_9 : ∀ p q,
      p ∈ (e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 9 →
      q ∈ (e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 9 →
      p * q ∈ T := by
    intro p q hp hq
    rw [e6Ideal_deg9_eq_span hs ht] at hp hq
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hp
    rintro _ ⟨⟨a, i⟩, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx) hq
    rintro _ ⟨⟨b, j⟩, rfl⟩
    rcases X_mul_X_eq_e6MonPoly K a b with ⟨m, hm⟩
    have heq : (X a * e6Gen8 s t i) * (X b * e6Gen8 s t j) =
        e6MonPoly K (eval18Mon2 m) * e6Gen8 s t i * e6Gen8 s t j := by
      rw [← hm]; ring
    rw [heq]
    exact Submodule.subset_span ⟨(m, i, j), rfl⟩
  have hcomp : ∀ G ∈ (e6Ideal hs ht) ^ 2, MvPolynomial.homogeneousComponent 18 G ∈ T := by
    intro G hG
    rw [pow_two] at hG
    refine Submodule.mul_induction_on hG (fun p hp q hq ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [← MvPolynomial.sum_homogeneousComponent p, ← MvPolynomial.sum_homogeneousComponent q,
        Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hp_comp : MvPolynomial.homogeneousComponent i p ∈ e6Ideal hs ht :=
        MvPolynomial.homogeneousComponent_mem_of_mem (e6Ideal_isHomogeneous hs ht) hp i
      have hq_comp : MvPolynomial.homogeneousComponent j q ∈ e6Ideal hs ht :=
        MvPolynomial.homogeneousComponent_mem_of_mem (e6Ideal_isHomogeneous hs ht) hq j
      have hp_hom := MvPolynomial.homogeneousComponent_isHomogeneous i p
      have hq_hom := MvPolynomial.homogeneousComponent_isHomogeneous j q
      by_cases hij : i + j = 18
      · have hprod_hom :
            (MvPolynomial.homogeneousComponent i p *
              MvPolynomial.homogeneousComponent j q).IsHomogeneous 18 := by
          simpa [hij] using hp_hom.mul hq_hom
        rw [MvPolynomial.homogeneousComponent_eq_self hprod_hom]
        by_cases h1 : i ≤ 7
        · rw [eq_zero_of_mem_e6Ideal_of_le_seven hs ht h1 hp_hom hp_comp, zero_mul]
          exact Submodule.zero_mem _
        · by_cases h2 : j ≤ 7
          · rw [eq_zero_of_mem_e6Ideal_of_le_seven hs ht h2 hq_hom hq_comp, mul_zero]
            exact Submodule.zero_mem _
          · have hcases : (i = 8 ∧ j = 10) ∨ (i = 9 ∧ j = 9) ∨ (i = 10 ∧ j = 8) := by omega
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hmul_8_10 _ _ ⟨hp_comp, hp_hom⟩ ⟨hq_comp, hq_hom⟩
            · exact hmul_9_9 _ _ ⟨hp_comp, hp_hom⟩ ⟨hq_comp, hq_hom⟩
            · rw [mul_comm]
              exact hmul_8_10 _ _ ⟨hq_comp, hq_hom⟩ ⟨hp_comp, hp_hom⟩
      · have hzero :
            MvPolynomial.homogeneousComponent 18
              (MvPolynomial.homogeneousComponent i p *
                MvPolynomial.homogeneousComponent j q) = 0 := by
          have hmem_deg :
              MvPolynomial.homogeneousComponent i p *
                MvPolynomial.homogeneousComponent j q ∈
                  MvPolynomial.homogeneousSubmodule (Fin 3) K (i + j) :=
            hp_hom.mul hq_hom
          rw [MvPolynomial.homogeneousComponent_of_mem hmem_deg]
          simp [Ne.symm hij]
        rw [hzero]
        exact Submodule.zero_mem _
    · rw [map_add]; exact Submodule.add_mem _ hx hy
  have hself : MvPolynomial.homogeneousComponent 18 F = F :=
    MvPolynomial.homogeneousComponent_eq_self hF_hom
  rw [← hself]
  exact hcomp F hF_mem

/-! ### 2. Alternating projection of $(I_{E6}^2)_{18}$ and $F_{E6} \notin I_{E6}^2$ -/

private noncomputable def altForm {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (k : Fin 5) : MvPolynomial (Fin 3) K :=
  let g0 := e6Gen8 s t 0
  let g1 := e6Gen8 s t 1
  let g2 := e6Gen8 s t 2
  match k.val with
  | 0 => (X 1 ^ 2 - X 2 ^ 2) * g0 ^ 2 + (X 2 ^ 2 - X 0 ^ 2) * g1 ^ 2 +
      (X 0 ^ 2 - X 1 ^ 2) * g2 ^ 2
  | 1 => X 0 * (X 1 - X 2) * g0 ^ 2 + X 1 * (X 2 - X 0) * g1 ^ 2 + X 2 * (X 0 - X 1) * g2 ^ 2
  | 2 => (X 1 ^ 2 - X 2 ^ 2) * g1 * g2 + (X 2 ^ 2 - X 0 ^ 2) * g2 * g0 +
      (X 0 ^ 2 - X 1 ^ 2) * g0 * g1
  | 3 => X 0 * (X 1 - X 2) * g1 * g2 + X 1 * (X 2 - X 0) * g2 * g0 +
      X 2 * (X 0 - X 1) * g0 * g1
  | _ => e6LineProd hs ht

private lemma altForm_zero {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    altForm hs ht 0 =
      (X 1 ^ 2 - X 2 ^ 2) * e6Gen8 s t 0 ^ 2 + (X 2 ^ 2 - X 0 ^ 2) * e6Gen8 s t 1 ^ 2 +
        (X 0 ^ 2 - X 1 ^ 2) * e6Gen8 s t 2 ^ 2 := rfl

private lemma altForm_one {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    altForm hs ht 1 =
      X 0 * (X 1 - X 2) * e6Gen8 s t 0 ^ 2 + X 1 * (X 2 - X 0) * e6Gen8 s t 1 ^ 2 +
        X 2 * (X 0 - X 1) * e6Gen8 s t 2 ^ 2 := rfl

private lemma altForm_two {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    altForm hs ht 2 =
      (X 1 ^ 2 - X 2 ^ 2) * e6Gen8 s t 1 * e6Gen8 s t 2 +
        (X 2 ^ 2 - X 0 ^ 2) * e6Gen8 s t 2 * e6Gen8 s t 0 +
        (X 0 ^ 2 - X 1 ^ 2) * e6Gen8 s t 0 * e6Gen8 s t 1 := rfl

private lemma altForm_three {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    altForm hs ht 3 =
      X 0 * (X 1 - X 2) * e6Gen8 s t 1 * e6Gen8 s t 2 +
        X 1 * (X 2 - X 0) * e6Gen8 s t 2 * e6Gen8 s t 0 +
        X 2 * (X 0 - X 1) * e6Gen8 s t 0 * e6Gen8 s t 1 := rfl

private lemma eval_e6LineProd_liftVec {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (v : Fin 3 → E6Int) :
    eval (liftVec hs ht v) (e6LineProd hs ht) = e6Lift hs ht (evalLineProdE6 v) := by
  rw [e6LineProd_def, evalLineProdE6_def, map_prod, map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [e6UniqueLine_def, eval_e6LinearForm_liftVec]

private lemma eval_altForm_liftVec {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (k : Fin 5) (v : Fin 3 → E6Int) :
    eval (liftVec hs ht v) (altForm hs ht k) = e6Lift hs ht (evalA5E6 k v) := by
  fin_cases k
  · change eval (liftVec hs ht v) (altForm hs ht 0) = e6Lift hs ht (evalA5E6 0 v)
    simp only [altForm_zero, evalA5E6_zero, map_add, map_mul, map_sub, map_pow, eval_X,
      liftVec_apply, eval_e6Gen8_liftVec]
  · change eval (liftVec hs ht v) (altForm hs ht 1) = e6Lift hs ht (evalA5E6 1 v)
    simp only [altForm_one, evalA5E6_one, map_add, map_mul, map_sub, map_pow, eval_X,
      liftVec_apply, eval_e6Gen8_liftVec]
  · change eval (liftVec hs ht v) (altForm hs ht 2) = e6Lift hs ht (evalA5E6 2 v)
    simp only [altForm_two, evalA5E6_two, map_add, map_mul, map_sub, map_pow, eval_X,
      liftVec_apply, eval_e6Gen8_liftVec]
  · change eval (liftVec hs ht v) (altForm hs ht 3) = e6Lift hs ht (evalA5E6 3 v)
    simp only [altForm_three, evalA5E6_three, map_add, map_mul, map_sub, eval_X,
      liftVec_apply, eval_e6Gen8_liftVec]
  · change eval (liftVec hs ht v) (e6LineProd hs ht) = e6Lift hs ht (evalA5E6 4 v)
    rw [evalA5E6_four, eval_e6LineProd_liftVec]

private lemma s3Act_cswp_e6Gen0 {K : Type*} [Field K] (s t : K) :
    s3Act (cycPerm * swap02Perm) (e6Gen0 s t) = -e6Gen0 s t := by
  have h0 : (cycPerm * swap02Perm) 0 = 0 := by decide
  have h1 : (cycPerm * swap02Perm) 1 = 2 := by decide
  have h2 : (cycPerm * swap02Perm) 2 = 1 := by decide
  simp only [s3Act_apply, e6Gen0_def, map_mul, map_sub, map_add, map_pow,
    MvPolynomial.rename_C, MvPolynomial.rename_X, h0, h1, h2]
  ring

private lemma s3Act_cyc_e6Gen8 {K : Type*} [Field K] (s t : K) :
    s3Act cycPerm (e6Gen8 s t 0) = e6Gen8 s t 1 ∧
    s3Act cycPerm (e6Gen8 s t 1) = e6Gen8 s t 2 ∧
    s3Act cycPerm (e6Gen8 s t 2) = e6Gen8 s t 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [e6Gen8_one, e6Gen8_two, ← s3Act_mul]
  · rw [e6Gen8_two, e6Gen8_zero, ← s3Act_mul, show cycPerm * (cycPerm * cycPerm) = 1 by decide,
      s3Act_one]

private lemma s3Act_swp_e6Gen8 {K : Type*} [Field K] (s t : K) :
    s3Act swap02Perm (e6Gen8 s t 0) = -e6Gen8 s t 2 ∧
    s3Act swap02Perm (e6Gen8 s t 1) = -e6Gen8 s t 1 ∧
    s3Act swap02Perm (e6Gen8 s t 2) = -e6Gen8 s t 0 := by
  have h0 : swap02Perm = (cycPerm * cycPerm) * (cycPerm * swap02Perm) := by decide
  have h1 : swap02Perm * cycPerm = cycPerm * (cycPerm * swap02Perm) := by decide
  have h2 : swap02Perm * (cycPerm * cycPerm) = cycPerm * swap02Perm := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [e6Gen8_zero, e6Gen8_two, h0, s3Act_mul, s3Act_cswp_e6Gen0, map_neg]
  · rw [e6Gen8_one, ← s3Act_mul, h1, s3Act_mul, s3Act_cswp_e6Gen0, map_neg]
  · rw [e6Gen8_two, e6Gen8_zero, ← s3Act_mul, h2, s3Act_cswp_e6Gen0]

private lemma s3Act_cswp_e6Gen8 {K : Type*} [Field K] (s t : K) :
    s3Act (cycPerm * swap02Perm) (e6Gen8 s t 0) = -e6Gen8 s t 0 ∧
    s3Act (cycPerm * swap02Perm) (e6Gen8 s t 1) = -e6Gen8 s t 2 ∧
    s3Act (cycPerm * swap02Perm) (e6Gen8 s t 2) = -e6Gen8 s t 1 := by
  have hc := s3Act_cyc_e6Gen8 s t
  have hs' := s3Act_swp_e6Gen8 s t
  refine ⟨?_, ?_, ?_⟩
  · rw [s3Act_mul, hs'.1, map_neg, hc.2.2]
  · rw [s3Act_mul, hs'.2.1, map_neg, hc.2.1]
  · rw [s3Act_mul, hs'.2.2, map_neg, hc.1]

private lemma s3Act_c2swp_e6Gen8 {K : Type*} [Field K] (s t : K) :
    s3Act (cycPerm * cycPerm * swap02Perm) (e6Gen8 s t 0) = -e6Gen8 s t 1 ∧
    s3Act (cycPerm * cycPerm * swap02Perm) (e6Gen8 s t 1) = -e6Gen8 s t 0 ∧
    s3Act (cycPerm * cycPerm * swap02Perm) (e6Gen8 s t 2) = -e6Gen8 s t 2 := by
  have hc := s3Act_cyc_e6Gen8 s t
  have hcs := s3Act_cswp_e6Gen8 s t
  have ha : cycPerm * cycPerm * swap02Perm = cycPerm * (cycPerm * swap02Perm) := by decide
  rw [ha]
  refine ⟨?_, ?_, ?_⟩
  · rw [s3Act_mul, hcs.1, map_neg, hc.1]
  · rw [s3Act_mul, hcs.2.1, map_neg, hc.2.2]
  · rw [s3Act_mul, hcs.2.2, map_neg, hc.2.1]

private lemma projAlt_mon2_g_mul_g_mem_span {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (m : Fin 6) (i j : Fin 3) :
    projAlt K (e6MonPoly K (eval18Mon2 m) * e6Gen8 s t i * e6Gen8 s t j) ∈
      Submodule.span K (Set.range fun k : Fin 4 ↦ altForm hs ht k.castSucc) := by
  let S4 := Submodule.span K (Set.range fun k : Fin 4 ↦ altForm hs ht k.castSucc)
  have hA0 : altForm hs ht 0 ∈ S4 := Submodule.subset_span ⟨0, rfl⟩
  have hA1 : altForm hs ht 1 ∈ S4 := Submodule.subset_span ⟨1, rfl⟩
  have hA2 : altForm hs ht 2 ∈ S4 := Submodule.subset_span ⟨2, rfl⟩
  have hA3 : altForm hs ht 3 ∈ S4 := Submodule.subset_span ⟨3, rfl⟩
  have hc := s3Act_cyc_e6Gen8 s t
  have hsw := s3Act_swp_e6Gen8 s t
  have hcs := s3Act_cswp_e6Gen8 s t
  have hc2s := s3Act_c2swp_e6Gen8 s t
  have hc2_0 : s3Act (cycPerm * cycPerm) (e6Gen8 s t 0) = e6Gen8 s t 2 := by
    rw [s3Act_mul, hc.1, hc.2.1]
  have hc2_1 : s3Act (cycPerm * cycPerm) (e6Gen8 s t 1) = e6Gen8 s t 0 := by
    rw [s3Act_mul, hc.2.1, hc.2.2]
  have hc2_2 : s3Act (cycPerm * cycPerm) (e6Gen8 s t 2) = e6Gen8 s t 1 := by
    rw [s3Act_mul, hc.2.2, hc.1]
  have hbase_diag : ∀ a b c : ℕ, a + b + c = 2 →
      projAlt K (e6MonPoly K (a, b, c) * e6Gen8 s t 0 * e6Gen8 s t 0) ∈ S4 := by
    intro a b c hdeg
    have h0 : s3Act (cycPerm * swap02Perm) (e6MonPoly K (a, b, c)) = e6MonPoly K (a, c, b) := by
      rw [s3Act_mul, s3Act_swp_e6MonPoly, s3Act_cyc_e6MonPoly]
    have h1 : s3Act (cycPerm * cycPerm * swap02Perm) (e6MonPoly K (a, b, c)) =
        e6MonPoly K (b, a, c) := by
      rw [s3Act_mul, s3Act_swp_e6MonPoly, s3Act_cyc2_e6MonPoly]
    have hexp :
        projAlt K (e6MonPoly K (a, b, c) * e6Gen8 s t 0 * e6Gen8 s t 0) =
          (e6MonPoly K (a, b, c) - e6MonPoly K (a, c, b)) * e6Gen8 s t 0 ^ 2 +
          (e6MonPoly K (c, a, b) - e6MonPoly K (b, a, c)) * e6Gen8 s t 1 ^ 2 +
          (e6MonPoly K (b, c, a) - e6MonPoly K (c, b, a)) * e6Gen8 s t 2 ^ 2 := by
      simp only [projAlt_apply, s3Act_mul_poly, s3Act_cyc_e6MonPoly, s3Act_cyc2_e6MonPoly,
        s3Act_swp_e6MonPoly, h0, h1, hc.1, hc2_0, hsw.1, hcs.1, hc2s.1]
      ring
    rw [hexp]
    have hcases : (a = 2 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨
        (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 0 ∧ b = 0 ∧ c = 2) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have : (e6MonPoly K (2, 0, 0) - e6MonPoly K (2, 0, 0)) * e6Gen8 s t 0 ^ 2 +
          (e6MonPoly K (0, 2, 0) - e6MonPoly K (0, 2, 0)) * e6Gen8 s t 1 ^ 2 +
          (e6MonPoly K (0, 0, 2) - e6MonPoly K (0, 0, 2)) * e6Gen8 s t 2 ^ 2 = 0 := by ring
      rw [this]; exact Submodule.zero_mem _
    · convert hA1 using 1; simp only [altForm_one, e6MonPoly_apply]; ring
    · convert Submodule.neg_mem S4 hA1 using 1; simp only [altForm_one, e6MonPoly_apply]; ring
    · convert hA0 using 1; simp only [altForm_zero, e6MonPoly_apply]; ring
    · have : (e6MonPoly K (0, 1, 1) - e6MonPoly K (0, 1, 1)) * e6Gen8 s t 0 ^ 2 +
          (e6MonPoly K (1, 0, 1) - e6MonPoly K (1, 0, 1)) * e6Gen8 s t 1 ^ 2 +
          (e6MonPoly K (1, 1, 0) - e6MonPoly K (1, 1, 0)) * e6Gen8 s t 2 ^ 2 = 0 := by ring
      rw [this]; exact Submodule.zero_mem _
    · convert Submodule.neg_mem S4 hA0 using 1; simp only [altForm_zero, e6MonPoly_apply]; ring
  have hbase_off : ∀ a b c : ℕ, a + b + c = 2 →
      projAlt K (e6MonPoly K (a, b, c) * e6Gen8 s t 1 * e6Gen8 s t 2) ∈ S4 := by
    intro a b c hdeg
    have h0 : s3Act (cycPerm * swap02Perm) (e6MonPoly K (a, b, c)) = e6MonPoly K (a, c, b) := by
      rw [s3Act_mul, s3Act_swp_e6MonPoly, s3Act_cyc_e6MonPoly]
    have h1 : s3Act (cycPerm * cycPerm * swap02Perm) (e6MonPoly K (a, b, c)) =
        e6MonPoly K (b, a, c) := by
      rw [s3Act_mul, s3Act_swp_e6MonPoly, s3Act_cyc2_e6MonPoly]
    have hexp :
        projAlt K (e6MonPoly K (a, b, c) * e6Gen8 s t 1 * e6Gen8 s t 2) =
          (e6MonPoly K (a, b, c) - e6MonPoly K (a, c, b)) * e6Gen8 s t 1 * e6Gen8 s t 2 +
          (e6MonPoly K (c, a, b) - e6MonPoly K (b, a, c)) * e6Gen8 s t 2 * e6Gen8 s t 0 +
          (e6MonPoly K (b, c, a) - e6MonPoly K (c, b, a)) * e6Gen8 s t 0 * e6Gen8 s t 1 := by
      simp only [projAlt_apply, s3Act_mul_poly, s3Act_cyc_e6MonPoly, s3Act_cyc2_e6MonPoly,
        s3Act_swp_e6MonPoly, h0, h1, hc.2.1, hc.2.2, hc2_1, hc2_2, hsw.2.1, hsw.2.2, hcs.2.1,
        hcs.2.2, hc2s.2.1, hc2s.2.2]
      ring
    rw [hexp]
    have hcases : (a = 2 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨
        (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 0 ∧ b = 0 ∧ c = 2) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have : (e6MonPoly K (2, 0, 0) - e6MonPoly K (2, 0, 0)) * e6Gen8 s t 1 * e6Gen8 s t 2 +
          (e6MonPoly K (0, 2, 0) - e6MonPoly K (0, 2, 0)) * e6Gen8 s t 2 * e6Gen8 s t 0 +
          (e6MonPoly K (0, 0, 2) - e6MonPoly K (0, 0, 2)) * e6Gen8 s t 0 * e6Gen8 s t 1 =
            0 := by
        ring
      rw [this]; exact Submodule.zero_mem _
    · convert hA3 using 1; simp only [altForm_three, e6MonPoly_apply]; ring
    · convert Submodule.neg_mem S4 hA3 using 1
      simp only [altForm_three, e6MonPoly_apply]; ring
    · convert hA2 using 1; simp only [altForm_two, e6MonPoly_apply]; ring
    · have : (e6MonPoly K (0, 1, 1) - e6MonPoly K (0, 1, 1)) * e6Gen8 s t 1 * e6Gen8 s t 2 +
          (e6MonPoly K (1, 0, 1) - e6MonPoly K (1, 0, 1)) * e6Gen8 s t 2 * e6Gen8 s t 0 +
          (e6MonPoly K (1, 1, 0) - e6MonPoly K (1, 1, 0)) * e6Gen8 s t 0 * e6Gen8 s t 1 =
            0 := by
        ring
      rw [this]; exact Submodule.zero_mem _
    · convert Submodule.neg_mem S4 hA2 using 1
      simp only [altForm_two, e6MonPoly_apply]; ring
  have hdeg : (eval18Mon2 m).1 + (eval18Mon2 m).2.1 + (eval18Mon2 m).2.2 = 2 := eval18Mon2_deg m
  rcases hmon : eval18Mon2 m with ⟨a, b, c⟩
  rw [hmon] at hdeg
  dsimp only at hdeg
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact hbase_diag a b c hdeg
  · change projAlt K (e6MonPoly K (a, b, c) * e6Gen8 s t 0 * e6Gen8 s t 1) ∈ S4
    rw [← projAlt_s3Act_cyc, s3Act_mul_poly, s3Act_mul_poly, s3Act_cyc_e6MonPoly, hc.1, hc.2.1]
    exact hbase_off c a b (by omega)
  · change projAlt K (e6MonPoly K (a, b, c) * e6Gen8 s t 0 * e6Gen8 s t 2) ∈ S4
    rw [← projAlt_s3Act_cyc, ← projAlt_s3Act_cyc, s3Act_mul_poly, s3Act_mul_poly, s3Act_mul_poly,
      s3Act_mul_poly, s3Act_cyc_e6MonPoly, s3Act_cyc_e6MonPoly, hc.1, hc.2.1, hc.2.2, hc.1]
    have hcomm : e6MonPoly K (b, c, a) * e6Gen8 s t 2 * e6Gen8 s t 1 =
        e6MonPoly K (b, c, a) * e6Gen8 s t 1 * e6Gen8 s t 2 := by ring
    rw [hcomm]; exact hbase_off b c a (by omega)
  · change projAlt K (e6MonPoly K (a, b, c) * e6Gen8 s t 1 * e6Gen8 s t 0) ∈ S4
    rw [← projAlt_s3Act_cyc, s3Act_mul_poly, s3Act_mul_poly, s3Act_cyc_e6MonPoly, hc.2.1, hc.1]
    have hcomm : e6MonPoly K (c, a, b) * e6Gen8 s t 2 * e6Gen8 s t 1 =
        e6MonPoly K (c, a, b) * e6Gen8 s t 1 * e6Gen8 s t 2 := by ring
    rw [hcomm]; exact hbase_off c a b (by omega)
  · change projAlt K (e6MonPoly K (a, b, c) * e6Gen8 s t 1 * e6Gen8 s t 1) ∈ S4
    rw [← projAlt_s3Act_cyc, ← projAlt_s3Act_cyc, s3Act_mul_poly, s3Act_mul_poly, s3Act_mul_poly,
      s3Act_mul_poly, s3Act_cyc_e6MonPoly, s3Act_cyc_e6MonPoly, hc.2.1, hc.2.2]
    exact hbase_diag b c a (by omega)
  · exact hbase_off a b c hdeg
  · change projAlt K (e6MonPoly K (a, b, c) * e6Gen8 s t 2 * e6Gen8 s t 0) ∈ S4
    rw [← projAlt_s3Act_cyc, ← projAlt_s3Act_cyc, s3Act_mul_poly, s3Act_mul_poly, s3Act_mul_poly,
      s3Act_mul_poly, s3Act_cyc_e6MonPoly, s3Act_cyc_e6MonPoly, hc.2.2, hc.1, hc.2.1]
    exact hbase_off b c a (by omega)
  · change projAlt K (e6MonPoly K (a, b, c) * e6Gen8 s t 2 * e6Gen8 s t 1) ∈ S4
    have hcomm : e6MonPoly K (a, b, c) * e6Gen8 s t 2 * e6Gen8 s t 1 =
        e6MonPoly K (a, b, c) * e6Gen8 s t 1 * e6Gen8 s t 2 := by ring
    rw [hcomm]; exact hbase_off a b c hdeg
  · change projAlt K (e6MonPoly K (a, b, c) * e6Gen8 s t 2 * e6Gen8 s t 2) ∈ S4
    rw [← projAlt_s3Act_cyc, s3Act_mul_poly, s3Act_mul_poly, s3Act_cyc_e6MonPoly, hc.2.2]
    exact hbase_diag c a b (by omega)

private lemma s3Act_e6LinearForm {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (π : Equiv.Perm (Fin 3)) (L : Fin 3 → E6Int) :
    s3Act π (e6LinearForm hs ht L) = e6LinearForm hs ht (s3VecAction π⁻¹ L) := by
  have hsum :
      e6LinearForm hs ht L = ∑ i : Fin 3, C (e6Lift hs ht (L i)) * X i := by
    rw [e6LinearForm_def, Fin.sum_univ_three]
  have hsum' :
      e6LinearForm hs ht (s3VecAction π⁻¹ L) =
        ∑ j : Fin 3, C (e6Lift hs ht (L (π⁻¹ j))) * X j := by
    rw [e6LinearForm_def, Fin.sum_univ_three]; rfl
  rw [hsum, hsum', s3Act_apply, map_sum]
  simp only [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  refine Fintype.sum_equiv π _ _ fun i ↦ ?_
  simp

private lemma s3Act_cyc_e6LineProd {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    s3Act cycPerm (e6LineProd hs ht) = e6LineProd hs ht := by
  rw [e6LineProd_def, s3Act_apply, map_prod]
  have hfac (k : Fin 18) :
      MvPolynomial.rename cycPerm (e6UniqueLine hs ht k) =
        e6UniqueLine hs ht (lineRenameCyc k) := by
    rw [← s3Act_apply, e6UniqueLine_def, e6UniqueLine_def]
    exact (s3Act_e6LinearForm hs ht cycPerm (e6UniqueLineRaw k)).trans
      (by rw [lineRenameCyc_spec k])
  simp_rw [hfac]
  exact Fintype.prod_bijective lineRenameCyc lineRenameCyc_bijective _ _ fun _ ↦ rfl

private lemma s3Act_swp_e6LineProd {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    s3Act swap02Perm (e6LineProd hs ht) = -e6LineProd hs ht := by
  rw [e6LineProd_def, s3Act_apply, map_prod]
  have hfac (k : Fin 18) :
      MvPolynomial.rename swap02Perm (e6UniqueLine hs ht k) =
        C (e6Lift hs ht (lineRenameSwpScalar k)) * e6UniqueLine hs ht (lineRenameSwp k) := by
    rw [← s3Act_apply, e6UniqueLine_def, e6UniqueLine_def]
    refine (s3Act_e6LinearForm hs ht swap02Perm (e6UniqueLineRaw k)).trans ?_
    rw [lineRenameSwp_spec k, e6LinearForm_def, e6LinearForm_def]
    simp only [map_mul]
    ring
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod, prod_lineRenameSwpScalar, map_neg, map_one,
    map_neg, map_one, neg_one_mul]
  congr 1
  exact Fintype.prod_bijective lineRenameSwp lineRenameSwp_bijective _ _ fun _ ↦ rfl

private lemma projAlt_e6LineProd {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    projAlt K (e6LineProd hs ht) = (6 : K) • e6LineProd hs ht := by
  have hc := s3Act_cyc_e6LineProd hs ht
  have hsw := s3Act_swp_e6LineProd hs ht
  have hc2 : s3Act (cycPerm * cycPerm) (e6LineProd hs ht) = e6LineProd hs ht := by
    rw [s3Act_mul, hc, hc]
  have hcs : s3Act (cycPerm * swap02Perm) (e6LineProd hs ht) = -e6LineProd hs ht := by
    rw [s3Act_mul, hsw, map_neg, hc]
  have hc2s : s3Act (cycPerm * cycPerm * swap02Perm) (e6LineProd hs ht) = -e6LineProd hs ht := by
    rw [s3Act_mul, hsw, map_neg, hc2]
  rw [projAlt_apply, hc, hc2, hsw, hcs, hc2s, smul_eq_C_mul, map_ofNat]
  ring

/-- The product $F_{E6}$ of the $18$ unique lines of $\mathcal{L}$ does not lie in $I_{E6}^2$. -/
theorem e6LineProd_not_mem_sq {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    e6LineProd hs ht ∉ (e6Ideal hs ht) ^ 2 := by
  intro hmem
  have hspan := mem_e6Ideal_sq_deg18_span hs ht (isHomogeneous_e6LineProd hs ht) hmem
  have halt_mem :
      projAlt K (e6LineProd hs ht) ∈
        Submodule.span K (Set.range fun k : Fin 4 ↦ altForm hs ht k.castSucc) := by
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hspan
    rintro _ ⟨⟨m, i, j⟩, rfl⟩
    exact projAlt_mon2_g_mul_g_mem_span hs ht m i j
  rw [projAlt_e6LineProd hs ht, Submodule.mem_span_range_iff_exists_fun] at halt_mem
  rcases halt_mem with ⟨c, hc⟩
  rcases exists_alt5_det_ne_zero hs ht with ⟨pts, hdet⟩
  have hli : LinearIndependent K (altForm hs ht) := by
    refine linearIndependent_of_eval_det_ne_zero (fun i ↦ liftVec hs ht (pts i))
      (altForm hs ht) ?_
    have heq :
        (Matrix.of fun i k ↦ eval (liftVec hs ht (pts i)) (altForm hs ht k)) =
          Matrix.of fun i (k : Fin 5) ↦ e6Lift hs ht (evalA5E6 k (pts i)) := by
      ext i k
      exact eval_altForm_liftVec hs ht k (pts i)
    rwa [heq]
  let w : Fin 5 → K := Fin.snoc c (-6)
  have hlast : w (Fin.last 4) = -6 := Fin.snoc_last (α := fun _ ↦ K) (-6) c
  have hsum : ∑ k : Fin 5, w k • altForm hs ht k = 0 := by
    rw [Fin.sum_univ_castSucc]
    have hA4 : altForm hs ht (Fin.last 4) = e6LineProd hs ht := rfl
    simp only [w, Fin.snoc_castSucc, hA4, hc, neg_smul, add_neg_cancel, Fin.snoc_last]
  have hzero := Fintype.linearIndependent_iff.mp hli w hsum (Fin.last 4)
  rw [hlast] at hzero
  have hne : (-6 : K) ≠ 0 := by norm_num
  exact hne hzero

/-- Failure of symbolic-power containment for the Elliptified Böröczky ideal:
$I_{E6}^{(3)} \not\subseteq I_{E6}^2$ over every characteristic-zero field $K$ containing roots of
$s^3 + 2 = 0$ and $t^2 + t + 1 = 0$. -/
theorem e6Ideal_minimalSymbolicPow_three_not_le_sq {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    ¬ (e6Ideal hs ht).minimalSymbolicPow 3 ≤ (e6Ideal hs ht) ^ 2 :=
  fun hle ↦ e6LineProd_not_mem_sq hs ht (hle (e6LineProd_mem_minimalSymbolicPow_three hs ht))

/-! ### 3. Concrete instantiations over $\mathbb{Q}(s, t)$ and $\mathbb{C}$ -/

/-- Over the concrete number field `E6Subfield` $= \mathbb{Q}(s, t)$, the product of the $18$
unique lines of $\mathcal{L}$ lies in $I_{E6}^{(3)} \setminus I_{E6}^2$. -/
theorem e6LineProd_sub_not_mem_sq :
    e6LineProd sSub_rel tSub_rel ∉ (e6Ideal sSub_rel tSub_rel) ^ 2 :=
  e6LineProd_not_mem_sq sSub_rel tSub_rel

/-- Over $\mathbb{Q}(s, t)$, the Elliptified Böröczky ideal fails $I_{E6}^{(3)} \subseteq I_{E6}^2$.
-/
theorem e6Ideal_sub_minimalSymbolicPow_three_not_le_sq :
    ¬ (e6Ideal sSub_rel tSub_rel).minimalSymbolicPow 3 ≤ (e6Ideal sSub_rel tSub_rel) ^ 2 :=
  e6Ideal_minimalSymbolicPow_three_not_le_sq sSub_rel tSub_rel

/-- Over $\mathbb{C}$, the product of the $18$ unique lines of $\mathcal{L}$ lies in
$I_{E6}^{(3)} \setminus I_{E6}^2$. -/
theorem e6LineProd_complex_not_mem_sq :
    e6LineProd sComplex_rel tComplex_rel ∉ (e6Ideal sComplex_rel tComplex_rel) ^ 2 :=
  e6LineProd_not_mem_sq sComplex_rel tComplex_rel

/-- Over $\mathbb{C}$, the Elliptified Böröczky ideal fails $I_{E6}^{(3)} \subseteq I_{E6}^2$. -/
theorem e6Ideal_complex_minimalSymbolicPow_three_not_le_sq :
    ¬ (e6Ideal sComplex_rel tComplex_rel).minimalSymbolicPow 3 ≤
      (e6Ideal sComplex_rel tComplex_rel) ^ 2 :=
  e6Ideal_minimalSymbolicPow_three_not_le_sq sComplex_rel tComplex_rel

end Papers.arxiv_2510_17029
