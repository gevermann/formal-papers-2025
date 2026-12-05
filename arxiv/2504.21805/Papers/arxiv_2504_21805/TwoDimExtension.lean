module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Shujun Zhao, "On a
   Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function",
   arXiv:2504.21805, https://arxiv.org/abs/2504.21805. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21805.AbsoluteIrred

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AubryPerret
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection

/-!
# Two-Dimensional Zero-Sum Extensions via Aubry–Perret and Affine Bézout

This module formalizes Theorem 3.4 (`\label{T3.2}` in `main.tex`)
from Xiang-dong Hou and Shujun Zhao, *"On a Conjecture About the Sum-Freedom of the Binary
Multiplicative Inverse Function"* (`arXiv:2504.21805`):

For any finite characteristic-$2$ field $K$ of $\mathbb{F}_2$-dimension $n \ge 4l + 7$ ($l \ge 1$)
and any basis $u_0, \dots, u_{l-1}$ of an $l$-dimensional non zero-sum $\mathbb{F}_2$-subspace of
$K$, combining the absolute irreducibility of $F_{2, l}$ (`fklPoly_isAbsolutelyIrreducible`),
the Aubry–Perret singular plane curve point-count bound
(`MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_sq_mul_sqrt`), and affine Bézout's
intersection bound (`MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le`) yields a point
$y \in K^2$ on $F_{2, l}(y) = 0$ with $\Delta(y_0, y_1, u_0, \dots, u_{l-1}) \ne 0$, extending
$u_0, \dots, u_{l-1}$ to a basis of an $(l + 2)$-dimensional zero-sum subspace of $K$.

## Main declarations

* `Papers.arxiv_2504_21805.theorem_3_4`
* `Papers.arxiv_2504_21805.theorem_3_4_subspace`

## Source correspondence

* `main.tex` (`arXiv:2504.21805`):
  * Section 3, eqs. `\eqref{3.9}`–`\eqref{3.10}` and Theorem 3.4:
    `theorem_3_4`, `theorem_3_4_subspace`.

## Formalization Notes

None.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2504_21805

private lemma aubryPerret_bezout_pos_gap {l n : ℕ} (hl : 1 ≤ l) (hn : 4 * l + 7 ≤ n) :
    (9 : ℝ) * (2 ^ (2 * l) : ℝ) * Real.sqrt ((2 ^ n : ℕ) : ℝ) +
        (9 : ℝ) * (2 ^ (2 * l) : ℝ) <
      ((2 ^ n : ℕ) : ℝ) := by
  set A : ℕ := 2 ^ (2 * l)
  set q : ℕ := 2 ^ n
  have hA4_nat : 4 ≤ A := by
    change 2 ^ 2 ≤ 2 ^ (2 * l)
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hq_nat : 128 * A ^ 2 ≤ q := by
    have hpow : 128 * A ^ 2 = 2 ^ (4 * l + 7) := by
      dsimp only [A]
      rw [← pow_mul, show 128 = 2 ^ 7 by decide, ← pow_add]
      congr 1
      omega
    rw [hpow]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hA4 : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA4_nat
  have hq_ge : (128 : ℝ) * (A : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast hq_nat
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hX_pos : (0 : ℝ) < (q : ℝ) - 9 * (A : ℝ) := by nlinarith
  have hsqrt_nonneg : (0 : ℝ) ≤ 9 * (A : ℝ) * Real.sqrt (q : ℝ) := by positivity
  have hsq_lt : (9 * (A : ℝ) * Real.sqrt (q : ℝ)) ^ 2 < ((q : ℝ) - 9 * (A : ℝ)) ^ 2 := by
    have hsq_lhs : (9 * (A : ℝ) * Real.sqrt (q : ℝ)) ^ 2 = 81 * (A : ℝ) ^ 2 * (q : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hq_nonneg]
      ring
    rw [hsq_lhs]
    have h18 : (18 : ℝ) * (A : ℝ) * (q : ℝ) ≤ 5 * (A : ℝ) ^ 2 * (q : ℝ) := by nlinarith
    have hq2 : (128 : ℝ) * (A : ℝ) ^ 2 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have hA2_q_pos : (0 : ℝ) < (A : ℝ) ^ 2 * (q : ℝ) := by nlinarith
    linarith [show ((q : ℝ) - 9 * (A : ℝ)) ^ 2 =
        (q : ℝ) ^ 2 - 18 * (A : ℝ) * (q : ℝ) + 81 * (A : ℝ) ^ 2 by ring,
      show (0 : ℝ) ≤ 81 * (A : ℝ) ^ 2 by positivity]
  have hlt : 9 * (A : ℝ) * Real.sqrt (q : ℝ) < (q : ℝ) - 9 * (A : ℝ) := by
    by_contra! hle
    have : ((q : ℝ) - 9 * (A : ℝ)) ^ 2 ≤ (9 * (A : ℝ) * Real.sqrt (q : ℝ)) ^ 2 := by
      nlinarith
    linarith
  have hA_cast : ((2 ^ (2 * l) : ℕ) : ℝ) = (2 ^ (2 * l) : ℝ) := by push_cast; rfl
  change 9 * (2 ^ (2 * l) : ℝ) * Real.sqrt (q : ℝ) + 9 * (2 ^ (2 * l) : ℝ) < (q : ℝ)
  rw [← hA_cast]
  linarith

/-- **Theorem 3.4**: let $l \ge 1$ and $u_0, \dots, u_{l-1} \in K$ be a basis
of an $l$-dimensional non zero-sum $\mathbb{F}_2$-subspace of a finite characteristic-$2$ field
$K$ with $\dim_{\mathbb{F}_2} K \ge 4l + 7$. Then there exists $y \in K^2$ extending $u$ to an
$\mathbb{F}_2$-linearly independent tuple $(y, u)$ spanning an $(l + 2)$-dimensional zero-sum
subspace of $K$. -/
theorem theorem_3_4 {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {l : ℕ} (hl : 1 ≤ l)
    (hn : 4 * l + 7 ≤ Module.finrank (ZMod 2) K)
    {u : Fin l → K}
    (hu_li : LinearIndependent (ZMod 2) u)
    (hu_nz : ¬ FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range u))) :
    ∃ y : Fin 2 → K,
      LinearIndependent (ZMod 2) (Fin.append y u) ∧
        FiniteField.IsZeroSumSubspace
          (Submodule.span (ZMod 2) (Set.range (Fin.append y u))) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  set F2l : MvPolynomial (Fin 2) K := fklPoly 2 l (by decide) u
  set Δ2l : MvPolynomial (Fin 2) K := deltaSpec 2 l u
  have hF_abs : F2l.IsAbsolutelyIrreducible :=
    fklPoly_isAbsolutelyIrreducible (by decide : 2 ≤ 2) hl hu_li hu_nz
  have hF_deg : F2l.totalDegree = 3 * 2 ^ l := by
    have ht := (totalDegree_fklPoly (by decide : 1 ≤ 2) hl hu_li hu_nz).2
    change F2l.totalDegree = 2 ^ (2 + l) - 2 ^ l at ht
    rw [ht, pow_add]
    norm_num
    omega
  have hΔ_deg : Δ2l.totalDegree = 3 * 2 ^ l := by
    have ht := (totalDegree_deltaSpec 2 l hu_li).2
    change Δ2l.totalDegree = 2 ^ (2 + l) - 2 ^ l at ht
    rw [ht, pow_add]
    norm_num
    omega
  have hrel : _root_.IsRelPrime F2l Δ2l :=
    isRelPrime_fklPoly_deltaSpec (by decide : 1 ≤ 2) l hu_li
  have hcardK : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K),
      Nat.card_zmod]
  let SF : Finset (Fin 2 → K) := Finset.univ.filter fun y ↦ eval y F2l = 0
  let SI : Finset (Fin 2 → K) := Finset.univ.filter fun y ↦ eval y F2l = 0 ∧ eval y Δ2l = 0
  have hSI_sub : SI ⊆ SF := fun y hy ↦ by
    simp only [SF, SI, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.1
  have hSF_card : SF.card = affineHypersurfaceCard K F2l := by
    rw [affineHypersurfaceCard_eq_natCard K F2l, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hSI_card : SI.card =
      Nat.card {x : Fin 2 → K // aeval x F2l = 0 ∧ aeval x Δ2l = 0} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have hAP := abs_affineHypersurfaceCard_sub_card_le_sq_mul_sqrt (F := K) hF_abs
  have hBez : SI.card ≤ 9 * 2 ^ (2 * l) := by
    rw [hSI_card]
    refine (IsRelPrime.natCard_commonAffineZeros_le K hrel).trans (le_of_eq ?_)
    rw [hF_deg, hΔ_deg]
    have hpow2 : 2 ^ l * 2 ^ l = 2 ^ (2 * l) := by
      rw [← pow_add, two_mul]
    calc
      3 * 2 ^ l * (3 * 2 ^ l) = 9 * (2 ^ l * 2 ^ l) := by ring
      _ = 9 * 2 ^ (2 * l) := by rw [hpow2]
  have hF_sq : (F2l.totalDegree : ℝ) ^ 2 = (9 : ℝ) * (2 ^ (2 * l) : ℝ) := by
    rw [hF_deg]
    push_cast
    have h2 : ((2 : ℝ) ^ l) ^ 2 = (2 : ℝ) ^ (2 * l) := by
      rw [← pow_mul, mul_comm]
    calc
      (3 * (2 : ℝ) ^ l) ^ 2 = 9 * ((2 : ℝ) ^ l) ^ 2 := by ring
      _ = 9 * (2 : ℝ) ^ (2 * l) := by rw [h2]
  have hSF_lower :
      (Fintype.card K : ℝ) - (9 : ℝ) * (2 ^ (2 * l) : ℝ) * Real.sqrt (Fintype.card K : ℝ) ≤
        (SF.card : ℝ) := by
    rw [← hSF_card] at hAP
    have hneg := (abs_le.mp hAP).1
    rw [hF_sq] at hneg
    linarith
  have hSI_upper : (SI.card : ℝ) ≤ (9 : ℝ) * (2 ^ (2 * l) : ℝ) := by
    have hBezR : (SI.card : ℝ) ≤ ((9 * 2 ^ (2 * l) : ℕ) : ℝ) := by exact_mod_cast hBez
    push_cast at hBezR
    exact hBezR
  have hgap := aubryPerret_bezout_pos_gap hl hn
  rw [← hcardK] at hgap
  have hSI_lt_SF : SI.card < SF.card := by
    have hltR : (SI.card : ℝ) < (SF.card : ℝ) := by linarith
    exact Nat.cast_lt.mp hltR
  have hdiff_ne : (SF \ SI).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff_of_subset hSI_sub]
    omega
  obtain ⟨y, hy⟩ := hdiff_ne
  simp only [Finset.mem_sdiff, SF, SI, Finset.mem_filter, Finset.mem_univ, true_and,
    not_and] at hy
  have hy_F : eval y F2l = 0 := hy.1
  have hy_Δ : eval y Δ2l ≠ 0 := hy.2 hy.1
  have hyu_li : LinearIndependent (ZMod 2) (Fin.append y u) := by
    refine (linearIndependent_iff_aeval_mooreDelta_ne_zero (Fin.append y u)).mpr ?_
    rw [← eval_specAlgHom 2 l u y (mooreDelta (2 + l)), ← deltaSpec_def 2 l u]
    exact hy_Δ
  exact ⟨y, hyu_li, (eval_fklPoly_eq_zero_iff (by decide : 1 ≤ 2) hyu_li).mp hy_F⟩

/-- Subspace form of Theorem 3.4: under the hypotheses of `theorem_3_4`,
$\mathrm{span}_{\mathbb{F}_2}(u_0, \dots, u_{l-1})$ extends to an $(l + 2)$-dimensional zero-sum
subspace of $K$. -/
theorem theorem_3_4_subspace {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {l : ℕ} (hl : 1 ≤ l)
    (hn : 4 * l + 7 ≤ Module.finrank (ZMod 2) K)
    {u : Fin l → K}
    (hu_li : LinearIndependent (ZMod 2) u)
    (hu_nz : ¬ FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range u))) :
    ∃ E : Submodule (ZMod 2) K,
      Submodule.span (ZMod 2) (Set.range u) ≤ E ∧
        Module.finrank (ZMod 2) E = l + 2 ∧
        FiniteField.IsZeroSumSubspace E := by
  obtain ⟨y, hyu_li, hyu_zero⟩ := theorem_3_4 hl hn hu_li hu_nz
  refine ⟨Submodule.span (ZMod 2) (Set.range (Fin.append y u)), ?_, ?_, hyu_zero⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Fin.natAdd 2 i, by simp⟩
  · rw [finrank_span_eq_card hyu_li, Fintype.card_fin]
    omega

end Papers.arxiv_2504_21805
