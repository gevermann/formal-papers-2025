module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "Diophantine approximation of
   multiple zeta-star values", arXiv:2503.23286, https://arxiv.org/abs/2503.23286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23286.TailEstimates
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Convergent Zero-One Law for Multiple Zeta-Star Values

This module formalizes, under standard Lean axioms, real-exponent multiple zeta-star series and
tail sums, the Diophantine approximation sets $\mathcal{U}_{k_1,\dots,k_r}(f)$,
$\mathcal{V}_r(f)$, $F_f$, and $B_f$, Conjecture `\label{con}`, Lemma `\label{mone}`, and the
convergent part `(i)` of Theorems `\label{01}` and `\label{eq01}` (with $m(B_f) = 0$) from
Sections 1 and 4 of Jiangtao Li, *Diophantine approximation of multiple zeta-star values*
(`Diophantine_approximation_of_multiple_zeta-star_values.tex`,
`arXiv:2503.23286`).

## Main declarations

- `Papers.arxiv_2503_23286.zetaStarAppendReal`,
  `Papers.arxiv_2503_23286.unsignedZetaStarFromAppendReal`,
  `Papers.arxiv_2503_23286.zetaStarAppendReal_sub_multipleZetaStar`,
  `Papers.arxiv_2503_23286.unsignedZetaStarFromAppendReal_strictAnti`,
  `Papers.arxiv_2503_23286.two_rpow_neg_lt_unsignedZetaStarFromAppendReal`: real-exponent
  multiple zeta-star series and tail bounds (`lines 169–175, 706–708`).
- `Papers.arxiv_2503_23286.zetaStarApproximationBall`,
  `Papers.arxiv_2503_23286.zetaStarApproximationLevel`,
  `Papers.arxiv_2503_23286.zetaStarApproximationSet`,
  `Papers.arxiv_2503_23286.zetaStarApproximationSet_eq_biInter_biUnion`,
  `Papers.arxiv_2503_23286.zetaStarApproximationSet_eq_Ici`,
  `Papers.arxiv_2503_23286.dyadicZetaStarApproximationSet`,
  `Papers.arxiv_2503_23286.DyadicZetaStarZeroOneConjecture`: Diophantine approximation sets
  $\mathcal{U}_s(f)$, $\mathcal{V}_r(f)$, $F_f$, $B_f$, and Conjecture `\label{con}`
  (`lines 159–181, 628–638`).
- `Papers.arxiv_2503_23286.summable_mone`,
  `Papers.arxiv_2503_23286.tsum_mone_lt`: Lemma `\label{mone}` (`lines 647–685`).
- `Papers.arxiv_2503_23286.measure_iInter_iUnion_zetaStarApproximationLevel_eq_zero`,
  `Papers.arxiv_2503_23286.measure_zetaStarApproximationSet_eq_zero`,
  `Papers.arxiv_2503_23286.measure_dyadicZetaStarApproximationSet_eq_zero`: Theorem
  `\label{eq01}`(i), Theorem `\label{01}`(i), and $m(B_f) = 0$ (`lines 164, 175, 642, 686–798`).

## Source correspondence

Corresponds to Section 1 (`lines 159–181`) and Section 4 (`lines 628–798`) of
`Diophantine_approximation_of_multiple_zeta-star_values.tex`.

## Formalization Notes

None for the convergent zero-one law.
-/

public section

namespace Papers.arxiv_2503_23286

open Filter MeasureTheory Set
open scoped Topology ENNReal

private abbrev AntiSeq (r : ℕ) := {n : Fin r → ℕ // Antitone n}

section RealExponentSeries

/-- Real-exponent multiple zeta-star series $\zeta^\star(k_1, \dots, k_r, u)$ (`line 707`). -/
noncomputable def zetaStarAppendReal (s : List ℕ) (u : ℝ) : ℝ :=
  ∑' n : {n : Fin (s.length + 1) → ℕ // Antitone n},
    (∏ i : Fin s.length, 1 / ((n.1 i.castSucc + 1 : ℝ) ^ s[i])) *
      (1 / ((n.1 (Fin.last s.length) + 1 : ℝ) ^ u))

/-- Explicit series definition of `zetaStarAppendReal`. -/
theorem zetaStarAppendReal_def (s : List ℕ) (u : ℝ) :
    zetaStarAppendReal s u = ∑' n : {n : Fin (s.length + 1) → ℕ // Antitone n},
      (∏ i : Fin s.length, 1 / ((n.1 i.castSucc + 1 : ℝ) ^ s[i])) *
        (1 / ((n.1 (Fin.last s.length) + 1 : ℝ) ^ u)) := by rfl

/-- Real-exponent shifted multiple zeta-star tail series (`lines 162, 630`). -/
noncomputable def unsignedZetaStarFromAppendReal (m : ℕ) (s : List ℕ) (u : ℝ) : ℝ :=
  ∑' n : {n : Fin (s.length + 1) → ℕ // Antitone n},
    (∏ i : Fin s.length, 1 / (((n.1 i.castSucc + m : ℕ) : ℝ) ^ s[i])) *
      (1 / (((n.1 (Fin.last s.length) + m : ℕ) : ℝ) ^ u))

/-- Explicit series definition of `unsignedZetaStarFromAppendReal`. -/
theorem unsignedZetaStarFromAppendReal_def (m : ℕ) (s : List ℕ) (u : ℝ) :
    unsignedZetaStarFromAppendReal m s u = ∑' n : {n : Fin (s.length + 1) → ℕ // Antitone n},
      (∏ i : Fin s.length, 1 / (((n.1 i.castSucc + m : ℕ) : ℝ) ^ s[i])) *
        (1 / (((n.1 (Fin.last s.length) + m : ℕ) : ℝ) ^ u)) := by rfl

/-- At lower endpoint $m = 1$, `unsignedZetaStarFromAppendReal` equals `zetaStarAppendReal`. -/
@[simp]
theorem unsignedZetaStarFromAppendReal_one (s : List ℕ) (u : ℝ) :
    unsignedZetaStarFromAppendReal 1 s u = zetaStarAppendReal s u := by
  rw [unsignedZetaStarFromAppendReal_def, zetaStarAppendReal_def]
  exact tsum_congr fun _ ↦ by push_cast; rfl

private lemma unsignedZetaStarFrom_eq_ofFn' {m r : ℕ} {s : List ℕ} (hlen : s.length = r) :
    MultipleZeta.unsignedZetaStarFrom m s = ∑' n : AntiSeq r, ∏ i : Fin r,
      1 / (((n.1 i + m : ℕ) : ℝ) ^ (s[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm))) := by
  subst hlen; rfl

private lemma summable_unsignedZetaStarFrom_length {m r : ℕ} (hm : 1 ≤ m) {s : List ℕ}
    (hs : IsAdmissibleIndex s) (hlen : s.length = r) :
    Summable (fun n : AntiSeq r ↦ ∏ i : Fin r,
      1 / (((n.1 i + m : ℕ) : ℝ) ^ (s[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)))) := by
  subst hlen
  exact MultipleZeta.summable_unsignedZetaStarFrom hm (fun _ hc ↦ hs.one_le_mem hc) hs.two_le_head

private lemma append_singleton_term_eq (m : ℕ) (s : List ℕ) (k : ℕ)
    (hlen : (s ++ [k]).length = s.length + 1) (n : AntiSeq (s.length + 1)) :
    (∏ i : Fin (s.length + 1),
        1 / (((n.1 i + m : ℕ) : ℝ) ^ ((s ++ [k])[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)))) =
      (∏ i : Fin s.length, 1 / (((n.1 i.castSucc + m : ℕ) : ℝ) ^ s[i])) *
        (1 / (((n.1 (Fin.last s.length) + m : ℕ) : ℝ) ^ (k : ℝ))) := by
  rw [Fin.prod_univ_castSucc, Real.rpow_natCast]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_) ?_
  · simp [Fin.val_castSucc, List.getElem_append_left i.2]
  · simp [Fin.val_last, show (s ++ [k])[s.length]'(by omega) = k by
      rw [List.getElem_append_right le_rfl]; simp]

/-- At integer exponent $k \in \mathbb{N}$, `unsignedZetaStarFromAppendReal` specializes to
`MultipleZeta.unsignedZetaStarFrom m (s ++ [k])`. -/
@[simp]
theorem unsignedZetaStarFromAppendReal_natCast (m : ℕ) (s : List ℕ) (k : ℕ) :
    unsignedZetaStarFromAppendReal m s (k : ℝ) =
      MultipleZeta.unsignedZetaStarFrom m (s ++ [k]) := by
  have hlen : (s ++ [k]).length = s.length + 1 := List.length_append
  rw [unsignedZetaStarFrom_eq_ofFn' hlen, unsignedZetaStarFromAppendReal_def]
  exact tsum_congr fun n ↦ (append_singleton_term_eq m s k hlen n).symm

/-- At integer exponent $k \in \mathbb{N}$, `zetaStarAppendReal` specializes to
`MultipleZeta.multipleZetaStar (s ++ [k])`. -/
@[simp]
theorem zetaStarAppendReal_natCast (s : List ℕ) (k : ℕ) :
    zetaStarAppendReal s (k : ℝ) = MultipleZeta.multipleZetaStar (s ++ [k]) := by
  rw [← unsignedZetaStarFromAppendReal_one, unsignedZetaStarFromAppendReal_natCast,
    MultipleZeta.unsignedZetaStarFrom_one]

/-- Summability of `unsignedZetaStarFromAppendReal m s u` for $m \ge 1, s \in \mathcal{S},
u \ge 1$. -/
theorem summable_unsignedZetaStarFromAppendReal {m : ℕ} (hm : 1 ≤ m) {s : List ℕ}
    (hs : IsAdmissibleIndex s) {u : ℝ} (hu : 1 ≤ u) :
    Summable (fun n : {n : Fin (s.length + 1) → ℕ // Antitone n} ↦
      (∏ i : Fin s.length, 1 / (((n.1 i.castSucc + m : ℕ) : ℝ) ^ s[i])) *
        (1 / (((n.1 (Fin.last s.length) + m : ℕ) : ℝ) ^ u))) := by
  have hlen : (s ++ [1]).length = s.length + 1 := List.length_append
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_unsignedZetaStarFrom_length hm (hs.append_singleton le_rfl) hlen).congr
      (append_singleton_term_eq m s 1 hlen))
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega)) (by simpa using hu)))
    (Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- Summability of `zetaStarAppendReal s u` for $s \in \mathcal{S}$ and $u \ge 1$. -/
theorem summable_zetaStarAppendReal {s : List ℕ} (hs : IsAdmissibleIndex s) {u : ℝ} (hu : 1 ≤ u) :
    Summable (fun n : {n : Fin (s.length + 1) → ℕ // Antitone n} ↦
      (∏ i : Fin s.length, 1 / ((n.1 i.castSucc + 1 : ℝ) ^ s[i])) *
        (1 / ((n.1 (Fin.last s.length) + 1 : ℝ) ^ u))) :=
  (summable_unsignedZetaStarFromAppendReal le_rfl hs hu).congr fun _ ↦ by push_cast; rfl

/-- Strict positivity of `unsignedZetaStarFromAppendReal 2 s u` for $s \in \mathcal{S}$. -/
theorem unsignedZetaStarFromAppendReal_pos {s : List ℕ} (hs : IsAdmissibleIndex s) {u : ℝ}
    (hu : 1 ≤ u) : 0 < unsignedZetaStarFromAppendReal 2 s u := by
  rw [unsignedZetaStarFromAppendReal_def]
  exact lt_of_lt_of_le (mul_pos (Finset.prod_pos fun _ _ ↦ by positivity) (by positivity))
    ((summable_unsignedZetaStarFromAppendReal (m := 2) (by decide) hs hu).le_tsum
      ⟨fun _ ↦ 0, antitone_const⟩
      fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity))

private def antitoneSnocEquiv' (r : ℕ) :
    AntiSeq (r + 1) ≃ AntiSeq r ⊕ AntiSeq (r + 1) where
  toFun n := if _ : n.1 (Fin.last r) = 0 then
      Sum.inl ⟨fun i ↦ n.1 i.castSucc, fun _ _ hij ↦ n.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩
    else Sum.inr ⟨fun i ↦ n.1 i - 1, fun _ _ hij ↦ Nat.sub_le_sub_right (n.2 hij) 1⟩
  invFun
    | Sum.inl m => ⟨fun i ↦ if h : i = Fin.last r then 0 else m.1 (i.castPred h), fun i j hij ↦ by
        by_cases hj : j = Fin.last r
        · simp [hj]
        · simp only [show i ≠ Fin.last r from fun h ↦ hj (le_antisymm (Fin.le_last j) (h ▸ hij)),
            hj, ↓reduceDIte]
          exact m.2 (Fin.le_def.mpr hij)⟩
    | Sum.inr m => ⟨fun i ↦ m.1 i + 1, fun _ _ hij ↦ Nat.add_le_add_right (m.2 hij) 1⟩
  left_inv n := by
    dsimp only; by_cases h : n.1 (Fin.last r) = 0
    · rw [dite_eq_left_of_eq_true (eq_true h)]; exact Subtype.ext (funext fun i ↦ by
        dsimp only; split_ifs with hi
        · exact (hi ▸ h).symm
        · exact congrArg n.1 (Fin.castSucc_castPred i hi))
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      refine Subtype.ext (funext fun i ↦ Nat.sub_add_cancel ?_)
      have := n.2 (Fin.le_last i); omega
  right_inv
    | Sum.inl _ => by
      dsimp only; simp only [↓reduceDIte]
      exact congrArg Sum.inl (Subtype.ext (funext fun i ↦ by simp [Fin.castSucc_ne_last i]))
    | Sum.inr _ => by
      dsimp only; rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero _))]
      exact congrArg Sum.inr (Subtype.ext (funext fun _ ↦ Nat.add_sub_cancel _ 1))

/-- Real-exponent tail identity (`lines 170, 707`):
$\zeta^\star(s, u) - \zeta^\star(s) = \mathrm{unsignedZetaStarFromAppendReal}\ 2\ s\ u$. -/
theorem zetaStarAppendReal_sub_multipleZetaStar {s : List ℕ} (hs : IsAdmissibleIndex s) {u : ℝ}
    (hu : 1 ≤ u) :
    zetaStarAppendReal s u - MultipleZeta.multipleZetaStar s =
      unsignedZetaStarFromAppendReal 2 s u := by
  let g : AntiSeq (s.length + 1) → ℝ := fun n ↦
    (∏ i : Fin s.length, 1 / ((n.1 i.castSucc + 1 : ℝ) ^ s[i])) *
      (1 / ((n.1 (Fin.last s.length) + 1 : ℝ) ^ u))
  have hg' :=
    (antitoneSnocEquiv' s.length).symm.summable_iff.mpr (summable_zetaStarAppendReal hs hu)
  have hsplit : zetaStarAppendReal s u =
      (∑' m, g ((antitoneSnocEquiv' s.length).symm (Sum.inl m))) +
      (∑' m, g ((antitoneSnocEquiv' s.length).symm (Sum.inr m))) := by
    rw [zetaStarAppendReal_def, ← (antitoneSnocEquiv' s.length).symm.tsum_eq]
    exact Summable.tsum_sum (hg'.comp_injective Sum.inl_injective)
      (hg'.comp_injective Sum.inr_injective)
  have hinl : (∑' m, g ((antitoneSnocEquiv' s.length).symm (Sum.inl m))) =
      MultipleZeta.multipleZetaStar s := by
    rw [MultipleZeta.multipleZetaStar_def]; refine tsum_congr fun m ↦ ?_
    dsimp only [g, antitoneSnocEquiv', Equiv.coe_fn_symm_mk]
    simp only [↓reduceDIte, Nat.cast_zero, zero_add, Real.one_rpow, div_one, mul_one]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.castSucc_ne_last i]
  have hinr : (∑' m, g ((antitoneSnocEquiv' s.length).symm (Sum.inr m))) =
      unsignedZetaStarFromAppendReal 2 s u := by
    rw [unsignedZetaStarFromAppendReal_def]; refine tsum_congr fun m ↦ ?_
    dsimp only [g, antitoneSnocEquiv', Equiv.coe_fn_symm_mk]; push_cast; ring_nf
  rw [hsplit, hinl, hinr]; ring

/-- Additive form of the real-exponent tail identity (`line 707`). -/
theorem multipleZetaStar_add_unsignedZetaStarFromAppendReal {s : List ℕ}
    (hs : IsAdmissibleIndex s) {u : ℝ} (hu : 1 ≤ u) :
    MultipleZeta.multipleZetaStar s + unsignedZetaStarFromAppendReal 2 s u =
      zetaStarAppendReal s u := by
  linarith [zetaStarAppendReal_sub_multipleZetaStar hs hu]

/-- Strict antitonicity of `unsignedZetaStarFromAppendReal 2 s u` in $u \ge 1$. -/
theorem unsignedZetaStarFromAppendReal_strictAnti {s : List ℕ} (hs : IsAdmissibleIndex s)
    {u v : ℝ} (hu : 1 ≤ u) (huv : u < v) :
    unsignedZetaStarFromAppendReal 2 s v < unsignedZetaStarFromAppendReal 2 s u := by
  rw [unsignedZetaStarFromAppendReal_def, unsignedZetaStarFromAppendReal_def]
  let z0 : AntiSeq (s.length + 1) := ⟨fun _ ↦ 0, antitone_const⟩
  have hlt : (∏ i : Fin s.length, 1 / (((z0.1 i.castSucc + 2 : ℕ) : ℝ) ^ s[i])) *
        (1 / (((z0.1 (Fin.last s.length) + 2 : ℕ) : ℝ) ^ v)) <
      (∏ i : Fin s.length, 1 / (((z0.1 i.castSucc + 2 : ℕ) : ℝ) ^ s[i])) *
        (1 / (((z0.1 (Fin.last s.length) + 2 : ℕ) : ℝ) ^ u)) := by
    refine mul_lt_mul_of_pos_left ?_ (Finset.prod_pos fun _ _ ↦ by positivity)
    simpa [z0] using one_div_lt_one_div_of_lt (by positivity)
      (Real.rpow_lt_rpow_of_exponent_lt one_lt_two huv)
  refine (summable_unsignedZetaStarFromAppendReal (m := 2) (by decide) hs
    (hu.trans huv.le)).tsum_lt_tsum (fun n ↦ ?_) hlt
    (summable_unsignedZetaStarFromAppendReal (m := 2) (by decide) hs hu)
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega)) huv.le))
    (Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- Non-strict antitonicity of `unsignedZetaStarFromAppendReal 2 s u` for $1 \le u \le v$. -/
theorem unsignedZetaStarFromAppendReal_le_of_le {s : List ℕ} (hs : IsAdmissibleIndex s)
    {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    unsignedZetaStarFromAppendReal 2 s v ≤ unsignedZetaStarFromAppendReal 2 s u :=
  (eq_or_lt_of_le huv).elim (fun h ↦ h ▸ le_rfl) fun h ↦
    (unsignedZetaStarFromAppendReal_strictAnti hs hu h).le

private lemma prod_one_div_two_pow_getElem :
    ∀ s : List ℕ, (∏ i : Fin s.length, (1 / (2 : ℝ) ^ s[i])) = 1 / (2 : ℝ) ^ s.sum
  | [] => by simp
  | a :: t => by
    change (∏ i : Fin (t.length + 1), 1 / (2 : ℝ) ^ (a :: t)[i.1]) = 1 / (2 : ℝ) ^ (a :: t).sum
    rw [Fin.prod_univ_succ, List.sum_cons, pow_add, ← one_div_mul_one_div]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      ← Fin.getElem_fin, prod_one_div_two_pow_getElem t]

/-- Dyadic lower bound (`line 175`):
$\frac{1}{2^{s_1 + \cdots + s_r + u}} < \mathrm{unsignedZetaStarFromAppendReal}\ 2\ s\ u$. -/
theorem two_rpow_neg_lt_unsignedZetaStarFromAppendReal {s : List ℕ} (hs : IsAdmissibleIndex s)
    {u : ℝ} (hu : 1 ≤ u) :
    1 / (2 : ℝ) ^ ((s.sum : ℝ) + u) < unsignedZetaStarFromAppendReal 2 s u := by
  rw [unsignedZetaStarFromAppendReal_def]
  let g : AntiSeq (s.length + 1) → ℝ := fun n ↦
    (∏ i : Fin s.length, 1 / (((n.1 i.castSucc + 2 : ℕ) : ℝ) ^ s[i])) *
      (1 / (((n.1 (Fin.last s.length) + 2 : ℕ) : ℝ) ^ u))
  have hsum : Summable g := summable_unsignedZetaStarFromAppendReal (m := 2) (by decide) hs hu
  let z0 : AntiSeq (s.length + 1) := ⟨fun _ ↦ 0, antitone_const⟩
  let z1 : AntiSeq (s.length + 1) :=
    ⟨fun i ↦ if i.1 = 0 then 1 else 0, fun _ _ _ ↦ by dsimp only; split_ifs <;> omega⟩
  have hne : z0 ≠ z1 := fun h ↦ by simpa [z0, z1] using congrArg (fun x ↦ x.1 0) h
  have hz0 : g z0 = 1 / (2 : ℝ) ^ ((s.sum : ℝ) + u) := by
    dsimp only [g, z0]; simp only [zero_add, Nat.cast_ofNat]
    rw [prod_one_div_two_pow_getElem, one_div_mul_one_div, Real.rpow_add two_pos,
      Real.rpow_natCast]
  have hz1 : 0 < g z1 := mul_pos (Finset.prod_pos fun _ _ ↦ by positivity) (by positivity)
  have hpair := hsum.sum_le_tsum {z0, z1}
    fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
  rw [Finset.sum_pair hne] at hpair
  change 1 / (2 : ℝ) ^ ((s.sum : ℝ) + u) < ∑' n, g n; linarith

end RealExponentSeries

section ApproximationSets

/-- Elementary approximation neighbourhood $\mathcal{U}_{k_1, \dots, k_r}(f)$ (`line 630`). -/
def zetaStarApproximationBall (f : ℕ → ℝ) (s : List ℕ) : Set ℝ :=
  {x : ℝ | 1 < x ∧
    |x - MultipleZeta.multipleZetaStar s| < unsignedZetaStarFromAppendReal 2 s (f s.length)}

/-- Explicit definition of `zetaStarApproximationBall`. -/
theorem zetaStarApproximationBall_def (f : ℕ → ℝ) (s : List ℕ) :
    zetaStarApproximationBall f s = {x : ℝ | 1 < x ∧
      |x - MultipleZeta.multipleZetaStar s| <
        unsignedZetaStarFromAppendReal 2 s (f s.length)} := by rfl

/-- Membership characterization for `zetaStarApproximationBall`. -/
@[simp]
theorem mem_zetaStarApproximationBall_iff {f : ℕ → ℝ} {s : List ℕ} {x : ℝ} :
    x ∈ zetaStarApproximationBall f s ↔ 1 < x ∧
      |x - MultipleZeta.multipleZetaStar s| <
        unsignedZetaStarFromAppendReal 2 s (f s.length) := by rfl

/-- Depth-$r$ union $\mathcal{V}_r(f) = \bigcup_{s \in \mathcal{S}_r} \mathcal{U}_s(f)$
(`line 632`). -/
def zetaStarApproximationLevel (f : ℕ → ℝ) (r : ℕ) : Set ℝ :=
  ⋃ (s : List ℕ) (_ : IsAdmissibleIndex s ∧ s.length = r), zetaStarApproximationBall f s

/-- Explicit definition of `zetaStarApproximationLevel`. -/
theorem zetaStarApproximationLevel_def (f : ℕ → ℝ) (r : ℕ) :
    zetaStarApproximationLevel f r =
      ⋃ (s : List ℕ) (_ : IsAdmissibleIndex s ∧ s.length = r), zetaStarApproximationBall f s := by
  rfl

/-- Membership characterization for `zetaStarApproximationLevel`. -/
@[simp]
theorem mem_zetaStarApproximationLevel_iff {f : ℕ → ℝ} {r : ℕ} {x : ℝ} :
    x ∈ zetaStarApproximationLevel f r ↔
      ∃ s : List ℕ, (IsAdmissibleIndex s ∧ s.length = r) ∧ x ∈ zetaStarApproximationBall f s := by
  simp only [zetaStarApproximationLevel, mem_iUnion, exists_prop]

/-- At depth $0$, `zetaStarApproximationLevel f 0` is empty. -/
@[simp]
theorem zetaStarApproximationLevel_zero (f : ℕ → ℝ) : zetaStarApproximationLevel f 0 = ∅ := by
  ext x; simp only [mem_zetaStarApproximationLevel_iff, mem_empty_iff_false, iff_false]
  rintro ⟨s, ⟨hs, hlen⟩, _⟩; exact absurd hs.one_le_length (by omega)

/-- Multiple zeta-star Diophantine approximation set $F_f \subseteq (1, +\infty)$
(`lines 160–162`). -/
def zetaStarApproximationSet (f : ℕ → ℝ) : Set ℝ :=
  {α : ℝ | 1 < α ∧ ∃ᶠ r : ℕ in atTop, ∃ s : List ℕ, IsAdmissibleIndex s ∧ s.length = r ∧
    |α - MultipleZeta.multipleZetaStar s| < unsignedZetaStarFromAppendReal 2 s (f r)}

/-- Explicit definition of `zetaStarApproximationSet`. -/
theorem zetaStarApproximationSet_def (f : ℕ → ℝ) :
    zetaStarApproximationSet f = {α : ℝ | 1 < α ∧ ∃ᶠ r : ℕ in atTop, ∃ s : List ℕ,
      IsAdmissibleIndex s ∧ s.length = r ∧
        |α - MultipleZeta.multipleZetaStar s| <
          unsignedZetaStarFromAppendReal 2 s (f r)} := by rfl

/-- Membership characterization for `zetaStarApproximationSet`. -/
@[simp]
theorem mem_zetaStarApproximationSet_iff {f : ℕ → ℝ} {α : ℝ} :
    α ∈ zetaStarApproximationSet f ↔ 1 < α ∧ ∃ᶠ r : ℕ in atTop, ∃ s : List ℕ,
      IsAdmissibleIndex s ∧ s.length = r ∧
        |α - MultipleZeta.multipleZetaStar s| <
          unsignedZetaStarFromAppendReal 2 s (f r) := by rfl

/-- Limsup representation $F_f = \bigcap_{s \ge 1} \bigcup_{r \ge s} \mathcal{V}_r(f)$
(`line 637`). -/
theorem zetaStarApproximationSet_eq_biInter_biUnion (f : ℕ → ℝ) :
    zetaStarApproximationSet f =
      ⋂ (s : ℕ) (_ : 1 ≤ s), ⋃ (r : ℕ) (_ : s ≤ r), zetaStarApproximationLevel f r := by
  ext α; simp only [mem_zetaStarApproximationSet_iff, Filter.frequently_atTop, mem_iInter,
    mem_iUnion, mem_zetaStarApproximationLevel_iff, mem_zetaStarApproximationBall_iff]
  refine ⟨fun ⟨hα, hfreq⟩ s _ ↦ let ⟨r, hrs, k, hk, hlen, hd⟩ := hfreq s
    ⟨r, hrs, k, ⟨hk, hlen⟩, hα, hlen.symm ▸ hd⟩, fun hall ↦ ?_⟩
  rcases hall 1 le_rfl with ⟨_, _, _, _, hα, _⟩
  refine ⟨hα, fun N ↦ ?_⟩
  rcases hall (max 1 N) (le_max_left 1 N) with ⟨r, hr, k, ⟨hk, hlen⟩, _, hd⟩
  exact ⟨r, le_trans (le_max_right 1 N) hr, k, hk, hlen, hlen ▸ hd⟩

/-- Equivalent `max 1 s`-indexed limsup representation of `zetaStarApproximationSet`. -/
theorem zetaStarApproximationSet_eq_iInter_iUnion (f : ℕ → ℝ) :
    zetaStarApproximationSet f = ⋂ s : ℕ, ⋃ r ≥ max 1 s, zetaStarApproximationLevel f r := by
  rw [zetaStarApproximationSet_eq_biInter_biUnion]; ext α; simp only [mem_iInter, mem_iUnion]
  exact ⟨fun h s ↦ h (max 1 s) (le_max_left 1 s),
    fun h s hs ↦ let ⟨r, hr, hm⟩ := h s; ⟨r, max_eq_right hs ▸ hr, hm⟩⟩

/-- Every admissible multiple zeta-star value strictly exceeds $1$. -/
theorem one_lt_multipleZetaStar {s : List ℕ} (hs : IsAdmissibleIndex s) :
    1 < MultipleZeta.multipleZetaStar s := by
  rcases hs with ⟨c, cs, rfl, hc, hcs⟩
  have hle : MultipleZeta.multipleZetaStar [c] ≤ MultipleZeta.multipleZetaStar (c :: cs) := by
    simpa using multipleZetaStar_le_append ⟨c, [], rfl, hc, fun _ h ↦ nomatch h⟩ hcs
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ c)) :=
    (((Real.summable_nat_pow_inv (p := c)).mpr (by omega)).comp_injective
      (add_left_injective 1)).congr fun _ ↦ by simp [one_div]
  have hp := hsum.sum_le_tsum {0, 1} fun _ _ ↦ by positivity
  rw [Finset.sum_pair zero_ne_one] at hp; rw [MultipleZeta.multipleZetaStar_singleton] at hle
  have hpos : (0 : ℝ) < 1 / ((1 + 1 : ℝ) ^ c) := by positivity
  simp only [Nat.cast_zero, zero_add, one_pow, div_one, Nat.cast_one] at hp; linarith

private lemma unsignedZetaStarFrom_append_ge_two_one_lt {w : List ℕ} (hw : IsAdmissibleIndex w)
    {b : ℕ} (hb : 2 ≤ b) :
    MultipleZeta.unsignedZetaStarFrom 2 (w ++ [b, 1]) <
      MultipleZeta.unsignedZetaStarFrom 2 w := by
  have hlen_wb : (w ++ [b, 1]).length = w.length + 2 := by simp
  have hadm_wb : IsAdmissibleIndex (w ++ [b, 1]) := by
    simpa using (hw.append_singleton (k := b) (by omega)).append_singleton (k := 1) le_rfl
  let u21 : List ℕ := [2, 1]
  let F : AntiSeq w.length → ℝ := fun p ↦ ∏ i : Fin w.length, 1 / (((p.1 i + 2 : ℕ) : ℝ) ^ w[i])
  let G : AntiSeq u21.length → ℝ :=
    fun q ↦ ∏ i : Fin u21.length, 1 / (((q.1 i + 2 : ℕ) : ℝ) ^ u21[i])
  have hF_sum : Summable F := summable_unsignedZetaStarFrom_length (by decide) hw rfl
  have hFN : Summable (fun p ↦ ‖F p‖) :=
    hF_sum.congr fun _ ↦ (Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)).symm
  have hGN : Summable (fun q ↦ ‖G q‖) := (summable_unsignedZetaStarFrom_length (by decide)
    (isAdmissibleIndex_cons_replicate_one le_rfl 1) rfl).congr fun _ ↦
      (Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)).symm
  let emb : AntiSeq (w.length + 2) → AntiSeq w.length × AntiSeq u21.length := fun n ↦
    (⟨fun i ↦ n.1 ⟨i.1, by omega⟩, fun _ _ hij ↦ n.2 (Fin.mk_le_mk.mpr hij)⟩,
      ⟨fun j ↦ n.1 ⟨w.length + j.1, by have := j.2; simp [u21] at this; omega⟩,
        fun _ _ hij ↦ n.2 (Fin.mk_le_mk.mpr (by omega))⟩)
  have hemb_inj : Function.Injective emb := fun n₁ n₂ h ↦ Subtype.ext (funext fun i ↦ by
    by_cases hi : i.1 < w.length
    · exact congrArg (fun x ↦ x.1.1 ⟨i.1, hi⟩) h
    · have h2 := congrArg (fun x ↦ x.2.1 ⟨i.1 - w.length, by simp [u21]; omega⟩) h
      dsimp only [emb] at h2
      exact (congrArg n₁.1 (Fin.ext (by dsimp; omega))).trans
        (h2.trans (congrArg n₂.1 (Fin.ext (by dsimp; omega)))))
  have hterm_le : ∀ n : AntiSeq (w.length + 2),
      (∏ i : Fin (w.length + 2),
        (1 : ℝ) / (((n.1 i + 2 : ℕ) : ℝ) ^ ((w ++ [b, 1])[i.1]'(by omega)))) ≤
      F (emb n).1 * G (emb n).2 := fun n ↦ by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]
    refine mul_le_mul (le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_)) ?_
      (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    · simp only [List.getElem_append_left i.2, emb, Fin.getElem_fin,
        show i.castSucc.castSucc = (⟨i.1, by omega⟩ : Fin (w.length + 2)) from Fin.ext (by simp)]
    · change _ * _ ≤ ∏ j : Fin 2, 1 / (((n.1 ⟨w.length + j.1, by omega⟩ + 2 : ℕ) : ℝ) ^ u21[j.1])
      rw [Fin.prod_univ_two]
      simp only [u21, Fin.val_zero, Fin.val_one, add_zero, List.getElem_cons_zero,
        List.getElem_cons_succ,
        show (w ++ [b, 1])[w.length]'(by simp) = b by rw [List.getElem_append_right le_rfl]; simp,
        show (w ++ [b, 1])[w.length + 1]'(by simp) = 1 by
          rw [List.getElem_append_right (by omega)]; simp,
        show (Fin.last w.length).castSucc = (⟨w.length, by omega⟩ : Fin (w.length + 2)) from
          Fin.ext (by simp),
        show Fin.last (w.length + 1) = (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) from
          Fin.ext (by simp)]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by exact_mod_cast (by omega)) hb)) (by positivity)
  have hFG_sum := summable_mul_of_summable_norm hFN hGN
  have hcomp_le : MultipleZeta.unsignedZetaStarFrom 2 (w ++ [b, 1]) ≤
      MultipleZeta.unsignedZetaStarFrom 2 w * MultipleZeta.unsignedZetaStarFrom 2 u21 := by
    rw [unsignedZetaStarFrom_eq_ofFn' hlen_wb, MultipleZeta.unsignedZetaStarFrom_def,
      MultipleZeta.unsignedZetaStarFrom_def]
    exact ((summable_unsignedZetaStarFrom_length (by decide) hadm_wb hlen_wb).tsum_le_tsum
      hterm_le (hFG_sum.comp_injective hemb_inj)).trans ((tsum_comp_le_tsum_of_inj hFG_sum
        (fun _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)) hemb_inj).trans_eq
        (tsum_mul_tsum_of_summable_norm hFN hGN).symm)
  have hw_pos : 0 < MultipleZeta.unsignedZetaStarFrom 2 w := by
    rw [MultipleZeta.unsignedZetaStarFrom_def]
    exact lt_of_lt_of_le (Finset.prod_pos fun _ _ ↦ by positivity)
      (hF_sum.le_tsum ⟨fun _ ↦ 0, antitone_const⟩ fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ by positivity)
  exact hcomp_le.trans_lt (mul_lt_of_lt_one_right hw_pos
    (unsignedZetaStarFrom_two_cons_replicate_one_lt_one (p := 2) le_rfl))

/-- Lower-endpoint bound for depth $r \ge 3$ (`lines 716–740`). -/
theorem multipleZetaStar_take_lt_sub_unsignedZetaStarFromAppendReal {s : List ℕ}
    (hs : IsAdmissibleIndex s) (hr : 3 ≤ s.length) {u : ℝ} (hu : 1 ≤ u) :
    MultipleZeta.multipleZetaStar (s.take (s.length - 2)) <
      MultipleZeta.multipleZetaStar s - unsignedZetaStarFromAppendReal 2 s u := by
  set s0 := s.take (s.length - 2)
  let a := s[s.length - 2]'(by omega); let b := s[s.length - 1]'(by omega)
  have hs0 : IsAdmissibleIndex s0 := hs.take (by omega)
  have ha : 1 ≤ a := hs.one_le_mem (List.getElem_mem _)
  have hb : 1 ≤ b := hs.one_le_mem (List.getElem_mem _)
  have hw : IsAdmissibleIndex (s0 ++ [a]) := hs0.append_singleton ha
  have hs_eq : s = (s0 ++ [a]) ++ [b] := List.ext_getElem (by simp [s0]; omega) fun i _ h2 ↦ by
    rcases lt_trichotomy i (s.length - 2) with hi | rfl | hi
    · rw [List.getElem_append_left (by simp [s0]; omega),
        List.getElem_append_left (by simp [s0]; omega), List.getElem_take]
    · have hlen_s0 : s0.length = s.length - 2 := by simp [s0]
      rw [List.getElem_append_left (by simp [hlen_s0]),
        List.getElem_append_right (by simp [hlen_s0])]
      simp [hlen_s0, a]
    · obtain rfl : i = s.length - 1 := by simp [s0] at h2; omega
      have hlen_w : (s0 ++ [a]).length = s.length - 1 := by simp [s0]; omega
      rw [List.getElem_append_right (by omega)]; simp [hlen_w, b]
  have hdiff1 := multipleZetaStar_append_singleton_sub hs0 ha
  have hdiff2 := multipleZetaStar_append_singleton_sub hw hb; rw [← hs_eq] at hdiff2
  have hle_u : unsignedZetaStarFromAppendReal 2 s u ≤
      MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1]) := by
    have h := unsignedZetaStarFromAppendReal_le_of_le hs le_rfl hu
    rwa [← Nat.cast_one, unsignedZetaStarFromAppendReal_natCast] at h
  by_cases hb1 : b = 1
  · have hmzv := unsignedZetaStarFrom_append_one_one_lt hw
    rw [show s ++ [1] = (s0 ++ [a]) ++ [1, 1] by rw [hs_eq, hb1, List.append_assoc]; rfl] at hle_u
    rw [← show s = (s0 ++ [a]) ++ [1] by rw [hs_eq, hb1]] at hmzv; linarith
  · have hpos_s : 0 < MultipleZeta.unsignedZetaStarFrom 2 s := by
      have h := unsignedZetaStarFromAppendReal_pos hw (u := (b : ℝ)) (by exact_mod_cast hb)
      rwa [unsignedZetaStarFromAppendReal_natCast, ← hs_eq] at h
    have hlt_w : MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1]) <
        MultipleZeta.unsignedZetaStarFrom 2 (s0 ++ [a]) := by
      rw [show s ++ [1] = (s0 ++ [a]) ++ [b, 1] by rw [hs_eq, List.append_assoc]; rfl]
      exact unsignedZetaStarFrom_append_ge_two_one_lt hw (by omega)
    linarith

/-- Open-interval inclusion $\mathcal{U}_s(f) \subseteq
(\zeta^\star(s_1, \dots, s_{r-2}), \zeta^\star(s, f(r)))$ for $r \ge 3$ (`lines 739–740`). -/
theorem zetaStarApproximationBall_subset_Ioo {f : ℕ → ℝ} {s : List ℕ} (hs : IsAdmissibleIndex s)
    (hr : 3 ≤ s.length) (hf : 1 ≤ f s.length) :
    zetaStarApproximationBall f s ⊆
      Ioo (MultipleZeta.multipleZetaStar (s.take (s.length - 2)))
        (zetaStarAppendReal s (f s.length)) := fun _ hx ↦ by
  rcases mem_zetaStarApproximationBall_iff.mp hx with ⟨_, hdist⟩
  rw [abs_sub_lt_iff] at hdist
  have hlow := multipleZetaStar_take_lt_sub_unsignedZetaStarFromAppendReal hs hr hf
  have hhigh := multipleZetaStar_add_unsignedZetaStarFromAppendReal hs hf
  exact ⟨by linarith, by linarith⟩

/-- Equivalence between the $(1, +\infty)$ (`line 160`) and $[1, +\infty)$ (`line 633`)
definitions of $F_f$ when $f : \mathbb{N} \to [1, +\infty)$. -/
theorem zetaStarApproximationSet_eq_Ici {f : ℕ → ℝ} (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r) :
    zetaStarApproximationSet f = {α : ℝ | 1 ≤ α ∧ ∃ᶠ r : ℕ in atTop, ∃ s : List ℕ,
      IsAdmissibleIndex s ∧ s.length = r ∧
        |α - MultipleZeta.multipleZetaStar s| <
          unsignedZetaStarFromAppendReal 2 s (f r)} := by
  ext α; simp only [mem_zetaStarApproximationSet_iff, Set.mem_ofPred]
  refine ⟨fun ⟨hα, hfreq⟩ ↦ ⟨hα.le, hfreq⟩, fun ⟨_, hfreq⟩ ↦ ⟨?_, hfreq⟩⟩
  rcases (Filter.frequently_atTop.mp hfreq) 3 with ⟨r, hr3, s, hs, rfl, hdist⟩
  rw [abs_sub_lt_iff] at hdist
  have hlow := multipleZetaStar_take_lt_sub_unsignedZetaStarFromAppendReal hs hr3
    (hf s.length (by omega))
  have h1 := one_lt_multipleZetaStar (hs.take (r := s.length - 2) (by omega))
  linarith

/-- Dyadic multiple zeta-star Diophantine approximation set $B_f \subseteq [1, +\infty)$
(`lines 172–174`). -/
def dyadicZetaStarApproximationSet (f : ℕ → ℝ) : Set ℝ :=
  {α : ℝ | 1 ≤ α ∧ ∃ᶠ r : ℕ in atTop, ∃ s : List ℕ, IsAdmissibleIndex s ∧ s.length = r ∧
    |α - MultipleZeta.multipleZetaStar s| < 1 / (2 : ℝ) ^ ((s.sum : ℝ) + f r)}

/-- Explicit definition of `dyadicZetaStarApproximationSet`. -/
theorem dyadicZetaStarApproximationSet_def (f : ℕ → ℝ) :
    dyadicZetaStarApproximationSet f = {α : ℝ | 1 ≤ α ∧ ∃ᶠ r : ℕ in atTop, ∃ s : List ℕ,
      IsAdmissibleIndex s ∧ s.length = r ∧
        |α - MultipleZeta.multipleZetaStar s| <
          1 / (2 : ℝ) ^ ((s.sum : ℝ) + f r)} := by rfl

/-- Membership characterization for `dyadicZetaStarApproximationSet`. -/
@[simp]
theorem mem_dyadicZetaStarApproximationSet_iff {f : ℕ → ℝ} {α : ℝ} :
    α ∈ dyadicZetaStarApproximationSet f ↔ 1 ≤ α ∧ ∃ᶠ r : ℕ in atTop, ∃ s : List ℕ,
      IsAdmissibleIndex s ∧ s.length = r ∧
        |α - MultipleZeta.multipleZetaStar s| <
          1 / (2 : ℝ) ^ ((s.sum : ℝ) + f r) := by rfl

/-- Inclusion $B_f \subseteq F_f$ (`line 175`) for $f : \mathbb{N} \to [1, +\infty)$. -/
theorem dyadicZetaStarApproximationSet_subset_zetaStarApproximationSet {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r) :
    dyadicZetaStarApproximationSet f ⊆ zetaStarApproximationSet f := fun α hα ↦ by
  rcases mem_dyadicZetaStarApproximationSet_iff.mp hα with ⟨h1α, hfreq⟩
  rw [zetaStarApproximationSet_eq_Ici hf]
  exact ⟨h1α, hfreq.mono fun r ⟨s, hs, hlen, hlt⟩ ↦ ⟨s, hs, hlen, hlt.trans
    (two_rpow_neg_lt_unsignedZetaStarFromAppendReal hs (hf r (hlen ▸ hs.one_le_length)))⟩⟩

/-- Conjecture `\label{con}` of Jiangtao Li (`arXiv:2503.23286`, Section 1, `lines 178–181`). -/
def DyadicZetaStarZeroOneConjecture : Prop :=
  ∀ f : ℕ → ℝ, (∀ r : ℕ, 1 ≤ r → 1 ≤ f r) → ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1)) →
    MeasureTheory.volume (Set.Ioi (1 : ℝ) \ dyadicZetaStarApproximationSet f) = 0

/-- Explicit definition of `DyadicZetaStarZeroOneConjecture`. -/
theorem dyadicZetaStarZeroOneConjecture_def :
    DyadicZetaStarZeroOneConjecture =
      (∀ f : ℕ → ℝ, (∀ r : ℕ, 1 ≤ r → 1 ≤ f r) →
        ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1)) →
        MeasureTheory.volume (Set.Ioi (1 : ℝ) \ dyadicZetaStarApproximationSet f) = 0) := by rfl

/-- Logical characterization of `DyadicZetaStarZeroOneConjecture`. -/
@[simp]
theorem dyadicZetaStarZeroOneConjecture_iff :
    DyadicZetaStarZeroOneConjecture ↔
      ∀ f : ℕ → ℝ, (∀ r : ℕ, 1 ≤ r → 1 ≤ f r) →
        ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1)) →
        MeasureTheory.volume (Set.Ioi (1 : ℝ) \ dyadicZetaStarApproximationSet f) = 0 := by rfl

end ApproximationSets

section LemmaMone

private def antitoneLastFiberEquiv (m : ℕ) :
    AntiSeq (m + 2) ≃ Σ p : AntiSeq (m + 1), Fin (p.1 (Fin.last m) + 1) where
  toFun n :=
    ⟨⟨fun i ↦ n.1 i.castSucc, fun _ _ hij ↦ n.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩,
      ⟨n.1 (Fin.last (m + 1)), Nat.lt_succ_of_le (n.2 (Fin.le_def.mpr (Nat.le_succ m)))⟩⟩
  invFun q :=
    ⟨fun i ↦ if h : i = Fin.last (m + 1) then q.2.1 else q.1.1 (i.castPred h), fun i j hij ↦ by
      by_cases hj : j = Fin.last (m + 1)
      · by_cases hi : i = Fin.last (m + 1)
        · simp [hi, hj]
        · simp only [hi, hj, ↓reduceDIte]
          exact le_trans (Nat.le_of_lt_succ q.2.2) (q.1.2 (Fin.le_last _))
      · simp only [show i ≠ Fin.last (m + 1) from
          fun h ↦ hj (le_antisymm (Fin.le_last j) (h ▸ hij)), hj, ↓reduceDIte]
        exact q.1.2 (Fin.le_def.mpr hij)⟩
  left_inv n := Subtype.ext (funext fun i ↦ by
    dsimp only; split_ifs with hi
    · exact congrArg n.1 hi.symm
    · exact congrArg n.1 (Fin.castSucc_castPred i hi))
  right_inv := fun ⟨p, k⟩ ↦ by
    suffices ∀ (p' : AntiSeq (m + 1)) (k' : Fin (p'.1 (Fin.last m) + 1)),
        p' = p → (k' : ℕ) = (k : ℕ) →
        (⟨p', k'⟩ : Σ x : AntiSeq (m + 1), Fin (x.1 (Fin.last m) + 1)) = ⟨p, k⟩ from
      this _ _ (Subtype.ext (funext fun _ ↦ by dsimp only; simp [Fin.castSucc_ne_last]))
        (by dsimp only; simp)
    rintro p' _ rfl hk; exact congrArg (Sigma.mk p') (Fin.ext hk)

private lemma antitoneLastFiberEquiv_symm_castSucc {m : ℕ} (p : AntiSeq (m + 1))
    (j : Fin (p.1 (Fin.last m) + 1)) (i : Fin (m + 1)) :
    ((antitoneLastFiberEquiv m).symm ⟨p, j⟩).1 i.castSucc = p.1 i := by
  dsimp only [antitoneLastFiberEquiv, Equiv.coe_fn_symm_mk]; simp [Fin.castSucc_ne_last]

private lemma summable_and_tsum_of_antitoneLastFiber {m : ℕ} {F : AntiSeq (m + 2) → ℝ}
    {G : AntiSeq (m + 1) → ℝ} (hF0 : ∀ n, 0 ≤ F n) (hG : Summable G)
    (hfiber : ∀ p, (∑ j : Fin (p.1 (Fin.last m) + 1),
      F ((antitoneLastFiberEquiv m).symm ⟨p, j⟩)) = G p) :
    Summable F ∧ (∑' n, F n) = ∑' p, G p := by
  let eqv := antitoneLastFiberEquiv m
  have hfin : ∀ p : AntiSeq (m + 1),
      Summable (fun j : Fin (p.1 (Fin.last m) + 1) ↦ F (eqv.symm ⟨p, j⟩)) :=
    fun _ ↦ (hasSum_fintype _).summable
  have hsig : Summable (fun q : Σ p : AntiSeq (m + 1), Fin (p.1 (Fin.last m) + 1) ↦
      F (eqv.symm q)) := (summable_sigma_of_nonneg fun q ↦ hF0 (eqv.symm q)).mpr
        ⟨hfin, hG.congr fun p ↦ by rw [tsum_fintype, hfiber]⟩
  refine ⟨eqv.symm.summable_iff.mp hsig, ?_⟩
  rw [← eqv.symm.tsum_eq, hsig.tsum_sigma' hfin]
  exact tsum_congr fun p ↦ by rw [tsum_fintype, hfiber]

private noncomputable def moneMajTerm (t k : ℕ) (_ : t ≤ k) (n : AntiSeq (k + 1)) : ℝ :=
  (1 / (((n.1 0 + 2 : ℕ) : ℝ) * ∏ i : Fin k, ((n.1 i.castSucc + 1 : ℕ) : ℝ))) *
    (1 / ((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ))

private lemma summable_and_tsum_moneMajTerm_succ {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hsum : Summable (moneMajTerm t k htk)) :
    Summable (moneMajTerm t (k + 1) (Nat.le_succ_of_le htk)) ∧
      (∑' n, moneMajTerm t (k + 1) (Nat.le_succ_of_le htk) n) = ∑' p, moneMajTerm t k htk p := by
  refine summable_and_tsum_of_antitoneLastFiber (fun _ ↦ by dsimp [moneMajTerm]; positivity)
    hsum fun p ↦ ?_
  have hconst : ∀ j : Fin (p.1 (Fin.last k) + 1),
      moneMajTerm t (k + 1) (Nat.le_succ_of_le htk) ((antitoneLastFiberEquiv k).symm ⟨p, j⟩) =
        moneMajTerm t k htk p / ((p.1 (Fin.last k) + 1 : ℕ) : ℝ) := fun j ↦ by
    have hp_eq := antitoneLastFiberEquiv_symm_castSucc p j
    have h0 : ((antitoneLastFiberEquiv k).symm ⟨p, j⟩).1 0 = p.1 0 := hp_eq 0
    have ht1 : ((antitoneLastFiberEquiv k).symm ⟨p, j⟩).1 ⟨t - 1, by omega⟩ =
        p.1 ⟨t - 1, by omega⟩ := hp_eq ⟨t - 1, by omega⟩
    dsimp only [moneMajTerm]; simp_rw [hp_eq, Fin.prod_univ_castSucc]; rw [h0, ht1]
    have hpos : ((p.1 (Fin.last k) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : ((p.1 (Fin.last k) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

private lemma summable_and_tsum_mone_majorant {t r : ℕ} (ht : 1 ≤ t) (hr : t + 2 ≤ r) :
    Summable (moneMajTerm t r (by omega)) ∧
      (∑' n, moneMajTerm t r (by omega) n) <
        MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) := by
  have hbase : Summable (moneMajTerm t t le_rfl) ∧
      (∑' n, moneMajTerm t t le_rfl n) <
        MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) := by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
    let C : AntiSeq (t' + 1) → ℝ := fun p ↦
      (1 / (((p.1 0 + 2 : ℕ) : ℝ) * ∏ i : Fin (t' + 1), ((p.1 i + 1 : ℕ) : ℝ))) *
        (((p.1 (Fin.last t') + 1 : ℕ) : ℝ) / ((p.1 (Fin.last t') + 2 : ℕ) : ℝ))
    let s_t := 2 :: List.replicate t' 1
    have hlen_t : s_t.length = t' + 1 := by simp [s_t]
    let Z : AntiSeq (t' + 1) → ℝ :=
      fun p ↦ ∏ i : Fin (t' + 1), 1 / (((p.1 i + 1 : ℕ) : ℝ) ^ (s_t[i.1]'(by omega)))
    have hZ_sum : Summable Z := summable_unsignedZetaStarFrom_length le_rfl
      (isAdmissibleIndex_cons_replicate_one le_rfl t') hlen_t
    have hCZ_lt : ∀ p, C p < Z p := fun p ↦ by
      have hZ_eq : Z p =
          1 / (((p.1 0 + 1 : ℕ) : ℝ) * ∏ i : Fin (t' + 1), ((p.1 i + 1 : ℕ) : ℝ)) := by
        dsimp only [Z, s_t]; rw [Fin.prod_univ_succ, Fin.prod_univ_succ (n := t')]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
          List.getElem_replicate, pow_one, sq, one_div, mul_inv, Finset.prod_inv_distrib]; ring
      rw [hZ_eq]; dsimp only [C]
      refine lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_succ _)))
        (one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_right
          (by exact_mod_cast Nat.lt_succ_self (p.1 0 + 1))
          (Finset.prod_pos fun _ _ ↦ by positivity)))
    have hC_sum : Summable C :=
      Summable.of_nonneg_of_le (fun _ ↦ by dsimp [C]; positivity) (fun p ↦ (hCZ_lt p).le) hZ_sum
    have hfib : ∀ p : AntiSeq (t' + 1),
        (∑ j : Fin (p.1 (Fin.last t') + 1),
          moneMajTerm (t' + 1) (t' + 1) le_rfl ((antitoneLastFiberEquiv t').symm ⟨p, j⟩)) =
        C p := fun p ↦ by
      have hconst : ∀ j : Fin (p.1 (Fin.last t') + 1),
          moneMajTerm (t' + 1) (t' + 1) le_rfl ((antitoneLastFiberEquiv t').symm ⟨p, j⟩) =
            (1 / (((p.1 0 + 2 : ℕ) : ℝ) * ∏ i : Fin (t' + 1), ((p.1 i + 1 : ℕ) : ℝ))) *
              (1 / ((p.1 (Fin.last t') + 2 : ℕ) : ℝ)) := fun j ↦ by
        have hp_eq := antitoneLastFiberEquiv_symm_castSucc p j
        have h0 : ((antitoneLastFiberEquiv t').symm ⟨p, j⟩).1 0 = p.1 0 := hp_eq 0
        have hlast : ((antitoneLastFiberEquiv t').symm ⟨p, j⟩).1 ⟨t' + 1 - 1, by omega⟩ =
            p.1 (Fin.last t') := hp_eq (Fin.last t')
        dsimp only [moneMajTerm]; simp_rw [hp_eq]; rw [h0, hlast]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [C]; ring
    rcases summable_and_tsum_of_antitoneLastFiber (fun _ ↦ by dsimp [moneMajTerm]; positivity)
      hC_sum hfib with ⟨hM_sum, hM_eq⟩
    refine ⟨hM_sum, ?_⟩
    rw [Nat.add_sub_cancel, hM_eq, ← MultipleZeta.unsignedZetaStarFrom_one,
      unsignedZetaStarFrom_eq_ofFn' hlen_t]
    exact hC_sum.tsum_lt_tsum (fun p ↦ (hCZ_lt p).le) (hCZ_lt ⟨fun _ ↦ 0, antitone_const⟩) hZ_sum
  have hind : ∀ d : ℕ, Summable (moneMajTerm t (t + d) (Nat.le_add_right t d)) ∧
      (∑' n, moneMajTerm t (t + d) (Nat.le_add_right t d) n) = ∑' n, moneMajTerm t t le_rfl n :=
    Nat.rec ⟨hbase.1, rfl⟩ fun d ih ↦
      let ⟨hs1, heq1⟩ := summable_and_tsum_moneMajTerm_succ ht (Nat.le_add_right t d) ih.1
      ⟨hs1, heq1.trans ih.2⟩
  obtain ⟨d, rfl⟩ : ∃ d, r = t + d := ⟨r - t, (Nat.add_sub_of_le (by omega)).symm⟩
  exact ⟨(hind d).1, (hind d).2.trans_lt hbase.2⟩

private lemma mone_term_le_majorant {t r : ℕ} (htr : t ≤ r) {u : ℝ} (hu : 1 ≤ u)
    (n : AntiSeq (r + 1)) :
    (1 / (((n.1 0 + 2 : ℕ) : ℝ) * ∏ i : Fin r, ((n.1 i.castSucc + 1 : ℕ) : ℝ))) *
        (1 / (((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ) *
          ((n.1 (Fin.last r) + 2 : ℕ) : ℝ) ^ u)) ≤
      moneMajTerm t r htr n * (1 / (2 : ℝ) ^ u) := by
  dsimp only [moneMajTerm]; conv_rhs => rw [mul_assoc, one_div_mul_one_div]
  have h2 : (2 : ℝ) ≤ ((n.1 (Fin.last r) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hu0 : (0 : ℝ) ≤ u := by linarith
  gcongr

/-- Summability for Lemma `\label{mone}` (`lines 647–685`). -/
theorem summable_mone {t r : ℕ} (ht : 1 ≤ t) (hr : t + 2 ≤ r) {u : ℝ} (hu : 1 ≤ u) :
    Summable (fun n : {n : Fin (r + 1) → ℕ // Antitone n} ↦
      (1 / (((n.1 0 + 2 : ℕ) : ℝ) * ∏ i : Fin r, ((n.1 i.castSucc + 1 : ℕ) : ℝ))) *
        (1 / (((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ) *
          ((n.1 (Fin.last r) + 2 : ℕ) : ℝ) ^ u))) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (mone_term_le_majorant (by omega) hu)
    ((summable_and_tsum_mone_majorant ht hr).1.mul_right _)

/-- Lemma `\label{mone}` (`lines 647–685`): for $t \ge 1$, $r \ge t + 2$, and $u \ge 1$,
$\sum_{n_1 \ge \cdots \ge n_{r+1} \ge 2} \frac{1}{n_1(n_1 - 1)\cdots(n_r - 1)} \cdot
\frac{1}{n_t n_{r+1}^u} < \frac{\zeta^\star(2, \{1\}^{t-1})}{2^u}$. -/
theorem tsum_mone_lt {t r : ℕ} (ht : 1 ≤ t) (hr : t + 2 ≤ r) {u : ℝ} (hu : 1 ≤ u) :
    (∑' n : {n : Fin (r + 1) → ℕ // Antitone n},
      (1 / (((n.1 0 + 2 : ℕ) : ℝ) * ∏ i : Fin r, ((n.1 i.castSucc + 1 : ℕ) : ℝ))) *
        (1 / (((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ) *
          ((n.1 (Fin.last r) + 2 : ℕ) : ℝ) ^ u))) <
      MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) / (2 : ℝ) ^ u := by
  have ⟨hmaj_sum, hmaj_lt⟩ := summable_and_tsum_mone_majorant ht hr
  have hrhs : (∑' n, moneMajTerm t r (by omega) n) * (1 / (2 : ℝ) ^ u) <
      MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) / (2 : ℝ) ^ u := by
    rw [mul_one_div]; exact div_lt_div_of_pos_right hmaj_lt (by positivity)
  rw [← tsum_mul_right] at hrhs
  exact lt_of_le_of_lt
    ((summable_mone ht hr hu).tsum_le_tsum (mone_term_le_majorant (by omega) hu)
      (hmaj_sum.mul_right _))
    hrhs

end LemmaMone

section ConvergentZeroOneLaw

private lemma disjoint_zetaStarApproximationBall_Ioo {f : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    {k : List ℕ} (hk : IsAdmissibleIndex k) (hr : t + 3 ≤ k.length) (hf : 1 ≤ f k.length)
    (hpref : k.take t = 2 :: List.replicate (t - 1) 1) :
    zetaStarApproximationBall f k ∩
      Ioo (1 : ℝ) (MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1)) = ∅ := by
  ext x; simp only [mem_inter_iff, Set.mem_Ioo, mem_empty_iff_false, iff_false]
  rintro ⟨hx_ball, _, hx_lt⟩
  have hgt : IndexGt (k.take (k.length - 2)) (2 :: List.replicate (t - 1) 1) :=
    Or.inl ⟨by simp; omega, fun i hi ↦ by
      have h1 : (k.take (k.length - 2))[i]'(by simp at hi ⊢; omega) =
          k[i]'(by simp at hi; omega) := List.getElem_take
      have h2 : (2 :: List.replicate (t - 1) 1)[i]'hi =
          (k.take t)[i]'(by simp at hi ⊢; omega) := by simp [hpref]
      rw [h1, h2, List.getElem_take]⟩
  linarith [(zetaStarApproximationBall_subset_Ioo hk (by omega) hf hx_ball).1,
    multipleZetaStar_gt_of_indexGt (hk.take (by omega))
      (isAdmissibleIndex_cons_replicate_one le_rfl (t - 1)) hgt]

private lemma volume_zetaStarApproximationBall_le (f : ℕ → ℝ) (k : List ℕ) :
    volume (zetaStarApproximationBall f k) ≤
      ENNReal.ofReal (2 * unsignedZetaStarFromAppendReal 2 k (f k.length)) := by
  set c := MultipleZeta.multipleZetaStar k
  set R := unsignedZetaStarFromAppendReal 2 k (f k.length)
  have hsub : zetaStarApproximationBall f k ⊆ Ioo (c - R) (c + R) := fun _ hx ↦ by
    rcases mem_zetaStarApproximationBall_iff.mp hx with ⟨_, hdist⟩
    rw [abs_sub_lt_iff] at hdist; exact ⟨by linarith, by linarith⟩
  exact (measure_mono hsub).trans (by rw [Real.volume_Ioo]; ring_nf; exact le_rfl)

private def raisedMinExp {t r : ℕ} (j : Fin t) (i : Fin r) : ℕ :=
  (if i.1 = 0 then 2 else 1) + (if i.1 = j.1 then 1 else 0)

private def raisedTuple {t r : ℕ} (j : Fin t) (m : Fin r → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin r ↦ m i + raisedMinExp j i)

private lemma exists_raisedTuple_of_take_ne {t r : ℕ} (ht : 1 ≤ t) (htr : t ≤ r) {k : List ℕ}
    (hk : IsAdmissibleIndex k) (hlen : k.length = r)
    (hne : k.take t ≠ 2 :: List.replicate (t - 1) 1) :
    ∃ (j : Fin t) (m : Fin r → ℕ), k = raisedTuple j m := by
  have hlen_take : (k.take t).length = (2 :: List.replicate (t - 1) 1).length := by
    simp [hlen, Nat.min_eq_left htr]; omega
  obtain ⟨j0, hj0_lt, hj0_lt', _, hdiff⟩ := exists_first_diff_of_ne hne hlen_take
  have hj0_t : j0 < t := by simpa [hlen, Nat.min_eq_left htr] using hj0_lt
  let j : Fin t := ⟨j0, hj0_t⟩
  have hbase : ∀ idx : Fin r, (if idx.1 = 0 then 2 else 1) ≤ k[idx.1]'(by omega) := fun idx ↦ by
    split_ifs with h0
    · simpa [h0, List.head_eq_getElem_zero hk.ne_nil] using hk.two_le_head hk.ne_nil
    · exact hk.one_le_mem (List.getElem_mem _)
  have hrep_j0 : (2 :: List.replicate (t - 1) 1)[j0]'hj0_lt' = if j0 = 0 then 2 else 1 := by
    rcases j0 with _ | _ <;> simp
  have hj0_ne : k[j0]'(by omega) ≠ if j0 = 0 then 2 else 1 := by
    have hkt : (k.take t)[j0]'hj0_lt = k[j0]'(by omega) := List.getElem_take
    rwa [hkt, hrep_j0] at hdiff
  have hge : ∀ i : Fin r, raisedMinExp j i ≤ k[i.1]'(by omega) := fun i ↦ by
    have hb := hbase i; dsimp only [raisedMinExp]
    by_cases hij : i.1 = j0
    · have hki : k[i.1]'(by omega) = k[j0]'(by omega) :=
        congrArg (fun x : Fin r ↦ k[x.1]'(by omega)) (Fin.ext hij : i = ⟨j0, by omega⟩)
      simp only [j, hij, ↓reduceIte] at hb ⊢; omega
    · simp only [j, hij, ↓reduceIte, add_zero]; exact hb
  refine ⟨j, fun i ↦ (k[i.1]'(by omega)) - raisedMinExp j i,
    List.ext_getElem (by simp [raisedTuple, hlen]) fun i _ _ ↦ ?_⟩
  simp only [raisedTuple, List.getElem_ofFn]; exact (Nat.sub_add_cancel (hge ⟨i, by omega⟩)).symm

private lemma unsignedZetaStarFromAppendReal_eq_of_length (m : ℕ) {r : ℕ} {s : List ℕ}
    (hlen : s.length = r) (u : ℝ) :
    unsignedZetaStarFromAppendReal m s u = ∑' n : AntiSeq (r + 1),
      (∏ i : Fin r, 1 / (((n.1 i.castSucc + m : ℕ) : ℝ) ^
        (s[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)))) *
        (1 / (((n.1 (Fin.last r) + m : ℕ) : ℝ) ^ u)) := by
  subst hlen; rfl

private lemma summable_unsignedZetaStarFromAppendReal_length {m r : ℕ} (hm : 1 ≤ m) {s : List ℕ}
    (hs : IsAdmissibleIndex s) (hlen : s.length = r) {u : ℝ} (hu : 1 ≤ u) :
    Summable (fun n : AntiSeq (r + 1) ↦
      (∏ i : Fin r, 1 / (((n.1 i.castSucc + m : ℕ) : ℝ) ^
        (s[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)))) *
        (1 / (((n.1 (Fin.last r) + m : ℕ) : ℝ) ^ u))) := by
  subst hlen; exact summable_unsignedZetaStarFromAppendReal hm hs hu

private lemma ennreal_tsum_pi_fin_prod :
    ∀ (r : ℕ) (g : Fin r → ℕ → ℝ≥0∞),
      (∑' m : Fin r → ℕ, ∏ i : Fin r, g i (m i)) = ∏ i : Fin r, ∑' a : ℕ, g i a
  | 0, _ => by rw [tsum_fintype]; simp
  | r + 1, g => by
    let eqv : (ℕ × (Fin r → ℕ)) ≃ (Fin (r + 1) → ℕ) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun m ↦ (m 0, fun i ↦ m i.succ),
        fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl),
        fun m ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩
    rw [← eqv.tsum_eq, tsum_prod']
    have hstep : ∀ a : ℕ, (∑' m' : Fin r → ℕ, ∏ i : Fin (r + 1), g i (eqv (a, m') i)) =
        g 0 a * ∏ i : Fin r, ∑' b : ℕ, g i.succ b := fun a ↦ by
      have hprod : ∀ m' : Fin r → ℕ, (∏ i : Fin (r + 1), g i (eqv (a, m') i)) =
          g 0 a * ∏ i : Fin r, g i.succ (m' i) := fun _ ↦ Fin.prod_univ_succ _
      simp_rw [hprod, ENNReal.tsum_mul_left, ennreal_tsum_pi_fin_prod r (fun i ↦ g i.succ)]
    simp_rw [hstep, ENNReal.tsum_mul_right, Fin.prod_univ_succ]

private lemma ennreal_tsum_geom_shift (d b : ℕ) :
    (∑' a : ℕ, ENNReal.ofReal (1 / (((d + 2 : ℕ) : ℝ) ^ (a + (b + 1))))) =
      ENNReal.ofReal (1 / ((((d + 2 : ℕ) : ℝ) ^ b) * ((d + 1 : ℕ) : ℝ))) := by
  set x : ℝ := ((d + 2 : ℕ) : ℝ)
  have hx1 : (1 : ℝ) < x := by dsimp [x]; exact_mod_cast (by omega : 1 < d + 2)
  have h1x_lt : 1 / x < 1 := (div_lt_one (by linarith)).mpr hx1
  have hrew : (fun a : ℕ ↦ 1 / (x ^ (a + (b + 1)))) =
      fun a : ℕ ↦ (1 / x ^ (b + 1)) * (1 / x) ^ a := funext fun _ ↦ by
    rw [one_div_pow, one_div_mul_one_div, ← pow_add, add_comm]
  have hsum : Summable (fun a : ℕ ↦ 1 / (x ^ (a + (b + 1)))) := by
    rw [hrew]; exact (summable_geometric_of_lt_one (by positivity) h1x_lt).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum, hrew, tsum_mul_left,
    tsum_geometric_of_lt_one (by positivity) h1x_lt]
  have hsub : x - 1 = ((d + 1 : ℕ) : ℝ) := by dsimp [x]; push_cast; ring
  congr 1; rw [← hsub, pow_succ x b]
  field_simp [(by linarith : x ≠ 0), (by linarith : x - 1 ≠ 0)]

private lemma volume_zetaStarApproximationLevel_inter_Ioo_le {f : ℕ → ℝ} {t r : ℕ}
    (ht : 1 ≤ t) (hr : t + 3 ≤ r) (hf : 1 ≤ f r) :
    volume (zetaStarApproximationLevel f r ∩
        Ioo (1 : ℝ) (MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1))) ≤
      ENNReal.ofReal (2 * (t : ℝ) *
        MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) *
          (1 / (2 : ℝ) ^ f r)) := by
  let I_t := Ioo (1 : ℝ) (MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1))
  have hcov : zetaStarApproximationLevel f r ∩ I_t ⊆
      ⋃ (j : Fin t) (m : Fin r → ℕ), zetaStarApproximationBall f (raisedTuple j m) := by
    rintro x ⟨hx_lvl, hx_It⟩
    rcases mem_zetaStarApproximationLevel_iff.mp hx_lvl with ⟨k, ⟨hk, hlen⟩, hx_ball⟩
    have hne : k.take t ≠ 2 :: List.replicate (t - 1) 1 := fun hpref ↦
      Set.eq_empty_iff_forall_notMem.mp
        (disjoint_zetaStarApproximationBall_Ioo ht hk (hlen ▸ hr) (hlen ▸ hf) hpref)
        x ⟨hx_ball, hx_It⟩
    rcases exists_raisedTuple_of_take_ne ht (by omega) hk hlen hne with ⟨j, m, rfl⟩
    exact mem_iUnion₂.mpr ⟨j, m, hx_ball⟩
  let moneTerm : AntiSeq (r + 1) → ℝ := fun n ↦
    (1 / (((n.1 0 + 2 : ℕ) : ℝ) * ∏ i : Fin r, ((n.1 i.castSucc + 1 : ℕ) : ℝ))) *
      (1 / (((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ) * ((n.1 (Fin.last r) + 2 : ℕ) : ℝ) ^ f r))
  have hmone_sum : Summable moneTerm := summable_mone ht (by omega) hf
  have hj_bound : ∀ j : Fin t,
      (∑' m : Fin r → ℕ, volume (zetaStarApproximationBall f (raisedTuple j m))) ≤
        ENNReal.ofReal (2 * ∑' n, moneTerm n) := fun j ↦ by
    have hadm_jm : ∀ m : Fin r → ℕ, IsAdmissibleIndex (raisedTuple j m) := fun m ↦ by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      simp only [raisedTuple, List.ofFn_succ, isAdmissibleIndex_cons_iff]
      refine ⟨by dsimp [raisedMinExp]; omega, fun x hx ↦ ?_⟩
      rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩; dsimp [raisedMinExp]; split_ifs <;> omega
    let pTerm (m : Fin r → ℕ) (n : AntiSeq (r + 1)) : ℝ≥0∞ := ∏ i : Fin r,
      ENNReal.ofReal (1 / (((n.1 i.castSucc + 2 : ℕ) : ℝ) ^ (m i + raisedMinExp j i)))
    let uTerm (n : AntiSeq (r + 1)) : ℝ≥0∞ :=
      ENNReal.ofReal (1 / (((n.1 (Fin.last r) + 2 : ℕ) : ℝ) ^ f r))
    have hball_le : ∀ m : Fin r → ℕ, volume (zetaStarApproximationBall f (raisedTuple j m)) ≤
        (2 : ℝ≥0∞) * ∑' n, pTerm m n * uTerm n := fun m ↦ by
      have hlen_jm : (raisedTuple j m).length = r := by simp [raisedTuple]
      have hsum_jm := summable_unsignedZetaStarFromAppendReal_length (m := 2) (by decide)
        (hadm_jm m) hlen_jm hf
      have hv := volume_zetaStarApproximationBall_le f (raisedTuple j m)
      rw [hlen_jm, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        unsignedZetaStarFromAppendReal_eq_of_length 2 hlen_jm,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_jm] at hv
      refine hv.trans (le_of_eq (congrArg (2 * ·) (tsum_congr fun n ↦ ?_)))
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity),
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ by simp [raisedTuple]) rfl
    have htsum_step : (∑' m : Fin r → ℕ, volume (zetaStarApproximationBall f (raisedTuple j m))) ≤
        (2 : ℝ≥0∞) * ∑' n, (∑' m : Fin r → ℕ, pTerm m n) * uTerm n := by
      refine (tsum_le_tsum hball_le).trans (le_of_eq ?_)
      rw [ENNReal.tsum_mul_left, tsum_comm]; congr 1
      exact tsum_congr fun _ ↦ by rw [ENNReal.tsum_mul_right]
    refine htsum_step.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [moneTerm]; positivity) hmone_sum]
    gcongr with n; dsimp only [pTerm, uTerm]
    rw [ennreal_tsum_pi_fin_prod r
      (fun i a ↦ ENNReal.ofReal (1 / (((n.1 i.castSucc + 2 : ℕ) : ℝ) ^ (a + raisedMinExp j i))))]
    let i0 : Fin r := ⟨0, by omega⟩; let ij : Fin r := ⟨j.1, by omega⟩
    let bExp : Fin r → ℕ := fun i ↦ (if i = i0 then 1 else 0) + (if i = ij then 1 else 0)
    have hmin_eq : ∀ i : Fin r, raisedMinExp j i = bExp i + 1 := fun i ↦ by
      have h0 : (i = i0) ↔ (i.1 = 0) := Fin.ext_iff
      have hj : (i = ij) ↔ (i.1 = j.1) := Fin.ext_iff
      dsimp only [raisedMinExp, bExp]; simp only [h0, hj]; split_ifs <;> omega
    simp_rw [hmin_eq, ennreal_tsum_geom_shift]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity,
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsingle : ∀ idx : Fin r,
        (∏ i : Fin r, 1 / (((n.1 i.castSucc + 2 : ℕ) : ℝ) ^ (if i = idx then 1 else 0))) =
          1 / ((n.1 idx.castSucc + 2 : ℕ) : ℝ) := fun idx ↦ by
      simp_rw [fun i : Fin r ↦ (show 1 / (((n.1 i.castSucc + 2 : ℕ) : ℝ) ^
        (if i = idx then 1 else 0)) = if i = idx then 1 / ((n.1 idx.castSucc + 2 : ℕ) : ℝ) else 1
        by split_ifs with hi <;> simp [hi])]
      simp
    have hprod_factor : (∏ i : Fin r,
        1 / ((((n.1 i.castSucc + 2 : ℕ) : ℝ) ^ bExp i) * ((n.1 i.castSucc + 1 : ℕ) : ℝ))) =
        (1 / (((n.1 0 + 2 : ℕ) : ℝ) * ∏ i : Fin r, ((n.1 i.castSucc + 1 : ℕ) : ℝ))) *
          (1 / ((n.1 ⟨j.1, by omega⟩ + 2 : ℕ) : ℝ)) := by
      have hp1 : ∀ i : Fin r,
          1 / ((((n.1 i.castSucc + 2 : ℕ) : ℝ) ^ bExp i) * ((n.1 i.castSucc + 1 : ℕ) : ℝ)) =
            (1 / (((n.1 i.castSucc + 2 : ℕ) : ℝ) ^ (if i = i0 then 1 else 0))) *
              ((1 / (((n.1 i.castSucc + 2 : ℕ) : ℝ) ^ (if i = ij then 1 else 0))) *
                (1 / ((n.1 i.castSucc + 1 : ℕ) : ℝ))) := fun i ↦ by
        dsimp only [bExp]; rw [pow_add, one_div_mul_one_div, one_div_mul_one_div, mul_assoc]
      simp_rw [hp1, Finset.prod_mul_distrib, hsingle i0, hsingle ij]
      rw [show i0.castSucc = 0 from rfl, show ij.castSucc = ⟨j.1, by omega⟩ from rfl]
      simp only [one_div, mul_inv, Finset.prod_inv_distrib]; ring
    rw [hprod_factor]; dsimp only [moneTerm]
    conv_lhs => rw [mul_assoc, one_div_mul_one_div]
    have hanti : ((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ) ≤ ((n.1 ⟨j.1, by omega⟩ + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (n.2 (Fin.mk_le_mk.mpr (by omega))) 2
    gcongr
  have hmone_lt := (tsum_mone_lt ht (by omega : t + 2 ≤ r) hf).le
  refine (measure_mono hcov).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun j _ ↦ (measure_iUnion_le _).trans (hj_bound j)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrew : 2 * (t : ℝ) * MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) *
      (1 / (2 : ℝ) ^ f r) = (t : ℝ) *
      (2 * (MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) / (2 : ℝ) ^ f r)) := by
    ring
  rw [hrew]; exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg t)

/-- **Theorem `\label{eq01}`(i)** (`line 642`): for $f : \mathbb{N} \to [1, +\infty)$ with
$\sum_{r \ge 1} \frac{1}{2^{f(r)}} < +\infty$,
$m\left(\bigcap_{s \ge 1} \bigcup_{r \ge s} \mathcal{V}_r(f)\right) = 0$. -/
theorem measure_iInter_iUnion_zetaStarApproximationLevel_eq_zero {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r)
    (hconv : Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1))) :
    volume (⋂ (s : ℕ) (_ : 1 ≤ s), ⋃ (r : ℕ) (_ : s ≤ r),
      zetaStarApproximationLevel f r) = 0 := by
  set E := ⋂ (s : ℕ) (_ : 1 ≤ s), ⋃ (r : ℕ) (_ : s ≤ r), zetaStarApproximationLevel f r
  have hE_Ioi : E ⊆ Ioi (1 : ℝ) := fun x hx ↦ by
    rcases mem_iUnion₂.mp (mem_iInter₂.mp hx 1 le_rfl) with ⟨_, _, hx_lvl⟩
    rcases mem_zetaStarApproximationLevel_iff.mp hx_lvl with ⟨_, _, hx_ball⟩
    exact (mem_zetaStarApproximationBall_iff.mp hx_ball).1
  have hcov : E ⊆ ⋃ p : ℕ,
      E ∩ Ioo (1 : ℝ) (MultipleZeta.multipleZetaStar (2 :: List.replicate p 1)) := fun x hx ↦ by
    obtain ⟨p, hp⟩ := exists_nat_gt x
    have hle := le_multipleZetaStar_two_cons_replicate_one (p := p + 1) (Nat.succ_pos p)
    rw [Nat.add_sub_cancel] at hle
    exact mem_iUnion.mpr ⟨p, hx, hE_Ioi hx,
      lt_of_lt_of_le (lt_trans hp (by push_cast; linarith)) hle⟩
  refine measure_mono_null hcov (measure_iUnion_null_iff.mpr fun p ↦ ?_)
  set t := p + 1; have ht : 1 ≤ t := Nat.succ_pos p
  let C : ℝ := 2 * (t : ℝ) * MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1)
  let g : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (C * (1 / (2 : ℝ) ^ f (m + 1)))
  have htend := ENNReal.tendsto_sum_nat_add g (hconv.mul_left C).tsum_ofReal_ne_top
  have hle_tail : ∀ m : ℕ, t + 2 ≤ m →
      volume (E ∩ Ioo (1 : ℝ) (MultipleZeta.multipleZetaStar (2 :: List.replicate p 1))) ≤
        ∑' k : ℕ, g (k + m) := fun m hm ↦ by
    have hsub_s :
        E ∩ Ioo (1 : ℝ) (MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1)) ⊆
          ⋃ k : ℕ, zetaStarApproximationLevel f ((k + m) + 1) ∩
            Ioo (1 : ℝ) (MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1)) := by
      rintro x ⟨hxE, hxI⟩
      rcases mem_iUnion₂.mp (mem_iInter₂.mp hxE (m + 1) (by omega)) with ⟨r, hr, hxr⟩
      exact mem_iUnion.mpr ⟨r - (m + 1), by
        rw [show (r - (m + 1) + m) + 1 = r by omega]; exact ⟨hxr, hxI⟩⟩
    exact (measure_mono hsub_s).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun k ↦
      volume_zetaStarApproximationLevel_inter_Ioo_le (r := (k + m) + 1) ht
        (by dsimp [t] at hm ⊢; omega) (hf _ (by omega))))
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend (eventually_atTop.mpr ⟨t + 2, hle_tail⟩))

/-- **Theorem `\label{01}`(i)** (`line 164`): for $f : \mathbb{N} \to [1, +\infty)$, if
$\sum_{r \ge 1} \frac{1}{2^{f(r)}}$ converges, then $m(F_f) = 0$. -/
theorem measure_zetaStarApproximationSet_eq_zero {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r)
    (hconv : Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1))) :
    volume (zetaStarApproximationSet f) = 0 := by
  rw [zetaStarApproximationSet_eq_biInter_biUnion]
  exact measure_iInter_iUnion_zetaStarApproximationLevel_eq_zero hf hconv

/-- Measure-zero corollary $m(B_f) = 0$ (`line 175`) when $\sum_{r \ge 1} \frac{1}{2^{f(r)}}$
converges. -/
theorem measure_dyadicZetaStarApproximationSet_eq_zero {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r)
    (hconv : Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1))) :
    volume (dyadicZetaStarApproximationSet f) = 0 :=
  measure_mono_null (dyadicZetaStarApproximationSet_subset_zetaStarApproximationSet hf)
    (measure_zetaStarApproximationSet_eq_zero hf hconv)

end ConvergentZeroOneLaw

end Papers.arxiv_2503_23286
