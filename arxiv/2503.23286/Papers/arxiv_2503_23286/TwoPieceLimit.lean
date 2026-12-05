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

public import Papers.arxiv_2503_23286.ZeroOneLawConvergent
public import Papers.arxiv_2503_23286.ZetaStarCells

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Asymptotic Vanishing of Truncated Geometric Cell Series (Lemma `\label{2pc}`)

This module formalizes, under standard Lean axioms, Lemma `\label{2pc}` (`lines 883–998`) from
Section 4 of Jiangtao Li, *Diophantine approximation of multiple zeta-star values*
(`Diophantine_approximation_of_multiple_zeta-star_values.tex`,
`arXiv:2503.23286`).

## Main declarations

- `Papers.arxiv_2503_23286.summable_two_pc`: summability of the truncated geometric cell series
  in Lemma `\label{2pc}` for $t \ge 2$ and $p = t + 1 + d$.
- `Papers.arxiv_2503_23286.tendsto_tsum_two_pc_zero_add`: Lemma `\label{2pc}` indexed by
  $d = p - t - 1 \to +\infty$ (`lines 883–998`).
- `Papers.arxiv_2503_23286.tendsto_tsum_two_pc_zero`: Lemma `\label{2pc}` indexed by
  $p \in \{p : \mathbb{N} \mid t + 1 \le p\}$ along `atTop` (`lines 883–895`).

## Source correspondence

Corresponds to Section 4 (`lines 883–998`) of
`Diophantine_approximation_of_multiple_zeta-star_values.tex`:
- **Lemma `\label{2pc}` (`lines 883–998`)**: `summable_two_pc`,
  `tendsto_tsum_two_pc_zero_add`, `tendsto_tsum_two_pc_zero`.

## Formalization Notes

None in Lemma `\label{2pc}`.
-/

public section

namespace Papers.arxiv_2503_23286

open Filter Finset Set
open scoped Topology

private abbrev AntiSeqP (r : ℕ) := {n : Fin r → ℕ // Antitone n}

private lemma isAdmissibleIndex_append_of_one_leP {k w : List ℕ} (hk : IsAdmissibleIndex k)
    (hw : ∀ x ∈ w, 1 ≤ x) : IsAdmissibleIndex (k ++ w) := by
  induction w generalizing k with
  | nil => simpa using hk
  | cons a tl ih =>
    have ha : 1 ≤ a := hw a List.mem_cons_self
    have htl : ∀ x ∈ tl, 1 ≤ x := fun x hx ↦ hw x (List.mem_cons_of_mem a hx)
    simpa using ih (hk.append_singleton ha) htl

private lemma summable_ite_of_nonnegP {α : Type*} {p : α → Prop} {d : ∀ x, Decidable (p x)}
    {g : α → ℝ} (hg : Summable g) (h0 : ∀ x, 0 ≤ g x) :
    Summable (fun x ↦ @ite ℝ (p x) (d x) (g x) 0) :=
  hg.of_nonneg_of_le
    (fun x ↦ by split_ifs; exacts [h0 x, le_rfl])
    (fun x ↦ by split_ifs; exacts [le_rfl, h0 x])

private lemma ite_zero_add_ite_one_leP (m : ℕ) (x : ℝ) :
    (if m = 0 then x else 0) + (if 1 ≤ m then x else 0) = x := by
  rcases m with _ | _ <;> simp

section LemmaTwoPc

private def antitoneSnocEquivP (r : ℕ) :
    AntiSeqP (r + 1) ≃ AntiSeqP r ⊕ AntiSeqP (r + 1) where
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
      exact congrArg Sum.inl (Subtype.ext (funext fun i ↦ by simp))
    | Sum.inr _ => by
      dsimp only; rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero _))]
      exact congrArg Sum.inr (Subtype.ext (funext fun _ ↦ Nat.add_sub_cancel _ 1))

private def antitoneLastFiberEquivP (m : ℕ) :
    AntiSeqP (m + 2) ≃ Σ p : AntiSeqP (m + 1), Fin (p.1 (Fin.last m) + 1) where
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
    suffices ∀ (p' : AntiSeqP (m + 1)) (k' : Fin (p'.1 (Fin.last m) + 1)),
        p' = p → (k' : ℕ) = (k : ℕ) →
        (⟨p', k'⟩ : Σ x : AntiSeqP (m + 1), Fin (x.1 (Fin.last m) + 1)) = ⟨p, k⟩ from
      this _ _ (Subtype.ext (funext fun _ ↦ by dsimp only; simp))
        (by dsimp only; simp)
    rintro p' _ rfl hk; exact congrArg (Sigma.mk p') (Fin.ext hk)

private lemma summable_and_tsum_of_lastFiberP {m : ℕ} {F : AntiSeqP (m + 2) → ℝ}
    {G : AntiSeqP (m + 1) → ℝ} (hF0 : ∀ n, 0 ≤ F n) (hG : Summable G)
    (hfiber : ∀ p, (∑ j : Fin (p.1 (Fin.last m) + 1),
      F ((antitoneLastFiberEquivP m).symm ⟨p, j⟩)) = G p) :
    Summable F ∧ (∑' n, F n) = ∑' p, G p := by
  let eqv := antitoneLastFiberEquivP m
  have hfin : ∀ p : AntiSeqP (m + 1),
      Summable (fun j : Fin (p.1 (Fin.last m) + 1) ↦ F (eqv.symm ⟨p, j⟩)) :=
    fun _ ↦ (hasSum_fintype _).summable
  have hsig : Summable (fun q : Σ p : AntiSeqP (m + 1), Fin (p.1 (Fin.last m) + 1) ↦
      F (eqv.symm q)) := (summable_sigma_of_nonneg fun q ↦ hF0 (eqv.symm q)).mpr
        ⟨hfin, hG.congr fun p ↦ by rw [tsum_fintype, hfiber]⟩
  refine ⟨eqv.symm.summable_iff.mp hsig, ?_⟩
  rw [← eqv.symm.tsum_eq, hsig.tsum_sigma' hfin]
  exact tsum_congr fun p ↦ by rw [tsum_fintype, hfiber]

private lemma multipleZetaStar_ofFn_eqP {r : ℕ} (f : Fin r → ℕ)
    (hadm : IsAdmissibleIndex (List.ofFn f)) :
    Summable (fun n : AntiSeqP r ↦ ∏ i : Fin r, 1 / ((n.1 i + 1 : ℝ) ^ f i)) ∧
      MultipleZeta.multipleZetaStar (List.ofFn f) =
        ∑' n : AntiSeqP r, ∏ i : Fin r, 1 / ((n.1 i + 1 : ℝ) ^ f i) := by
  have hlen : (List.ofFn f).length = r := List.length_ofFn
  let e : AntiSeqP (List.ofFn f).length ≃ AntiSeqP r :=
    { toFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hlen.symm), fun _ _ hij ↦ n.2 hij⟩
      invFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hlen), fun _ _ hij ↦ n.2 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum0 := MultipleZeta.summable_multipleZetaStar
    (fun c hc ↦ hadm.one_le_mem hc) (fun hne ↦ hadm.two_le_head hne)
  have hterm : ∀ n : AntiSeqP r,
      (∏ i : Fin (List.ofFn f).length, 1 / (((e.symm n).1 i + 1 : ℝ) ^ (List.ofFn f)[i])) =
        ∏ i : Fin r, 1 / ((n.1 i + 1 : ℝ) ^ f i) := fun n ↦ by
    rw [← (finCongr hlen).symm.prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ by
      change 1 / ((n.1 ((i.cast hlen.symm).cast hlen) + 1 : ℝ) ^
        (List.ofFn f)[(i.cast hlen.symm).1]) = _
      have hc : (i.cast hlen.symm).cast hlen = i := Fin.ext (by simp)
      rw [hc]; simp
  refine ⟨(e.symm.summable_iff.mpr hsum0).congr hterm, ?_⟩
  rw [MultipleZeta.multipleZetaStar_def, ← e.symm.tsum_eq]
  exact tsum_congr hterm

private def twoPcIndex (t d : ℕ) : List ℕ :=
  (2 :: List.replicate (t - 2) 1) ++ (2 :: List.replicate d 1)

private def twoPcExp (t d : ℕ) (i : Fin (t + d)) : ℕ :=
  if i.1 = 0 ∨ i.1 = t - 1 then 2 else 1

private lemma ofFn_twoPcExp {t : ℕ} (ht : 2 ≤ t) (d : ℕ) :
    List.ofFn (twoPcExp t d) = twoPcIndex t d := by
  have hlen1 : (2 :: List.replicate (t - 2) 1).length = t - 1 := by simp; omega
  unfold twoPcIndex
  refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
  rw [List.getElem_ofFn]
  dsimp only [twoPcExp]
  rcases lt_trichotomy i (t - 1) with hi | rfl | hi
  · rw [List.getElem_append_left (by omega)]
    rcases i with _ | i'
    · simp
    · have hne : i' + 1 ≠ t - 1 := by omega
      simp [hne]
  · rw [List.getElem_append_right (by omega)]
    simp [hlen1]
  · rw [List.getElem_append_right (by omega)]
    have hpos : i - ((t - 2) + 1) = (i - t) + 1 := by omega
    have hne0 : i ≠ 0 := by omega
    have hnet : i ≠ t - 1 := by omega
    simp [hpos, hne0, hnet]

private lemma isAdmissibleIndex_twoPcIndex (t d : ℕ) :
    IsAdmissibleIndex (twoPcIndex t d) := by
  refine isAdmissibleIndex_append_of_one_leP (isAdmissibleIndex_cons_replicate_one le_rfl (t - 2))
    fun x hx ↦ ?_
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · rw [List.eq_of_mem_replicate hx]

private noncomputable def twoPcBase (t d : ℕ) (u : AntiSeqP (t + d)) : ℝ :=
  ∏ i : Fin (t + d), 1 / ((u.1 i + 1 : ℝ) ^ twoPcExp t d i)

private lemma summable_and_tsum_twoPcBase {t : ℕ} (ht : 2 ≤ t) (d : ℕ) :
    Summable (twoPcBase t d) ∧
      (∑' u : AntiSeqP (t + d), twoPcBase t d u) =
        MultipleZeta.multipleZetaStar (twoPcIndex t d) := by
  have hadm : IsAdmissibleIndex (List.ofFn (twoPcExp t d)) := by
    rw [ofFn_twoPcExp ht d]; exact isAdmissibleIndex_twoPcIndex t d
  obtain ⟨hsum, heq⟩ := multipleZetaStar_ofFn_eqP (twoPcExp t d) hadm
  rw [ofFn_twoPcExp ht d] at heq
  exact ⟨hsum, heq.symm⟩

private noncomputable def twoPcMaj (t d : ℕ) (n : AntiSeqP ((t + d) + 1)) : ℝ :=
  twoPcBase t d ⟨fun i ↦ n.1 i.castSucc,
    fun _ _ hij ↦ n.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩

private lemma twoPcMaj_nonneg (t d : ℕ) (n : AntiSeqP ((t + d) + 1)) :
    0 ≤ twoPcMaj t d n := by
  dsimp only [twoPcMaj, twoPcBase]
  exact Finset.prod_nonneg fun _ _ ↦ by positivity

private lemma summable_and_tsum_twoPcMaj_zero {t : ℕ} (ht : 2 ≤ t) :
    Summable (twoPcMaj t 0) ∧
      (∑' n : AntiSeqP ((t + 0) + 1), twoPcMaj t 0 n) =
        MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) := by
  let f1 : Fin t → ℕ := fun i ↦ if i.1 = 0 then 2 else 1
  have hof_f1 : List.ofFn f1 = 2 :: List.replicate (t - 1) 1 := by
    refine List.ext_getElem (by simp [f1]; omega) fun i h1 _ ↦ ?_
    rw [List.getElem_ofFn]; rcases i with _ | _ <;> simp [f1]
  have hadm_f1 : IsAdmissibleIndex (List.ofFn f1) := by
    rw [hof_f1]; exact isAdmissibleIndex_cons_replicate_one le_rfl (t - 1)
  obtain ⟨hsum_f1, heq_f1⟩ := multipleZetaStar_ofFn_eqP f1 hadm_f1
  rw [hof_f1] at heq_f1
  obtain ⟨tm1, htm1⟩ : ∃ m, t = m + 1 := ⟨t - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  let G : AntiSeqP (tm1 + 1) → ℝ := fun p ↦
    ∏ i : Fin (tm1 + 1), 1 / ((p.1 i + 1 : ℝ) ^ (if i.1 = 0 then 2 else 1))
  have hG_sum : Summable G := by subst htm1; exact hsum_f1
  have hG_eq : (∑' p, G p) = MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) := by
    subst htm1; exact heq_f1.symm
  have hres : Summable (twoPcMaj (tm1 + 1) 0) ∧
      (∑' n, twoPcMaj (tm1 + 1) 0 n) = ∑' p, G p := by
    refine summable_and_tsum_of_lastFiberP (m := tm1)
      (fun n ↦ twoPcMaj_nonneg (tm1 + 1) 0 n) hG_sum fun p ↦ ?_
    have hconst : ∀ j : Fin (p.1 (Fin.last tm1) + 1),
        twoPcMaj (tm1 + 1) 0 ((antitoneLastFiberEquivP tm1).symm ⟨p, j⟩) =
          twoPcBase (tm1 + 1) 0 p := fun j ↦ by
      dsimp only [twoPcMaj, twoPcBase]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcast : ((antitoneLastFiberEquivP tm1).symm ⟨p, j⟩).1 i.castSucc = p.1 i := by
        dsimp only [antitoneLastFiberEquivP, Equiv.coe_fn_symm_mk]
        simp
      rw [hcast]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [twoPcBase, G]
    change ((p.1 (Fin.last tm1) + 1 : ℕ) : ℝ) *
        (∏ i : Fin (tm1 + 1), 1 / ((p.1 i + 1 : ℝ) ^ twoPcExp (tm1 + 1) 0 i)) =
      ∏ i : Fin (tm1 + 1), 1 / ((p.1 i + 1 : ℝ) ^ (if i.1 = 0 then 2 else 1))
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hpref : (∏ i : Fin tm1, 1 / ((p.1 i.castSucc + 1 : ℝ) ^
          twoPcExp (tm1 + 1) 0 i.castSucc)) =
        ∏ i : Fin tm1, 1 / ((p.1 i.castSucc + 1 : ℝ) ^
          (if i.castSucc.1 = 0 then 2 else 1)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        have hne : i.1 ≠ tm1 := ne_of_lt i.2
        simp [twoPcExp, hne]
    have hexp_last : twoPcExp (tm1 + 1) 0 (Fin.last tm1) = 2 := by simp [twoPcExp]
    have hne0 : (Fin.last tm1).1 ≠ 0 := by
      have : 1 ≤ tm1 := by omega
      simp; omega
    rw [hpref, hexp_last]
    simp only [hne0, ↓reduceIte, pow_one]
    have hpos : (p.1 (Fin.last tm1) + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hpos]
  subst htm1
  exact ⟨hres.1, hres.2.trans hG_eq⟩

private lemma twoPcMaj_succ_fiber {t : ℕ} (ht : 2 ≤ t) (d : ℕ)
    (p : AntiSeqP ((t + d) + 1)) :
    (∑ j : Fin (p.1 (Fin.last (t + d)) + 1),
      twoPcMaj t (d + 1) ((antitoneLastFiberEquivP (t + d)).symm ⟨p, j⟩)) =
      twoPcMaj t d p := by
  have hconst : ∀ j : Fin (p.1 (Fin.last (t + d)) + 1),
      twoPcMaj t (d + 1) ((antitoneLastFiberEquivP (t + d)).symm ⟨p, j⟩) =
        twoPcBase t (d + 1) p := fun j ↦ by
    dsimp only [twoPcMaj, twoPcBase]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcast : ((antitoneLastFiberEquivP (t + d)).symm ⟨p, j⟩).1 i.castSucc = p.1 i := by
      have hne : (i.castSucc : Fin ((t + (d + 1)) + 1)) ≠ Fin.last ((t + d) + 1) :=
        Fin.ne_of_val_ne (by have := i.2; dsimp; omega)
      dsimp only [antitoneLastFiberEquivP, Equiv.coe_fn_symm_mk]
      rw [dite_eq_right_of_eq_false (eq_false hne)]
      exact congrArg p.1 (Fin.ext rfl)
    rw [hcast]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [twoPcBase, twoPcMaj]
  change ((p.1 (Fin.last (t + d)) + 1 : ℕ) : ℝ) *
      (∏ i : Fin ((t + d) + 1), 1 / ((p.1 i + 1 : ℝ) ^ twoPcExp t (d + 1) i)) =
    ∏ i : Fin (t + d), 1 / ((p.1 i.castSucc + 1 : ℝ) ^ twoPcExp t d i)
  rw [Fin.prod_univ_castSucc]
  have hpref : (∏ i : Fin (t + d), 1 / ((p.1 i.castSucc + 1 : ℝ) ^
        twoPcExp t (d + 1) i.castSucc)) =
      ∏ i : Fin (t + d), 1 / ((p.1 i.castSucc + 1 : ℝ) ^ twoPcExp t d i) :=
    Finset.prod_congr rfl fun i _ ↦ by simp [twoPcExp]
  have hexp_last : twoPcExp t (d + 1) (Fin.last (t + d)) = 1 := by
    dsimp [twoPcExp]
    exact ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h <;> omega
  rw [hpref, hexp_last, pow_one]
  have hpos : (p.1 (Fin.last (t + d)) + 1 : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hpos]

private lemma summable_and_tsum_twoPcMaj {t : ℕ} (ht : 2 ≤ t) (d : ℕ) :
    Summable (twoPcMaj t d) ∧
      (∑' n : AntiSeqP ((t + d) + 1), twoPcMaj t d n) =
        MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) := by
  induction d with
  | zero => exact summable_and_tsum_twoPcMaj_zero ht
  | succ d ih =>
    obtain ⟨hsum, heq⟩ := summable_and_tsum_of_lastFiberP (m := t + d)
      (twoPcMaj_nonneg t (d + 1)) ih.1 (twoPcMaj_succ_fiber ht d)
    exact ⟨hsum, heq.trans ih.2⟩

private lemma tsum_ite_last_eq_zero {r : ℕ} {g : AntiSeqP (r + 1) → ℝ}
    (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n) :
    (∑' n : AntiSeqP (r + 1), if n.1 (Fin.last r) = 0 then g n else 0) =
      ∑' u : AntiSeqP r, g ((antitoneSnocEquivP r).symm (Sum.inl u)) := by
  set f0 : AntiSeqP (r + 1) → ℝ := fun n ↦ if n.1 (Fin.last r) = 0 then g n else 0
  have hf0_sum : Summable f0 :=
    summable_ite_of_nonnegP hg hg0
  have heqv_sum : Summable (fun x ↦ f0 ((antitoneSnocEquivP r).symm x)) :=
    (antitoneSnocEquivP r).symm.summable_iff.mpr hf0_sum
  have hinr_zero : ∀ m : AntiSeqP (r + 1),
      f0 ((antitoneSnocEquivP r).symm (Sum.inr m)) = 0 := fun m ↦ by
    have hne : ((antitoneSnocEquivP r).symm (Sum.inr m)).1 (Fin.last r) ≠ 0 :=
      Nat.succ_ne_zero _
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  have hinl_eq : ∀ u : AntiSeqP r,
      f0 ((antitoneSnocEquivP r).symm (Sum.inl u)) =
        g ((antitoneSnocEquivP r).symm (Sum.inl u)) := fun u ↦ by
    have h0 : ((antitoneSnocEquivP r).symm (Sum.inl u)).1 (Fin.last r) = 0 := by
      dsimp only [antitoneSnocEquivP, Equiv.coe_fn_symm_mk]; simp
    exact ite_eq_left_iff.mpr fun h ↦ (h h0).elim
  rw [← (antitoneSnocEquivP r).symm.tsum_eq,
    Summable.tsum_sum (heqv_sum.comp_injective Sum.inl_injective)
      (heqv_sum.comp_injective Sum.inr_injective),
    tsum_congr hinr_zero, tsum_zero, add_zero, tsum_congr hinl_eq]

private lemma tsum_twoPcMaj_ge_one_base {t : ℕ} (ht : 2 ≤ t) (k : ℕ) :
    (∑' n : AntiSeqP ((t + k) + 1),
      if 1 ≤ n.1 (Fin.last (t + k)) then twoPcMaj t k n else 0) =
      MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) -
        MultipleZeta.multipleZetaStar (twoPcIndex t k) := by
  obtain ⟨hmaj_sum, hmaj_eq⟩ := summable_and_tsum_twoPcMaj ht k
  set f0 : AntiSeqP ((t + k) + 1) → ℝ :=
    fun n ↦ if n.1 (Fin.last (t + k)) = 0 then twoPcMaj t k n else 0
  set f1 : AntiSeqP ((t + k) + 1) → ℝ :=
    fun n ↦ if 1 ≤ n.1 (Fin.last (t + k)) then twoPcMaj t k n else 0
  have hf0_sum : Summable f0 :=
    summable_ite_of_nonnegP hmaj_sum (twoPcMaj_nonneg t k)
  have hf1_sum : Summable f1 :=
    summable_ite_of_nonnegP hmaj_sum (twoPcMaj_nonneg t k)
  have hadd : ∀ n, f0 n + f1 n = twoPcMaj t k n :=
    fun n ↦ ite_zero_add_ite_one_leP (n.1 (Fin.last (t + k))) (twoPcMaj t k n)
  have hinl_base : ∀ u : AntiSeqP (t + k),
      twoPcMaj t k ((antitoneSnocEquivP (t + k)).symm (Sum.inl u)) = twoPcBase t k u := fun u ↦ by
    dsimp only [twoPcMaj, twoPcBase]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcast : ((antitoneSnocEquivP (t + k)).symm (Sum.inl u)).1 i.castSucc = u.1 i := by
      dsimp only [antitoneSnocEquivP, Equiv.coe_fn_symm_mk]; simp
    rw [hcast]
  have hf0_tsum : (∑' n, f0 n) = MultipleZeta.multipleZetaStar (twoPcIndex t k) := by
    rw [tsum_ite_last_eq_zero hmaj_sum (twoPcMaj_nonneg t k), tsum_congr hinl_base,
      (summable_and_tsum_twoPcBase ht k).2]
  have htot : (∑' n, f0 n) + (∑' n, f1 n) =
      MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) := by
    rw [← hf0_sum.tsum_add hf1_sum, tsum_congr hadd, hmaj_eq]
  rw [hf0_tsum] at htot
  exact eq_sub_of_add_eq' htot

private lemma tsum_twoPcMaj_ge_one {t : ℕ} (ht : 2 ≤ t) (k : ℕ) :
    ∀ e : ℕ,
      (∑' n : AntiSeqP ((t + (k + e)) + 1),
        if 1 ≤ n.1 ⟨t + k, by omega⟩ then twoPcMaj t (k + e) n else 0) =
      MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) -
        MultipleZeta.multipleZetaStar (twoPcIndex t k)
  | 0 => by
    simpa [show (⟨t + k, by omega⟩ : Fin ((t + (k + 0)) + 1)) = Fin.last (t + k) from
      Fin.ext (by simp)] using tsum_twoPcMaj_ge_one_base ht k
  | e + 1 => by
    let G : AntiSeqP ((t + (k + e)) + 1) → ℝ :=
      fun p ↦ if 1 ≤ p.1 ⟨t + k, by omega⟩ then twoPcMaj t (k + e) p else 0
    have hG_sum : Summable G :=
      summable_ite_of_nonnegP
        (summable_and_tsum_twoPcMaj ht (k + e)).1 (twoPcMaj_nonneg t (k + e))
    let F : AntiSeqP ((t + (k + (e + 1))) + 1) → ℝ :=
      fun n ↦ if 1 ≤ n.1 ⟨t + k, by omega⟩ then twoPcMaj t (k + (e + 1)) n else 0
    let eqvCast : AntiSeqP (((t + (k + e)) + 1) + 1) ≃ AntiSeqP ((t + (k + (e + 1))) + 1) :=
      { toFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast (by omega)), fun _ _ hij ↦ n.2 hij⟩
        invFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast (by omega)), fun _ _ hij ↦ n.2 hij⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hfib_step : (∑' n : AntiSeqP (((t + (k + e)) + 1) + 1), F (eqvCast n)) =
        ∑' p, G p := by
      refine (summable_and_tsum_of_lastFiberP (m := t + (k + e))
        (fun n ↦ by dsimp only [F]; split_ifs; exacts [twoPcMaj_nonneg _ _ _, le_rfl])
        hG_sum fun p ↦ ?_).2
      have hidx : ∀ j : Fin (p.1 (Fin.last (t + (k + e))) + 1),
          (eqvCast ((antitoneLastFiberEquivP (t + (k + e))).symm ⟨p, j⟩)).1
            ⟨t + k, by omega⟩ = p.1 ⟨t + k, by omega⟩ := fun j ↦ by
        have hne : (⟨t + k, by omega⟩ : Fin (((t + (k + e)) + 1) + 1)) ≠
            Fin.last ((t + (k + e)) + 1) := Fin.ne_of_val_ne (by dsimp; omega)
        dsimp only [eqvCast, antitoneLastFiberEquivP, Equiv.coe_fn_symm_mk]
        change (if h : (⟨t + k, by omega⟩ : Fin (((t + (k + e)) + 1) + 1)) =
            Fin.last ((t + (k + e)) + 1) then j.1
          else p.1 ((⟨t + k, by omega⟩ : Fin (((t + (k + e)) + 1) + 1)).castPred h)) = _
        rw [dite_eq_right_of_eq_false (eq_false hne)]
        exact congrArg p.1 (Fin.ext rfl)
      by_cases hp : 1 ≤ p.1 ⟨t + k, by omega⟩
      · have hterm : ∀ j, F (eqvCast ((antitoneLastFiberEquivP (t + (k + e))).symm ⟨p, j⟩)) =
            twoPcMaj t ((k + e) + 1)
              ((antitoneLastFiberEquivP (t + (k + e))).symm ⟨p, j⟩) := fun j ↦ by
          dsimp only [F]
          rw [hidx j, ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
          dsimp only [twoPcMaj, twoPcBase]
          exact Finset.prod_congr rfl fun i _ ↦ by simp [eqvCast, twoPcExp]
        simp_rw [hterm, twoPcMaj_succ_fiber ht (k + e) p]
        dsimp only [G]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
      · have hterm : ∀ j,
            F (eqvCast ((antitoneLastFiberEquivP (t + (k + e))).symm ⟨p, j⟩)) = 0 := fun j ↦ by
          dsimp only [F]
          rw [hidx j, ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
        simp_rw [hterm, Finset.sum_const_zero]
        dsimp only [G]
        exact (ite_eq_right_iff.mpr fun h ↦ (hp h).elim).symm
    calc
      (∑' n, F n) = ∑' n, F (eqvCast n) := (eqvCast.tsum_eq F).symm
      _ = ∑' p, G p := hfib_step
      _ = _ := tsum_twoPcMaj_ge_one ht k e

/-- Summand of **Lemma `\label{2pc}`** (`lines 889–892`) at depth $p = t + 1 + d$. -/
noncomputable def twoPcTerm (h : ℕ → ℝ) (t d : ℕ)
    (n : {n : Fin ((t + d) + 1) → ℕ // Antitone n}) : ℝ :=
  (1 / (((n.1 0 + 2 : ℕ) : ℝ) *
      (∏ i : Fin t, ((n.1 ⟨i.1, by omega⟩ + 1 : ℕ) : ℝ)) *
      ((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ))) *
    (∏ j : Fin d,
      (1 - (1 / ((n.1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + j.1)) /
        ((n.1 ⟨t + j.1, by omega⟩ + 1 : ℕ) : ℝ)) *
    (1 - (1 / ((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + d))

/-- Explicit definition of `twoPcTerm`. -/
theorem twoPcTerm_def (h : ℕ → ℝ) (t d : ℕ)
    (n : {n : Fin ((t + d) + 1) → ℕ // Antitone n}) :
    twoPcTerm h t d n =
      (1 / (((n.1 0 + 2 : ℕ) : ℝ) *
          (∏ i : Fin t, ((n.1 ⟨i.1, by omega⟩ + 1 : ℕ) : ℝ)) *
          ((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ))) *
        (∏ j : Fin d,
          (1 - (1 / ((n.1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + j.1)) /
            ((n.1 ⟨t + j.1, by omega⟩ + 1 : ℕ) : ℝ)) *
        (1 - (1 / ((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + d)) := by
  unfold twoPcTerm; rfl

/-- Nonnegativity and unit upper bound for $1 - (1 / x)^y$ when $x \ge 2$ and $y \ge 1$. -/
theorem one_sub_inv_rpow_bounds {x y : ℝ} (hx : 2 ≤ x) (hy : 1 ≤ y) :
    0 ≤ 1 - (1 / x) ^ y ∧ 1 - (1 / x) ^ y ≤ 1 := by
  have hx_pos : 0 < x := by linarith
  have h1x_nn : 0 ≤ 1 / x := by positivity
  have h1x_le : 1 / x ≤ 1 := div_le_one_of_le₀ (by linarith) hx_pos.le
  refine ⟨sub_nonneg.mpr (Real.rpow_le_one h1x_nn h1x_le (by linarith)), ?_⟩
  linarith [Real.rpow_nonneg h1x_nn y]

/-- Nonnegativity of `twoPcTerm` for $h : \mathbb{N} \to [1, +\infty)$ and $t \ge 2$. -/
theorem twoPcTerm_nonneg {h : ℕ → ℝ} (hh : ∀ r : ℕ, 1 ≤ r → 1 ≤ h r)
    {t : ℕ} (ht : 2 ≤ t) (d : ℕ) (n : {n : Fin ((t + d) + 1) → ℕ // Antitone n}) :
    0 ≤ twoPcTerm h t d n := by
  rw [twoPcTerm_def]
  refine mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ ?_)) ?_
  · exact div_nonneg (one_sub_inv_rpow_bounds
      (x := ((n.1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ))
      (by exact_mod_cast Nat.le_add_left 2 _)
      (hh (t + j.1) (by omega))).1 (by positivity)
  · exact (one_sub_inv_rpow_bounds
      (x := ((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ))
      (by exact_mod_cast Nat.le_add_left 2 _)
      (hh (t + d) (by omega))).1

private lemma prefix_le_twoPcBase_zero {t : ℕ} (ht : 2 ≤ t) (u : AntiSeqP t) :
    1 / (((u.1 ⟨0, by omega⟩ + 2 : ℕ) : ℝ) *
        (∏ i : Fin t, ((u.1 i + 1 : ℕ) : ℝ)) *
        ((u.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ)) ≤
      ∏ i : Fin t, 1 / ((u.1 i + 1 : ℝ) ^ (if i.1 = 0 ∨ i.1 = t - 1 then 2 else 1)) := by
  let i0 : Fin t := ⟨0, by omega⟩
  let it : Fin t := ⟨t - 1, by omega⟩
  have hsingle : ∀ idx : Fin t,
      (∏ i : Fin t, ((u.1 i + 1 : ℝ) ^ (if i = idx then 1 else 0))) = (u.1 idx + 1 : ℝ) :=
    fun idx ↦ by
      simp_rw [fun i : Fin t ↦ (show (u.1 i + 1 : ℝ) ^ (if i = idx then 1 else 0) =
        if i = idx then (u.1 idx + 1 : ℝ) else 1 by split_ifs with hi <;> simp [hi])]
      simp
  have hprod_eq : (∏ i : Fin t, ((u.1 i + 1 : ℝ) ^
        (if i.1 = 0 ∨ i.1 = t - 1 then 2 else 1))) =
      (u.1 i0 + 1 : ℝ) * (∏ i : Fin t, (u.1 i + 1 : ℝ)) * (u.1 it + 1 : ℝ) := by
    have hexp : ∀ i : Fin t, (if i.1 = 0 ∨ i.1 = t - 1 then 2 else 1) =
        (if i = i0 then 1 else 0) + 1 + (if i = it then 1 else 0) := fun i ↦ by
      have h0 : (i = i0) ↔ i.1 = 0 := Fin.ext_iff
      have ht' : (i = it) ↔ i.1 = t - 1 := Fin.ext_iff
      simp only [h0, ht']; split_ifs <;> omega
    simp_rw [hexp, pow_add, pow_one, Finset.prod_mul_distrib, hsingle i0, hsingle it]
  simp only [one_div]
  rw [Finset.prod_inv_distrib]
  refine inv_anti₀ (by positivity) ?_
  rw [hprod_eq]
  have h1 : (u.1 i0 + 1 : ℝ) ≤ ((u.1 ⟨0, by omega⟩ + 2 : ℕ) : ℝ) := by
    dsimp [i0]; push_cast; linarith
  have h2 : (∏ i : Fin t, (u.1 i + 1 : ℝ)) = ∏ i : Fin t, ((u.1 i + 1 : ℕ) : ℝ) :=
    Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl
  have h3 : (u.1 it + 1 : ℝ) ≤ ((u.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ) := by
    dsimp [it]; push_cast; linarith
  rw [h2]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ ↦ by positivity))
    h3 (by positivity) (by positivity)

private lemma twoPcTerm_le_twoPcMaj {h : ℕ → ℝ} (hh : ∀ r : ℕ, 1 ≤ r → 1 ≤ h r)
    {t : ℕ} (ht : 2 ≤ t) (d : ℕ) (n : AntiSeqP ((t + d) + 1)) :
    twoPcTerm h t d n ≤ twoPcMaj t d n := by
  rw [twoPcTerm_def]
  dsimp only [twoPcMaj, twoPcBase]
  rw [Fin.prod_univ_add]
  let u0 : AntiSeqP t :=
    ⟨fun i ↦ n.1 ⟨i.1, by omega⟩, fun _ _ hij ↦ n.2 (Fin.mk_le_mk.mpr hij)⟩
  have hpref_le : 1 / (((n.1 0 + 2 : ℕ) : ℝ) *
        (∏ i : Fin t, ((n.1 ⟨i.1, by omega⟩ + 1 : ℕ) : ℝ)) *
        ((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ)) ≤
      ∏ i : Fin t, 1 / ((n.1 (Fin.castAdd d i).castSucc + 1 : ℝ) ^
        twoPcExp t d (Fin.castAdd d i)) := by
    have hu0_0 : u0.1 ⟨0, by omega⟩ = n.1 0 := rfl
    rw [← hu0_0]
    refine (prefix_le_twoPcBase_zero ht u0).trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
    dsimp [u0, twoPcExp]; rfl
  have hmid_le : (∏ j : Fin d,
        (1 - (1 / ((n.1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + j.1)) /
          ((n.1 ⟨t + j.1, by omega⟩ + 1 : ℕ) : ℝ)) ≤
      ∏ j : Fin d, 1 / ((n.1 (Fin.natAdd t j).castSucc + 1 : ℝ) ^
        twoPcExp t d (Fin.natAdd t j)) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ div_nonneg
      (one_sub_inv_rpow_bounds (x := ((n.1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ))
        (by exact_mod_cast Nat.le_add_left 2 _)
        (hh (t + j.1) (by omega))).1 (by positivity)) fun j _ ↦ ?_
    have hexp : twoPcExp t d (Fin.natAdd t j) = 1 := by
      dsimp [twoPcExp, Fin.natAdd]
      exact ite_eq_right_iff.mpr fun h0 ↦ by rcases h0 with h0 | h0 <;> omega
    rw [hexp, pow_one]
    have hub := (one_sub_inv_rpow_bounds
      (x := ((n.1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ))
      (by exact_mod_cast Nat.le_add_left 2 _) (hh (t + j.1) (by omega))).2
    have hden : ((n.1 ⟨t + j.1, by omega⟩ + 1 : ℕ) : ℝ) =
        (n.1 (Fin.natAdd t j).castSucc + 1 : ℝ) := by
      push_cast; rfl
    rw [hden]
    exact div_le_div_of_nonneg_right hub (by positivity)
  have hlast_le : 1 - (1 / ((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + d) ≤ 1 :=
    (one_sub_inv_rpow_bounds (x := ((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ))
      (by exact_mod_cast Nat.le_add_left 2 _)
      (hh (t + d) (by omega))).2
  calc
    _ ≤ (∏ i : Fin t, 1 / ((n.1 (Fin.castAdd d i).castSucc + 1 : ℝ) ^
          twoPcExp t d (Fin.castAdd d i))) *
        (∏ j : Fin d, 1 / ((n.1 (Fin.natAdd t j).castSucc + 1 : ℝ) ^
          twoPcExp t d (Fin.natAdd t j))) * 1 := by
      refine mul_le_mul (mul_le_mul hpref_le hmid_le ?_
          (Finset.prod_nonneg fun _ _ ↦ by positivity))
        hlast_le ?_ (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (Finset.prod_nonneg fun _ _ ↦ by positivity))
      · exact Finset.prod_nonneg fun j _ ↦ div_nonneg
          (one_sub_inv_rpow_bounds (x := ((n.1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ))
            (by exact_mod_cast Nat.le_add_left 2 _)
            (hh (t + j.1) (by omega))).1 (by positivity)
      · exact (one_sub_inv_rpow_bounds (x := ((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ))
          (by exact_mod_cast Nat.le_add_left 2 _)
          (hh (t + d) (by omega))).1
    _ = _ := by rw [mul_one]

/-- Summability of `twoPcTerm h t d` for $h : \mathbb{N} \to [1, +\infty)$ and $t \ge 2$. -/
theorem summable_twoPcTerm {h : ℕ → ℝ} (hh : ∀ r : ℕ, 1 ≤ r → 1 ≤ h r)
    {t : ℕ} (ht : 2 ≤ t) (d : ℕ) :
    Summable (twoPcTerm h t d) :=
  (summable_and_tsum_twoPcMaj ht d).1.of_nonneg_of_le
    (twoPcTerm_nonneg hh ht d) (twoPcTerm_le_twoPcMaj hh ht d)

/-- Summability of the truncated geometric cell sum in **Lemma `\label{2pc}`** (`lines 889–892`)
for $t \ge 2$ and $p = t + 1 + d$. -/
theorem summable_two_pc {h : ℕ → ℝ} (hh : ∀ r : ℕ, 1 ≤ r → 1 ≤ h r)
    {t : ℕ} (ht : 2 ≤ t) (d : ℕ) :
    Summable (fun n : {n : Fin ((t + d) + 1) → ℕ // Antitone n} ↦
      (1 / (((n.1 0 + 2 : ℕ) : ℝ) *
          (∏ i : Fin t, ((n.1 ⟨i.1, by omega⟩ + 1 : ℕ) : ℝ)) *
          ((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ))) *
        (∏ j : Fin d,
          (1 - (1 / ((n.1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + j.1)) /
            ((n.1 ⟨t + j.1, by omega⟩ + 1 : ℕ) : ℝ)) *
        (1 - (1 / ((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + d))) :=
  (summable_twoPcTerm hh ht d).congr fun n ↦ twoPcTerm_def h t d n

private lemma tsum_twoPcTerm_eq_zero_part_le {h : ℕ → ℝ} (hh : ∀ r : ℕ, 1 ≤ r → 1 ≤ h r)
    {t : ℕ} (ht : 2 ≤ t) (k e : ℕ) :
    (∑' n : AntiSeqP ((t + (k + e)) + 1),
      if n.1 ⟨t + k, by omega⟩ = 0 then twoPcTerm h t (k + e) n else 0) ≤
      (∏ r ∈ Finset.range (e + 1), (1 - 1 / (2 : ℝ) ^ h (t + k + r))) *
        MultipleZeta.multipleZetaStar (twoPcIndex t k) := by
  have hinv_two_rpow : ∀ y : ℝ, (1 / (2 : ℝ)) ^ y = 1 / (2 : ℝ) ^ y := fun y ↦ by
    rw [Real.div_rpow zero_le_one zero_le_two, Real.one_rpow]
  set P : ℝ := ∏ r ∈ Finset.range (e + 1), (1 - 1 / (2 : ℝ) ^ h (t + k + r))
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun r _ ↦ by
    have hb := (one_sub_inv_rpow_bounds (x := 2) le_rfl (hh (t + k + r) (by omega))).1
    rwa [hinv_two_rpow] at hb
  let proj : AntiSeqP ((t + (k + e)) + 1) → AntiSeqP (t + k) := fun n ↦
    ⟨fun i ↦ n.1 ⟨i.1, by omega⟩, fun _ _ hij ↦ n.2 (Fin.mk_le_mk.mpr hij)⟩
  let pad : AntiSeqP (t + k) → AntiSeqP ((t + (k + e)) + 1) := fun u ↦
    ⟨fun i ↦ if hi : i.1 < t + k then u.1 ⟨i.1, hi⟩ else 0, fun i j hij ↦ by
      dsimp only; split_ifs with hj hi
      · exact u.2 (Fin.mk_le_mk.mpr hij)
      · omega
      · exact Nat.zero_le _
      · exact le_rfl⟩
  have hpad_inj : Function.Injective pad := fun u₁ u₂ heq ↦
    Subtype.ext (funext fun i ↦ by
      have h := congrArg (fun x ↦ x.1 ⟨i.1, by omega⟩) heq
      simpa [pad, i.2] using h)
  have hpad_left : ∀ n : AntiSeqP ((t + (k + e)) + 1),
      n.1 ⟨t + k, by omega⟩ = 0 → pad (proj n) = n := fun n hn0 ↦
    Subtype.ext (funext fun i ↦ by
      dsimp only [pad, proj]
      split_ifs with hi
      · rfl
      · have hle : n.1 i ≤ n.1 ⟨t + k, by omega⟩ := n.2 (Fin.mk_le_mk.mpr (by omega))
        omega)
  let lhsTerm : AntiSeqP ((t + (k + e)) + 1) → ℝ :=
    fun n ↦ if n.1 ⟨t + k, by omega⟩ = 0 then twoPcTerm h t (k + e) n else 0
  have hlhs_sum : Summable lhsTerm :=
    summable_ite_of_nonnegP
      (summable_twoPcTerm hh ht (k + e)) (twoPcTerm_nonneg hh ht (k + e))
  have hterm_pad_le : ∀ u : AntiSeqP (t + k),
      lhsTerm (pad u) ≤ P * twoPcBase t k u := fun u ↦ by
    dsimp only [lhsTerm]
    split_ifs with h0
    · rw [twoPcTerm_def]
      rw [Fin.prod_univ_add]
      let u0 : AntiSeqP t :=
        ⟨fun i ↦ u.1 ⟨i.1, by omega⟩, fun _ _ hij ↦ u.2 (Fin.mk_le_mk.mpr hij)⟩
      have hpref_eq : 1 / ((((pad u).1 0 + 2 : ℕ) : ℝ) *
            (∏ i : Fin t, (((pad u).1 ⟨i.1, by omega⟩ + 1 : ℕ) : ℝ)) *
            (((pad u).1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ)) =
          1 / (((u0.1 ⟨0, by omega⟩ + 2 : ℕ) : ℝ) *
            (∏ i : Fin t, ((u0.1 i + 1 : ℕ) : ℝ)) *
            ((u0.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ)) := by
        dsimp [pad, u0]
        have h0_lt : 0 < t + k := by omega
        have ht_lt : t - 1 < t + k := by omega
        simp only [h0_lt, ht_lt, ↓reduceDIte]
        congr 3
        exact Finset.prod_congr rfl fun i _ ↦ by
          simp [show i.1 < t + k by omega]
      have hmid1_eq :
          (∏ i : Fin k,
            (1 - (1 / (((pad u).1 ⟨t + (Fin.castAdd e i).1, by omega⟩ + 2 : ℕ) : ℝ)) ^
                h (t + (Fin.castAdd e i).1)) /
              (((pad u).1 ⟨t + (Fin.castAdd e i).1, by omega⟩ + 1 : ℕ) : ℝ)) =
          ∏ j : Fin k,
            (1 - (1 / (((pad u).1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + j.1)) /
              (((pad u).1 ⟨t + j.1, by omega⟩ + 1 : ℕ) : ℝ) :=
        Finset.prod_congr rfl fun _ _ ↦ rfl
      have hmid2_eq :
          (∏ i : Fin e,
            (1 - (1 / (((pad u).1 ⟨t + (Fin.natAdd k i).1, by omega⟩ + 2 : ℕ) : ℝ)) ^
                h (t + (Fin.natAdd k i).1)) /
              (((pad u).1 ⟨t + (Fin.natAdd k i).1, by omega⟩ + 1 : ℕ) : ℝ)) =
          ∏ j : Fin e,
            (1 - (1 / (((pad u).1 ⟨t + (k + j.1), by omega⟩ + 2 : ℕ) : ℝ)) ^
                h (t + (k + j.1))) /
              (((pad u).1 ⟨t + (k + j.1), by omega⟩ + 1 : ℕ) : ℝ) :=
        Finset.prod_congr rfl fun _ _ ↦ rfl
      have hmid1_le : (∏ j : Fin k,
            (1 - (1 / (((pad u).1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + j.1)) /
              (((pad u).1 ⟨t + j.1, by omega⟩ + 1 : ℕ) : ℝ)) ≤
          ∏ j : Fin k, 1 / ((u.1 (Fin.natAdd t j) + 1 : ℝ) ^
            twoPcExp t k (Fin.natAdd t j)) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ div_nonneg
          (one_sub_inv_rpow_bounds
            (x := (((pad u).1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ))
            (by exact_mod_cast Nat.le_add_left 2 _)
            (hh (t + j.1) (by omega))).1 (by positivity)) fun j _ ↦ ?_
        have hexp : twoPcExp t k (Fin.natAdd t j) = 1 := by
          dsimp [twoPcExp, Fin.natAdd]
          exact ite_eq_right_iff.mpr fun hc ↦ by rcases hc with hc | hc <;> omega
        rw [hexp, pow_one]
        have hub := (one_sub_inv_rpow_bounds
          (x := (((pad u).1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ))
          (by exact_mod_cast Nat.le_add_left 2 _) (hh (t + j.1) (by omega))).2
        have hpad_j : (((pad u).1 ⟨t + j.1, by omega⟩ + 1 : ℕ) : ℝ) =
            (u.1 (Fin.natAdd t j) + 1 : ℝ) := by
          dsimp [pad, Fin.natAdd]
          simp [show t + j.1 < t + k by omega]
        rw [hpad_j]
        exact div_le_div_of_nonneg_right hub (by positivity)
      have htail_eq :
          (∏ j : Fin e,
            (1 - (1 / (((pad u).1 ⟨t + (k + j.1), by omega⟩ + 2 : ℕ) : ℝ)) ^
                h (t + (k + j.1))) /
              (((pad u).1 ⟨t + (k + j.1), by omega⟩ + 1 : ℕ) : ℝ)) *
            (1 - (1 / (((pad u).1 ⟨t + (k + e), by omega⟩ + 2 : ℕ) : ℝ)) ^
              h (t + (k + e))) = P := by
        dsimp only [P]
        rw [Finset.prod_range_succ, ← Fin.prod_univ_eq_prod_range]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hpad_z : (pad u).1 ⟨t + (k + j.1), by omega⟩ = 0 := by
            dsimp [pad]; simp [show ¬ (t + (k + j.1) < t + k) by omega]
          rw [hpad_z]
          simp only [Nat.zero_add, Nat.cast_one, div_one, Nat.cast_ofNat,
            Nat.add_assoc t k j.1, hinv_two_rpow]
        · have hpad_z : (pad u).1 ⟨t + (k + e), by omega⟩ = 0 := by
            dsimp [pad]; simp [show ¬ (t + (k + e) < t + k) by omega]
          rw [hpad_z]
          simp only [Nat.zero_add, Nat.cast_ofNat, Nat.add_assoc t k e, hinv_two_rpow]
      have hbase_split : twoPcBase t k u =
          (∏ i : Fin t, 1 / ((u0.1 i + 1 : ℝ) ^ (if i.1 = 0 ∨ i.1 = t - 1 then 2 else 1))) *
            ∏ j : Fin k, 1 / ((u.1 (Fin.natAdd t j) + 1 : ℝ) ^
              twoPcExp t k (Fin.natAdd t j)) := by
        dsimp only [twoPcBase]
        rw [Fin.prod_univ_add]
        rfl
      rw [hpref_eq, hmid1_eq, hmid2_eq]
      set A := 1 / (((u0.1 ⟨0, by omega⟩ + 2 : ℕ) : ℝ) *
        (∏ i : Fin t, ((u0.1 i + 1 : ℕ) : ℝ)) *
        ((u0.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ))
      set B1 := ∏ j : Fin k,
        (1 - (1 / (((pad u).1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + j.1)) /
          (((pad u).1 ⟨t + j.1, by omega⟩ + 1 : ℕ) : ℝ)
      set B2 := ∏ j : Fin e,
        (1 - (1 / (((pad u).1 ⟨t + (k + j.1), by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + (k + j.1))) /
          (((pad u).1 ⟨t + (k + j.1), by omega⟩ + 1 : ℕ) : ℝ)
      set C := 1 - (1 / (((pad u).1 ⟨t + (k + e), by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + (k + e))
      have reassoc : A * (B1 * B2) * C = (A * B1) * (B2 * C) := by ring
      rw [reassoc, htail_eq]
      calc
        (A * B1) * P ≤
            ((∏ i : Fin t, 1 / ((u0.1 i + 1 : ℝ) ^
                (if i.1 = 0 ∨ i.1 = t - 1 then 2 else 1))) *
              (∏ j : Fin k, 1 / ((u.1 (Fin.natAdd t j) + 1 : ℝ) ^
                twoPcExp t k (Fin.natAdd t j)))) * P := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul (prefix_le_twoPcBase_zero ht u0) hmid1_le ?_
              (Finset.prod_nonneg fun _ _ ↦ by positivity)) hP_nn
          exact Finset.prod_nonneg fun j _ ↦ div_nonneg
            (one_sub_inv_rpow_bounds
              (x := (((pad u).1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ))
              (by exact_mod_cast Nat.le_add_left 2 _)
              (hh (t + j.1) (by omega))).1 (by positivity)
        _ = P * twoPcBase t k u := by rw [← hbase_split, mul_comm]
    · exact mul_nonneg hP_nn (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have htsum_eq_pad : (∑' n, lhsTerm n) = ∑' u, lhsTerm (pad u) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun u ↦ pad u.1) (fun _ _ h ↦ Subtype.ext (hpad_inj h))
      (fun n hn ↦ ?_) (fun _ ↦ rfl)
    have hn0 : n.1 ⟨t + k, by omega⟩ = 0 := by
      by_contra hne
      exact hn (by simp [lhsTerm, hne])
    have hu_mem : lhsTerm (pad (proj n)) ≠ 0 := by rwa [hpad_left n hn0]
    exact ⟨⟨proj n, Function.mem_support.mpr hu_mem⟩, hpad_left n hn0⟩
  obtain ⟨hbase_sum, hbase_eq⟩ := summable_and_tsum_twoPcBase ht k
  rw [htsum_eq_pad, ← hbase_eq, ← tsum_mul_left]
  exact (hlhs_sum.comp_injective hpad_inj).tsum_le_tsum hterm_pad_le (hbase_sum.mul_left P)

/-- **Lemma `\label{2pc}`** (`twoPcTerm` limit form, `lines 883–998`): for
$h : \mathbb{N} \to [1, +\infty)$ with $\sum_{r \ge 1} \frac{1}{2^{h(r)}}$ divergent and $t \ge 2$,
$\lim_{d \to +\infty} \sum_n \mathrm{twoPcTerm}(h, t, d, n) = 0$. -/
theorem tendsto_tsum_twoPcTerm_zero {h : ℕ → ℝ}
    (hh : ∀ r : ℕ, 1 ≤ r → 1 ≤ h r)
    (hdiv : ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ h (r + 1)))
    {t : ℕ} (ht : 2 ≤ t) :
    Tendsto (fun d : ℕ ↦ ∑' n, twoPcTerm h t d n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hs0 : IsAdmissibleIndex (2 :: List.replicate (t - 2) 1) :=
    isAdmissibleIndex_cons_replicate_one le_rfl (t - 2)
  have happ_lim : MultipleZeta.multipleZetaStar ((2 :: List.replicate (t - 2) 1) ++ [1]) =
      MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) := by
    have hrep : List.replicate (t - 2) 1 ++ [1] = List.replicate (t - 1) 1 := by
      rw [← List.replicate_succ', show (t - 2) + 1 = t - 1 by omega]
    rw [List.cons_append, hrep]
  have htend_idx : Tendsto (fun k : ℕ ↦ MultipleZeta.multipleZetaStar (twoPcIndex t k))
      atTop (𝓝 (MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1))) := by
    rw [← happ_lim]
    exact tendsto_multipleZetaStar_append_succ_replicate_one hs0 (k := 1) le_rfl
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htend_idx) (ε / 2) (half_pos hε)
  have htail_lt : MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) -
      MultipleZeta.multipleZetaStar (twoPcIndex t k) < ε / 2 := by
    have hd := hk k le_rfl
    rw [Real.dist_eq] at hd
    exact (le_abs_self _).trans_lt (by rwa [abs_sub_comm] at hd)
  let mShift : ℕ := (t + k) - 1
  let hShift : ℕ → ℝ := fun r ↦ h (r + mShift)
  have hhShift : ∀ r : ℕ, 1 ≤ r → 1 ≤ hShift r := fun r hr ↦ hh _ (by omega)
  have hdivShift : ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ hShift (r + 1)) := by
    intro hsumS
    have hrew : (fun r : ℕ ↦ 1 / (2 : ℝ) ^ hShift (r + 1)) =
        fun r : ℕ ↦ 1 / (2 : ℝ) ^ h ((r + mShift) + 1) := funext fun r ↦ by
      dsimp [hShift]; rw [Nat.add_right_comm]
    rw [hrew] at hsumS
    exact hdiv ((summable_nat_add_iff mShift).mp hsumS)
  have hprod_zero := tendsto_prod_one_sub_two_rpow_neg_zero hhShift hdivShift
  have hprod_mul : Tendsto (fun l : ℕ ↦
      (∏ r ∈ Finset.range l, (1 - 1 / (2 : ℝ) ^ h (t + k + r))) *
        MultipleZeta.multipleZetaStar (twoPcIndex t k)) atTop (𝓝 0) := by
    have hcongr : ∀ l : ℕ,
        (∏ r ∈ Finset.range l, (1 - 1 / (2 : ℝ) ^ hShift (r + 1))) *
            MultipleZeta.multipleZetaStar (twoPcIndex t k) =
          (∏ r ∈ Finset.range l, (1 - 1 / (2 : ℝ) ^ h (t + k + r))) *
            MultipleZeta.multipleZetaStar (twoPcIndex t k) := fun l ↦ by
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      dsimp [hShift, mShift]
      have hidx : r + 1 + (t + k - 1) = t + k + r := by omega
      rw [hidx]
    simpa using
      (hprod_zero.mul_const (MultipleZeta.multipleZetaStar (twoPcIndex t k))).congr hcongr
  obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.mp hprod_mul) (ε / 2) (half_pos hε)
  refine ⟨k + L, fun d hd ↦ ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = k + e := ⟨d - k, (Nat.add_sub_of_le (by omega)).symm⟩
  have he_ge : L ≤ e + 1 := by omega
  have hprod_lt : (∏ r ∈ Finset.range (e + 1), (1 - 1 / (2 : ℝ) ^ h (t + k + r))) *
      MultipleZeta.multipleZetaStar (twoPcIndex t k) < ε / 2 := by
    have hdL := hL (e + 1) he_ge
    rw [Real.dist_eq, sub_zero] at hdL
    exact (le_abs_self _).trans_lt hdL
  have hnn : 0 ≤ ∑' n, twoPcTerm h t (k + e) n :=
    tsum_nonneg (twoPcTerm_nonneg hh ht (k + e))
  let f0 : AntiSeqP ((t + (k + e)) + 1) → ℝ :=
    fun n ↦ if n.1 ⟨t + k, by omega⟩ = 0 then twoPcTerm h t (k + e) n else 0
  let f1 : AntiSeqP ((t + (k + e)) + 1) → ℝ :=
    fun n ↦ if 1 ≤ n.1 ⟨t + k, by omega⟩ then twoPcTerm h t (k + e) n else 0
  have ht_sum : Summable (twoPcTerm h t (k + e)) := summable_twoPcTerm hh ht (k + e)
  have hf0_sum : Summable f0 :=
    summable_ite_of_nonnegP ht_sum (twoPcTerm_nonneg hh ht (k + e))
  have hf1_sum : Summable f1 :=
    summable_ite_of_nonnegP ht_sum (twoPcTerm_nonneg hh ht (k + e))
  have hsplit_eq : (∑' n, twoPcTerm h t (k + e) n) = (∑' n, f0 n) + (∑' n, f1 n) := by
    rw [← hf0_sum.tsum_add hf1_sum]
    exact tsum_congr fun n ↦
      (ite_zero_add_ite_one_leP (n.1 ⟨t + k, by omega⟩) (twoPcTerm h t (k + e) n)).symm
  let gm : AntiSeqP ((t + (k + e)) + 1) → ℝ :=
    fun m ↦ if 1 ≤ m.1 ⟨t + k, by omega⟩ then twoPcMaj t (k + e) m else 0
  have hgm_sum : Summable gm :=
    summable_ite_of_nonnegP
      (summable_and_tsum_twoPcMaj ht (k + e)).1 (twoPcMaj_nonneg t (k + e))
  have hf1_le : (∑' n, f1 n) ≤
      MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) -
        MultipleZeta.multipleZetaStar (twoPcIndex t k) := by
    rw [← tsum_twoPcMaj_ge_one ht k e]
    refine hf1_sum.tsum_le_tsum (fun n ↦ ?_) hgm_sum
    dsimp only [f1]
    split_ifs
    · exact twoPcTerm_le_twoPcMaj hh ht (k + e) n
    · exact le_rfl
  have hf0_le := tsum_twoPcTerm_eq_zero_part_le hh ht k e
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hsplit_eq]
  change (∑' n, f0 n) + (∑' n, f1 n) < ε
  linarith

/-- **Lemma `\label{2pc}`** ($d = p - t - 1$ indexed form, `lines 883–998`): for
$h : \mathbb{N} \to [1, +\infty)$ with $\sum_{r \ge 1} \frac{1}{2^{h(r)}}$ divergent and $t \ge 2$,
the truncated geometric cell sum at depth $p = t + 1 + d$ tends to $0$ as $d \to +\infty$. -/
theorem tendsto_tsum_two_pc_zero_add {h : ℕ → ℝ}
    (hh : ∀ r : ℕ, 1 ≤ r → 1 ≤ h r)
    (hdiv : ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ h (r + 1)))
    {t : ℕ} (ht : 2 ≤ t) :
    Tendsto (fun d : ℕ ↦
      ∑' n : {n : Fin ((t + d) + 1) → ℕ // Antitone n},
        (1 / (((n.1 0 + 2 : ℕ) : ℝ) *
            (∏ i : Fin t, ((n.1 ⟨i.1, by omega⟩ + 1 : ℕ) : ℝ)) *
            ((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ))) *
          (∏ j : Fin d,
            (1 - (1 / ((n.1 ⟨t + j.1, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + j.1)) /
              ((n.1 ⟨t + j.1, by omega⟩ + 1 : ℕ) : ℝ)) *
          (1 - (1 / ((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + d)))
      atTop (𝓝 0) :=
  (tendsto_tsum_twoPcTerm_zero hh hdiv ht).congr fun d ↦
    tsum_congr fun n ↦ twoPcTerm_def h t d n

/-- **Lemma `\label{2pc}`** (`p ≥ t + 1` subtype limit form, `lines 883–895`): as
$p \to +\infty$ ($p \ge t + 1$),
$\sum_{n_1 \ge \cdots \ge n_p \ge 2} \frac{1}{n_1(n_1 - 1)\cdots(n_t - 1) n_t}
\prod_{j=0}^{p-t-2} \frac{1 - (1/n_{t+1+j})^{h(t+j)}}{n_{t+1+j} - 1}
\left(1 - (1/n_p)^{h(p-1)}\right) \to 0$. -/
theorem tendsto_tsum_two_pc_zero {h : ℕ → ℝ}
    (hh : ∀ r : ℕ, 1 ≤ r → 1 ≤ h r)
    (hdiv : ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ h (r + 1)))
    {t : ℕ} (ht : 2 ≤ t) :
    Tendsto (fun p : {p : ℕ // t + 1 ≤ p} ↦
      ∑' n : {n : Fin p.1 → ℕ // Antitone n},
        (1 / (((n.1 ⟨0, by have := p.2; omega⟩ + 2 : ℕ) : ℝ) *
            (∏ i : Fin t, ((n.1 ⟨i.1, by have := p.2; omega⟩ + 1 : ℕ) : ℝ)) *
            ((n.1 ⟨t - 1, by have := p.2; omega⟩ + 2 : ℕ) : ℝ))) *
          (∏ j : Fin (p.1 - 1 - t),
            (1 - (1 / ((n.1 ⟨t + j.1, by have := p.2; omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + j.1)) /
              ((n.1 ⟨t + j.1, by have := p.2; omega⟩ + 1 : ℕ) : ℝ)) *
          (1 - (1 / ((n.1 ⟨p.1 - 1, by have := p.2; omega⟩ + 2 : ℕ) : ℝ)) ^ h (p.1 - 1)))
      atTop (𝓝 0) := by
  have htend_d : Tendsto (fun p : {p : ℕ // t + 1 ≤ p} ↦ p.1 - (t + 1)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨⟨t + 1 + b, by omega⟩, fun p hp ↦ by
      have : t + 1 + b ≤ p.1 := Subtype.mk_le_mk.mp hp; omega⟩
  refine ((tendsto_tsum_two_pc_zero_add hh hdiv ht).comp htend_d).congr fun p ↦ ?_
  dsimp only [Function.comp_def]
  set d := p.1 - (t + 1)
  have hp_eq : (t + d) + 1 = p.1 := by have := p.2; omega
  have hd_eq : d = p.1 - 1 - t := by have := p.2; omega
  let eqv : AntiSeqP ((t + d) + 1) ≃ AntiSeqP p.1 :=
    { toFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hp_eq.symm), fun _ _ hij ↦ n.2 hij⟩
      invFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hp_eq), fun _ _ hij ↦ n.2 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← eqv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hp1 : t + d = p.1 - 1 := by have := p.2; omega
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · rfl
  · rw [← (finCongr hd_eq).prod_comp]
    exact Finset.prod_congr rfl fun _ _ ↦ rfl
  · congr 1
    exact congrArg₂ Real.rpow (by
      dsimp [eqv]
      congr 3
      exact congrArg n.1 (Fin.ext (by dsimp; omega))) (congrArg h hp1)

end LemmaTwoPc

end Papers.arxiv_2503_23286
