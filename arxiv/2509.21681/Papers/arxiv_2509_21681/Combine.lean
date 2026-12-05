module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Algorithms for Dynamic
   Computational Geometry with Applications", arXiv:2509.21681,
   https://arxiv.org/abs/2509.21681. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2509_21681.Piecewise
public import Papers.arxiv_2509_21681.PolyPartition

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic

/-!
# Combining Piecewise Polynomial Functions (Lemma 5.6, Theorem 5.9, Corollary 5.11)

This module formalizes the positive combination theorems and linear-time merge algorithm from
Section 5 of Laurence Boxer, *"Algorithms for Dynamic Computational Geometry with Applications"*
(`arXiv:2509.21681`):

- **Lemma 5.6** (`notPieceBd`, `main.tex:587-622`): for continuous piecewise polynomial functions
  `F` and `G` with `u` and `v` switchpoints, every piece endpoint of `F + G`, `F - G`, or `F * G`
  is a piece endpoint of `F` or `G`, yielding at most `u + v` switchpoints.
- **Theorem 5.9 (repaired)** (`combine`, `main.tex:677-698`) & **Algorithm 5.10** (`combineAlg`,
  `main.tex:722-743`):
  1. Sharp switchpoint-parameterized repair (`theorem_combine_repaired`) with an explicit
     two-pointer merge algorithm `combineAlg` in `TimeM ℕ` running in `Θ(k + m + 1)` sequential
     time (`combineAlg_time_isTheta`).
  2. Sharp basis-size bound `(k.choose 2 + m.choose 2) * s` (`theorem_combine_basis_bound`).
  (See `CombineCounterexamples.lean` for counterexamples to the literal basis-size bound `k + m`,
  the proof's `(k + m) * s` bound, and the non-polynomial case.)
- **Corollary 5.11** (`combine3`, `main.tex:750-771`): combining three piecewise polynomial
  functions `±F ± G ± H` yields at most `k + m + r` switchpoints and runs in `Θ(k + m + r + 1)`
  time (`Θ(1)` for bounded `k, m, r`).

All theorems are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_21681

open Set Cslib.Algorithms.Lean Filter Asymptotics

/-! ### Two-Pointer Merge Algorithm (`combineAlg`, Algorithm 5.10) -/

/-- Two-pointer merge of two sorted `PolyPiece` partitions starting at `cur`, applying binary
polynomial operation `op` on each elementary overlap interval. Charges `1` tick per step. -/
noncomputable def mergePolyPartitionsAux (op : Polynomial ℝ → Polynomial ℝ → Polynomial ℝ)
    (cur : ℝ) : List PolyPiece → List PolyPiece → TimeM ℕ (List PolyPiece)
  | [], _ => ⟨[], 1⟩
  | _, [] => ⟨[], 1⟩
  | p :: ps, q :: qs => by
      classical
      exact do
        TimeM.tick 1
        let r := min p.right q.right
        let tail ←
          if p.right < q.right then
            mergePolyPartitionsAux op r ps (q :: qs)
          else if q.right < p.right then
            mergePolyPartitionsAux op r (p :: ps) qs
          else
            mergePolyPartitionsAux op r ps qs
        pure (⟨op p.poly q.poly, cur, r⟩ :: tail)
termination_by L₁ L₂ => L₁.length + L₂.length

/-- **Algorithm 5.10 (repaired two-pointer merge)** (`combineAlg`, `main.tex:722-743`):
Given sorted `PolyPiece` descriptions `L₁` of `F` and `L₂` of `G` on `[0, M]` and a binary
polynomial operation `op`, merge their intervals in linear time and compress adjacent identical
polynomials. -/
noncomputable def combineAlg (op : Polynomial ℝ → Polynomial ℝ → Polynomial ℝ)
    (L₁ L₂ : List PolyPiece) : TimeM ℕ (List PolyPiece) := do
  let merged ← mergePolyPartitionsAux op 0 L₁ L₂
  compressPolyPiecesM merged

/-- Combined correctness, length, and exact time bounds for `mergePolyPartitionsAux` on two
chained positive-length suffixes covering `[cur, M]`. -/
private theorem mergePolyPartitionsAux_spec
    {M : ℝ} {F G : Set.Icc (0 : ℝ) M → ℝ}
    (op : Polynomial ℝ → Polynomial ℝ → Polynomial ℝ) (opR : ℝ → ℝ → ℝ)
    (hop : ∀ p q t, polyOn M (op p q) t = opR (polyOn M p t) (polyOn M q t)) :
    ∀ (n : ℕ) (cur : ℝ) (L₁ L₂ : List PolyPiece),
      L₁.length + L₂.length ≤ n →
      (h1 : L₁ ≠ []) → (h2 : L₂ ≠ []) →
      (L₁.head h1).left ≤ cur → cur < (L₁.head h1).right →
      (L₂.head h2).left ≤ cur → cur < (L₂.head h2).right →
      (L₁.getLast h1).right = M → (L₂.getLast h2).right = M →
      L₁.IsChain (fun a b => a.right = b.left) →
      L₂.IsChain (fun a b => a.right = b.left) →
      (∀ pp ∈ L₁, pp.left < pp.right ∧ EqOnSubinterval M F (polyOn M pp.poly) pp.left pp.right) →
      (∀ pp ∈ L₂, pp.left < pp.right ∧ EqOnSubinterval M G (polyOn M pp.poly) pp.left pp.right) →
      ∃ hne : (mergePolyPartitionsAux op cur L₁ L₂).ret ≠ [],
        ((mergePolyPartitionsAux op cur L₁ L₂).ret.head hne).left = cur ∧
        ((mergePolyPartitionsAux op cur L₁ L₂).ret.getLast hne).right = M ∧
        (mergePolyPartitionsAux op cur L₁ L₂).ret.IsChain (fun a b => a.right = b.left) ∧
        (∀ pp ∈ (mergePolyPartitionsAux op cur L₁ L₂).ret,
          pp.left < pp.right ∧
          EqOnSubinterval M (fun t => opR (F t) (G t)) (polyOn M pp.poly) pp.left pp.right ∧
          ∃ p ∈ L₁, ∃ q ∈ L₂, pp.poly = op p.poly q.poly) ∧
        max L₁.length L₂.length ≤ (mergePolyPartitionsAux op cur L₁ L₂).time ∧
        (mergePolyPartitionsAux op cur L₁ L₂).time ≤ L₁.length + L₂.length + 1 ∧
        (mergePolyPartitionsAux op cur L₁ L₂).ret.length ≤ L₁.length + L₂.length - 1 := by
  intro n
  induction n with
  | zero =>
    intro cur L₁ L₂ hlen h1
    exact (h1 (List.eq_nil_of_length_eq_zero (by omega))).elim
  | succ n ih =>
    intro cur L₁ L₂ hlen h1 h2 hhd1_le hhd1_lt hhd2_le hhd2_lt hlast1 hlast2 hch1 hch2 hall1 hall2
    cases L₁ with
    | nil => exact (h1 rfl).elim
    | cons p ps =>
      cases L₂ with
      | nil => exact (h2 rfl).elim
      | cons q qs =>
        simp only [List.head_cons] at hhd1_le hhd1_lt hhd2_le hhd2_lt
        have hp := hall1 p (List.mem_cons_self ..)
        have hq := hall2 q (List.mem_cons_self ..)
        set r := min p.right q.right with hr_def
        have hcur_lt_r : cur < r := lt_min hhd1_lt hhd2_lt
        have heq_head : EqOnSubinterval M (fun t => opR (F t) (G t))
            (polyOn M (op p.poly q.poly)) cur r := by
          rw [eqOnSubinterval_iff]
          intro t ht
          rw [hop, hp.2.apply ⟨hhd1_le.trans ht.1, ht.2.trans (min_le_left _ _)⟩,
            hq.2.apply ⟨hhd2_le.trans ht.1, ht.2.trans (min_le_right _ _)⟩]
        have hhead_le_M : ∀ (l : List PolyPiece) (hl : l ≠ []),
            l.IsChain (fun a b => a.right = b.left) →
            (∀ pp ∈ l, pp.left < pp.right) →
            (l.head hl).right ≤ (l.getLast hl).right := by
          intro l
          induction l with
          | nil => intro hl; exact (hl rfl).elim
          | cons a t iht =>
            intro _ hch hlt
            cases t with
            | nil => exact le_rfl
            | cons b t' =>
              have hchc := List.isChain_cons_cons.mp hch
              have hsub := iht (List.cons_ne_nil _ _) hchc.2
                (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
              rw [List.getLast_cons (List.cons_ne_nil _ _)]
              have hblt := hlt b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              exact (hchc.1.le.trans hblt.le).trans hsub
        have hp_le_M : p.right ≤ M := by
          simpa [hlast1] using hhead_le_M (p :: ps) (List.cons_ne_nil _ _) hch1
            (fun x hx => (hall1 x hx).1)
        have hq_le_M : q.right ≤ M := by
          simpa [hlast2] using hhead_le_M (q :: qs) (List.cons_ne_nil _ _) hch2
            (fun x hx => (hall2 x hx).1)
        classical
        have hstep_ret : (mergePolyPartitionsAux op cur (p :: ps) (q :: qs)).ret =
            ⟨op p.poly q.poly, cur, r⟩ ::
              (if p.right < q.right then mergePolyPartitionsAux op r ps (q :: qs)
               else if q.right < p.right then mergePolyPartitionsAux op r (p :: ps) qs
               else mergePolyPartitionsAux op r ps qs).ret := by
          rw [mergePolyPartitionsAux]
          split_ifs <;> simp [hr_def]
        have hstep_time : (mergePolyPartitionsAux op cur (p :: ps) (q :: qs)).time =
            1 +
              (if p.right < q.right then mergePolyPartitionsAux op r ps (q :: qs)
               else if q.right < p.right then mergePolyPartitionsAux op r (p :: ps) qs
               else mergePolyPartitionsAux op r ps qs).time := by
          rw [mergePolyPartitionsAux]
          split_ifs <;> simp [hr_def]
        rw [hstep_ret, hstep_time]
        split_ifs with hlt1 hlt2
        · -- Case `p.right < q.right`: `ps` must be nonempty since `p.right < q.right ≤ M`
          have hps_ne : ps ≠ [] := by
            intro hemp; subst hemp
            simp only [List.getLast_singleton] at hlast1
            linarith
          have hr_eq : r = p.right := min_eq_left hlt1.le
          have hps_head : (ps.head hps_ne).left = r := by
            cases ps with
            | nil => exact (hps_ne rfl).elim
            | cons p' ps' =>
              have := (List.isChain_cons_cons.mp hch1).1
              simp [hr_eq, this]
          have hps_ch : ps.IsChain (fun a b => a.right = b.left) := by
            cases ps with
            | nil => exact List.isChain_nil
            | cons p' ps' => exact (List.isChain_cons_cons.mp hch1).2
          have hps_last : (ps.getLast hps_ne).right = M := by
            rwa [List.getLast_cons hps_ne] at hlast1
          have hps_all : ∀ pp ∈ ps, pp.left < pp.right ∧
              EqOnSubinterval M F (polyOn M pp.poly) pp.left pp.right :=
            fun pp hpp => hall1 pp (List.mem_cons_of_mem _ hpp)
          have hps_lt : r < (ps.head hps_ne).right :=
            hps_head ▸ (hps_all (ps.head hps_ne) (List.head_mem hps_ne)).1
          obtain ⟨hne_t, hhd_t, hlast_t, hch_t, hall_t, htge_t, htle_t, hlen_t⟩ :=
            ih r ps (q :: qs) (by simp at hlen ⊢; omega) hps_ne (List.cons_ne_nil _ _)
              hps_head.le hps_lt (hhd2_le.trans hcur_lt_r.le) (hr_eq ▸ hlt1)
              hps_last hlast2 hps_ch hch2 hps_all hall2
          refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.getLast_cons hne_t]; exact hlast_t
          · cases hEq : (mergePolyPartitionsAux op r ps (q :: qs)).ret with
            | nil => exact (hne_t hEq).elim
            | cons u us =>
              have hu : u.left = r := by
                have := hhd_t; simp only [hEq, List.head_cons] at this; exact this
              rw [hEq] at hch_t
              exact List.isChain_cons_cons.mpr ⟨hu.symm, hch_t⟩
          · intro pp hpp
            rcases List.mem_cons.mp hpp with rfl | hmem
            · exact ⟨hcur_lt_r, heq_head, p, List.mem_cons_self .., q, List.mem_cons_self .., rfl⟩
            · obtain ⟨h1', h2', a, ha, b, hb, hab⟩ := hall_t pp hmem
              exact ⟨h1', h2', a, List.mem_cons_of_mem _ ha, b, hb, hab⟩
          · simp only [List.length_cons] at htge_t ⊢; omega
          · simp only [List.length_cons] at htle_t ⊢; omega
          · simp only [List.length_cons] at hlen_t ⊢
            have hps_pos : 1 ≤ ps.length := List.length_pos_iff.mpr hps_ne
            omega
        · -- Case `q.right < p.right`: `qs` must be nonempty since `q.right < p.right ≤ M`
          have hqs_ne : qs ≠ [] := by
            intro hemp; subst hemp
            simp only [List.getLast_singleton] at hlast2
            linarith
          have hr_eq : r = q.right := min_eq_right hlt2.le
          have hqs_head : (qs.head hqs_ne).left = r := by
            cases qs with
            | nil => exact (hqs_ne rfl).elim
            | cons q' qs' =>
              have := (List.isChain_cons_cons.mp hch2).1
              simp [hr_eq, this]
          have hqs_ch : qs.IsChain (fun a b => a.right = b.left) := by
            cases qs with
            | nil => exact List.isChain_nil
            | cons q' qs' => exact (List.isChain_cons_cons.mp hch2).2
          have hqs_last : (qs.getLast hqs_ne).right = M := by
            rwa [List.getLast_cons hqs_ne] at hlast2
          have hqs_all : ∀ pp ∈ qs, pp.left < pp.right ∧
              EqOnSubinterval M G (polyOn M pp.poly) pp.left pp.right :=
            fun pp hpp => hall2 pp (List.mem_cons_of_mem _ hpp)
          have hqs_lt : r < (qs.head hqs_ne).right :=
            hqs_head ▸ (hqs_all (qs.head hqs_ne) (List.head_mem hqs_ne)).1
          obtain ⟨hne_t, hhd_t, hlast_t, hch_t, hall_t, htge_t, htle_t, hlen_t⟩ :=
            ih r (p :: ps) qs (by simp at hlen ⊢; omega) (List.cons_ne_nil _ _) hqs_ne
              (hhd1_le.trans hcur_lt_r.le) (hr_eq ▸ hlt2) hqs_head.le hqs_lt
              hlast1 hqs_last hch1 hqs_ch hall1 hqs_all
          refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.getLast_cons hne_t]; exact hlast_t
          · cases hEq : (mergePolyPartitionsAux op r (p :: ps) qs).ret with
            | nil => exact (hne_t hEq).elim
            | cons u us =>
              have hu : u.left = r := by
                have := hhd_t; simp only [hEq, List.head_cons] at this; exact this
              rw [hEq] at hch_t
              exact List.isChain_cons_cons.mpr ⟨hu.symm, hch_t⟩
          · intro pp hpp
            rcases List.mem_cons.mp hpp with rfl | hmem
            · exact ⟨hcur_lt_r, heq_head, p, List.mem_cons_self .., q, List.mem_cons_self .., rfl⟩
            · obtain ⟨h1', h2', a, ha, b, hb, hab⟩ := hall_t pp hmem
              exact ⟨h1', h2', a, ha, b, List.mem_cons_of_mem _ hb, hab⟩
          · simp only [List.length_cons] at htge_t ⊢; omega
          · simp only [List.length_cons] at htle_t ⊢; omega
          · simp only [List.length_cons] at hlen_t ⊢
            have hqs_pos : 1 ≤ qs.length := List.length_pos_iff.mpr hqs_ne
            omega
        · -- Case `p.right = q.right`
          have hpq : p.right = q.right := le_antisymm (le_of_not_gt hlt2) (le_of_not_gt hlt1)
          have hr_eq : r = p.right := by simp [hr_def, hpq]
          by_cases hps_nil : ps = []
          · subst hps_nil
            simp only [List.getLast_singleton] at hlast1
            have hqs_nil : qs = [] := by
              by_contra hqs_ne
              cases qs with
              | nil => exact hqs_ne rfl
              | cons q' qs' =>
                have hq'l : q'.left = M := by
                  have := (List.isChain_cons_cons.mp hch2).1
                  linarith
                have hq'_lt := (hall2 q' (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
                have hq'_le : q'.right ≤ M := by
                  have hlast' : ((q' :: qs').getLast (List.cons_ne_nil _ _)).right = M := by
                    rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hlast2
                  simpa [hlast'] using hhead_le_M (q' :: qs') (List.cons_ne_nil _ _)
                    (List.isChain_cons_cons.mp hch2).2
                    (fun x hx => (hall2 x (List.mem_cons_of_mem _ hx)).1)
                linarith
            subst hqs_nil
            have hbase_ret : (mergePolyPartitionsAux op r [] []).ret = [] := by
              rw [mergePolyPartitionsAux]
            have hbase_time : (mergePolyPartitionsAux op r [] []).time = 1 := by
              rw [mergePolyPartitionsAux]
            simp only [hbase_ret, hbase_time]
            refine ⟨List.cons_ne_nil _ _, rfl, hr_eq.trans hlast1, List.isChain_singleton _, ?_,
              by simp, by simp, by simp⟩
            intro pp hpp
            simp only [List.mem_singleton] at hpp; subst hpp
            exact ⟨hcur_lt_r, heq_head, p, List.mem_cons_self .., q, List.mem_cons_self .., rfl⟩
          · have hqs_ne : qs ≠ [] := by
              intro hemp; subst hemp
              simp only [List.getLast_singleton] at hlast2
              cases ps with
              | nil => exact hps_nil rfl
              | cons p' ps' =>
                have hp'l : p'.left = M := by
                  have := (List.isChain_cons_cons.mp hch1).1
                  linarith
                have hp'_lt := (hall1 p' (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
                have hp'_le : p'.right ≤ M := by
                  have hlast' : ((p' :: ps').getLast (List.cons_ne_nil _ _)).right = M := by
                    rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hlast1
                  simpa [hlast'] using hhead_le_M (p' :: ps') (List.cons_ne_nil _ _)
                    (List.isChain_cons_cons.mp hch1).2
                    (fun x hx => (hall1 x (List.mem_cons_of_mem _ hx)).1)
                linarith
            have hps_head : (ps.head hps_nil).left = r := by
              cases ps with
              | nil => exact (hps_nil rfl).elim
              | cons p' ps' =>
                have := (List.isChain_cons_cons.mp hch1).1
                simp [hr_eq, this]
            have hqs_head : (qs.head hqs_ne).left = r := by
              cases qs with
              | nil => exact (hqs_ne rfl).elim
              | cons q' qs' =>
                have := (List.isChain_cons_cons.mp hch2).1
                simp [hr_eq, hpq, this]
            have hps_ch : ps.IsChain (fun a b => a.right = b.left) := by
              cases ps with
              | nil => exact List.isChain_nil
              | cons p' ps' => exact (List.isChain_cons_cons.mp hch1).2
            have hqs_ch : qs.IsChain (fun a b => a.right = b.left) := by
              cases qs with
              | nil => exact List.isChain_nil
              | cons q' qs' => exact (List.isChain_cons_cons.mp hch2).2
            have hps_last : (ps.getLast hps_nil).right = M := by
              rwa [List.getLast_cons hps_nil] at hlast1
            have hqs_last : (qs.getLast hqs_ne).right = M := by
              rwa [List.getLast_cons hqs_ne] at hlast2
            have hps_all : ∀ pp ∈ ps, pp.left < pp.right ∧
                EqOnSubinterval M F (polyOn M pp.poly) pp.left pp.right :=
              fun pp hpp => hall1 pp (List.mem_cons_of_mem _ hpp)
            have hqs_all : ∀ pp ∈ qs, pp.left < pp.right ∧
                EqOnSubinterval M G (polyOn M pp.poly) pp.left pp.right :=
              fun pp hpp => hall2 pp (List.mem_cons_of_mem _ hpp)
            have hps_lt : r < (ps.head hps_nil).right :=
              hps_head ▸ (hps_all (ps.head hps_nil) (List.head_mem hps_nil)).1
            have hqs_lt : r < (qs.head hqs_ne).right :=
              hqs_head ▸ (hqs_all (qs.head hqs_ne) (List.head_mem hqs_ne)).1
            obtain ⟨hne_t, hhd_t, hlast_t, hch_t, hall_t, htge_t, htle_t, hlen_t⟩ :=
              ih r ps qs (by simp at hlen ⊢; omega) hps_nil hqs_ne
                hps_head.le hps_lt hqs_head.le hqs_lt
                hps_last hqs_last hps_ch hqs_ch hps_all hqs_all
            refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [List.getLast_cons hne_t]; exact hlast_t
            · cases hEq : (mergePolyPartitionsAux op r ps qs).ret with
              | nil => exact (hne_t hEq).elim
              | cons u us =>
                have hu : u.left = r := by
                  have := hhd_t; simp only [hEq, List.head_cons] at this; exact this
                rw [hEq] at hch_t
                exact List.isChain_cons_cons.mpr ⟨hu.symm, hch_t⟩
            · intro pp hpp
              rcases List.mem_cons.mp hpp with rfl | hmem
              · exact ⟨hcur_lt_r, heq_head, p, List.mem_cons_self .., q, List.mem_cons_self ..,
                  rfl⟩
              · obtain ⟨h1', h2', a, ha, b, hb, hab⟩ := hall_t pp hmem
                exact ⟨h1', h2', a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab⟩
            · simp only [List.length_cons] at htge_t ⊢; omega
            · simp only [List.length_cons] at htle_t ⊢; omega
            · simp only [List.length_cons] at hlen_t ⊢
              have hps_pos : 1 ≤ ps.length := List.length_pos_iff.mpr hps_nil
              have hqs_pos : 1 ≤ qs.length := List.length_pos_iff.mpr hqs_ne
              omega

/-- Full specification of **Algorithm 5.10** (`combineAlg`): correctness, compression,
`≤ L₁.length + L₂.length - 1` piece bound, and tight `Θ(L₁.length + L₂.length)` time bounds. -/
theorem combineAlg_spec {M : ℝ} {F G : Set.Icc (0 : ℝ) M → ℝ}
    {L₁ L₂ : List PolyPiece}
    (op : Polynomial ℝ → Polynomial ℝ → Polynomial ℝ) (opR : ℝ → ℝ → ℝ)
    (hop : ∀ p q t, polyOn M (op p q) t = opR (polyOn M p t) (polyOn M q t))
    (hP₁ : IsPolyPartition M F L₁) (hP₂ : IsPolyPartition M G L₂) :
    let res := combineAlg op L₁ L₂
    IsPolyPartition M (fun t => opR (F t) (G t)) res.ret ∧
    IsCompressed res.ret ∧
    (∀ pp ∈ res.ret, ∃ p ∈ L₁, ∃ q ∈ L₂, pp.poly = op p.poly q.poly) ∧
    res.ret.length ≤ L₁.length + L₂.length - 1 ∧
    max L₁.length L₂.length ≤ res.time ∧
    res.time ≤ 2 * (L₁.length + L₂.length) + 1 := by
  obtain ⟨h1, hhd1, hlast1, hch1, hall1⟩ := isPolyPartition_iff.mp hP₁
  obtain ⟨h2, hhd2, hlast2, hch2, hall2⟩ := isPolyPartition_iff.mp hP₂
  have h1lt : 0 < (L₁.head h1).right := hhd1 ▸ (hall1 _ (List.head_mem h1)).1
  have h2lt : 0 < (L₂.head h2).right := hhd2 ▸ (hall2 _ (List.head_mem h2)).1
  obtain ⟨hne, hhd, hlast, hch, hall, htge, htle, hlen⟩ :=
    mergePolyPartitionsAux_spec op opR hop (L₁.length + L₂.length) 0 L₁ L₂ le_rfl
      h1 h2 hhd1.le h1lt hhd2.le h2lt hlast1 hlast2 hch1 hch2 hall1 hall2
  have hPm : IsPolyPartition M (fun t => opR (F t) (G t))
      (mergePolyPartitionsAux op 0 L₁ L₂).ret := by
    rw [isPolyPartition_iff]
    exact ⟨hne, hhd, hlast, hch, fun pp hpp => ⟨(hall pp hpp).1, (hall pp hpp).2.1⟩⟩
  obtain ⟨hPC, hcompC, hlenC, hmemC⟩ := compressPolyPieces_spec hPm
  have hret : (combineAlg op L₁ L₂).ret =
      compressPolyPieces (mergePolyPartitionsAux op 0 L₁ L₂).ret := by
    simp [combineAlg]
  have htime : (combineAlg op L₁ L₂).time =
      (mergePolyPartitionsAux op 0 L₁ L₂).time +
        max 1 (mergePolyPartitionsAux op 0 L₁ L₂).ret.length := by
    simp [combineAlg, compressPolyPiecesM_time]
  have h1pos : 1 ≤ L₁.length := List.length_pos_iff.mpr h1
  have h2pos : 1 ≤ L₂.length := List.length_pos_iff.mpr h2
  dsimp only
  rw [hret, htime]
  refine ⟨hPC, hcompC, ?_, hlenC.trans hlen, by omega, by omega⟩
  intro pp hpp
  obtain ⟨r, hr, hpr⟩ := hmemC pp hpp
  obtain ⟨p, hp, q, hq, hpq⟩ := (hall r hr).2.2
  exact ⟨p, hp, q, hq, hpr.trans hpq⟩

/-! ### Lemma 5.6 (`notPieceBd`) -/

/-- Helper: general binary polynomial-operation version of **Lemma 5.6** (`notPieceBd`,
`main.tex:587-622`). Every endpoint of a piece of `opR F G` is an endpoint of a piece of `F` or
a piece of `G`, and `switchpoints(opR F G) ⊆ switchpoints(F) ∪ switchpoints(G)`. -/
theorem notPieceBd_op {M : ℝ} (hM : 0 < M)
    {F G : Set.Icc (0 : ℝ) M → ℝ} {ℱ 𝒢 : Set (Polynomial ℝ)}
    (hF : Continuous F) (hG : Continuous G)
    (hpbF : IsPiecewiseBasedOn M F (polyOn M '' ℱ))
    (hpbG : IsPiecewiseBasedOn M G (polyOn M '' 𝒢))
    (hfinF : (switchpoints M F (polyOn M '' ℱ)).Finite)
    (hfinG : (switchpoints M G (polyOn M '' 𝒢)).Finite)
    (op : Polynomial ℝ → Polynomial ℝ → Polynomial ℝ) (opR : ℝ → ℝ → ℝ)
    (hop : ∀ p q t, polyOn M (op p q) t = opR (polyOn M p t) (polyOn M q t)) :
    let H : Set.Icc (0 : ℝ) M → ℝ := fun t => opR (F t) (G t)
    let ℋ : Set (Polynomial ℝ) := {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = op p q}
    IsPiecewiseBasedOn M H (polyOn M '' ℋ) ∧
    (∀ pc ∈ pieces M H (polyOn M '' ℋ),
      (∃ pF ∈ pieces M F (polyOn M '' ℱ), pc.left = pF.left ∨ pc.left = pF.right) ∨
      (∃ pG ∈ pieces M G (polyOn M '' 𝒢), pc.left = pG.left ∨ pc.left = pG.right)) ∧
    (∀ pc ∈ pieces M H (polyOn M '' ℋ),
      (∃ pF ∈ pieces M F (polyOn M '' ℱ), pc.right = pF.left ∨ pc.right = pF.right) ∨
      (∃ pG ∈ pieces M G (polyOn M '' 𝒢), pc.right = pG.left ∨ pc.right = pG.right)) ∧
    switchpoints M H (polyOn M '' ℋ) ⊆
      switchpoints M F (polyOn M '' ℱ) ∪ switchpoints M G (polyOn M '' 𝒢) ∧
    (switchpoints M H (polyOn M '' ℋ)).Finite ∧
    (switchpoints M H (polyOn M '' ℋ)).ncard ≤
      (switchpoints M F (polyOn M '' ℱ)).ncard + (switchpoints M G (polyOn M '' 𝒢)).ncard := by
  dsimp only
  set H : Set.Icc (0 : ℝ) M → ℝ := fun t => opR (F t) (G t)
  set ℋ : Set (Polynomial ℝ) := {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = op p q}
  obtain ⟨L₁, hP₁, _, hS₁, _⟩ := exists_compressed_polyPartition hM hF hpbF hfinF
  obtain ⟨L₂, hP₂, _, hS₂, _⟩ := exists_compressed_polyPartition hM hG hpbG hfinG
  have hcomb := combineAlg_spec op opR hop hP₁ hP₂
  have hSH : ∀ pp ∈ (combineAlg op L₁ L₂).ret, pp.poly ∈ ℋ := by
    intro pp hpp
    obtain ⟨p, hp, q, hq, hpq⟩ := hcomb.2.2.1 pp hpp
    exact ⟨p.poly, hS₁ p hp, q.poly, hS₂ q hq, hpq⟩
  have hHres := pieces_and_switchpoints_of_compressed hcomb.1 hcomb.2.1 hSH
  have hnot_ep : ∀ (pc : Piece M), IsPiece M H (polyOn M '' ℋ) pc →
      ∀ (t₀ : ℝ), (t₀ = pc.left ∨ t₀ = pc.right) →
      (∃ pF ∈ pieces M F (polyOn M '' ℱ), t₀ = pF.left ∨ t₀ = pF.right) ∨
      (∃ pG ∈ pieces M G (polyOn M '' 𝒢), t₀ = pG.left ∨ t₀ = pG.right) := by
    intro pc hpc t₀ ht₀
    by_contra hnone
    push Not at hnone
    have ht₀M : t₀ ∈ Set.Icc (0 : ℝ) M := by
      rcases ht₀ with rfl | rfl
      · exact ⟨hpc.left_nonneg, hpc.left_lt_right.le.trans hpc.right_le⟩
      · exact ⟨hpc.left_nonneg.trans hpc.left_lt_right.le, hpc.right_le⟩
    obtain ⟨pF, hpF_mem, ht₀F⟩ := pieces_cover hF hpbF ⟨t₀, ht₀M⟩
    obtain ⟨pG, hpG_mem, ht₀G⟩ := pieces_cover hG hpbG ⟨t₀, ht₀M⟩
    have hpF : IsPiece M F (polyOn M '' ℱ) pF := mem_pieces_iff.mp hpF_mem
    have hpG : IsPiece M G (polyOn M '' 𝒢) pG := mem_pieces_iff.mp hpG_mem
    have hF_ne := hnone.1 pF hpF_mem
    have hG_ne := hnone.2 pG hpG_mem
    have ht₀F_Ioo : t₀ ∈ Set.Ioo pF.left pF.right :=
      ⟨lt_of_le_of_ne ht₀F.1 (Ne.symm hF_ne.1), lt_of_le_of_ne ht₀F.2 hF_ne.2⟩
    have ht₀G_Ioo : t₀ ∈ Set.Ioo pG.left pG.right :=
      ⟨lt_of_le_of_ne ht₀G.1 (Ne.symm hG_ne.1), lt_of_le_of_ne ht₀G.2 hG_ne.2⟩
    obtain ⟨p, hpℱ, hpF_eq⟩ := hpF.func_mem
    obtain ⟨q, hq𝒢, hpG_eq⟩ := hpG.func_mem
    obtain ⟨r, hrℋ, hpc_eq⟩ := hpc.func_mem
    set a := max pF.left pG.left
    set b := min pF.right pG.right
    have ha_lt : a < t₀ := max_lt ht₀F_Ioo.1 ht₀G_Ioo.1
    have ht₀_lt_b : t₀ < b := lt_min ht₀F_Ioo.2 ht₀G_Ioo.2
    have ha0 : 0 ≤ a := le_max_of_le_left hpF.left_nonneg
    have hbM : b ≤ M := min_le_of_left_le hpF.right_le
    have hH_ab : EqOnSubinterval M H (polyOn M (op p q)) a b := by
      rw [eqOnSubinterval_iff]
      intro t ht
      change opR (F t) (G t) = polyOn M (op p q) t
      rw [hop]
      have h1 : F t = polyOn M p t := by
        rw [hpF_eq]
        exact hpF.eqOn.apply ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
      have h2 : G t = polyOn M q t := by
        rw [hpG_eq]
        exact hpG.eqOn.apply ⟨(le_max_right _ _).trans ht.1, ht.2.trans (min_le_right _ _)⟩
      rw [h1, h2]
    rcases ht₀ with rfl | rfl
    · have hmin_gt : pc.left < min pc.right b := lt_min hpc.left_lt_right ht₀_lt_b
      have hr_eq : r = op p q := by
        apply polyOn_eq_of_eqOn_Icc hpc.left_nonneg hmin_gt (min_le_of_left_le hpc.right_le)
        intro t ht
        rw [hpc_eq, ← hpc.eqOn.apply ⟨ht.1, ht.2.trans (min_le_left _ _)⟩]
        exact hH_ab.apply ⟨ha_lt.le.trans ht.1, ht.2.trans (min_le_right _ _)⟩
      have hext : EqOnSubinterval M H pc.func a pc.right := by
        rw [eqOnSubinterval_iff]
        intro t ht
        by_cases hle : t.1 ≤ pc.left
        · rw [← hpc_eq, hr_eq]
          exact hH_ab.apply ⟨ht.1, hle.trans ht₀_lt_b.le⟩
        · exact hpc.eqOn.apply ⟨le_of_not_ge hle, ht.2⟩
      have hmax := hpc.maximal ha0 ha_lt.le le_rfl hpc.right_le hext
      linarith [hmax.1, ha_lt]
    · have hmax_lt : max pc.left a < pc.right := max_lt hpc.left_lt_right ha_lt
      have hr_eq : r = op p q := by
        apply polyOn_eq_of_eqOn_Icc (le_max_of_le_left hpc.left_nonneg) hmax_lt hpc.right_le
        intro t ht
        rw [hpc_eq, ← hpc.eqOn.apply ⟨(le_max_left _ _).trans ht.1, ht.2⟩]
        exact hH_ab.apply ⟨(le_max_right _ _).trans ht.1, ht.2.trans ht₀_lt_b.le⟩
      have hext : EqOnSubinterval M H pc.func pc.left b := by
        rw [eqOnSubinterval_iff]
        intro t ht
        by_cases hle : t.1 ≤ pc.right
        · exact hpc.eqOn.apply ⟨ht.1, hle⟩
        · rw [← hpc_eq, hr_eq]
          exact hH_ab.apply ⟨ha_lt.le.trans (le_of_not_ge hle), ht.2⟩
      have hmax := hpc.maximal hpc.left_nonneg le_rfl ht₀_lt_b.le hbM hext
      linarith [hmax.2, ht₀_lt_b]
  have hsw_sub : switchpoints M H (polyOn M '' ℋ) ⊆
      switchpoints M F (polyOn M '' ℱ) ∪ switchpoints M G (polyOn M '' 𝒢) := by
    intro τ hτ
    have hτsw := mem_switchpoints_iff.mp hτ
    have hτIoo := switchpoint_mem_Ioo hτsw
    obtain ⟨p₁, _, hp₁, _, hr₁, _, _⟩ := isSwitchpoint_iff.mp hτsw
    have hBF := pieceBoundary_eq_switchpoints_union_endpoints hM hF hpbF
      (pairwiseNoIntervalOverlap_poly M ℱ) hfinF
    have hBG := pieceBoundary_eq_switchpoints_union_endpoints hM hG hpbG
      (pairwiseNoIntervalOverlap_poly M 𝒢) hfinG
    rcases hnot_ep p₁ hp₁ τ (Or.inr hr₁.symm) with
      ⟨pF, hpF_mem, hF_ep⟩ | ⟨pG, hpG_mem, hG_ep⟩
    · have hpF := mem_pieces_iff.mp hpF_mem
      have hτB : τ ∈ pieceBoundary M F (polyOn M '' ℱ) := by
        rcases hF_ep with rfl | rfl
        · exact piece_left_mem_pieceBoundary (pairwiseNoIntervalOverlap_poly M ℱ) hpF
        · exact piece_right_mem_pieceBoundary (pairwiseNoIntervalOverlap_poly M ℱ) hpF
      rw [hBF] at hτB
      rcases hτB with hswF | rfl | rfl
      · exact Or.inl hswF
      · exact (lt_irrefl _ hτIoo.1).elim
      · exact (lt_irrefl _ hτIoo.2).elim
    · have hpG := mem_pieces_iff.mp hpG_mem
      have hτB : τ ∈ pieceBoundary M G (polyOn M '' 𝒢) := by
        rcases hG_ep with rfl | rfl
        · exact piece_left_mem_pieceBoundary (pairwiseNoIntervalOverlap_poly M 𝒢) hpG
        · exact piece_right_mem_pieceBoundary (pairwiseNoIntervalOverlap_poly M 𝒢) hpG
      rw [hBG] at hτB
      rcases hτB with hswG | rfl | rfl
      · exact Or.inr hswG
      · exact (lt_irrefl _ hτIoo.1).elim
      · exact (lt_irrefl _ hτIoo.2).elim
  have hcard : (switchpoints M H (polyOn M '' ℋ)).ncard ≤
      (switchpoints M F (polyOn M '' ℱ)).ncard + (switchpoints M G (polyOn M '' 𝒢)).ncard := by
    calc (switchpoints M H (polyOn M '' ℋ)).ncard
        ≤ (switchpoints M F (polyOn M '' ℱ) ∪ switchpoints M G (polyOn M '' 𝒢)).ncard :=
          Set.ncard_le_ncard hsw_sub (hfinF.union hfinG)
      _ ≤ (switchpoints M F (polyOn M '' ℱ)).ncard +
            (switchpoints M G (polyOn M '' 𝒢)).ncard :=
          Set.ncard_union_le _ _
  refine ⟨hHres.1, ?_, ?_, hsw_sub, hHres.2.2.2.2.1, hcard⟩
  · intro pc hpc; exact hnot_ep pc (mem_pieces_iff.mp hpc) pc.left (Or.inl rfl)
  · intro pc hpc; exact hnot_ep pc (mem_pieces_iff.mp hpc) pc.right (Or.inr rfl)

/-- **Lemma 5.6** (`notPieceBd`, `main.tex:587-622`) for `F + G`, `F - G`, and `F * G`:
for continuous piecewise polynomial functions `F` and `G` with `u` and `v` switchpoints, each
of `F + G`, `F - G`, `F * G` has at most `u + v` switchpoints, and every endpoint of a piece
of `F + G`, `F - G`, or `F * G` is an endpoint of a piece of `F` or `G`. -/
theorem lemma_notPieceBd {M : ℝ} (hM : 0 < M)
    {F G : Set.Icc (0 : ℝ) M → ℝ} {ℱ 𝒢 : Set (Polynomial ℝ)}
    (hF : Continuous F) (hG : Continuous G)
    (hpbF : IsPiecewiseBasedOn M F (polyOn M '' ℱ))
    (hpbG : IsPiecewiseBasedOn M G (polyOn M '' 𝒢))
    (hfinF : (switchpoints M F (polyOn M '' ℱ)).Finite)
    (hfinG : (switchpoints M G (polyOn M '' 𝒢)).Finite) :
    let u := (switchpoints M F (polyOn M '' ℱ)).ncard
    let v := (switchpoints M G (polyOn M '' 𝒢)).ncard
    let Sadd : Set (Polynomial ℝ) := {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = p + q}
    let Ssub : Set (Polynomial ℝ) := {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = p - q}
    let Smul : Set (Polynomial ℝ) := {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = p * q}
    ((switchpoints M (F + G) (polyOn M '' Sadd)).Finite ∧
      (switchpoints M (F + G) (polyOn M '' Sadd)).ncard ≤ u + v) ∧
    ((switchpoints M (F - G) (polyOn M '' Ssub)).Finite ∧
      (switchpoints M (F - G) (polyOn M '' Ssub)).ncard ≤ u + v) ∧
    ((switchpoints M (F * G) (polyOn M '' Smul)).Finite ∧
      (switchpoints M (F * G) (polyOn M '' Smul)).ncard ≤ u + v) := by
  have hadd := notPieceBd_op hM hF hG hpbF hpbG hfinF hfinG (· + ·) (· + ·)
    (fun p q t => by simp)
  have hsub := notPieceBd_op hM hF hG hpbF hpbG hfinF hfinG (· - ·) (· - ·)
    (fun p q t => by simp)
  have hmul := notPieceBd_op hM hF hG hpbF hpbG hfinF hfinG (· * ·) (· * ·)
    (fun p q t => by simp)
  exact ⟨⟨hadd.2.2.2.2.1, hadd.2.2.2.2.2⟩,
    ⟨hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩,
    ⟨hmul.2.2.2.2.1, hmul.2.2.2.2.2⟩⟩

/-! ### Theorem 5.9 (`combine`): Sharp Repairs and Runtime Complexity -/

/-- **Sharp Repair A of Theorem 5.9** (`combine`, switchpoint-parameterized, matching Lemma 5.6
and Corollary 5.11): If `F` and `G` are continuous piecewise polynomial functions with `k` and `m`
switchpoints respectively (given by compressed partitions `L₁` and `L₂` of lengths `k + 1` and
`m + 1`), then each of `F + G`, `F - G`, `F * G` has at most `k + m` switchpoints and at most
`k + m + 1` pieces, and `combineAlg` computes their exact compressed descriptions in at most
`2 * (k + m) + 5` steps (and at least `max (k + 1) (m + 1)` steps, i.e., `Θ(k + m + 1)` time). -/
theorem theorem_combine_repaired {M : ℝ} (hM : 0 < M)
    {F G : Set.Icc (0 : ℝ) M → ℝ} {ℱ 𝒢 : Set (Polynomial ℝ)}
    (hF : Continuous F) (hG : Continuous G)
    (hpbF : IsPiecewiseBasedOn M F (polyOn M '' ℱ))
    (hpbG : IsPiecewiseBasedOn M G (polyOn M '' 𝒢))
    (hfinF : (switchpoints M F (polyOn M '' ℱ)).Finite)
    (hfinG : (switchpoints M G (polyOn M '' 𝒢)).Finite) :
    let k := (switchpoints M F (polyOn M '' ℱ)).ncard
    let m := (switchpoints M G (polyOn M '' 𝒢)).ncard
    ∃ L₁ L₂ : List PolyPiece,
      IsPolyPartition M F L₁ ∧ L₁.length = k + 1 ∧ (∀ pp ∈ L₁, pp.poly ∈ ℱ) ∧
      IsPolyPartition M G L₂ ∧ L₂.length = m + 1 ∧ (∀ pp ∈ L₂, pp.poly ∈ 𝒢) ∧
      (∀ (op : Polynomial ℝ → Polynomial ℝ → Polynomial ℝ) (opR : ℝ → ℝ → ℝ),
        (∀ p q t, polyOn M (op p q) t = opR (polyOn M p t) (polyOn M q t)) →
        let H := fun t => opR (F t) (G t)
        let ℋ : Set (Polynomial ℝ) := {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = op p q}
        let res := combineAlg op L₁ L₂
        pieces M H (polyOn M '' ℋ) = (fun pp => pp.toPiece M) '' {pp | pp ∈ res.ret} ∧
        (switchpoints M H (polyOn M '' ℋ)).Finite ∧
        (switchpoints M H (polyOn M '' ℋ)).ncard ≤ k + m ∧
        (pieces M H (polyOn M '' ℋ)).Finite ∧
        (pieces M H (polyOn M '' ℋ)).ncard ≤ k + m + 1 ∧
        max (k + 1) (m + 1) ≤ res.time ∧
        res.time ≤ 2 * (k + m) + 5) := by
  obtain ⟨L₁, hP₁, _, hS₁, hlen₁⟩ := exists_compressed_polyPartition hM hF hpbF hfinF
  obtain ⟨L₂, hP₂, _, hS₂, hlen₂⟩ := exists_compressed_polyPartition hM hG hpbG hfinG
  refine ⟨L₁, L₂, hP₁, hlen₁, hS₁, hP₂, hlen₂, hS₂, ?_⟩
  intro op opR hop
  have hspec := combineAlg_spec op opR hop hP₁ hP₂
  have hSH : ∀ pp ∈ (combineAlg op L₁ L₂).ret, pp.poly ∈ {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = op p q} := by
    intro pp hpp
    obtain ⟨p, hp, q, hq, hpq⟩ := hspec.2.2.1 pp hpp
    exact ⟨p.poly, hS₁ p hp, q.poly, hS₂ q hq, hpq⟩
  have hres := pieces_and_switchpoints_of_compressed hspec.1 hspec.2.1 hSH
  have hle_len : (combineAlg op L₁ L₂).ret.length ≤
      (switchpoints M F (polyOn M '' ℱ)).ncard + (switchpoints M G (polyOn M '' 𝒢)).ncard + 1 := by
    have := hspec.2.2.2.1
    omega
  refine ⟨hres.2.1, hres.2.2.2.2.1, by rw [hres.2.2.2.2.2]; omega, hres.2.2.1,
    by rw [hres.2.2.2.1]; exact hle_len, by have := hspec.2.2.2.2.1; omega,
    by have := hspec.2.2.2.2.2; omega⟩

/-- Asymptotic `Θ(n)` sequential runtime of `combineAlg` as a function of total switchpoint count
`n = k + m` (Theorem 5.9 / Algorithm 5.10, `main.tex:695`). -/
theorem combineAlg_time_isTheta (t : ℕ → ℕ)
    (hbounds : ∀ n, n + 1 ≤ 2 * t n ∧ t n ≤ 2 * n + 5) :
    (fun n : ℕ => (t n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨7, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle : t n ≤ 2 * n + 5 := (hbounds n).2
    have hcast : (t n : ℝ) ≤ 2 * (n : ℝ) + 5 := by exact_mod_cast hle
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n _ => ?_⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hge : n + 1 ≤ 2 * t n := (hbounds n).1
    have hcast : (n : ℝ) + 1 ≤ 2 * (t n : ℝ) := by exact_mod_cast hge
    linarith

/-- Helper: every switchpoint of a piecewise function based on a finite basis `S` of size `k`
whose distinct pairs intersect in at most `s` points is a pairwise intersection, yielding at
most `k.choose 2 * s` switchpoints. -/
theorem switchpoints_ncard_le_choose_two_mul {M : ℝ}
    {F : Set.Icc (0 : ℝ) M → ℝ} {S : Finset (Polynomial ℝ)} {s : ℕ}
    (hinter : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t}.Finite ∧
      {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t}.ncard ≤ s) :
    (switchpoints M F (polyOn M '' (S : Set (Polynomial ℝ)))).Finite ∧
    (switchpoints M F (polyOn M '' (S : Set (Polynomial ℝ)))).ncard ≤ S.card.choose 2 * s := by
  classical
  let pairSet : Finset (Finset (Polynomial ℝ)) := S.powersetCard 2
  have hpair_card : pairSet.card = S.card.choose 2 := Finset.card_powersetCard 2 S
  let interOfPair (P : Finset (Polynomial ℝ)) : Set ℝ :=
    if h : ∃ p q, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ P = {p, q} then
      let p := h.choose
      let q := h.choose_spec.choose
      Subtype.val '' {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t}
    else ∅
  have hinter_pair : ∀ P ∈ pairSet, (interOfPair P).Finite ∧ (interOfPair P).ncard ≤ s := by
    intro P hP
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
    have hsub := (Finset.mem_powersetCard.mp hP).1
    have hpS : p ∈ S := hsub (by simp)
    have hqS : q ∈ S := hsub (by simp)
    have hex : ∃ p' q', p' ∈ S ∧ q' ∈ S ∧ p' ≠ q' ∧ ({p, q} : Finset (Polynomial ℝ)) = {p', q'} :=
      ⟨p, q, hpS, hqS, hpq, rfl⟩
    have hdef : interOfPair {p, q} =
        Subtype.val '' {t : Set.Icc (0 : ℝ) M |
          polyOn M hex.choose t = polyOn M hex.choose_spec.choose t} := by
      dsimp only [interOfPair]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [hdef]
    have hspec := hex.choose_spec.choose_spec
    have hi := hinter hex.choose hspec.1 hex.choose_spec.choose hspec.2.1 hspec.2.2.1
    refine ⟨hi.1.image _, ?_⟩
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hi.2
  have hsw_sub : switchpoints M F (polyOn M '' (S : Set (Polynomial ℝ))) ⊆
      ⋃ P ∈ (pairSet : Set (Finset (Polynomial ℝ))), interOfPair P := by
    intro τ hτ
    have hτsw := mem_switchpoints_iff.mp hτ
    have hτIoo := switchpoint_mem_Ioo hτsw
    have hτM : τ ∈ Set.Icc (0 : ℝ) M := ⟨hτIoo.1.le, hτIoo.2.le⟩
    obtain ⟨pc₁, pc₂, hp₁, hp₂, hr₁, hl₂, hne⟩ := isSwitchpoint_iff.mp hτsw
    obtain ⟨p, hpS, hp_eq⟩ := hp₁.func_mem
    obtain ⟨q, hqS, hq_eq⟩ := hp₂.func_mem
    have hpq : p ≠ q := fun heq => hne (hp_eq.symm.trans (heq ▸ hq_eq))
    have hPmem : ({p, q} : Finset (Polynomial ℝ)) ∈ pairSet := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hpq⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    refine Set.mem_biUnion hPmem ?_
    have hex : ∃ p' q', p' ∈ S ∧ q' ∈ S ∧ p' ≠ q' ∧ ({p, q} : Finset (Polynomial ℝ)) = {p', q'} :=
      ⟨p, q, hpS, hqS, hpq, rfl⟩
    have hdef : interOfPair {p, q} =
        Subtype.val '' {t : Set.Icc (0 : ℝ) M |
          polyOn M hex.choose t = polyOn M hex.choose_spec.choose t} := by
      dsimp only [interOfPair]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [hdef]
    set a := hex.choose with ha_def
    set b := hex.choose_spec.choose with hb_def
    have hspec := hex.choose_spec.choose_spec
    have hne_ab : a ≠ b := hspec.2.2.1
    have hpair_eq : ({p, q} : Finset (Polynomial ℝ)) = {a, b} := hspec.2.2.2
    have hEq_pq : polyOn M p ⟨τ, hτM⟩ = polyOn M q ⟨τ, hτM⟩ := by
      rw [hp_eq, hq_eq]
      have h1 := hp₁.eqOn.apply (t := ⟨τ, hτM⟩)
        ⟨by linarith [hp₁.left_lt_right, hr₁], by linarith [hr₁]⟩
      have h2 := hp₂.eqOn.apply (t := ⟨τ, hτM⟩)
        ⟨by linarith [hl₂], by linarith [hp₂.left_lt_right, hl₂]⟩
      exact h1.symm.trans h2
    refine ⟨⟨τ, hτM⟩, ?_, rfl⟩
    change polyOn M a ⟨τ, hτM⟩ = polyOn M b ⟨τ, hτM⟩
    have hmem1 : a ∈ ({p, q} : Finset (Polynomial ℝ)) :=
      hpair_eq.symm ▸ Finset.mem_insert_self a {b}
    have hmem2 : b ∈ ({p, q} : Finset (Polynomial ℝ)) :=
      hpair_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with ha | ha <;> rcases hmem2 with hb | hb
    · exact (hne_ab (ha.trans hb.symm)).elim
    · rw [ha, hb]; exact hEq_pq
    · rw [ha, hb]; exact hEq_pq.symm
    · exact (hne_ab (ha.trans hb.symm)).elim
  have hunion_fin : (⋃ P ∈ (pairSet : Set (Finset (Polynomial ℝ))), interOfPair P).Finite :=
    (Finset.finite_toSet pairSet).biUnion (fun P hP => (hinter_pair P hP).1)
  have hfin : (switchpoints M F (polyOn M '' (S : Set (Polynomial ℝ)))).Finite :=
    hunion_fin.subset hsw_sub
  have hunion_card : (⋃ P ∈ (pairSet : Set (Finset (Polynomial ℝ))), interOfPair P).ncard ≤
      pairSet.card * s := by
    have hsum : ∀ (A : Finset (Finset (Polynomial ℝ))),
        (∀ P ∈ A, (interOfPair P).Finite ∧ (interOfPair P).ncard ≤ s) →
        (⋃ P ∈ (A : Set (Finset (Polynomial ℝ))), interOfPair P).ncard ≤ A.card * s := by
      intro A
      induction A using Finset.induction_on with
      | empty => intro _; simp
      | @insert a A ha ih =>
        intro hA
        have ha_spec := hA a (Finset.mem_insert_self ..)
        have hA_spec : ∀ P ∈ A, (interOfPair P).Finite ∧ (interOfPair P).ncard ≤ s :=
          fun P hP => hA P (Finset.mem_insert_of_mem hP)
        have hU : (⋃ P ∈ ((insert a A : Finset _) : Set (Finset (Polynomial ℝ))), interOfPair P) =
            interOfPair a ∪ ⋃ P ∈ (A : Set (Finset (Polynomial ℝ))), interOfPair P := by
          simp [Finset.coe_insert]
        rw [hU, Finset.card_insert_of_notMem ha, Nat.succ_mul]
        calc (interOfPair a ∪ ⋃ P ∈ (A : Set (Finset (Polynomial ℝ))), interOfPair P).ncard
            ≤ (interOfPair a).ncard +
                (⋃ P ∈ (A : Set (Finset (Polynomial ℝ))), interOfPair P).ncard :=
              Set.ncard_union_le _ _
          _ ≤ s + A.card * s := add_le_add ha_spec.2 (ih hA_spec)
          _ = A.card * s + s := Nat.add_comm ..
    exact hsum pairSet hinter_pair
  refine ⟨hfin, ?_⟩
  calc (switchpoints M F (polyOn M '' (S : Set (Polynomial ℝ)))).ncard
      ≤ (⋃ P ∈ (pairSet : Set (Finset (Polynomial ℝ))), interOfPair P).ncard :=
        Set.ncard_le_ncard hsw_sub hunion_fin
    _ ≤ pairSet.card * s := hunion_card
    _ = S.card.choose 2 * s := by rw [hpair_card]

/-- **Sharp Repair B of Theorem 5.9** (`combine`, basis-size-parameterized):
If `F` and `G` are continuous piecewise polynomial functions based on finite polynomial families
`ℱ` (`|ℱ| = k`) and `𝒢` (`|𝒢| = m`) whose pairwise distinct graphs intersect in at most `s`
points on `[0, M]`, then each of `F + G`, `F - G`, `F * G` has at most
`(k.choose 2 + m.choose 2) * s` switchpoints and at most `(k.choose 2 + m.choose 2) * s + 1`
pieces. -/
theorem theorem_combine_basis_bound {M : ℝ} (hM : 0 < M)
    {F G : Set.Icc (0 : ℝ) M → ℝ} {ℱ 𝒢 : Finset (Polynomial ℝ)} {s : ℕ}
    (hF : Continuous F) (hG : Continuous G)
    (hpbF : IsPiecewiseBasedOn M F (polyOn M '' (ℱ : Set (Polynomial ℝ))))
    (hpbG : IsPiecewiseBasedOn M G (polyOn M '' (𝒢 : Set (Polynomial ℝ))))
    (hinterF : ∀ p ∈ ℱ, ∀ q ∈ ℱ, p ≠ q →
      {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t}.Finite ∧
      {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t}.ncard ≤ s)
    (hinterG : ∀ p ∈ 𝒢, ∀ q ∈ 𝒢, p ≠ q →
      {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t}.Finite ∧
      {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t}.ncard ≤ s)
    (op : Polynomial ℝ → Polynomial ℝ → Polynomial ℝ) (opR : ℝ → ℝ → ℝ)
    (hop : ∀ p q t, polyOn M (op p q) t = opR (polyOn M p t) (polyOn M q t)) :
    let H := fun t => opR (F t) (G t)
    let ℋ : Set (Polynomial ℝ) := {r | ∃ p ∈ (ℱ : Set (Polynomial ℝ)),
      ∃ q ∈ (𝒢 : Set (Polynomial ℝ)), r = op p q}
    (switchpoints M H (polyOn M '' ℋ)).Finite ∧
    (switchpoints M H (polyOn M '' ℋ)).ncard ≤ (ℱ.card.choose 2 + 𝒢.card.choose 2) * s ∧
    (pieces M H (polyOn M '' ℋ)).Finite ∧
    (pieces M H (polyOn M '' ℋ)).ncard ≤ (ℱ.card.choose 2 + 𝒢.card.choose 2) * s + 1 := by
  have hbF := switchpoints_ncard_le_choose_two_mul (F := F) hinterF
  have hbG := switchpoints_ncard_le_choose_two_mul (F := G) hinterG
  have hnb := notPieceBd_op hM hF hG hpbF hpbG hbF.1 hbG.1 op opR hop
  have hsw_le : (switchpoints M (fun t => opR (F t) (G t))
      (polyOn M '' {r | ∃ p ∈ (ℱ : Set (Polynomial ℝ)),
        ∃ q ∈ (𝒢 : Set (Polynomial ℝ)), r = op p q})).ncard ≤
      (ℱ.card.choose 2 + 𝒢.card.choose 2) * s := by
    calc _ ≤ (switchpoints M F (polyOn M '' (ℱ : Set (Polynomial ℝ)))).ncard +
              (switchpoints M G (polyOn M '' (𝒢 : Set (Polynomial ℝ)))).ncard := hnb.2.2.2.2.2
      _ ≤ ℱ.card.choose 2 * s + 𝒢.card.choose 2 * s := add_le_add hbF.2 hbG.2
      _ = (ℱ.card.choose 2 + 𝒢.card.choose 2) * s := (Nat.add_mul ..).symm
  obtain ⟨L₁, hP₁, _, _, _⟩ := exists_compressed_polyPartition hM hF hpbF hbF.1
  obtain ⟨L₂, hP₂, _, _, _⟩ := exists_compressed_polyPartition hM hG hpbG hbG.1
  have hcomb := combineAlg_spec op opR hop hP₁ hP₂
  have hHcont : Continuous (fun t => opR (F t) (G t)) := continuous_of_isPolyPartition hcomb.1
  have hpieces := pieces_ncard_eq_switchpoints_ncard_add_one hM hHcont hnb.1
    (pairwiseNoIntervalOverlap_poly M _) hnb.2.2.2.2.1
  exact ⟨hnb.2.2.2.2.1, hsw_le, hpieces.1, by omega⟩

/-! ### Corollary 5.11 (`combine3`) -/

/-- Timed combination of three sorted polynomial partitions for a signed linear combination
`c₁ • F + c₂ • G + c₃ • H` (Corollary 5.11, `main.tex:750-771`). -/
noncomputable def combine3Alg (c₁ c₂ c₃ : ℝ) (L₁ L₂ L₃ : List PolyPiece) :
    TimeM ℕ (List PolyPiece) := do
  let L₁₂ ← combineAlg (fun p q => Polynomial.C c₁ * p + Polynomial.C c₂ * q) L₁ L₂
  combineAlg (fun r s => r + Polynomial.C c₃ * s) L₁₂ L₃

/-- **Corollary 5.11** (`combine3`, `main.tex:750-771`):
Let `F, G, H : [0, M] → ℝ` (`0 < M`) be continuous piecewise polynomial functions with `k`, `m`,
and `r` switchpoints respectively based on polynomial bases `ℱ`, `𝒢`, `ℋ`. Then for any signs
`c₁, c₂, c₃ ∈ {(-1 : ℝ), 1}` (in fact any real coefficients `c₁, c₂, c₃`), the combined function
`t ↦ c₁ * F t + c₂ * G t + c₃ * H t` has at most `k + m + r` switchpoints and at most
`k + m + r + 1` pieces based on `{c₁ • f + c₂ • g + c₃ • h}`, and `combine3Alg` computes them
in `Θ(k + m + r + 1)` sequential time (`Θ(1)` when `k, m, r` are bounded). -/
theorem corollary_combine3 {M : ℝ} (hM : 0 < M)
    {F G H : Set.Icc (0 : ℝ) M → ℝ} {ℱ 𝒢 ℋ : Set (Polynomial ℝ)}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    (hpbF : IsPiecewiseBasedOn M F (polyOn M '' ℱ))
    (hpbG : IsPiecewiseBasedOn M G (polyOn M '' 𝒢))
    (hpbH : IsPiecewiseBasedOn M H (polyOn M '' ℋ))
    (hfinF : (switchpoints M F (polyOn M '' ℱ)).Finite)
    (hfinG : (switchpoints M G (polyOn M '' 𝒢)).Finite)
    (hfinH : (switchpoints M H (polyOn M '' ℋ)).Finite)
    (c₁ c₂ c₃ : ℝ) :
    let k := (switchpoints M F (polyOn M '' ℱ)).ncard
    let m := (switchpoints M G (polyOn M '' 𝒢)).ncard
    let r := (switchpoints M H (polyOn M '' ℋ)).ncard
    let comb : Set.Icc (0 : ℝ) M → ℝ := fun t => c₁ * F t + c₂ * G t + c₃ * H t
    let ℬ : Set (Polynomial ℝ) :=
      {w | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, ∃ u ∈ ℋ,
        w = Polynomial.C c₁ * p + Polynomial.C c₂ * q + Polynomial.C c₃ * u}
    IsPiecewiseBasedOn M comb (polyOn M '' ℬ) ∧
    (switchpoints M comb (polyOn M '' ℬ)).Finite ∧
    (switchpoints M comb (polyOn M '' ℬ)).ncard ≤ k + m + r ∧
    (pieces M comb (polyOn M '' ℬ)).Finite ∧
    (pieces M comb (polyOn M '' ℬ)).ncard ≤ k + m + r + 1 ∧
    ∃ L₁ L₂ L₃ : List PolyPiece,
      IsPolyPartition M F L₁ ∧ IsPolyPartition M G L₂ ∧ IsPolyPartition M H L₃ ∧
      pieces M comb (polyOn M '' ℬ) =
        (fun pp => pp.toPiece M) '' {pp | pp ∈ (combine3Alg c₁ c₂ c₃ L₁ L₂ L₃).ret} ∧
      (combine3Alg c₁ c₂ c₃ L₁ L₂ L₃).time ≤ 4 * (k + m + r) + 12 := by
  dsimp only
  obtain ⟨L₁, hP₁, _, hS₁, hlen₁⟩ := exists_compressed_polyPartition hM hF hpbF hfinF
  obtain ⟨L₂, hP₂, _, hS₂, hlen₂⟩ := exists_compressed_polyPartition hM hG hpbG hfinG
  obtain ⟨L₃, hP₃, _, hS₃, hlen₃⟩ := exists_compressed_polyPartition hM hH hpbH hfinH
  have h12 := combineAlg_spec
    (fun p q => Polynomial.C c₁ * p + Polynomial.C c₂ * q)
    (fun x y => c₁ * x + c₂ * y)
    (fun p q t => by simp) hP₁ hP₂
  have h123 := combineAlg_spec
    (fun a b => a + Polynomial.C c₃ * b)
    (fun x y => x + c₃ * y)
    (fun p q t => by simp) h12.1 hP₃
  have hret_eq : (combine3Alg c₁ c₂ c₃ L₁ L₂ L₃).ret =
      (combineAlg (fun a b => a + Polynomial.C c₃ * b)
        (combineAlg (fun p q => Polynomial.C c₁ * p + Polynomial.C c₂ * q) L₁ L₂).ret L₃).ret := by
    simp [combine3Alg]
  have htime_eq : (combine3Alg c₁ c₂ c₃ L₁ L₂ L₃).time =
      (combineAlg (fun p q => Polynomial.C c₁ * p + Polynomial.C c₂ * q) L₁ L₂).time +
      (combineAlg (fun a b => a + Polynomial.C c₃ * b)
        (combineAlg (fun p q => Polynomial.C c₁ * p + Polynomial.C c₂ * q) L₁ L₂).ret L₃).time := by
    simp [combine3Alg]
  let ℬ : Set (Polynomial ℝ) :=
    {w | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, ∃ u ∈ ℋ,
      w = Polynomial.C c₁ * p + Polynomial.C c₂ * q + Polynomial.C c₃ * u}
  have hSℬ : ∀ pp ∈ (combine3Alg c₁ c₂ c₃ L₁ L₂ L₃).ret, pp.poly ∈ ℬ := by
    intro pp hpp
    rw [hret_eq] at hpp
    obtain ⟨a, ha, u, hu, hpp_eq⟩ := h123.2.2.1 pp hpp
    obtain ⟨p, hp, q, hq, ha_eq⟩ := h12.2.2.1 a ha
    exact ⟨p.poly, hS₁ p hp, q.poly, hS₂ q hq, u.poly, hS₃ u hu, hpp_eq.trans (by rw [ha_eq])⟩
  have hP123 : IsPolyPartition M (fun t => c₁ * F t + c₂ * G t + c₃ * H t)
      (combine3Alg c₁ c₂ c₃ L₁ L₂ L₃).ret := by
    rw [hret_eq]; exact h123.1
  have hC123 : IsCompressed (combine3Alg c₁ c₂ c₃ L₁ L₂ L₃).ret := by
    rw [hret_eq]; exact h123.2.1
  have hres := pieces_and_switchpoints_of_compressed hP123 hC123 hSℬ
  have hlen123 : (combine3Alg c₁ c₂ c₃ L₁ L₂ L₃).ret.length ≤
      (switchpoints M F (polyOn M '' ℱ)).ncard +
      (switchpoints M G (polyOn M '' 𝒢)).ncard +
      (switchpoints M H (polyOn M '' ℋ)).ncard + 1 := by
    rw [hret_eq]
    have h1 := h12.2.2.2.1
    have h2 := h123.2.2.2.1
    omega
  have htime_le : (combine3Alg c₁ c₂ c₃ L₁ L₂ L₃).time ≤
      4 * ((switchpoints M F (polyOn M '' ℱ)).ncard +
        (switchpoints M G (polyOn M '' 𝒢)).ncard +
        (switchpoints M H (polyOn M '' ℋ)).ncard) + 12 := by
    rw [htime_eq]
    have ht1 := h12.2.2.2.2.2
    have hl1 := h12.2.2.2.1
    have ht2 := h123.2.2.2.2.2
    omega
  exact ⟨hres.1, hres.2.2.2.2.1, by rw [hres.2.2.2.2.2]; omega, hres.2.2.1,
    by rw [hres.2.2.2.1]; exact hlen123,
    L₁, L₂, L₃, hP₁, hP₂, hP₃, hres.2.1, htime_le⟩

end Papers.arxiv_2509_21681

end
