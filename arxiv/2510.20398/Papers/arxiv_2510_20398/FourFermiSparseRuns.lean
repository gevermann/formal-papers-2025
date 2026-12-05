module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20398.FourFermiSparseSig

import Mathlib.Data.Finset.Interval

/-!
# Run-Length Contraction Specifications and Monomial Collapse Invariants

Proves exact closed-form specifications for the run-length pair-collapse pass
(`collapsePairsRun_spec`) and off-diagonal self-collapse pass (`collapseOffsRun_spec`), together
with monomial sortedness/length preservation (`collapseMon_inv`) and mismatch vanishing
(`collapseMon_eq_none_of_ne`).

## Main declarations

* `count_filter_ge`, `filter_pairwise`.
* `collapsePairsRun_spec`, `collapseOffsRun_spec`.
* `collapseMon_inv`, `collapseMon_eq_none_of_ne`.
-/

public section

namespace Papers.arxiv_2510_20398

section RunLengthSpec

private lemma intNegTwoPowFac_zero : intNegTwoPowFac 0 = 1 := by
  rw [intNegTwoPowFac_def]; simp

private lemma intEvenPairFactor_zero : intEvenPairFactor 0 = 1 := by
  rw [intEvenPairFactor_def]; simp

/-- Filtering `k ≤ ·` preserves counts of every `x ≥ k`. -/
theorem count_filter_ge (x k : ℕ) (hx : k ≤ x) (l : List ℕ) :
    (l.filter (k ≤ ·)).count x = l.count x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]; by_cases h : k ≤ a
    · simp [h, List.count_cons, ih]
    · have hne : a ≠ x := by omega
      simp [h, hne, ih]

/-- Filtering preserves `List.Pairwise R`. -/
theorem filter_pairwise {α : Type*} (R : α → α → Prop) (p : α → Bool) :
    ∀ {l : List α}, l.Pairwise R → (l.filter (fun a ↦ p a)).Pairwise R
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    rw [List.filter_cons]; split_ifs
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ (List.pairwise_cons.mp h).1 x
        (List.mem_of_mem_filter hx), filter_pairwise R p (List.pairwise_cons.mp h).2⟩
    · exact filter_pairwise R p (List.pairwise_cons.mp h).2

/-- Exact specification of `collapsePairsRun` on any sorted monomial tail. -/
theorem collapsePairsRun_spec (np curPair c0 c1 yDeg : ℕ) (acc : ℤ) :
    ∀ (tail : List ℕ), tail.Pairwise (· ≤ ·) →
      (∀ v ∈ tail, if c1 = 0 then 2 * curPair ≤ v else 2 * curPair + 1 ≤ v) →
      (c0 ≠ 0 ∨ c1 ≠ 0 → curPair < np) →
      let cnt0 := fun r ↦ (if r = curPair then c0 else 0) + tail.count (2 * r)
      let cnt1 := fun r ↦ (if r = curPair then c1 else 0) + tail.count (2 * r + 1)
      if ∀ r ∈ Finset.Ico curPair np, cnt0 r = cnt1 r then
        collapsePairsRun (2 * np) curPair c0 c1 yDeg acc tail =
          some (yDeg + ∑ r ∈ Finset.Ico curPair np, cnt0 r,
            acc * ∏ r ∈ Finset.Ico curPair np, intNegTwoPowFac (cnt0 r),
            tail.filter (2 * np ≤ ·))
      else
        collapsePairsRun (2 * np) curPair c0 c1 yDeg acc tail = none
  | [], _, _, hcur => by
    dsimp only; by_cases hcc : c0 = c1
    · have hcond : ∀ r ∈ Finset.Ico curPair np,
          ((if r = curPair then c0 else 0) + ([] : List ℕ).count (2 * r)) =
            ((if r = curPair then c1 else 0) + ([] : List ℕ).count (2 * r + 1)) := fun r _ ↦ by
        simp [hcc]
      rw [ite_eq_left hcond, collapsePairsRun_nil, ite_eq_left (beq_iff_eq.mpr hcc)]
      dsimp only; by_cases hc0 : c0 = 0
      · subst hc0
        have hsum : (∑ r ∈ Finset.Ico curPair np,
            ((if r = curPair then 0 else 0) + ([] : List ℕ).count (2 * r))) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by simp
        have hprod : (∏ r ∈ Finset.Ico curPair np, intNegTwoPowFac
            ((if r = curPair then 0 else 0) + ([] : List ℕ).count (2 * r))) = 1 :=
          Finset.prod_eq_one fun r _ ↦ by simp [intNegTwoPowFac_zero]
        rw [hsum, hprod]; simp
      · have hcp : curPair < np := hcur (Or.inl hc0)
        have hsum : (∑ r ∈ Finset.Ico curPair np,
            ((if r = curPair then c0 else 0) + ([] : List ℕ).count (2 * r))) = c0 := by
          rw [Finset.sum_eq_single curPair (fun r _ hr ↦ by simp [hr])
            (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, hcp⟩) h)]; simp
        have hprod : (∏ r ∈ Finset.Ico curPair np, intNegTwoPowFac
            ((if r = curPair then c0 else 0) + ([] : List ℕ).count (2 * r))) =
            intNegTwoPowFac c0 := by
          rw [Finset.prod_eq_single curPair (fun r _ hr ↦ by simp [hr, intNegTwoPowFac_zero])
            (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, hcp⟩) h)]; simp
        rw [hsum, hprod]; simp [hc0]
    · have hcp : curPair < np := by
        by_cases hc0 : c0 = 0
        · exact hcur (Or.inr fun hc1 ↦ hcc (hc0.trans hc1.symm))
        · exact hcur (Or.inl hc0)
      have hfail : ¬ ∀ r ∈ Finset.Ico curPair np,
          ((if r = curPair then c0 else 0) + ([] : List ℕ).count (2 * r)) =
            ((if r = curPair then c1 else 0) + ([] : List ℕ).count (2 * r + 1)) := fun h ↦
        hcc (by simpa using h curPair (Finset.mem_Ico.mpr ⟨le_rfl, hcp⟩))
      rw [ite_eq_right hfail, collapsePairsRun_nil, ite_eq_right (by simp [hcc])]
  | v :: vs, hpw, hv_le, hcur => by
    have hvs_pw := (List.pairwise_cons.mp hpw).2
    have hvs_le := (List.pairwise_cons.mp hpw).1
    dsimp only
    by_cases hv : v < 2 * np
    · let r := v / 2
      by_cases hrc : r = curPair
      · by_cases hvmod : v % 2 = 0
        · have hc1z : c1 = 0 := by
            by_contra hc1_ne
            have hle := hv_le v (List.mem_cons_self ..)
            rw [ite_eq_right hc1_ne] at hle; omega
          subst hc1z
          have hv_eq : v = 2 * curPair := by omega
          have hvs' : ∀ w ∈ vs,
              if (0 : ℕ) = 0 then 2 * curPair ≤ w else 2 * curPair + 1 ≤ w :=
            fun w hw ↦ by simp; have := hvs_le w hw; omega
          have ih := collapsePairsRun_spec np curPair (c0 + 1) 0 yDeg acc vs hvs_pw hvs'
            (fun _ ↦ by omega)
          dsimp only at ih
          have hcnt0 (s : ℕ) : (if s = curPair then c0 + 1 else 0) + vs.count (2 * s) =
              (if s = curPair then c0 else 0) + (v :: vs).count (2 * s) := by
            rw [List.count_cons, hv_eq]; by_cases hs : s = curPair
            · subst hs; simp; omega
            · have hne : 2 * curPair ≠ 2 * s := by omega
              simp [hs, beq_false_of_ne hne]
          have hcnt1 (s : ℕ) : (if s = curPair then 0 else 0) + vs.count (2 * s + 1) =
              (if s = curPair then 0 else 0) + (v :: vs).count (2 * s + 1) := by
            rw [List.count_cons, hv_eq]
            have hne : 2 * curPair ≠ 2 * s + 1 := by omega
            simp [beq_false_of_ne hne]
          have hfilt : (v :: vs).filter (2 * np ≤ ·) = vs.filter (2 * np ≤ ·) := by
            rw [List.filter_cons, ite_eq_right (by simp; omega)]
          simp_rw [hcnt0, hcnt1] at ih
          have hstep : collapsePairsRun (2 * np) curPair c0 0 yDeg acc (v :: vs) =
              collapsePairsRun (2 * np) curPair (c0 + 1) 0 yDeg acc vs := by
            rw [collapsePairsRun_cons, ite_eq_left hv]
            dsimp only
            rw [ite_eq_left (beq_iff_eq.mpr hrc), ite_eq_left (beq_iff_eq.mpr hvmod),
              ite_eq_left (beq_self_eq_true 0)]
          rw [hstep, hfilt]; exact ih
        · have hv_eq : v = 2 * curPair + 1 := by omega
          have hvs' : ∀ w ∈ vs,
              if c1 + 1 = 0 then 2 * curPair ≤ w else 2 * curPair + 1 ≤ w :=
            fun w hw ↦ by rw [ite_eq_right (by omega)]; have := hvs_le w hw; omega
          have ih := collapsePairsRun_spec np curPair c0 (c1 + 1) yDeg acc vs hvs_pw hvs'
            (fun _ ↦ by omega)
          dsimp only at ih
          have hcnt0 (s : ℕ) : (if s = curPair then c0 else 0) + vs.count (2 * s) =
              (if s = curPair then c0 else 0) + (v :: vs).count (2 * s) := by
            rw [List.count_cons, hv_eq]
            have hne : 2 * curPair + 1 ≠ 2 * s := by omega
            simp [beq_false_of_ne hne]
          have hcnt1 (s : ℕ) : (if s = curPair then c1 + 1 else 0) + vs.count (2 * s + 1) =
              (if s = curPair then c1 else 0) + (v :: vs).count (2 * s + 1) := by
            rw [List.count_cons, hv_eq]; by_cases hs : s = curPair
            · subst hs; simp; omega
            · have hne : 2 * curPair + 1 ≠ 2 * s + 1 := by omega
              simp [hs, beq_false_of_ne hne]
          have hfilt : (v :: vs).filter (2 * np ≤ ·) = vs.filter (2 * np ≤ ·) := by
            rw [List.filter_cons, ite_eq_right (by simp; omega)]
          simp_rw [hcnt0, hcnt1] at ih
          have hstep : collapsePairsRun (2 * np) curPair c0 c1 yDeg acc (v :: vs) =
              collapsePairsRun (2 * np) curPair c0 (c1 + 1) yDeg acc vs := by
            rw [collapsePairsRun_cons, ite_eq_left hv]
            dsimp only
            rw [ite_eq_left (beq_iff_eq.mpr hrc), ite_eq_right (by simp [hvmod])]
          rw [hstep, hfilt]; exact ih
      · have hr_gt : curPair < r := by
          have h0 := hv_le v (List.mem_cons_self ..); split_ifs at h0 <;> omega
        have hzero0 : (v :: vs).count (2 * curPair) = 0 := List.count_eq_zero.mpr fun hm0 ↦ by
          rcases List.mem_cons.mp hm0 with h0 | h0
          · omega
          · have := hvs_le _ h0; omega
        have hzero1 : (v :: vs).count (2 * curPair + 1) = 0 :=
          List.count_eq_zero.mpr fun hm0 ↦ by
            rcases List.mem_cons.mp hm0 with h0 | h0
            · omega
            · have := hvs_le _ h0; omega
        by_cases hcc : c0 = c1
        · by_cases hvmod : v % 2 = 0
          · have hv_eq : v = 2 * r := by omega
            have hvs' : ∀ w ∈ vs, if (0 : ℕ) = 0 then 2 * r ≤ w else 2 * r + 1 ≤ w :=
              fun w hw ↦ by simp; have := hvs_le w hw; omega
            let acc' := if c0 == 0 then acc else acc * intNegTwoPowFac c0
            have hacc' : acc' = acc * intNegTwoPowFac c0 := by
              dsimp only [acc']; split_ifs with h0
              · have hc0z : c0 = 0 := by simpa using h0
                subst hc0z; simp [intNegTwoPowFac_zero]
              · rfl
            have ih := collapsePairsRun_spec np r 1 0 (yDeg + c0) acc' vs hvs_pw hvs'
              (fun _ ↦ by omega)
            dsimp only at ih
            have hzero_mid (s : ℕ) (hs1 : curPair < s) (hs2 : s < r) :
                (v :: vs).count (2 * s) = 0 ∧ (v :: vs).count (2 * s + 1) = 0 := by
              refine ⟨List.count_eq_zero.mpr fun hm0 ↦ ?_, List.count_eq_zero.mpr fun hm0 ↦ ?_⟩
              · rcases List.mem_cons.mp hm0 with h0 | h0
                · omega
                · have := hvs_le _ h0; omega
              · rcases List.mem_cons.mp hm0 with h0 | h0
                · omega
                · have := hvs_le _ h0; omega
            have hr_lt_np : r < np := by omega
            have hsum_eq : yDeg + c0 + ∑ s ∈ Finset.Ico r np,
                  ((if s = r then 1 else 0) + vs.count (2 * s)) =
                yDeg + ∑ s ∈ Finset.Ico curPair np,
                  ((if s = curPair then c0 else 0) + (v :: vs).count (2 * s)) := by
              have hc0_eq : c0 = (if curPair = curPair then c0 else 0) +
                  (v :: vs).count (2 * curPair) := by simp [hzero0]
              have hmid_zero : ∑ s ∈ Finset.Ico (curPair + 1) r,
                  ((if s = curPair then c0 else 0) + (v :: vs).count (2 * s)) = 0 :=
                Finset.sum_eq_zero fun s hs ↦ by
                  have hs' := Finset.mem_Ico.mp hs
                  simp [show s ≠ curPair by omega, (hzero_mid s (by omega) hs'.2).1]
              have hico1 :
                  Finset.Ico curPair np = insert curPair (Finset.Ico (curPair + 1) np) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              have hico2 : Finset.Ico (curPair + 1) np =
                  Finset.Ico (curPair + 1) r ∪ Finset.Ico r np := by
                ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
              have hdisj : Disjoint (Finset.Ico (curPair + 1) r) (Finset.Ico r np) :=
                Finset.disjoint_left.mpr fun x h1 h2 ↦ by
                  simp only [Finset.mem_Ico] at h1 h2; omega
              have htail_eq : ∑ s ∈ Finset.Ico r np,
                    ((if s = r then 1 else 0) + vs.count (2 * s)) =
                  ∑ s ∈ Finset.Ico r np,
                    ((if s = curPair then c0 else 0) + (v :: vs).count (2 * s)) := by
                refine Finset.sum_congr rfl fun s hs ↦ ?_
                have hs' := Finset.mem_Ico.mp hs
                rw [List.count_cons, hv_eq]
                by_cases hsr : s = r
                · rw [hsr]; simp [show r ≠ curPair by omega]; omega
                · simp [hsr, show s ≠ curPair by omega, beq_false_of_ne (by omega : 2 * r ≠ 2 * s)]
              rw [hico1, Finset.sum_insert (by simp), hico2, Finset.sum_union hdisj,
                hmid_zero, zero_add, ← htail_eq, ← hc0_eq]; ring
            have hprod_eq : acc' * ∏ s ∈ Finset.Ico r np,
                  intNegTwoPowFac ((if s = r then 1 else 0) + vs.count (2 * s)) =
                acc * ∏ s ∈ Finset.Ico curPair np, intNegTwoPowFac
                  ((if s = curPair then c0 else 0) + (v :: vs).count (2 * s)) := by
              have hc0_eq : c0 = (if curPair = curPair then c0 else 0) +
                  (v :: vs).count (2 * curPair) := by simp [hzero0]
              have hmid_one : ∏ s ∈ Finset.Ico (curPair + 1) r, intNegTwoPowFac
                  ((if s = curPair then c0 else 0) + (v :: vs).count (2 * s)) = 1 :=
                Finset.prod_eq_one fun s hs ↦ by
                  have hs' := Finset.mem_Ico.mp hs
                  simp [show s ≠ curPair by omega, (hzero_mid s (by omega) hs'.2).1,
                    intNegTwoPowFac_zero]
              have hico1 :
                  Finset.Ico curPair np = insert curPair (Finset.Ico (curPair + 1) np) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              have hico2 : Finset.Ico (curPair + 1) np =
                  Finset.Ico (curPair + 1) r ∪ Finset.Ico r np := by
                ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
              have hdisj : Disjoint (Finset.Ico (curPair + 1) r) (Finset.Ico r np) :=
                Finset.disjoint_left.mpr fun x h1 h2 ↦ by
                  simp only [Finset.mem_Ico] at h1 h2; omega
              have htail_eq : ∏ s ∈ Finset.Ico r np, intNegTwoPowFac
                    ((if s = r then 1 else 0) + vs.count (2 * s)) =
                  ∏ s ∈ Finset.Ico r np, intNegTwoPowFac
                    ((if s = curPair then c0 else 0) + (v :: vs).count (2 * s)) := by
                refine Finset.prod_congr rfl fun s hs ↦ ?_
                have hs' := Finset.mem_Ico.mp hs
                rw [List.count_cons, hv_eq]
                by_cases hsr : s = r
                · rw [hsr]; simp [show r ≠ curPair by omega, Nat.add_comm 1]
                · simp [hsr, show s ≠ curPair by omega, beq_false_of_ne (by omega : 2 * r ≠ 2 * s)]
              rw [hico1, Finset.prod_insert (by simp), hico2, Finset.prod_union hdisj,
                hmid_one, one_mul, ← htail_eq, ← hc0_eq, hacc', mul_assoc]
            have hcond_eq : (∀ s ∈ Finset.Ico r np,
                  (if s = r then 1 else 0) + vs.count (2 * s) =
                    (if s = r then 0 else 0) + vs.count (2 * s + 1)) ↔
                (∀ s ∈ Finset.Ico curPair np,
                  (if s = curPair then c0 else 0) + (v :: vs).count (2 * s) =
                    (if s = curPair then c1 else 0) + (v :: vs).count (2 * s + 1)) := by
              constructor
              · intro h s hs
                have hs' := Finset.mem_Ico.mp hs
                rcases lt_trichotomy s r with hsr | rfl | hsr
                · by_cases hsc : s = curPair
                  · subst hsc; simp [hzero0, hzero1, hcc]
                  · have hm := hzero_mid s (by omega) hsr
                    simp [hsc, hm.1, hm.2]
                · have hsr0 := h r (Finset.mem_Ico.mpr ⟨le_rfl, hs'.2⟩)
                  rw [List.count_cons, List.count_cons, hv_eq]
                  simp [show r ≠ curPair by omega, beq_false_of_ne (by omega : 2 * r ≠ 2 * r + 1)]
                    at hsr0 ⊢
                  omega
                · have hsr0 := h s (Finset.mem_Ico.mpr ⟨le_of_lt hsr, hs'.2⟩)
                  rw [List.count_cons, List.count_cons, hv_eq]
                  simpa [show s ≠ curPair by omega, show s ≠ r by omega,
                    beq_false_of_ne (by omega : 2 * r ≠ 2 * s),
                    beq_false_of_ne (by omega : 2 * r ≠ 2 * s + 1)] using hsr0
              · intro h s hs
                have hs' := Finset.mem_Ico.mp hs
                have h0 := h s (Finset.mem_Ico.mpr ⟨by omega, hs'.2⟩)
                rw [List.count_cons, List.count_cons, hv_eq] at h0
                by_cases hsr : s = r
                · rw [hsr] at h0 ⊢
                  simp [show r ≠ curPair by omega, beq_false_of_ne (by omega : 2 * r ≠ 2 * r + 1)]
                    at h0 ⊢
                  omega
                · simpa [hsr, show s ≠ curPair by omega,
                    beq_false_of_ne (by omega : 2 * r ≠ 2 * s),
                    beq_false_of_ne (by omega : 2 * r ≠ 2 * s + 1)] using h0
            have hfilt : (v :: vs).filter (2 * np ≤ ·) = vs.filter (2 * np ≤ ·) := by
              rw [List.filter_cons, ite_eq_right (by simp; omega)]
            have hrc' : v / 2 ≠ curPair := hrc
            by_cases hcond : ∀ s ∈ Finset.Ico curPair np,
                (if s = curPair then c0 else 0) + (v :: vs).count (2 * s) =
                  (if s = curPair then c1 else 0) + (v :: vs).count (2 * s + 1)
            · rw [ite_eq_left hcond, collapsePairsRun_cons, ite_eq_left hv]
              dsimp only
              rw [ite_eq_right (by simp [hrc']), ite_eq_left hr_gt,
                ite_eq_left (beq_iff_eq.mpr hcc), ite_eq_left (beq_iff_eq.mpr hvmod)]
              rw [ite_eq_left (hcond_eq.mpr hcond), hsum_eq, hprod_eq] at ih
              rw [hfilt]; exact ih
            · rw [ite_eq_right hcond, collapsePairsRun_cons, ite_eq_left hv]
              dsimp only
              rw [ite_eq_right (by simp [hrc']), ite_eq_left hr_gt,
                ite_eq_left (beq_iff_eq.mpr hcc), ite_eq_left (beq_iff_eq.mpr hvmod)]
              rw [ite_eq_right (mt hcond_eq.mp hcond)] at ih
              exact ih
          · have hv_eq : v = 2 * r + 1 := by omega
            have hzero_r : (v :: vs).count (2 * r) = 0 := List.count_eq_zero.mpr fun hm0 ↦ by
              rcases List.mem_cons.mp hm0 with h0 | h0
              · omega
              · have := hvs_le _ h0; omega
            have hfalse : ¬ ∀ s ∈ Finset.Ico curPair np,
                (if s = curPair then c0 else 0) + (v :: vs).count (2 * s) =
                  (if s = curPair then c1 else 0) + (v :: vs).count (2 * s + 1) := by
              intro h
              have h0 := h r (Finset.mem_Ico.mpr ⟨le_of_lt hr_gt, by omega⟩)
              rw [hzero_r, List.count_cons, hv_eq] at h0
              simp [show r ≠ curPair by omega] at h0
            have hrc' : v / 2 ≠ curPair := hrc
            rw [ite_eq_right hfalse, collapsePairsRun_cons, ite_eq_left hv]
            dsimp only
            rw [ite_eq_right (by simp [hrc']), ite_eq_left hr_gt,
              ite_eq_left (beq_iff_eq.mpr hcc), ite_eq_right (by simp [hvmod])]
        · have hfalse : ¬ ∀ s ∈ Finset.Ico curPair np,
              (if s = curPair then c0 else 0) + (v :: vs).count (2 * s) =
                (if s = curPair then c1 else 0) + (v :: vs).count (2 * s + 1) := by
            intro h
            have hcp : curPair < np := by omega
            have h0 := h curPair (Finset.mem_Ico.mpr ⟨le_rfl, hcp⟩)
            simp only [↓reduceIte, hzero0, hzero1, add_zero] at h0; exact hcc h0
          have hrc' : v / 2 ≠ curPair := hrc
          rw [ite_eq_right hfalse, collapsePairsRun_cons, ite_eq_left hv]
          dsimp only
          rw [ite_eq_right (by simp [hrc']), ite_eq_left hr_gt,
            ite_eq_right (by simp [hcc])]
    · have hv_ge : 2 * np ≤ v := by omega
      have hzero0 (s : ℕ) (_ : s < np) : (v :: vs).count (2 * s) = 0 :=
        List.count_eq_zero.mpr fun hm0 ↦ by
          rcases List.mem_cons.mp hm0 with h0 | h0
          · omega
          · have := hvs_le _ h0; omega
      have hzero1 (s : ℕ) (_ : s < np) : (v :: vs).count (2 * s + 1) = 0 :=
        List.count_eq_zero.mpr fun hm0 ↦ by
          rcases List.mem_cons.mp hm0 with h0 | h0
          · omega
          · have := hvs_le _ h0; omega
      have hfilt : (v :: vs).filter (2 * np ≤ ·) = v :: vs := by
        refine List.filter_eq_self.mpr fun w hw ↦ decide_eq_true ?_
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hv_ge
        · exact le_trans hv_ge (hvs_le w hw')
      by_cases hcc : c0 = c1
      · have hcond : ∀ s ∈ Finset.Ico curPair np,
            (if s = curPair then c0 else 0) + (v :: vs).count (2 * s) =
              (if s = curPair then c1 else 0) + (v :: vs).count (2 * s + 1) := fun s hs ↦ by
          have hs' := Finset.mem_Ico.mp hs
          simp [hcc, hzero0 s hs'.2, hzero1 s hs'.2]
        rw [ite_eq_left hcond, collapsePairsRun_cons, ite_eq_right hv,
          ite_eq_left (beq_iff_eq.mpr hcc)]
        dsimp only; by_cases hc0 : c0 = 0
        · subst hc0
          have hsum : (∑ s ∈ Finset.Ico curPair np,
              ((if s = curPair then 0 else 0) + (v :: vs).count (2 * s))) = 0 :=
            Finset.sum_eq_zero fun s hs ↦ by simp [hzero0 s (Finset.mem_Ico.mp hs).2]
          have hprod : (∏ s ∈ Finset.Ico curPair np, intNegTwoPowFac
              ((if s = curPair then 0 else 0) + (v :: vs).count (2 * s))) = 1 :=
            Finset.prod_eq_one fun s hs ↦ by
              simp [hzero0 s (Finset.mem_Ico.mp hs).2, intNegTwoPowFac_zero]
          rw [hsum, hprod, hfilt]; simp
        · have hcp : curPair < np := hcur (Or.inl hc0)
          have hsum : (∑ s ∈ Finset.Ico curPair np,
              ((if s = curPair then c0 else 0) + (v :: vs).count (2 * s))) = c0 := by
            rw [Finset.sum_eq_single curPair
              (fun s hs hne ↦ by simp [hne, hzero0 s (Finset.mem_Ico.mp hs).2])
              (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, hcp⟩) h)]
            simp [hzero0 curPair hcp]
          have hprod : (∏ s ∈ Finset.Ico curPair np, intNegTwoPowFac
              ((if s = curPair then c0 else 0) + (v :: vs).count (2 * s))) =
              intNegTwoPowFac c0 := by
            rw [Finset.prod_eq_single curPair
              (fun s hs hne ↦ by
                simp [hne, hzero0 s (Finset.mem_Ico.mp hs).2, intNegTwoPowFac_zero])
              (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, hcp⟩) h)]
            simp [hzero0 curPair hcp]
          rw [hsum, hprod, hfilt]; simp [hc0]
      · have hcp : curPair < np := by
          by_cases hc0 : c0 = 0
          · exact hcur (Or.inr fun hc1 ↦ hcc (hc0.trans hc1.symm))
          · exact hcur (Or.inl hc0)
        have hfail : ¬ ∀ s ∈ Finset.Ico curPair np,
            (if s = curPair then c0 else 0) + (v :: vs).count (2 * s) =
              (if s = curPair then c1 else 0) + (v :: vs).count (2 * s + 1) := fun h ↦ by
          have h0 := h curPair (Finset.mem_Ico.mpr ⟨le_rfl, hcp⟩)
          simp only [↓reduceIte, hzero0 curPair hcp, hzero1 curPair hcp, add_zero] at h0
          exact hcc h0
        rw [ite_eq_right hfail, collapsePairsRun_cons, ite_eq_right hv,
          ite_eq_right (by simp [hcc])]

/-- Exact specification of `collapseOffsRun` on any sorted monomial tail. -/
theorem collapseOffsRun_spec (offLim curV cnt yDeg : ℕ) (acc : ℤ) :
    ∀ (tail : List ℕ), tail.Pairwise (· ≤ ·) → (∀ v ∈ tail, curV ≤ v) →
      (cnt ≠ 0 → curV < offLim) →
      let cntV := fun w ↦ (if w = curV then cnt else 0) + tail.count w
      if ∀ w ∈ Finset.Ico curV offLim, cntV w % 2 = 0 then
        collapseOffsRun offLim curV cnt yDeg acc tail =
          some (yDeg + ∑ w ∈ Finset.Ico curV offLim, cntV w / 2,
            acc * ∏ w ∈ Finset.Ico curV offLim, intEvenPairFactor (cntV w / 2),
            tail.filter (offLim ≤ ·))
      else
        collapseOffsRun offLim curV cnt yDeg acc tail = none
  | [], _, _, hcur => by
    dsimp only; by_cases hmod : cnt % 2 = 0
    · have hcond : ∀ w ∈ Finset.Ico curV offLim,
          ((if w = curV then cnt else 0) + ([] : List ℕ).count w) % 2 = 0 := fun w _ ↦ by
        by_cases hw : w = curV <;> simp [hw, hmod]
      rw [ite_eq_left hcond, collapseOffsRun_nil, ite_eq_left (beq_iff_eq.mpr hmod)]
      dsimp only; by_cases hcv : curV < offLim
      · have hsum : (∑ w ∈ Finset.Ico curV offLim,
            ((if w = curV then cnt else 0) + ([] : List ℕ).count w) / 2) = cnt / 2 := by
          rw [Finset.sum_eq_single curV (fun w _ hw ↦ by simp [hw])
            (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, hcv⟩) h)]; simp
        have hprod : (∏ w ∈ Finset.Ico curV offLim, intEvenPairFactor
            (((if w = curV then cnt else 0) + ([] : List ℕ).count w) / 2)) =
            intEvenPairFactor (cnt / 2) := by
          rw [Finset.prod_eq_single curV (fun w _ hw ↦ by simp [hw, intEvenPairFactor_zero])
            (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, hcv⟩) h)]; simp
        have hfac : (if cnt / 2 == 0 then (1 : ℤ) else intEvenPairFactor (cnt / 2)) =
            intEvenPairFactor (cnt / 2) := by
          split_ifs with h0
          · have hk : cnt / 2 = 0 := by simpa using h0
            rw [hk, intEvenPairFactor_zero]
          · rfl
        rw [hsum, hprod, hfac]; simp
      · have hcz : cnt = 0 := by_contra fun h ↦ hcv (hcur h)
        subst hcz
        have hico : Finset.Ico curV offLim = ∅ := Finset.Ico_eq_empty_of_le (not_lt.mp hcv)
        simp [hico]
    · have hcv : curV < offLim := hcur (fun h0 ↦ hmod (by simp [h0]))
      have hfail : ¬ ∀ w ∈ Finset.Ico curV offLim,
          ((if w = curV then cnt else 0) + ([] : List ℕ).count w) % 2 = 0 := fun h ↦
        hmod (by simpa using h curV (Finset.mem_Ico.mpr ⟨le_rfl, hcv⟩))
      rw [ite_eq_right hfail, collapseOffsRun_nil, ite_eq_right (by simp [hmod])]
  | v :: vs, hpw, hv_le, hcur => by
    have hvs_pw := (List.pairwise_cons.mp hpw).2
    have hvs_le := (List.pairwise_cons.mp hpw).1
    dsimp only
    by_cases hv : v < offLim
    · by_cases hvc : v = curV
      · subst hvc
        have ih := collapseOffsRun_spec offLim v (cnt + 1) yDeg acc vs hvs_pw hvs_le
          (fun _ ↦ hv)
        dsimp only at ih
        have hcnt (w : ℕ) : (if w = v then cnt + 1 else 0) + vs.count w =
            (if w = v then cnt else 0) + (v :: vs).count w := by
          rw [List.count_cons]; by_cases hwv : w = v
          · subst hwv; simp; omega
          · simp [hwv, beq_false_of_ne (Ne.symm hwv)]
        have hfilt : (v :: vs).filter (offLim ≤ ·) = vs.filter (offLim ≤ ·) := by
          rw [List.filter_cons, ite_eq_right (by simp; omega)]
        simp_rw [hcnt] at ih
        have hstep : collapseOffsRun offLim v cnt yDeg acc (v :: vs) =
            collapseOffsRun offLim v (cnt + 1) yDeg acc vs := by
          rw [collapseOffsRun_cons, ite_eq_left hv, ite_eq_left (beq_self_eq_true v)]
        rw [hstep, hfilt]
        exact ih
      · have hcv_lt : curV < v := by have := hv_le v (List.mem_cons_self ..); omega
        have hzero_cur : (v :: vs).count curV = 0 := List.count_eq_zero.mpr fun hm0 ↦ by
          rcases List.mem_cons.mp hm0 with h0 | h0
          · exact hvc h0.symm
          · have := hvs_le _ h0; omega
        have hzero_mid (w : ℕ) (hw1 : curV < w) (hw2 : w < v) : (v :: vs).count w = 0 :=
          List.count_eq_zero.mpr fun hm0 ↦ by
            rcases List.mem_cons.mp hm0 with h0 | h0
            · omega
            · have := hvs_le _ h0; omega
        by_cases hmod : cnt % 2 = 0
        · let k := cnt / 2
          let fac := if k == 0 then (1 : ℤ) else intEvenPairFactor k
          have hfac : fac = intEvenPairFactor k := by
            dsimp only [fac]; split_ifs with h0
            · have hk : k = 0 := by simpa using h0
              rw [hk, intEvenPairFactor_zero]
            · rfl
          have ih := collapseOffsRun_spec offLim v 1 (yDeg + k) (acc * fac) vs hvs_pw hvs_le
            (fun _ ↦ hv)
          dsimp only at ih
          have hico1 : Finset.Ico curV offLim = insert curV (Finset.Ico (curV + 1) offLim) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hico2 : Finset.Ico (curV + 1) offLim =
              Finset.Ico (curV + 1) v ∪ Finset.Ico v offLim := by
            ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.Ico (curV + 1) v) (Finset.Ico v offLim) :=
            Finset.disjoint_left.mpr fun x h1 h2 ↦ by
              simp only [Finset.mem_Ico] at h1 h2; omega
          have hsum_eq : yDeg + k + ∑ w ∈ Finset.Ico v offLim,
                ((if w = v then 1 else 0) + vs.count w) / 2 =
              yDeg + ∑ w ∈ Finset.Ico curV offLim,
                ((if w = curV then cnt else 0) + (v :: vs).count w) / 2 := by
            have hk_eq : k = ((if curV = curV then cnt else 0) + (v :: vs).count curV) / 2 := by
              simp [k, hzero_cur]
            have hmid_zero : ∑ w ∈ Finset.Ico (curV + 1) v,
                ((if w = curV then cnt else 0) + (v :: vs).count w) / 2 = 0 :=
              Finset.sum_eq_zero fun w hw ↦ by
                have hw' := Finset.mem_Ico.mp hw
                simp [show w ≠ curV by omega, hzero_mid w (by omega) hw'.2]
            have htail_eq : ∑ w ∈ Finset.Ico v offLim,
                  ((if w = v then 1 else 0) + vs.count w) / 2 =
                ∑ w ∈ Finset.Ico v offLim,
                  ((if w = curV then cnt else 0) + (v :: vs).count w) / 2 := by
              refine Finset.sum_congr rfl fun w hw ↦ ?_
              have hw' := Finset.mem_Ico.mp hw
              rw [List.count_cons]; by_cases hwv : w = v
              · rw [hwv]; simp [hvc, Nat.add_comm 1]
              · simp [hwv, show w ≠ curV by omega, beq_false_of_ne (Ne.symm hwv)]
            rw [hico1, Finset.sum_insert (by simp), hico2, Finset.sum_union hdisj,
              hmid_zero, zero_add, ← htail_eq, ← hk_eq]; ring
          have hprod_eq : acc * fac * ∏ w ∈ Finset.Ico v offLim,
                intEvenPairFactor (((if w = v then 1 else 0) + vs.count w) / 2) =
              acc * ∏ w ∈ Finset.Ico curV offLim, intEvenPairFactor
                (((if w = curV then cnt else 0) + (v :: vs).count w) / 2) := by
            have hk_eq : k = ((if curV = curV then cnt else 0) + (v :: vs).count curV) / 2 := by
              simp [k, hzero_cur]
            have hmid_one : ∏ w ∈ Finset.Ico (curV + 1) v, intEvenPairFactor
                (((if w = curV then cnt else 0) + (v :: vs).count w) / 2) = 1 :=
              Finset.prod_eq_one fun w hw ↦ by
                have hw' := Finset.mem_Ico.mp hw
                simp [show w ≠ curV by omega, hzero_mid w (by omega) hw'.2, intEvenPairFactor_zero]
            have htail_eq : ∏ w ∈ Finset.Ico v offLim,
                  intEvenPairFactor (((if w = v then 1 else 0) + vs.count w) / 2) =
                ∏ w ∈ Finset.Ico v offLim, intEvenPairFactor
                  (((if w = curV then cnt else 0) + (v :: vs).count w) / 2) := by
              refine Finset.prod_congr rfl fun w hw ↦ ?_
              have hw' := Finset.mem_Ico.mp hw
              rw [List.count_cons]; by_cases hwv : w = v
              · rw [hwv]; simp [hvc, Nat.add_comm 1]
              · simp [hwv, show w ≠ curV by omega, beq_false_of_ne (Ne.symm hwv)]
            rw [hico1, Finset.prod_insert (by simp), hico2, Finset.prod_union hdisj,
              hmid_one, one_mul, ← htail_eq, ← hk_eq, hfac, mul_assoc]
          have hcond_eq : (∀ w ∈ Finset.Ico v offLim,
                ((if w = v then 1 else 0) + vs.count w) % 2 = 0) ↔
              (∀ w ∈ Finset.Ico curV offLim,
                ((if w = curV then cnt else 0) + (v :: vs).count w) % 2 = 0) := by
            constructor
            · intro h w hw
              have hw' := Finset.mem_Ico.mp hw
              rcases lt_trichotomy w v with hwv | rfl | hwv
              · by_cases hwc : w = curV
                · subst hwc; simp [hzero_cur, hmod]
                · simp [hwc, hzero_mid w (by omega) hwv]
              · have hw0 := h w (Finset.mem_Ico.mpr ⟨le_rfl, hw'.2⟩)
                rw [List.count_cons]
                simp [show w ≠ curV by omega] at hw0 ⊢; omega
              · have hw0 := h w (Finset.mem_Ico.mpr ⟨le_of_lt hwv, hw'.2⟩)
                rw [List.count_cons]
                simpa [show w ≠ curV by omega, show w ≠ v by omega,
                  beq_false_of_ne (by omega : v ≠ w)] using hw0
            · intro h w hw
              have hw' := Finset.mem_Ico.mp hw
              have h0 := h w (Finset.mem_Ico.mpr ⟨by omega, hw'.2⟩)
              rw [List.count_cons] at h0
              by_cases hwv : w = v
              · subst hwv; simp [show w ≠ curV by omega] at h0 ⊢; omega
              · simpa [hwv, show w ≠ curV by omega,
                  beq_false_of_ne (by omega : v ≠ w)] using h0
          have hfilt : (v :: vs).filter (offLim ≤ ·) = vs.filter (offLim ≤ ·) := by
            rw [List.filter_cons, ite_eq_right (by simp; omega)]
          by_cases hcond : ∀ w ∈ Finset.Ico curV offLim,
              ((if w = curV then cnt else 0) + (v :: vs).count w) % 2 = 0
          · rw [ite_eq_left hcond, collapseOffsRun_cons, ite_eq_left hv,
              ite_eq_right (by simp [hvc]), ite_eq_left (beq_iff_eq.mpr hmod)]
            dsimp only
            rw [ite_eq_left (hcond_eq.mpr hcond), hsum_eq, hprod_eq] at ih
            rw [hfilt]; exact ih
          · rw [ite_eq_right hcond, collapseOffsRun_cons, ite_eq_left hv,
              ite_eq_right (by simp [hvc]), ite_eq_left (beq_iff_eq.mpr hmod)]
            dsimp only
            rw [ite_eq_right (mt hcond_eq.mp hcond)] at ih
            exact ih
        · have hfalse : ¬ ∀ w ∈ Finset.Ico curV offLim,
              ((if w = curV then cnt else 0) + (v :: vs).count w) % 2 = 0 := by
            intro h
            have h0 := h curV (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
            simp only [↓reduceIte, hzero_cur, add_zero] at h0; exact hmod h0
          rw [ite_eq_right hfalse, collapseOffsRun_cons, ite_eq_left hv,
            ite_eq_right (by simp [hvc]), ite_eq_right (by simp [hmod])]
    · have hv_ge : offLim ≤ v := by omega
      have hzero (w : ℕ) (_ : w < offLim) : (v :: vs).count w = 0 :=
        List.count_eq_zero.mpr fun hm0 ↦ by
          rcases List.mem_cons.mp hm0 with h0 | h0
          · omega
          · have := hvs_le _ h0; omega
      have hfilt : (v :: vs).filter (offLim ≤ ·) = v :: vs := by
        refine List.filter_eq_self.mpr fun w hw ↦ decide_eq_true ?_
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hv_ge
        · exact le_trans hv_ge (hvs_le w hw')
      by_cases hmod : cnt % 2 = 0
      · have hcond : ∀ w ∈ Finset.Ico curV offLim,
            ((if w = curV then cnt else 0) + (v :: vs).count w) % 2 = 0 := fun w hw ↦ by
          have hw' := Finset.mem_Ico.mp hw
          by_cases hwv : w = curV
          · rw [ite_eq_left hwv, hzero w hw'.2, add_zero]; exact hmod
          · simp [hwv, hzero w hw'.2]
        rw [ite_eq_left hcond, collapseOffsRun_cons, ite_eq_right hv,
          ite_eq_left (beq_iff_eq.mpr hmod)]
        dsimp only; by_cases hcv : curV < offLim
        · have hsum : (∑ w ∈ Finset.Ico curV offLim,
              ((if w = curV then cnt else 0) + (v :: vs).count w) / 2) = cnt / 2 := by
            rw [Finset.sum_eq_single curV
              (fun w hw hne ↦ by simp [hne, hzero w (Finset.mem_Ico.mp hw).2])
              (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, hcv⟩) h)]
            simp [hzero curV hcv]
          have hprod : (∏ w ∈ Finset.Ico curV offLim, intEvenPairFactor
              (((if w = curV then cnt else 0) + (v :: vs).count w) / 2)) =
              intEvenPairFactor (cnt / 2) := by
            rw [Finset.prod_eq_single curV
              (fun w hw hne ↦ by
                simp [hne, hzero w (Finset.mem_Ico.mp hw).2, intEvenPairFactor_zero])
              (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, hcv⟩) h)]
            simp [hzero curV hcv]
          have hfac : (if cnt / 2 == 0 then (1 : ℤ) else intEvenPairFactor (cnt / 2)) =
              intEvenPairFactor (cnt / 2) := by
            split_ifs with h0
            · have hk : cnt / 2 = 0 := by simpa using h0
              rw [hk, intEvenPairFactor_zero]
            · rfl
          rw [hsum, hprod, hfac, hfilt]
        · have hcz : cnt = 0 := by_contra fun h ↦ hcv (hcur h)
          subst hcz
          have hico : Finset.Ico curV offLim = ∅ := Finset.Ico_eq_empty_of_le (not_lt.mp hcv)
          simp [hico, hfilt]
      · have hcv : curV < offLim := hcur (fun h0 ↦ hmod (by simp [h0]))
        have hfail : ¬ ∀ w ∈ Finset.Ico curV offLim,
            ((if w = curV then cnt else 0) + (v :: vs).count w) % 2 = 0 := fun h ↦
          hmod (by simpa [hzero curV hcv] using h curV (Finset.mem_Ico.mpr ⟨le_rfl, hcv⟩))
        rw [ite_eq_right hfail, collapseOffsRun_cons, ite_eq_right hv,
          ite_eq_right (by simp [hmod])]

/-- Sortedness and length invariants preserved by `collapseMon` on sorted monomials. -/
theorem collapseMon_inv (np offLim : ℕ) (_hoff : 2 * np ≤ offLim) (m : List ℕ) (cf : ℤ)
    (hm : m.Pairwise (· ≤ ·)) {y : ℕ} {ds : List ℕ} {cf' : ℤ}
    (hres : collapseMon (2 * np) offLim m cf = some ((y, ds), cf')) :
    ds.Pairwise (· ≤ ·) ∧ ds.length ≤ m.length := by
  have hcp := collapsePairsRun_spec np 0 0 0 0 cf m hm (fun _ _ ↦ by simp) (fun h ↦ by simp at h)
  rw [collapseMon_def] at hres
  dsimp only at hcp
  split_ifs at hcp with hpc
  · rw [zero_add] at hcp
    rw [hcp] at hres; dsimp only at hres
    have hco := collapseOffsRun_spec offLim 0 0
      (∑ r ∈ Finset.Ico 0 np, ((if r = 0 then 0 else 0) + m.count (2 * r)))
      (cf * ∏ r ∈ Finset.Ico 0 np, intNegTwoPowFac ((if r = 0 then 0 else 0) + m.count (2 * r)))
      (m.filter (2 * np ≤ ·)) (filter_pairwise _ _ hm) (fun _ _ ↦ Nat.zero_le _)
      (fun h ↦ absurd rfl h)
    dsimp only at hco
    split_ifs at hco with htc
    · rw [hco] at hres; dsimp only at hres
      split_ifs at hres with hc2
      injection hres with hpair
      have hds : ds = ((m.filter (2 * np ≤ ·)).filter (offLim ≤ ·)).map (· - offLim) :=
        (congrArg Prod.snd (congrArg Prod.fst hpair)).symm
      rw [hds]
      refine ⟨?_, ?_⟩
      · exact List.pairwise_map.mpr (List.Pairwise.imp
          (fun {a b} hab ↦ Nat.sub_le_sub_right hab offLim)
          (filter_pairwise _ _ (filter_pairwise _ _ hm)))
      · rw [List.length_map]
        exact le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
    · rw [hco] at hres; cases hres
  · rw [hcp] at hres; cases hres

/-- If a sorted monomial fails pair balance or off-diagonal parity, `collapseMon` returns `none`. -/
theorem collapseMon_eq_none_of_ne (np offLim : ℕ) (_hoff : 2 * np ≤ offLim) (m : List ℕ) (cf : ℤ)
    (hm : m.Pairwise (· ≤ ·))
    (hne : (∃ r < np, m.count (2 * r) ≠ m.count (2 * r + 1)) ∨
      (∃ v, 2 * np ≤ v ∧ v < offLim ∧ m.count v % 2 ≠ 0)) :
    collapseMon (2 * np) offLim m cf = none := by
  have hcp := collapsePairsRun_spec np 0 0 0 0 cf m hm (fun _ _ ↦ by simp) (fun h ↦ by simp at h)
  rw [collapseMon_def]; dsimp only at hcp
  split_ifs at hcp with hpc
  · rw [zero_add] at hcp
    rw [hcp]; dsimp only
    rcases hne with ⟨r, hr, hnr⟩ | ⟨v, hv1, hv2, hnv⟩
    · exact absurd (hpc r (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hr⟩)) (by simpa using hnr)
    · have hco := collapseOffsRun_spec offLim 0 0
        (∑ r ∈ Finset.Ico 0 np, ((if r = 0 then 0 else 0) + m.count (2 * r)))
        (cf * ∏ r ∈ Finset.Ico 0 np, intNegTwoPowFac ((if r = 0 then 0 else 0) + m.count (2 * r)))
        (m.filter (2 * np ≤ ·)) (filter_pairwise _ _ hm) (fun _ _ ↦ Nat.zero_le _)
        (fun h ↦ absurd rfl h)
      dsimp only at hco
      have hbad : ¬ ∀ w ∈ Finset.Ico 0 offLim,
          ((if w = 0 then 0 else 0) + (m.filter (2 * np ≤ ·)).count w) % 2 = 0 := by
        intro h
        have h0 := h v (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hv2⟩)
        simp only [ite_self, zero_add, count_filter_ge _ _ hv1] at h0; exact hnv h0
      rw [ite_eq_right hbad] at hco; rw [hco]
  · rw [hcp]

end RunLengthSpec

end Papers.arxiv_2510_20398
