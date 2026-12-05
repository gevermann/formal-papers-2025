module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.WordRAM.FptSearchProg
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Candidate Evaluation Specification for FPT Search (`arXiv:2505.05213`, Section 4)

This module defines `QuotientTableLoaded` and proves `evalCandidateProg_spec`: given a loaded
`FPTQuotient q`, a coloring `col`, its split-node list `splitCISList col`, and a split-assignment
tuple `guess`, `evalCandidateProg` returns `1` iff `fptInBiq col guess` covers all CISs with
`fptMatrixCost Q (fptInBiq col guess) ≤ k`, using at most `400 * (k + 1) ^ 3` memory operations.
-/

public section

namespace Papers.arxiv_2505_05213

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### Quotient Table Invariant -/

/-- Invariant asserting that the Stage-2 tables at `fb` faithfully encode `Q : FPTQuotient q` with
all CIS weights at most `k + 1`. -/
@[expose] def QuotientTableLoaded {q : ℕ} (Q : FPTQuotient q) (fb k : ℕ)
    (s : Memory.State) : Prop :=
  (∀ i : Fin q, s.mem (cisSideBase fb + i.1) = if Q.side i then 1 else 0) ∧
  (∀ i : Fin q, s.mem (cisWeightBase fb q + i.1) = Q.weight i ∧ Q.weight i ≤ k + 1) ∧
  (∀ i p : Fin q, s.mem (qAdjBase fb q k + (i.1 * q + p.1)) = if Q.qAdj i p then 1 else 0)

/-- Preservation of `QuotientTableLoaded` when `cisSide`, `cisWeight`, and `qAdj` are unchanged. -/
theorem quotientTableLoaded_of_agree {q fb k : ℕ} {Q : FPTQuotient q} {s t : Memory.State}
    (hs : QuotientTableLoaded Q fb k s)
    (h1 : ∀ a < colBase fb q, t.mem a = s.mem a)
    (h2 : ∀ a, qAdjBase fb q k ≤ a → a < inBiqBase fb q k → t.mem a = s.mem a) :
    QuotientTableLoaded Q fb k t := by
  refine ⟨fun i => (h1 _ (by rw [cisSideBase_offset, colBase_offset]; omega)).trans (hs.1 i),
    fun i => ⟨(h1 _ (by
      simp only [cisWeightBase_offset]; omega)).trans (hs.2.1 i).1, (hs.2.1 i).2⟩,
    fun i p => (h2 _ (by omega) (by
      simp only [qAdjBase_offset, inBiqBase_offset]; have := i.2; have := p.2
      nlinarith)).trans (hs.2.2 i p)⟩

/-! ### Phases 1–3: Populating the `inBiq` Matrix -/

private theorem fillBiq_spec {q k fb : ℕ} (hk : 1 ≤ k)
    (col : Fin q → Fin (2 * k + 1)) (hsLe : (splitCISList col).length ≤ q)
    (guess : Fin (2 * k) → Fin ((splitCISList col).length * (2 * k) + 1))
    {s : Memory.State}
    (hcol : ∀ i : Fin q, s.mem (colBase fb q + i.1) = (col i).1)
    (hsn : ∀ (r : ℕ) (hr : r < (splitCISList col).length),
      s.mem (splitNodesBase fb q + r) = ((splitCISList col)[r]).1)
    (hguess : ∀ t : Fin (2 * k), s.mem (guessBase fb q + t.1) = (guess t).1) :
    let sLen := (splitCISList col).length
    let s1 := (Memory.spec 0).clientState s (fillRange ((inBiqBase fb q k, 0), q * (2 * k)))
    let s2 := (Memory.spec 0).clientState s1 (iterate fillUnsplitStep ((fb, q), k) q 0)
    let s3 := (Memory.spec 0).clientState s2 (iterate fillSplitStep (((fb, q), k), sLen) (2 * k) 0)
    memoryCost (fillRange ((inBiqBase fb q k, 0), q * (2 * k))) s ≤ q * (2 * k) ∧
    memoryCost (iterate fillUnsplitStep ((fb, q), k) q 0) s1 ≤ 2 * q ∧
    memoryCost (iterate fillSplitStep (((fb, q), k), sLen) (2 * k) 0) s2 ≤ 6 * k ∧
    (∀ a < inBiqBase fb q k, s3.mem a = s.mem a) ∧
    (∀ (i : Fin q) (j : Fin (2 * k)),
      s3.mem (inBiqBase fb q k + (i.1 * (2 * k) + j.1)) =
        if fptInBiq col guess i j = true then 1 else 0) := by
  intro sLen s1 s2 s3
  have hs1 := fillRange_spec (inBiqBase fb q k) 0 (q * (2 * k)) s
  have hc1 : memoryCost (fillRange ((inBiqBase fb q k, 0), q * (2 * k))) s ≤ q * (2 * k) :=
    memoryCost_fillRange_le ((inBiqBase fb q k, 0), q * (2 * k)) s
  have hc2 : memoryCost (iterate fillUnsplitStep ((fb, q), k) q 0) s1 ≤ 2 * q := by
    simpa [Nat.mul_comm] using
      memoryCost_iterate_le_of fillUnsplitStep 2 ((fb, q), k)
        (memoryCost_fillUnsplitStep_le fb q k) q 0 s1
  have hlu_inv := iterate_invariant_of fillUnsplitStep ((fb, q), k)
    (fun rem (idx : ℕ) t => idx + rem = q ∧
      (∀ a < inBiqBase fb q k, t.mem a = s.mem a) ∧
      (∀ (i : Fin q) (j : Fin (2 * k)),
        t.mem (inBiqBase fb q k + (i.1 * (2 * k) + j.1)) =
          if i.1 < idx ∧ (col i).1 = j.1 + 1 then 1 else 0))
    (fun rem idx t ⟨hsum, hlo, hib⟩ => by
      have hidx : idx < q := by omega
      have hci : t.mem (colBase fb q + idx) = (col ⟨idx, hidx⟩).1 :=
        (hlo _ (by simp only [colBase_offset, inBiqBase_offset]; omega)).trans (hcol ⟨idx, hidx⟩)
      by_cases hpos : 0 < (col ⟨idx, hidx⟩).1 ∧ (col ⟨idx, hidx⟩).1 ≤ 2 * k
      · obtain ⟨hr_s, hs_s⟩ := fillUnsplitStep_eval_pos hci hpos
        rw [hr_s, hs_s]
        dsimp only
        refine ⟨by omega, fun a ha => by
          rw [Function.update_of_ne (by omega)]; exact hlo a ha, fun i j => ?_⟩
        by_cases heq : i.1 = idx ∧ j.1 = (col ⟨idx, hidx⟩).1 - 1
        · have hi_eq : i = ⟨idx, hidx⟩ := Fin.ext heq.1
          rw [hi_eq,
            show idx * (2 * k) + j.1 = idx * (2 * k) + ((col ⟨idx, hidx⟩).1 - 1) by omega,
            Function.update_self, ite_eq_left ⟨by omega, by omega⟩]
        · have haddr_ne : inBiqBase fb q k + (i.1 * (2 * k) + j.1) ≠
              inBiqBase fb q k + (idx * (2 * k) + ((col ⟨idx, hidx⟩).1 - 1)) := by
            intro h
            have h1 : i.1 * (2 * k) + j.1 = idx * (2 * k) + ((col ⟨idx, hidx⟩).1 - 1) := by omega
            have hj1 : j.1 < 2 * k := j.2
            have hj2 : (col ⟨idx, hidx⟩).1 - 1 < 2 * k := by omega
            have hi_eq : i.1 = idx := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : (i.1 + 1) * (2 * k) ≤ idx * (2 * k) := Nat.mul_le_mul_right _ hlt
                rw [Nat.succ_mul] at this; omega
              · have : (idx + 1) * (2 * k) ≤ i.1 * (2 * k) := Nat.mul_le_mul_right _ hgt
                rw [Nat.succ_mul] at this; omega
            exact heq ⟨hi_eq, by rw [hi_eq] at h1; omega⟩
          rw [Function.update_of_ne haddr_ne, hib i j]
          have hiff : (i.1 < idx ∧ (col i).1 = j.1 + 1) ↔
              (i.1 < idx + 1 ∧ (col i).1 = j.1 + 1) := by
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
            · rintro ⟨h1, h2⟩
              refine ⟨?_, h2⟩
              by_contra hge
              have hi_eq : i = ⟨idx, hidx⟩ := Fin.ext (show i.1 = idx by omega)
              rw [hi_eq] at h2
              exact heq ⟨by omega, by omega⟩
          by_cases hc : i.1 < idx ∧ (col i).1 = j.1 + 1
          · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
          · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
      · obtain ⟨hr_s, hs_s⟩ := fillUnsplitStep_eval_zero hci hpos
        rw [hr_s, hs_s]
        have hzero : (col ⟨idx, hidx⟩).1 = 0 := by have := (col ⟨idx, hidx⟩).2; omega
        refine ⟨by omega, hlo, fun i j => ?_⟩
        rw [hib i j]
        have hiff : (i.1 < idx ∧ (col i).1 = j.1 + 1) ↔
            (i.1 < idx + 1 ∧ (col i).1 = j.1 + 1) := by
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            by_contra hge
            have hi_eq : i = ⟨idx, hidx⟩ := Fin.ext (show i.1 = idx by omega)
            rw [hi_eq, hzero] at h2; omega
        by_cases hc : i.1 < idx ∧ (col i).1 = j.1 + 1
        · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
        · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)])
    (n := q) (a := 0) (s := s1)
    ⟨Nat.zero_add _, fun a ha => hs1.2 a (Or.inl ha), fun i j => by
      rw [hs1.1 _ (by have := i.2; have := j.2; nlinarith), ite_eq_right (by omega)]⟩
  have hs2_lo : ∀ a < inBiqBase fb q k, s2.mem a = s.mem a := hlu_inv.2.1
  have hs2_ib : ∀ (i : Fin q) (j : Fin (2 * k)),
      s2.mem (inBiqBase fb q k + (i.1 * (2 * k) + j.1)) =
        if (col i).1 = j.1 + 1 then 1 else 0 := fun i j => by
    have h1 := hlu_inv.2.2 i j
    have hq_eq : (Memory.spec 0).clientResult s1
        (iterate fillUnsplitStep ((fb, q), k) q 0) = q := by
      have := hlu_inv.1; omega
    rw [hq_eq] at h1
    simpa [i.2] using h1
  have hc3 : memoryCost (iterate fillSplitStep (((fb, q), k), sLen) (2 * k) 0) s2 ≤ 6 * k := by
    have h := memoryCost_iterate_le_of fillSplitStep 3 (((fb, q), k), sLen)
      (memoryCost_fillSplitStep_le fb q k sLen) (2 * k) 0 s2
    omega
  have hls_inv := iterate_invariant_of fillSplitStep (((fb, q), k), sLen)
    (fun rem (idx : ℕ) t => idx + rem = 2 * k ∧
      (∀ a < inBiqBase fb q k, t.mem a = s.mem a) ∧
      (∀ (i : Fin q) (j : Fin (2 * k)),
        t.mem (inBiqBase fb q k + (i.1 * (2 * k) + j.1)) =
          if (col i).1 = j.1 + 1 ∨
              ((col i).1 = 0 ∧ ∃ (r : ℕ) (hr : r < sLen),
                (splitCISList col)[r] = i ∧
                ∃ (τ : Fin (2 * k)), τ.1 < idx ∧ (guess τ).1 = 1 + r * (2 * k) + j.1)
          then 1 else 0))
    (fun rem idx t ⟨hsum, hlo, hib⟩ => by
      have hidx : idx < 2 * k := by omega
      have hg_mem : t.mem (guessBase fb q + idx) = (guess ⟨idx, hidx⟩).1 :=
        (hlo _ (by
          simp only [guessBase_offset, inBiqBase_offset]; omega)).trans (hguess ⟨idx, hidx⟩)
      by_cases hgpos : 0 < (guess ⟨idx, hidx⟩).1
      · set g := (guess ⟨idx, hidx⟩).1
        have hg_lt : g < sLen * (2 * k) + 1 := (guess ⟨idx, hidx⟩).2
        set r0 := (g - 1) / (2 * k)
        set j0 := (g - 1) % (2 * k)
        have hr0_lt : r0 < sLen := Nat.div_lt_of_lt_mul (by
          have hmul : 2 * k * sLen = sLen * (2 * k) := Nat.mul_comm _ _
          omega)
        have hj0_lt : j0 < 2 * k := Nat.mod_lt _ (by omega)
        have hg_decomp : (guess ⟨idx, hidx⟩).1 = 1 + r0 * (2 * k) + j0 := by
          have := Nat.div_add_mod (g - 1) (2 * k)
          have hmul : 2 * k * r0 = r0 * (2 * k) := Nat.mul_comm _ _
          dsimp only [g, r0, j0] at hmul this ⊢
          omega
        set i0 := (splitCISList col)[r0]'hr0_lt
        have hi0_col : (col i0).1 = 0 :=
          (mem_splitCISList_iff col i0).mp (List.getElem_mem _)
        have hsn_mem : t.mem (splitNodesBase fb q + r0) = i0.1 :=
          (hlo _ (by
            simp only [splitNodesBase_offset, inBiqBase_offset]; omega)).trans (hsn r0 hr0_lt)
        obtain ⟨hr_s, hs_s⟩ :=
          fillSplitStep_eval_write hg_mem ⟨hgpos, hk⟩ ⟨hr0_lt, hsLe, hj0_lt⟩ hsn_mem i0.2
        rw [hr_s, hs_s]
        dsimp only
        refine ⟨by omega, fun a ha => by
          rw [Function.update_of_ne (by omega)]; exact hlo a ha, fun i j => ?_⟩
        by_cases heq : i.1 = i0.1 ∧ j.1 = j0
        · have hi_eq : i = i0 := Fin.ext heq.1
          rw [hi_eq, show i0.1 * (2 * k) + j.1 = i0.1 * (2 * k) + j0 by omega,
            Function.update_self, ite_eq_left]
          exact Or.inr ⟨hi0_col, r0, hr0_lt, rfl, ⟨idx, hidx⟩, Nat.lt_succ_self _,
            by rw [hg_decomp, heq.2]⟩
        · have haddr_ne : inBiqBase fb q k + (i.1 * (2 * k) + j.1) ≠
              inBiqBase fb q k + (i0.1 * (2 * k) + j0) := by
            intro h
            have h1 : i.1 * (2 * k) + j.1 = i0.1 * (2 * k) + j0 := by omega
            have hj_lt := j.2
            have hi_eq : i.1 = i0.1 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : (i.1 + 1) * (2 * k) ≤ i0.1 * (2 * k) := Nat.mul_le_mul_right _ hlt
                rw [Nat.succ_mul] at this; omega
              · have : (i0.1 + 1) * (2 * k) ≤ i.1 * (2 * k) := Nat.mul_le_mul_right _ hgt
                rw [Nat.succ_mul] at this; omega
            exact heq ⟨hi_eq, by rw [hi_eq] at h1; omega⟩
          rw [Function.update_of_ne haddr_ne, hib i j]
          have hiff :
              ((col i).1 = j.1 + 1 ∨ ((col i).1 = 0 ∧ ∃ (r : ℕ) (hr : r < sLen),
                (splitCISList col)[r] = i ∧
                ∃ (τ : Fin (2 * k)), τ.1 < idx ∧ (guess τ).1 = 1 + r * (2 * k) + j.1)) ↔
              ((col i).1 = j.1 + 1 ∨ ((col i).1 = 0 ∧ ∃ (r : ℕ) (hr : r < sLen),
                (splitCISList col)[r] = i ∧
                ∃ (τ : Fin (2 * k)), τ.1 < idx + 1 ∧ (guess τ).1 = 1 + r * (2 * k) + j.1)) := by
            constructor
            · rintro (h1 | ⟨h0, r, hr, hget, τ, hτ, hgv⟩)
              · exact Or.inl h1
              · exact Or.inr ⟨h0, r, hr, hget, τ, by omega, hgv⟩
            · rintro (h1 | ⟨h0, r, hr, hget, τ, hτ, hgv⟩)
              · exact Or.inl h1
              · by_cases hτ_eq : τ.1 = idx
                · have hτ_fin : τ = ⟨idx, hidx⟩ := Fin.ext hτ_eq
                  rw [hτ_fin] at hgv
                  have hdiv : r = r0 ∧ j.1 = j0 := by
                    have hsub : r * (2 * k) + j.1 = r0 * (2 * k) + j0 := by omega
                    have hj_lt := j.2
                    have hr_eq : r = r0 := by
                      by_contra hne
                      rcases lt_or_gt_of_ne hne with hlt | hgt
                      · have : (r + 1) * (2 * k) ≤ r0 * (2 * k) := Nat.mul_le_mul_right _ hlt
                        rw [Nat.succ_mul] at this; omega
                      · have : (r0 + 1) * (2 * k) ≤ r * (2 * k) := Nat.mul_le_mul_right _ hgt
                        rw [Nat.succ_mul] at this; omega
                    exact ⟨hr_eq, by rw [hr_eq] at hsub; omega⟩
                  have hi_eq : i = i0 := by rw [← hget]; simp [i0, hdiv.1]
                  exact absurd ⟨congrArg Fin.val hi_eq, hdiv.2⟩ heq
                · exact Or.inr ⟨h0, r, hr, hget, τ, by omega, hgv⟩
          by_cases hc : (col i).1 = j.1 + 1 ∨ ((col i).1 = 0 ∧ ∃ (r : ℕ) (hr : r < sLen),
              (splitCISList col)[r] = i ∧
              ∃ (τ : Fin (2 * k)), τ.1 < idx ∧ (guess τ).1 = 1 + r * (2 * k) + j.1)
          · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
          · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
      · have hg0 : (guess ⟨idx, hidx⟩).1 = 0 := by omega
        obtain ⟨hr_s, hs_s⟩ := fillSplitStep_eval_zero (hg_mem.trans hg0)
        rw [hr_s, hs_s]
        refine ⟨by omega, hlo, fun i j => ?_⟩
        rw [hib i j]
        have hiff :
            ((col i).1 = j.1 + 1 ∨ ((col i).1 = 0 ∧ ∃ (r : ℕ) (hr : r < sLen),
              (splitCISList col)[r] = i ∧
              ∃ (τ : Fin (2 * k)), τ.1 < idx ∧ (guess τ).1 = 1 + r * (2 * k) + j.1)) ↔
            ((col i).1 = j.1 + 1 ∨ ((col i).1 = 0 ∧ ∃ (r : ℕ) (hr : r < sLen),
              (splitCISList col)[r] = i ∧
              ∃ (τ : Fin (2 * k)), τ.1 < idx + 1 ∧ (guess τ).1 = 1 + r * (2 * k) + j.1)) := by
          constructor
          · rintro (h1 | ⟨h0, r, hr, hget, τ, hτ, hgv⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨h0, r, hr, hget, τ, by omega, hgv⟩
          · rintro (h1 | ⟨h0, r, hr, hget, τ, hτ, hgv⟩)
            · exact Or.inl h1
            · by_cases hτ_eq : τ.1 = idx
              · have hτ_fin : τ = ⟨idx, hidx⟩ := Fin.ext hτ_eq
                rw [hτ_fin] at hgv; omega
              · exact Or.inr ⟨h0, r, hr, hget, τ, by omega, hgv⟩
        by_cases hc : (col i).1 = j.1 + 1 ∨ ((col i).1 = 0 ∧ ∃ (r : ℕ) (hr : r < sLen),
            (splitCISList col)[r] = i ∧
            ∃ (τ : Fin (2 * k)), τ.1 < idx ∧ (guess τ).1 = 1 + r * (2 * k) + j.1)
        · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
        · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)])
    (n := 2 * k) (a := 0) (s := s2)
    ⟨Nat.zero_add _, hs2_lo, fun i j => by
      rw [hs2_ib i j]
      by_cases h1 : (col i).1 = j.1 + 1
      · rw [ite_eq_left h1, ite_eq_left (Or.inl h1)]
      · rw [ite_eq_right h1, ite_eq_right (by
          rintro (h | ⟨_, _, _, _, _, hlt, _⟩)
          · exact h1 h
          · omega)]⟩
  refine ⟨hc1, hc2, hc3, hls_inv.2.1, fun i j => ?_⟩
  have h1 := hls_inv.2.2 i j
  have hlen_eq : (Memory.spec 0).clientResult s2
      (iterate fillSplitStep (((fb, q), k), sLen) (2 * k) 0) = 2 * k := by
    have := hls_inv.1; omega
  rw [hlen_eq] at h1
  rw [h1]
  have hiff :
      ((col i).1 = j.1 + 1 ∨ ((col i).1 = 0 ∧ ∃ (r : ℕ) (hr : r < sLen),
        (splitCISList col)[r] = i ∧
        ∃ (τ : Fin (2 * k)), τ.1 < 2 * k ∧ (guess τ).1 = 1 + r * (2 * k) + j.1)) ↔
      fptInBiq col guess i j = true := by
    by_cases hpos : 0 < (col i).1
    · rw [fptInBiq_eq_true_iff_of_pos col _ hpos j]
      exact ⟨fun h => h.elim id fun h0 => by omega, Or.inl⟩
    · have hi0 : (col i).1 = 0 := by omega
      have hmem : i ∈ splitCISList col := (mem_splitCISList_iff col i).mpr hi0
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmem
      rw [fptInBiq_eq_true_iff_of_zero col _ hi0 hr hget j]
      constructor
      · rintro (h | ⟨_, r', hr', hget', τ, _, hgv⟩)
        · omega
        · have hr_eq : r' = r :=
            (List.Nodup.getElem_inj_iff (nodup_splitCISList col)).mp (hget'.trans hget.symm)
          subst hr_eq
          exact ⟨τ, hgv⟩
      · rintro ⟨τ, hgv⟩
        exact Or.inr ⟨hi0, r, hr, hget, τ, τ.2, hgv⟩
  by_cases hB : fptInBiq col guess i j = true
  · rw [ite_eq_left hB, ite_eq_left (hiff.mpr hB)]
  · rw [ite_eq_right hB, ite_eq_right (mt hiff.mp hB)]

/-! ### Phase 4: Coverage and Split-Edit Cost Loop -/

private theorem splitCost_spec {q k fb : ℕ} {Q : FPTQuotient q}
    (B : Fin q → Fin (2 * k) → Bool) {s3 : Memory.State}
    (hQ : QuotientTableLoaded Q fb k s3)
    (hB : ∀ (i : Fin q) (j : Fin (2 * k)),
      s3.mem (inBiqBase fb q k + (i.1 * (2 * k) + j.1)) = if B i j = true then 1 else 0) :
    let scRes := (Memory.spec 0).clientResult s3 (iterate splitCostStep ((fb, q), k) q (0, (1, 0)))
    (Memory.spec 0).clientState s3 (iterate splitCostStep ((fb, q), k) q (0, (1, 0))) = s3 ∧
    memoryCost (iterate splitCostStep ((fb, q), k) q (0, (1, 0))) s3 ≤ q * (2 * k + 1) ∧
    (scRes.2.1 = 1 ↔ ∀ i : Fin q, ∃ j : Fin (2 * k), B i j = true) ∧
    scRes.2.2 = min (∑ i : Fin q,
      Q.weight i * ((Finset.univ.filter fun j : Fin (2 * k) => B i j = true).card - 1))
      (k + 1) := by
  intro scRes
  have hcnt_spec : ∀ i : Fin q,
      let rC := (Memory.spec 0).clientResult s3
        (iterate countRowStep (((fb, q), k), i.1) (2 * k) (0, 0))
      (Memory.spec 0).clientState s3
        (iterate countRowStep (((fb, q), k), i.1) (2 * k) (0, 0)) = s3 ∧
      rC.2 = (Finset.univ.filter fun j : Fin (2 * k) => B i j = true).card := by
    intro i
    have hinv_c := iterate_invariant_of countRowStep (((fb, q), k), i.1)
      (fun rem (p : ℕ × ℕ) u => u = s3 ∧ p.1 + rem = 2 * k ∧
        p.2 = (Finset.univ.filter fun j : Fin (2 * k) => j.1 < p.1 ∧ B i j = true).card)
      (fun rem ⟨j, cnt⟩ u ⟨hu, hsum, hcard⟩ => by
        rcases hu.symm with rfl
        dsimp only at hsum hcard
        have hj : j < 2 * k := by omega
        have hcnt_lt : cnt < 2 * k := by
          have hsub : (Finset.univ.filter fun j' : Fin (2 * k) => j'.1 < j ∧ B i j' = true) ⊆
              Finset.univ.filter fun j' : Fin (2 * k) => j'.1 < j := fun _ h =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
          have h1 := Finset.card_le_card hsub
          have h2 : (Finset.univ.filter fun j' : Fin (2 * k) => j'.1 < j).card ≤ j := by
            have : (Finset.univ.filter fun j' : Fin (2 * k) => j'.1 < j).card ≤
                (Finset.range j).card := by
              refine Finset.card_le_card_of_injOn Fin.val (fun x hx => by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                simp [hx]) (fun a _ b _ h => Fin.ext h)
            simpa using this
          omega
        have hset : (Finset.univ.filter fun j' : Fin (2 * k) => j'.1 < j + 1 ∧ B i j' = true) =
            (Finset.univ.filter fun j' : Fin (2 * k) => j'.1 < j ∧ B i j' = true) ∪
            (if B i ⟨j, hj⟩ = true then {⟨j, hj⟩} else ∅) := by
          ext j'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hje : j'.1 = j
          · have : j' = ⟨j, hj⟩ := Fin.ext hje
            subst this; split_ifs with h <;> simp [h]
          · have hne : j' ≠ ⟨j, hj⟩ := fun h => hje (congrArg Fin.val h)
            split_ifs <;> simp [hne] <;> omega
        by_cases hBi : B i ⟨j, hj⟩ = true
        · have hb1 : s3.mem (inBiqBase fb q k + (i.1 * (2 * k) + j)) = 1 := by
            rw [hB i ⟨j, hj⟩, ite_eq_left hBi]
          obtain ⟨hr_s, hs_s⟩ := countRowStep_eval_one hb1 hcnt_lt
          rw [hr_s, hs_s]
          refine ⟨rfl, by omega, ?_⟩
          rw [hset, ite_eq_left hBi, Finset.card_union_of_disjoint, Finset.card_singleton, hcard]
          rw [Finset.disjoint_singleton_right]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · have hb0 : s3.mem (inBiqBase fb q k + (i.1 * (2 * k) + j)) ≠ 1 := by
            rw [hB i ⟨j, hj⟩, ite_eq_right hBi]; decide
          obtain ⟨hr_s, hs_s⟩ := countRowStep_eval_zero (cnt := cnt) hb0
          rw [hr_s, hs_s]
          refine ⟨rfl, by omega, ?_⟩
          rw [hset, ite_eq_right hBi, Finset.union_empty, hcard])
      (n := 2 * k) (a := (0, 0)) (s := s3) ⟨rfl, Nat.zero_add _, by simp⟩
    have hj_end : ((Memory.spec 0).clientResult s3
        (iterate countRowStep (((fb, q), k), i.1) (2 * k) (0, 0))).1 = 2 * k := by
      have := hinv_c.2.1; omega
    have hcard_end := hinv_c.2.2
    rw [hj_end] at hcard_end
    exact ⟨hinv_c.1, hcard_end.trans (congrArg Finset.card (by ext j; simp))⟩
  have hsc_cost : memoryCost (iterate splitCostStep ((fb, q), k) q (0, (1, 0))) s3 ≤
      q * (2 * k + 1) := by
    simpa [Nat.mul_comm] using
      memoryCost_iterate_le_of splitCostStep (2 * k + 1) ((fb, q), k)
        (memoryCost_splitCostStep_le fb q k) q (0, (1, 0)) s3
  have hsc_inv := iterate_invariant_of splitCostStep ((fb, q), k)
    (fun rem (p : ℕ × (ℕ × ℕ)) u => u = s3 ∧ p.1 + rem = q ∧
      p.2.1 ≤ 1 ∧
      (p.2.1 = 1 ↔ ∀ i : Fin q, i.1 < p.1 → ∃ j : Fin (2 * k), B i j = true) ∧
      p.2.2 = min (∑ i : Fin q, if i.1 < p.1 then
        Q.weight i * ((Finset.univ.filter fun j : Fin (2 * k) => B i j = true).card - 1) else 0)
        (k + 1))
    (fun rem ⟨idx, ⟨ok, cost⟩⟩ u ⟨hu, hsum, hok_le, hok_iff, hcost_eq⟩ => by
      rcases hu.symm with rfl
      dsimp only at hsum hok_le hok_iff hcost_eq
      have hidx : idx < q := by omega
      let i : Fin q := ⟨idx, hidx⟩
      obtain ⟨hcs_c, hcnt_eq⟩ := hcnt_spec i
      have hwi_eq : s3.mem (cisWeightBase fb q + idx) = Q.weight i := (hQ.2.1 i).1
      have hwi_le : Q.weight i ≤ k + 1 := (hQ.2.1 i).2
      have hcnt_le : (Finset.univ.filter fun j : Fin (2 * k) => B i j = true).card ≤ 2 * k := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (2 * k))) _
      have hcost_le : cost ≤ k + 1 := by rw [hcost_eq]; exact Nat.min_le_right _ _
      have hsum_step : (∑ i' : Fin q, if i'.1 < idx + 1 then
            Q.weight i' * ((Finset.univ.filter fun j : Fin (2 * k) => B i' j = true).card - 1)
            else 0) =
          (∑ i' : Fin q, if i'.1 < idx then
            Q.weight i' * ((Finset.univ.filter fun j : Fin (2 * k) => B i' j = true).card - 1)
            else 0) +
          Q.weight i * ((Finset.univ.filter fun j : Fin (2 * k) => B i j = true).card - 1) := by
        have hadd : ∀ i' : Fin q,
            (if i'.1 < idx + 1 then
              Q.weight i' * ((Finset.univ.filter fun j : Fin (2 * k) => B i' j = true).card - 1)
              else 0) =
            (if i'.1 < idx then
              Q.weight i' * ((Finset.univ.filter fun j : Fin (2 * k) => B i' j = true).card - 1)
              else 0) +
            (if i' = i then
              Q.weight i * ((Finset.univ.filter fun j : Fin (2 * k) => B i j = true).card - 1)
              else 0) := fun i' => by
          by_cases he : i' = i
          · subst he; simp [i]
          · have hne : i'.1 ≠ idx := fun h => he (Fin.ext h)
            by_cases hlt : i'.1 < idx
            · rw [ite_eq_left (by omega), ite_eq_left hlt, ite_eq_right he, Nat.add_zero]
            · rw [ite_eq_right (by omega), ite_eq_right hlt, ite_eq_right he, Nat.add_zero]
        simp only [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hcnt0 : (Finset.univ.filter fun j : Fin (2 * k) => B i j = true).card = 0
      · obtain ⟨hr_s, hs_s⟩ :=
          splitCostStep_eval_zero (ok := ok) (cost := cost) hcs_c (hcnt_eq.trans hcnt0)
        rw [hr_s, hs_s]
        dsimp only [i]
        refine ⟨rfl, by omega, Nat.zero_le _, ?_, ?_⟩
        · refine iff_of_false (by decide) fun hall => ?_
          obtain ⟨j, hj⟩ := hall i (Nat.lt_succ_self _)
          have hmem : j ∈ Finset.univ.filter fun j' : Fin (2 * k) => B i j' = true :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          have := Finset.card_pos.mpr ⟨j, hmem⟩; omega
        · rw [hsum_step, hcnt0, Nat.zero_sub, Nat.mul_zero, Nat.add_zero]; exact hcost_eq
      · obtain ⟨hr_s, hs_s⟩ :=
          splitCostStep_eval_pos (ok := ok) hwi_eq hcs_c hcnt_eq hcnt0 ⟨hwi_le, hcnt_le, hcost_le⟩
        rw [hr_s, hs_s]
        have hex_i : ∃ j : Fin (2 * k), B i j = true := by
          obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcnt0)
          exact ⟨j, (Finset.mem_filter.mp hj).2⟩
        have hok_iff' : ok = 1 ↔
            ∀ i' : Fin q, i'.1 < idx + 1 → ∃ j : Fin (2 * k), B i' j = true := by
          rw [hok_iff]
          constructor
          · intro hall i' hi'
            by_cases he : i'.1 = idx
            · have : i' = i := Fin.ext he; subst this; exact hex_i
            · exact hall i' (by omega)
          · intro hall i' hi'; exact hall i' (by omega)
        dsimp only
        refine ⟨rfl, by omega, hok_le, hok_iff', ?_⟩
        rw [hsum_step]
        split_ifs <;> (simp only [min_def] at hcost_eq ⊢; split_ifs at hcost_eq ⊢ <;> omega))
    (n := q) (a := (0, (1, 0))) (s := s3)
    ⟨rfl, Nat.zero_add _, le_rfl,
      iff_of_true rfl (fun _ h => absurd h (Nat.not_lt_zero _)), by simp⟩
  have hsc_fst : scRes.1 = q := by have := hsc_inv.2.1; omega
  have hsc_ok_iff : scRes.2.1 = 1 ↔ ∀ i : Fin q, ∃ j : Fin (2 * k), B i j = true := by
    have := hsc_inv.2.2.2.1; rw [hsc_fst] at this
    exact this.trans ⟨fun h i => h i i.2, fun h i _ => h i⟩
  have hsc_cost_eq : scRes.2.2 = min (∑ i : Fin q,
      Q.weight i * ((Finset.univ.filter fun j : Fin (2 * k) => B i j = true).card - 1))
      (k + 1) := by
    have := hsc_inv.2.2.2.2; rw [hsc_fst] at this
    simpa [Fin.is_lt] using this
  exact ⟨hsc_inv.1, hsc_cost, hsc_ok_iff, hsc_cost_eq⟩

/-! ### Phase 5: Edge-Edit Cost Loop -/

private theorem edgeCost_spec {q k fb : ℕ} {Q : FPTQuotient q}
    (B : Fin q → Fin (2 * k) → Bool) {s3 : Memory.State}
    (hQ : QuotientTableLoaded Q fb k s3)
    (hB : ∀ (i : Fin q) (j : Fin (2 * k)),
      s3.mem (inBiqBase fb q k + (i.1 * (2 * k) + j.1)) = if B i j = true then 1 else 0)
    (c0 : ℕ) (hc0 : c0 ≤ k + 1) :
    let edgeTerm (i p : Fin q) : ℕ :=
      if Q.side i = true ∧ Q.side p = false ∧
          ((Q.qAdj i p = true) ≠ ∃ j : Fin (2 * k), B i j = true ∧ B p j = true) then
        Q.weight i * Q.weight p
      else 0
    memoryCost (iterate edgeCostOuterStep ((fb, q), k) q (0, c0)) s3 ≤
      q * (1 + q * (4 + 4 * k)) ∧
    ((Memory.spec 0).clientResult s3 (iterate edgeCostOuterStep ((fb, q), k) q (0, c0))).2 =
      min (c0 + ∑ i : Fin q, ∑ p : Fin q, edgeTerm i p) (k + 1) := by
  intro edgeTerm
  have hsh_spec : ∀ i p : Fin q,
      let rS := (Memory.spec 0).clientResult s3
        (iterate shareBiqStep (((fb, q), k), (i.1, p.1)) (2 * k) (0, 0))
      (Memory.spec 0).clientState s3
        (iterate shareBiqStep (((fb, q), k), (i.1, p.1)) (2 * k) (0, 0)) = s3 ∧
      rS.2 = if ∃ j : Fin (2 * k), B i j = true ∧ B p j = true then 1 else 0 := by
    intro i p
    have hinv_s := iterate_invariant_of shareBiqStep (((fb, q), k), (i.1, p.1))
      (fun rem (st : ℕ × ℕ) u => u = s3 ∧ st.1 + rem = 2 * k ∧
        st.2 = if ∃ j : Fin (2 * k), j.1 < st.1 ∧ B i j = true ∧ B p j = true then 1 else 0)
      (fun rem ⟨j, sh⟩ u ⟨hu, hsum, hsh⟩ => by
        rcases hu.symm with rfl
        dsimp only at hsum hsh
        have hj : j < 2 * k := by omega
        by_cases hboth : B i ⟨j, hj⟩ = true ∧ B p ⟨j, hj⟩ = true
        · obtain ⟨hr_s, hs_s⟩ := shareBiqStep_eval_both (sh := sh)
            (by rw [hB i ⟨j, hj⟩, ite_eq_left hboth.1])
            (by rw [hB p ⟨j, hj⟩, ite_eq_left hboth.2])
          rw [hr_s, hs_s]
          dsimp only
          refine ⟨rfl, by omega, ?_⟩
          rw [ite_eq_left ⟨⟨j, hj⟩, Nat.lt_succ_self _, hboth⟩]
        · have hnot : ¬(s3.mem (inBiqBase fb q k + (i.1 * (2 * k) + j)) = 1 ∧
              s3.mem (inBiqBase fb q k + (p.1 * (2 * k) + j)) = 1) := by
            rw [hB i ⟨j, hj⟩, hB p ⟨j, hj⟩]
            intro h; exact hboth ⟨by by_contra hn; rw [ite_eq_right hn] at h; omega,
              by by_contra hn; rw [ite_eq_right hn] at h; omega⟩
          obtain ⟨hr_s, hs_s⟩ := shareBiqStep_eval_other (sh := sh) hnot
          rw [hr_s, hs_s]
          refine ⟨rfl, by omega, ?_⟩
          rw [hsh]
          have hiff : (∃ j' : Fin (2 * k), j'.1 < j ∧ B i j' = true ∧ B p j' = true) ↔
              (∃ j' : Fin (2 * k), j'.1 < j + 1 ∧ B i j' = true ∧ B p j' = true) := by
            constructor
            · rintro ⟨j', hj', h⟩; exact ⟨j', by omega, h⟩
            · rintro ⟨j', hj', h⟩
              by_cases hje : j'.1 = j
              · have : j' = ⟨j, hj⟩ := Fin.ext hje; subst this; exact absurd h hboth
              · exact ⟨j', by omega, h⟩
          by_cases hc : ∃ j' : Fin (2 * k), j'.1 < j ∧ B i j' = true ∧ B p j' = true
          · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
          · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)])
      (n := 2 * k) (a := (0, 0)) (s := s3) ⟨rfl, Nat.zero_add _, by simp⟩
    have hj_end : ((Memory.spec 0).clientResult s3
        (iterate shareBiqStep (((fb, q), k), (i.1, p.1)) (2 * k) (0, 0))).1 = 2 * k := by
      have := hinv_s.2.1; omega
    have hval := hinv_s.2.2
    rw [hj_end] at hval
    refine ⟨hinv_s.1, hval.trans ?_⟩
    have hiff : (∃ j : Fin (2 * k), j.1 < 2 * k ∧ B i j = true ∧ B p j = true) ↔
        (∃ j : Fin (2 * k), B i j = true ∧ B p j = true) :=
      ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, j.2, h⟩⟩
    by_cases hc : ∃ j : Fin (2 * k), B i j = true ∧ B p j = true
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  have hei_spec : ∀ (i : Fin q) (c1 : ℕ), Q.side i = true → c1 ≤ k + 1 →
      let rI := (Memory.spec 0).clientResult s3
        (iterate edgeCostInnerStep (((fb, q), k), i.1) q (0, c1))
      (Memory.spec 0).clientState s3
        (iterate edgeCostInnerStep (((fb, q), k), i.1) q (0, c1)) = s3 ∧
      rI.2 = min (c1 + ∑ p : Fin q, edgeTerm i p) (k + 1) := by
    intro i c1 hiL hc1
    have hinv_ei := iterate_invariant_of edgeCostInnerStep (((fb, q), k), i.1)
      (fun rem (st : ℕ × ℕ) u => u = s3 ∧ st.1 + rem = q ∧
        st.2 = min (c1 + ∑ p : Fin q, if p.1 < st.1 then edgeTerm i p else 0) (k + 1))
      (fun rem ⟨idx, cost⟩ u ⟨hu, hsum, hcost⟩ => by
        rcases hu.symm with rfl
        dsimp only at hsum hcost
        have hidx : idx < q := by omega
        let p : Fin q := ⟨idx, hidx⟩
        have hcost_le : cost ≤ k + 1 := by rw [hcost]; exact Nat.min_le_right _ _
        have hsp_eq : s3.mem (cisSideBase fb + idx) = if Q.side p then 1 else 0 := hQ.1 p
        have hsum_step : (∑ p' : Fin q, if p'.1 < idx + 1 then edgeTerm i p' else 0) =
            (∑ p' : Fin q, if p'.1 < idx then edgeTerm i p' else 0) + edgeTerm i p := by
          have hadd : ∀ p' : Fin q,
              (if p'.1 < idx + 1 then edgeTerm i p' else 0) =
              (if p'.1 < idx then edgeTerm i p' else 0) + (if p' = p then edgeTerm i p else 0) := by
            intro p'
            by_cases he : p' = p
            · subst he; simp [p]
            · have hne : p'.1 ≠ idx := fun h => he (Fin.ext h)
              by_cases hlt : p'.1 < idx
              · rw [ite_eq_left (by omega), ite_eq_left hlt, ite_eq_right he, Nat.add_zero]
              · rw [ite_eq_right (by omega), ite_eq_right hlt, ite_eq_right he, Nat.add_zero]
          simp only [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hpR : Q.side p = false
        · have hsp0 : s3.mem (cisSideBase fb + idx) = 0 := by rw [hsp_eq, hpR]; rfl
          have hadj_eq : s3.mem (qAdjBase fb q k + (i.1 * q + idx)) = if Q.qAdj i p then 1 else 0 :=
            hQ.2.2 i p
          obtain ⟨hsh_st, hsh_res⟩ := hsh_spec i p
          have hne_iff :
              ((if Q.qAdj i p = true then 1 else 0) ≠
                (if ∃ j : Fin (2 * k), B i j = true ∧ B p j = true then 1 else 0)) ↔
              ((Q.qAdj i p = true) ≠ ∃ j : Fin (2 * k), B i j = true ∧ B p j = true) := by
            by_cases ha : Q.qAdj i p = true <;>
              by_cases hb : ∃ j : Fin (2 * k), B i j = true ∧ B p j = true <;>
              simp [ha, hb]
          by_cases hdiff : (Q.qAdj i p = true) ≠ ∃ j : Fin (2 * k), B i j = true ∧ B p j = true
          · obtain ⟨hr_s, hs_s⟩ := edgeCostInnerStep_eval_diff hsp0 hadj_eq hsh_st hsh_res
              (hne_iff.mpr hdiff) (hQ.2.1 i).1 (hQ.2.1 p).1 ⟨(hQ.2.1 i).2, (hQ.2.1 p).2, hcost_le⟩
            rw [hr_s, hs_s]
            have het : edgeTerm i p = Q.weight i * Q.weight p := by
              dsimp only [edgeTerm]; rw [ite_eq_left ⟨hiL, hpR, hdiff⟩]
            dsimp only
            refine ⟨rfl, by omega, ?_⟩
            rw [hsum_step, het]
            split_ifs <;> (simp only [min_def] at hcost ⊢; split_ifs at hcost ⊢ <;> omega)
          · have heq_sh : ((Memory.spec 0).clientResult s3
                (iterate shareBiqStep (((fb, q), k), (i.1, idx)) (2 * k) (0, 0))).2 =
                if Q.qAdj i p = true then 1 else 0 := by
              rw [hsh_res]; exact (not_ne_iff.mp (mt hne_iff.mp hdiff)).symm
            obtain ⟨hr_s, hs_s⟩ :=
              edgeCostInnerStep_eval_eq (cost := cost) hsp0 hadj_eq hsh_st heq_sh
            rw [hr_s, hs_s]
            have het : edgeTerm i p = 0 := by
              dsimp only [edgeTerm]; rw [ite_eq_right (fun h => hdiff h.2.2)]
            refine ⟨rfl, by omega, ?_⟩
            rw [hsum_step, het, Nat.add_zero]; exact hcost
        · have hpT : Q.side p = true := by cases h : Q.side p <;> simp_all
          have hsp_ne : s3.mem (cisSideBase fb + idx) ≠ 0 := by rw [hsp_eq, hpT]; decide
          obtain ⟨hr_s, hs_s⟩ := edgeCostInnerStep_eval_skip (i := i.1) (cost := cost) hsp_ne
          rw [hr_s, hs_s]
          have het : edgeTerm i p = 0 := by
            dsimp only [edgeTerm]
            rw [ite_eq_right (by intro h; rw [hpT] at h; exact absurd h.2.1 (by decide))]
          refine ⟨rfl, by omega, ?_⟩
          rw [hsum_step, het, Nat.add_zero]; exact hcost)
      (n := q) (a := (0, c1)) (s := s3) ⟨rfl, Nat.zero_add _, by simp; omega⟩
    have hp_end : ((Memory.spec 0).clientResult s3
        (iterate edgeCostInnerStep (((fb, q), k), i.1) q (0, c1))).1 = q := by
      have := hinv_ei.2.1; omega
    have hval := hinv_ei.2.2
    rw [hp_end] at hval
    exact ⟨hinv_ei.1, by simpa [Fin.is_lt] using hval⟩
  have heo_spec :
      ((Memory.spec 0).clientResult s3 (iterate edgeCostOuterStep ((fb, q), k) q (0, c0))).2 =
        min (c0 + ∑ i : Fin q, ∑ p : Fin q, edgeTerm i p) (k + 1) := by
    have hinv_eo := iterate_invariant_of edgeCostOuterStep ((fb, q), k)
      (fun rem (st : ℕ × ℕ) u => u = s3 ∧ st.1 + rem = q ∧
        st.2 = min (c0 + ∑ i : Fin q, if i.1 < st.1 then ∑ p : Fin q, edgeTerm i p else 0) (k + 1))
      (fun rem ⟨idx, cost⟩ u ⟨hu, hsum, hcost⟩ => by
        rcases hu.symm with rfl
        dsimp only at hsum hcost
        have hidx : idx < q := by omega
        let i : Fin q := ⟨idx, hidx⟩
        have hcost_le : cost ≤ k + 1 := by rw [hcost]; exact Nat.min_le_right _ _
        have hsi_eq : s3.mem (cisSideBase fb + idx) = if Q.side i then 1 else 0 := hQ.1 i
        have hsum_step : (∑ i' : Fin q, if i'.1 < idx + 1 then ∑ p : Fin q, edgeTerm i' p else 0) =
            (∑ i' : Fin q, if i'.1 < idx then ∑ p : Fin q, edgeTerm i' p else 0) +
            ∑ p : Fin q, edgeTerm i p := by
          have hadd : ∀ i' : Fin q,
              (if i'.1 < idx + 1 then ∑ p : Fin q, edgeTerm i' p else 0) =
              (if i'.1 < idx then ∑ p : Fin q, edgeTerm i' p else 0) +
              (if i' = i then ∑ p : Fin q, edgeTerm i p else 0) := fun i' => by
            by_cases he : i' = i
            · subst he; simp [i]
            · have hne : i'.1 ≠ idx := fun h => he (Fin.ext h)
              by_cases hlt : i'.1 < idx
              · rw [ite_eq_left (by omega), ite_eq_left hlt, ite_eq_right he, Nat.add_zero]
              · rw [ite_eq_right (by omega), ite_eq_right hlt, ite_eq_right he, Nat.add_zero]
          simp only [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hiL : Q.side i = true
        · have hsi1 : s3.mem (cisSideBase fb + idx) = 1 := by rw [hsi_eq, hiL]; rfl
          obtain ⟨hr_s, hs_s⟩ := edgeCostOuterStep_eval_left (q := q) (k := k) (cost := cost) hsi1
          obtain ⟨h_st, h_res⟩ := hei_spec i cost hiL hcost_le
          rw [hr_s, hs_s, h_st, h_res]
          refine ⟨rfl, by omega, ?_⟩
          rw [hsum_step]; simp only [min_def] at hcost ⊢; split_ifs at hcost ⊢ <;> omega
        · have hiF : Q.side i = false := by cases h : Q.side i <;> simp_all
          have hsi0 : s3.mem (cisSideBase fb + idx) ≠ 1 := by rw [hsi_eq, hiF]; decide
          obtain ⟨hr_s, hs_s⟩ := edgeCostOuterStep_eval_right (q := q) (k := k) (cost := cost) hsi0
          rw [hr_s, hs_s]
          have hzero_row : ∑ p : Fin q, edgeTerm i p = 0 :=
            Finset.sum_eq_zero fun p _ => by
              dsimp only [edgeTerm]
              rw [ite_eq_right (by intro h; rw [hiF] at h; exact absurd h.1 (by decide))]
          refine ⟨rfl, by omega, ?_⟩
          rw [hsum_step, hzero_row, Nat.add_zero]; exact hcost)
      (n := q) (a := (0, c0)) (s := s3) ⟨rfl, Nat.zero_add _, by simp; omega⟩
    have hi_end : ((Memory.spec 0).clientResult s3
        (iterate edgeCostOuterStep ((fb, q), k) q (0, c0))).1 = q := by
      have := hinv_eo.2.1; omega
    have hval := hinv_eo.2.2
    rw [hi_end] at hval
    simpa [Fin.is_lt] using hval
  have heo_cost : memoryCost (iterate edgeCostOuterStep ((fb, q), k) q (0, c0)) s3 ≤
      q * (1 + q * (4 + 4 * k)) := by
    have h2 := memoryCost_iterate_le_of edgeCostOuterStep (1 + q * (4 + 4 * k)) ((fb, q), k)
      (memoryCost_edgeCostOuterStep_le fb q k) q (0, c0) s3
    simpa [Nat.mul_comm] using h2
  exact ⟨heo_cost, heo_spec⟩

/-! ### Combined Candidate Evaluation Specification -/

/-- Exact functional correctness and `≤ 400 * (k + 1)^3` memory-cost bound for
`evalCandidateProg`. -/
theorem evalCandidateProg_spec {q k fb : ℕ} {Q : FPTQuotient q}
    (hk : 1 ≤ k) (_hq1 : 1 ≤ q) (hq : q ≤ 6 * k)
    (col : Fin q → Fin (2 * k + 1))
    (hsLe : (splitCISList col).length ≤ q)
    (guess : Fin (2 * k) → Fin ((splitCISList col).length * (2 * k) + 1))
    {s : Memory.State}
    (hQ : QuotientTableLoaded Q fb k s)
    (hcol : ∀ i : Fin q, s.mem (colBase fb q + i.1) = (col i).1)
    (hsn : ∀ (r : ℕ) (hr : r < (splitCISList col).length),
      s.mem (splitNodesBase fb q + r) = ((splitCISList col)[r]).1)
    (hguess : ∀ t : Fin (2 * k), s.mem (guessBase fb q + t.1) = (guess t).1) :
    let sLen := (splitCISList col).length
    let res := (Memory.spec 0).clientResult s (evalCandidateProg (((fb, q), k), sLen))
    memoryCost (evalCandidateProg (((fb, q), k), sLen)) s ≤ 400 * (k + 1) ^ 3 ∧
    res ≤ 1 ∧
    (res = 1 ↔
      (∀ i : Fin q, ∃ j : Fin (2 * k), fptInBiq col guess i j = true) ∧
      fptMatrixCost Q (fptInBiq col guess) ≤ k) := by
  intro sLen res
  obtain ⟨hc1, hc2, hc3, hs3_lo, hs3_ib⟩ := fillBiq_spec hk col hsLe guess hcol hsn hguess
  set s1 := (Memory.spec 0).clientState s (fillRange ((inBiqBase fb q k, 0), q * (2 * k)))
  set s2 := (Memory.spec 0).clientState s1 (iterate fillUnsplitStep ((fb, q), k) q 0)
  set s3 := (Memory.spec 0).clientState s2 (iterate fillSplitStep (((fb, q), k), sLen) (2 * k) 0)
  have hQ3 : QuotientTableLoaded Q fb k s3 :=
    quotientTableLoaded_of_agree hQ
      (fun a ha => hs3_lo a (by simp only [colBase_offset, inBiqBase_offset] at ha ⊢; omega))
      (fun a _ ha2 => hs3_lo a ha2)
  let B := fptInBiq col guess
  obtain ⟨hsc_st, hsc_cost, hsc_ok_iff, hsc_cost_eq⟩ := splitCost_spec B hQ3 hs3_ib
  set scRes := (Memory.spec 0).clientResult s3 (iterate splitCostStep ((fb, q), k) q (0, (1, 0)))
  set splitSum := ∑ i : Fin q,
    Q.weight i * ((Finset.univ.filter fun j : Fin (2 * k) => B i j = true).card - 1)
  obtain ⟨hev_res, hev_cost⟩ := evalCandidateProg_eval (sLen := sLen) s1 s2 s3 rfl rfl rfl hsc_st
  have htotal_cost : memoryCost (evalCandidateProg (((fb, q), k), sLen)) s ≤ 400 * (k + 1) ^ 3 := by
    rw [hev_cost]
    have htail : (if scRes.2.1 = 1 ∧ scRes.2.2 ≤ k then
        memoryCost (iterate edgeCostOuterStep ((fb, q), k) q (0, scRes.2.2)) s3
      else 0) ≤ q * (1 + q * (4 + 4 * k)) := by
      split_ifs with hcond
      · exact (edgeCost_spec B hQ3 hs3_ib scRes.2.2 (by omega)).1
      · exact Nat.zero_le _
    have hq2 : q * q ≤ 36 * k * k := by nlinarith
    have hq3 : q * q * k ≤ 36 * k * k * k := by nlinarith
    have hpow : (k + 1) ^ 3 = k * k * k + 3 * k * k + 3 * k + 1 := by ring
    dsimp only [scRes] at htail ⊢
    nlinarith
  have hres_spec : res ≤ 1 ∧ (res = 1 ↔
      (∀ i : Fin q, ∃ j : Fin (2 * k), B i j = true) ∧ fptMatrixCost Q B ≤ k) := by
    dsimp only [res]; rw [hev_res]
    by_cases hcond : scRes.2.1 = 1 ∧ scRes.2.2 ≤ k
    · rw [ite_eq_left hcond]
      have ho_val := (edgeCost_spec B hQ3 hs3_ib scRes.2.2 (by omega)).2
      set c2 := ((Memory.spec 0).clientResult s3
        (iterate edgeCostOuterStep ((fb, q), k) q (0, scRes.2.2))).2
      have hsplit_eq : scRes.2.2 = splitSum := by
        rw [hsc_cost_eq] at hcond ⊢; simp only [min_def] at hcond ⊢; split_ifs at hcond ⊢ <;> omega
      by_cases hc2 : c2 ≤ k
      · rw [ite_eq_left hc2]
        refine ⟨le_rfl, iff_of_true rfl ⟨hsc_ok_iff.mp hcond.1, ?_⟩⟩
        change splitSum + _ ≤ k
        rw [hsplit_eq] at ho_val
        simp only [min_def] at ho_val; split_ifs at ho_val <;> omega
      · rw [ite_eq_right hc2]
        refine ⟨Nat.zero_le _, iff_of_false (by decide) fun ⟨_, hcost⟩ => ?_⟩
        change splitSum + _ ≤ k at hcost
        rw [hsplit_eq] at ho_val
        simp only [min_def] at ho_val; split_ifs at ho_val <;> omega
    · rw [ite_eq_right hcond]
      refine ⟨Nat.zero_le _, iff_of_false (by decide) fun ⟨hcov, hcost⟩ => ?_⟩
      have h1 : scRes.2.1 = 1 := hsc_ok_iff.mpr hcov
      have hsplit_le : splitSum ≤ k := le_trans (Nat.le_add_right _ _) hcost
      have h2 : scRes.2.2 ≤ k := by
        rw [hsc_cost_eq]; simp only [min_def]; split_ifs <;> omega
      exact hcond ⟨h1, h2⟩
  exact ⟨htotal_cost, hres_spec.1, hres_spec.2⟩

end Papers.arxiv_2505_05213
