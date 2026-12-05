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

public import Papers.arxiv_2505_05213.WordRAM.FptSearchEval
public import Papers.arxiv_2505_05213.WordRAM.FptSearchValid
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional Correctness and Complexity Bounds for FPT Search (`arXiv:2505.05213`, Section 4)

This module proves the exact functional equivalence and `O((2k+1)^(6k) · (2k^2+1)^(2k) · (k+1)^3)`
memory-cost bound for `outerSearchProg`:

* `baseBVal`, `baseB_odom_loop`: generic completeness and cost theorem for any `boundedWhile`
  base-`B` odometer loop.
* `buildSplitNodesProg_spec`: exact correspondence with `ValidColoring` and `splitCISList`.
* `outerSearchProg_spec_and_cost`: `res = 1 ↔ HasFPTWitness mode k Q` within
  `≤ 450 * (2k + 1)^(6k) * (2k^2 + 1)^(2k) * (k + 1)^3` memory operations.
-/

public section

namespace Papers.arxiv_2505_05213

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### Generic Base-`B` Odometer Completeness -/

/-- Numeric base-`B` code of a digit vector `f : Fin L → Fin B`. -/
@[expose] def baseBVal (B : ℕ) {L : ℕ} (f : Fin L → Fin B) : ℕ :=
  baseBAt B (fun a => if h : a < L then (f ⟨a, h⟩).1 else 0) 0 L

private theorem baseBAt_eq_baseBVal {B L base : ℕ} {mem : ℕ → ℕ}
    (hdig : ∀ i < L, mem (base + i) < B) :
    baseBAt B mem base L = baseBVal B (fun i : Fin L => ⟨mem (base + i.1), hdig i.1 i.2⟩) := by
  unfold baseBVal
  have haux : ∀ j ≤ L,
      baseBAt B mem base j =
        baseBAt B (fun a => if h : a < L then mem (base + a) else 0) 0 j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [baseBAt_succ, Nat.zero_add, dite_eq_left (show j < L by omega), ih (by omega)]
  exact haux L le_rfl

private theorem baseBVal_lt {B L : ℕ} (hB : 1 ≤ B) (f : Fin L → Fin B) :
    baseBVal B f < B ^ L :=
  baseBAt_lt hB _ 0 L

private theorem baseBAt_inj {B base : ℕ} (hB : 1 ≤ B) {m₁ m₂ : ℕ → ℕ} :
    ∀ {L}, (∀ i < L, m₁ (base + i) < B) → (∀ i < L, m₂ (base + i) < B) →
      baseBAt B m₁ base L = baseBAt B m₂ base L →
      ∀ i < L, m₁ (base + i) = m₂ (base + i)
  | 0, _, _, _ => fun _ hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, h₁, h₂, heq => by
    have hlt₁ := baseBAt_lt hB m₁ base j
    have hlt₂ := baseBAt_lt hB m₂ base j
    have hm₁ : min (m₁ (base + j)) (B - 1) = m₁ (base + j) :=
      Nat.min_eq_left (by have := h₁ j (Nat.lt_succ_self j); omega)
    have hm₂ : min (m₂ (base + j)) (B - 1) = m₂ (base + j) :=
      Nat.min_eq_left (by have := h₂ j (Nat.lt_succ_self j); omega)
    simp only [baseBAt_succ, hm₁, hm₂] at heq
    have hdj : m₁ (base + j) = m₂ (base + j) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (m₁ (base + j) + 1) * B ^ j ≤ m₂ (base + j) * B ^ j :=
          Nat.mul_le_mul_right _ hlt
        rw [Nat.succ_mul] at this
        omega
      · have : (m₂ (base + j) + 1) * B ^ j ≤ m₁ (base + j) * B ^ j :=
          Nat.mul_le_mul_right _ hgt
        rw [Nat.succ_mul] at this
        omega
    have hprev : baseBAt B m₁ base j = baseBAt B m₂ base j := by
      rw [hdj] at heq; omega
    have ih := baseBAt_inj hB (fun i hi => h₁ i (Nat.lt_succ_of_lt hi))
      (fun i hi => h₂ i (Nat.lt_succ_of_lt hi)) hprev
    intro i hi
    by_cases hij : i = j
    · subst hij; exact hdj
    · exact ih i (by omega)

private theorem baseBVal_inj {B L : ℕ} (hB : 1 ≤ B) {f g : Fin L → Fin B}
    (h : baseBVal B f = baseBVal B g) : f = g := by
  funext i
  have h1 := baseBAt_inj (base := 0) hB
    (fun j hj => by simp only [Nat.zero_add, dite_eq_left hj]; exact (f ⟨j, hj⟩).2)
    (fun j hj => by simp only [Nat.zero_add, dite_eq_left hj]; exact (g ⟨j, hj⟩).2) h i.1 i.2
  simp only [Nat.zero_add, dite_eq_left i.2] at h1
  exact Fin.ext h1

private theorem baseB_odom_loop {δ : Type} (bodyStep : δ × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ))
    (evalProg : Memory.Prog ℕ) (d : δ) (base B L C_eval : ℕ) (hB : 1 ≤ B)
    (Inv : Memory.State → Prop) (P : (Fin L → Fin B) → Prop)
    (hstep_res : ∀ fd t,
      (Memory.spec 0).clientResult t (bodyStep (d, (0, fd))) =
        ((Memory.spec 0).clientResult
            ((Memory.spec 0).clientState t (if fd = 0 then evalProg else pure fd))
            (incBaseProg ((base, B), L)),
          (Memory.spec 0).clientResult t (if fd = 0 then evalProg else pure fd)))
    (hstep_st : ∀ fd t,
      (Memory.spec 0).clientState t (bodyStep (d, (0, fd))) =
        (Memory.spec 0).clientState
          ((Memory.spec 0).clientState t (if fd = 0 then evalProg else pure fd))
          (incBaseProg ((base, B), L)))
    (hstep_cost : ∀ fd t,
      memoryCost (bodyStep (d, (0, fd))) t ≤
        1 + memoryCost (if fd = 0 then evalProg else pure fd) t +
          memoryCost (incBaseProg ((base, B), L))
            ((Memory.spec 0).clientState t (if fd = 0 then evalProg else pure fd)))
    (heval : ∀ t, Inv t → ∀ (hdig : ∀ i < L, t.mem (base + i) < B),
      let r := (Memory.spec 0).clientResult t evalProg
      let t1 := (Memory.spec 0).clientState t evalProg
      memoryCost evalProg t ≤ C_eval ∧ r ≤ 1 ∧
      (r = 1 ↔ P (fun i : Fin L => ⟨t.mem (base + i.1), hdig i.1 i.2⟩)) ∧
      Inv t1 ∧ (∀ i < L, t1.mem (base + i) = t.mem (base + i)))
    (hinc_inv : ∀ t, Inv t → Inv ((Memory.spec 0).clientState t (incBaseProg ((base, B), L)))) :
    ∀ (N : ℕ) (st : ℕ × ℕ) (t : Memory.State),
      Inv t →
      (∀ i < L, t.mem (base + i) < B) →
      st.1 ≤ 1 → st.2 ≤ 1 →
      (st.1 = 0 → baseBAt B t.mem base L + N = B ^ L) →
      (st.1 = 1 → (st.2 = 1 ↔ ∃ f : Fin L → Fin B, P f)) →
      (st.1 = 0 → (st.2 = 1 ↔ ∃ f : Fin L → Fin B, baseBVal B f < baseBAt B t.mem base L ∧ P f)) →
      let res := (Memory.spec 0).clientResult t
        (boundedWhile (fun _ (st : ℕ × ℕ) => st.1 = 0) bodyStep d N st)
      memoryCost (boundedWhile (fun _ (st : ℕ × ℕ) => st.1 = 0) bodyStep d N st) t ≤
        N * (C_eval + 2 * L + 2) ∧
      res.2 ≤ 1 ∧ (res.2 = 1 ↔ ∃ f : Fin L → Fin B, P f) := by
  intro N
  induction N with
  | zero =>
    intro ⟨dn, fd⟩ t _ _ hdn hfd hsum hdone _
    have hdn1 : dn = 1 := by
      by_contra hne
      have h0 : dn = 0 := by omega
      have hlt := baseBAt_lt hB t.mem base L
      have := hsum h0; omega
    refine ⟨by simp [boundedWhile], hfd, hdone hdn1⟩
  | succ N ih =>
    intro ⟨dn, fd⟩ t hInv hdig hdn hfd hsum hdone hrun
    dsimp only [boundedWhile]
    by_cases hdn0 : dn = 0
    · subst hdn0
      rw [ite_eq_left rfl]
      set midProg := if fd = 0 then evalProg else pure fd
      set fd' := (Memory.spec 0).clientResult t midProg
      set t1 := (Memory.spec 0).clientState t midProg
      set dn' := (Memory.spec 0).clientResult t1 (incBaseProg ((base, B), L))
      set t2 := (Memory.spec 0).clientState t1 (incBaseProg ((base, B), L))
      have hmid_spec :
          memoryCost midProg t ≤ C_eval ∧ fd' ≤ 1 ∧ Inv t1 ∧
          (∀ i < L, t1.mem (base + i) = t.mem (base + i)) ∧
          (fd' = 1 ↔ ∃ f : Fin L → Fin B, baseBVal B f < baseBAt B t.mem base L + 1 ∧ P f) := by
        let f₀ : Fin L → Fin B := fun i => ⟨t.mem (base + i.1), hdig i.1 i.2⟩
        have hf₀_val : baseBVal B f₀ = baseBAt B t.mem base L := (baseBAt_eq_baseBVal hdig).symm
        by_cases hfd0 : fd = 0
        · obtain ⟨hcE, hrE, hiffE, hInvE, hdigE⟩ := heval t hInv hdig
          have hfd_no : ¬∃ f : Fin L → Fin B, baseBVal B f < baseBAt B t.mem base L ∧ P f := by
            intro hex; have := (hrun rfl).mpr hex; omega
          have hmid_eq : midProg = evalProg := by dsimp [midProg]; rw [ite_eq_left hfd0]
          refine ⟨by rw [hmid_eq]; exact hcE, by dsimp [fd']; rw [hmid_eq]; exact hrE,
            by dsimp [t1]; rw [hmid_eq]; exact hInvE,
            by dsimp [t1]; rw [hmid_eq]; exact hdigE, ?_⟩
          dsimp only [fd']; rw [hmid_eq, hiffE]
          constructor
          · intro hp; exact ⟨f₀, by omega, hp⟩
          · rintro ⟨f, hlt, hp⟩
            have heq : baseBVal B f = baseBVal B f₀ := by
              by_contra hne
              exact hfd_no ⟨f, by omega, hp⟩
            rw [baseBVal_inj hB heq] at hp
            exact hp
        · have hfd1 : fd = 1 := by omega
          have hmid_eq : midProg = pure 1 := by dsimp [midProg]; rw [ite_eq_right hfd0, hfd1]
          refine ⟨by rw [hmid_eq, memoryCost_pure]; exact Nat.zero_le _,
            by dsimp [fd']; rw [hmid_eq, clientResult_pure],
            by dsimp [t1]; rw [hmid_eq, clientState_pure]; exact hInv,
            fun i _ => by dsimp [t1]; rw [hmid_eq, clientState_pure], ?_⟩
          dsimp only [fd']; rw [hmid_eq, clientResult_pure]
          refine iff_of_true rfl ?_
          obtain ⟨f, hlt, hp⟩ := (hrun rfl).mp hfd1
          exact ⟨f, by omega, hp⟩
      obtain ⟨hc_mid, hfd'_le, hInv1, hdig1, hfd'_iff⟩ := hmid_spec
      obtain ⟨hc_inc, hdn'_le, hbase_inc, _, hdig2⟩ := incBaseProg_spec hB base L t1
      have hbase_t1 : baseBAt B t1.mem base L = baseBAt B t.mem base L := baseBAt_congr hdig1
      rw [hbase_t1] at hbase_inc
      have hbase_inc' : baseBAt B t2.mem base L + dn' * B ^ L = baseBAt B t.mem base L + 1 :=
        hbase_inc
      have hdig_t1 : ∀ i < L, t1.mem (base + i) < B := fun i hi => by
        rw [hdig1 i hi]; exact hdig i hi
      have hsum0 := hsum rfl
      have hih := ih (dn', fd') t2 (hinc_inv t1 hInv1) (hdig2 hdig_t1) hdn'_le hfd'_le
        (fun h0 => by
          dsimp only at h0; rw [h0, zero_mul, add_zero] at hbase_inc'; omega)
        (fun h1 => by
          dsimp only at h1 ⊢
          rw [h1, one_mul] at hbase_inc'
          have hlt2 := baseBAt_lt hB t2.mem base L
          have htop : baseBAt B t.mem base L + 1 = B ^ L := by omega
          rw [hfd'_iff, htop]
          exact ⟨fun ⟨f, _, hp⟩ => ⟨f, hp⟩, fun ⟨f, hp⟩ => ⟨f, baseBVal_lt hB f, hp⟩⟩)
        (fun h0 => by
          dsimp only at h0 ⊢
          rw [h0, zero_mul, add_zero] at hbase_inc'
          rw [hfd'_iff, hbase_inc'])
      have hsr : (Memory.spec 0).clientResult t (bodyStep (d, (0, fd))) = (dn', fd') :=
        hstep_res fd t
      have hss : (Memory.spec 0).clientState t (bodyStep (d, (0, fd))) = t2 :=
        hstep_st fd t
      have hsc : memoryCost (bodyStep (d, (0, fd))) t ≤ C_eval + 2 * L + 2 := by
        have h1 := hstep_cost fd t
        dsimp only [midProg, t1] at hc_mid hc_inc
        omega
      refine ⟨?_, ?_, ?_⟩
      · rw [memoryCost_bind', hsr, hss, Nat.succ_mul]
        omega
      · rw [clientResult_bind, hsr, hss]; exact hih.2.1
      · rw [clientResult_bind, hsr, hss]; exact hih.2.2
    · rw [ite_eq_right hdn0, memoryCost_pure, clientResult_pure]
      have hdn1 : dn = 1 := by omega
      exact ⟨Nat.zero_le _, hfd, hdone hdn1⟩

/-! ### Coloring Validation and Split-Node List Construction Specification -/

private theorem buildSplitNodesProg_spec {q k fb : ℕ} {Q : FPTQuotient q}
    (mode : SplitMode) (col : Fin q → Fin (2 * k + 1)) {s : Memory.State}
    (hQ : QuotientTableLoaded Q fb k s)
    (hcol : ∀ i : Fin q, s.mem (colBase fb q + i.1) = (col i).1) :
    let oneSided := if mode = .oneSided then 1 else 0
    let res := (Memory.spec 0).clientResult s (buildSplitNodesProg (((fb, q), k), oneSided))
    let s' := (Memory.spec 0).clientState s (buildSplitNodesProg (((fb, q), k), oneSided))
    memoryCost (buildSplitNodesProg (((fb, q), k), oneSided)) s ≤ 4 * q ∧
    (∀ a, (a < splitNodesBase fb q ∨ splitNodesBase fb q + q ≤ a) → s'.mem a = s.mem a) ∧
    res.1 ≤ 1 ∧
    (res.1 = 1 ↔ ValidColoring mode k Q col) ∧
    (res.1 = 1 →
      res.2 = (splitCISList col).length ∧ res.2 ≤ q ∧ res.2 ≤ k ∧
      ∀ (r : ℕ) (hr : r < (splitCISList col).length),
        s'.mem (splitNodesBase fb q + r) = ((splitCISList col)[r]).1) := by
  intro oneSided res s'
  have hcost : memoryCost (buildSplitNodesProg (((fb, q), k), oneSided)) s ≤ 4 * q :=
    memoryCost_buildSplitNodesProg_le fb q k oneSided s
  have hinv := iterate_invariant_of buildSplitStep (((fb, q), k), oneSided)
    (fun rem (st : ℕ × (ℕ × (ℕ × ℕ))) t =>
      st.1 + rem = q ∧
      (∀ a, (a < splitNodesBase fb q ∨ splitNodesBase fb q + q ≤ a) → t.mem a = s.mem a) ∧
      st.2.1 ≤ 1 ∧
      (st.2.1 = 1 ↔
        (mode = .oneSided → ∀ i : Fin q, i.1 < st.1 → Q.side i = false → (col i).1 ≠ 0) ∧
        (∑ i : Fin q, if i.1 < st.1 ∧ (col i).1 = 0 then Q.weight i else 0) ≤ k) ∧
      (st.2.1 = 1 →
        st.2.2.1 = (∑ i : Fin q, if i.1 < st.1 ∧ (col i).1 = 0 then Q.weight i else 0) ∧
        st.2.2.2 = (((List.finRange q).take st.1).filter fun i => (col i).1 == 0).length ∧
        ∀ (r : ℕ) (hr : r < (((List.finRange q).take st.1).filter fun i => (col i).1 == 0).length),
          t.mem (splitNodesBase fb q + r) =
            ((((List.finRange q).take st.1).filter fun i => (col i).1 == 0)[r]).1))
    (fun rem ⟨idx, ⟨ok, ⟨wSum, sLen⟩⟩⟩ t ⟨hsum, hfr, hok_le, hok_iff, hok_data⟩ => by
      dsimp only at hsum hok_le hok_iff hok_data
      have hidx : idx < q := by omega
      let i : Fin q := ⟨idx, hidx⟩
      have hci : t.mem (colBase fb q + idx) = (col i).1 :=
        (hfr _ (Or.inl (by
          simp only [colBase_offset, splitNodesBase_offset]; omega))).trans (hcol i)
      have hsi : t.mem (cisSideBase fb + idx) = if Q.side i then 1 else 0 :=
        (hfr _ (Or.inl (by rw [cisSideBase_offset, splitNodesBase_offset]; omega))).trans (hQ.1 i)
      have hwi : t.mem (cisWeightBase fb q + idx) = Q.weight i :=
        (hfr _ (Or.inl (by simp only [cisWeightBase_offset]; omega))).trans (hQ.2.1 i).1
      have htake_s : ((List.finRange q).take (idx + 1)).filter (fun j => (col j).1 == 0) =
          (((List.finRange q).take idx).filter (fun j => (col j).1 == 0)) ++
          ([i].filter (fun j => (col j).1 == 0)) := by
        have hlen : idx < (List.finRange q).length := by simp [hidx]
        rw [List.take_succ_eq_append_getElem hlen, List.filter_append]
        simp [i]
      have hsum_step : (∑ j : Fin q, if j.1 < idx + 1 ∧ (col j).1 = 0 then Q.weight j else 0) =
          (∑ j : Fin q, if j.1 < idx ∧ (col j).1 = 0 then Q.weight j else 0) +
          (if (col i).1 = 0 then Q.weight i else 0) := by
        have hadd : ∀ j : Fin q,
            (if j.1 < idx + 1 ∧ (col j).1 = 0 then Q.weight j else 0) =
            (if j.1 < idx ∧ (col j).1 = 0 then Q.weight j else 0) +
            (if j = i then (if (col i).1 = 0 then Q.weight i else 0) else 0) := fun j => by
          by_cases he : j = i
          · subst he; simp [i]
          · have hne : j.1 ≠ idx := fun h => he (Fin.ext h)
            by_cases hlt : j.1 < idx
            · by_cases hc : (col j).1 = 0
              · rw [ite_eq_left ⟨by omega, hc⟩, ite_eq_left ⟨hlt, hc⟩, ite_eq_right he,
                  Nat.add_zero]
              · rw [ite_eq_right (fun h => hc h.2), ite_eq_right (fun h => hc h.2),
                  ite_eq_right he, Nat.add_zero]
            · rw [ite_eq_right he, Nat.add_zero, ite_eq_right (fun h => hlt (by omega)),
                ite_eq_right (fun h => hlt h.1)]
        simp only [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hci0 : (col i).1 = 0
      · have htail_list : [i].filter (fun j => (col j).1 == 0) = [i] := by simp [hci0]
        by_cases hforb : oneSided = 1 ∧ (if Q.side i then 1 else 0) = 0
        · obtain ⟨hr_s, hs_s⟩ := buildSplitStep_eval_forb (k := k) (ok := ok) (wSum := wSum)
            (sLen := sLen) (hci.trans hci0) (by rw [hsi]; exact hforb)
          rw [hr_s, hs_s]; dsimp only
          have hm1 : mode = .oneSided := by
            by_contra hne
            have h1 : oneSided = 0 := by dsimp [oneSided]; exact ite_eq_right hne
            omega
          have hsiF : Q.side i = false := by
            cases h : Q.side i <;> simp [h] at hforb ⊢
          refine ⟨by omega, hfr, Nat.zero_le _, iff_of_false (by decide) fun h =>
            h.1 hm1 i (Nat.lt_succ_self _) hsiF hci0, fun h => absurd h (by decide)⟩
        · have hforb' : ¬(oneSided = 1 ∧ t.mem (cisSideBase fb + idx) = 0) := by
            rw [hsi]; exact hforb
          have hok_side : mode = .oneSided → Q.side i = false → False := fun hm hF => by
            apply hforb
            refine ⟨by dsimp [oneSided]; rw [ite_eq_left hm], by simp [hF]⟩
          by_cases hok1 : ok = 1
          · obtain ⟨hwSum_eq, hsLen_eq, hsn_prev⟩ := hok_data hok1
            obtain ⟨hside_prev, hsum_prev⟩ := hok_iff.mp hok1
            have hsLen_lt : sLen < q := by
              rw [hsLen_eq]
              have h1 := List.length_filter_le (fun j : Fin q => (col j).1 == 0)
                ((List.finRange q).take idx)
              have h2 : ((List.finRange q).take idx).length = idx := by simp; omega
              omega
            by_cases hlek : wSum + Q.weight i ≤ k
            · obtain ⟨hr_s, hs_s⟩ := buildSplitStep_eval_write (ok := ok) (hci.trans hci0)
                hforb' hwi ⟨(hQ.2.1 i).2, by omega, hsLen_lt⟩ hlek
              rw [hr_s, hs_s]
              dsimp only
              rw [htake_s, htail_list]
              refine ⟨by omega, fun a ha => by
                rw [Function.update_of_ne (by omega)]; exact hfr a ha,
                hok_le, iff_of_true hok1 ⟨fun hm j hj hF => ?_,
                  by rw [hsum_step, ite_eq_left hci0]; omega⟩,
                fun _ => ⟨by rw [hsum_step, ite_eq_left hci0]; omega,
                  by simp [hsLen_eq], fun r hr => ?_⟩⟩
              · by_cases hje : j.1 = idx
                · have : j = i := Fin.ext hje; subst this; exact absurd hF (hok_side hm)
                · exact hside_prev hm j (by omega) hF
              · simp only [List.length_append, List.length_cons, List.length_nil,
                  Nat.zero_add] at hr
                by_cases hr' :
                    r < (((List.finRange q).take idx).filter fun j => (col j).1 == 0).length
                · rw [List.getElem_append_left hr', Function.update_of_ne (by omega)]
                  exact hsn_prev r hr'
                · have hreq : r = sLen := by omega
                  rw [List.getElem_append_right (by omega)]
                  simp [hreq, i]
            · obtain ⟨hr_s, hs_s⟩ := buildSplitStep_eval_overflow (ok := ok) (hci.trans hci0)
                hforb' hwi (fun h => hlek h.2.2.2)
              rw [hr_s, hs_s]; dsimp only
              refine ⟨by omega, hfr, Nat.zero_le _,
                iff_of_false (by decide) fun h => by
                  rw [hsum_step, ite_eq_left hci0] at h; omega,
                fun h => absurd h (by decide)⟩
          · have hok0 : ok = 0 := by omega
            have hnot_prev : ¬((mode = .oneSided → ∀ j : Fin q, j.1 < idx → Q.side j = false →
                (col j).1 ≠ 0) ∧
                (∑ j : Fin q, if j.1 < idx ∧ (col j).1 = 0 then Q.weight j else 0) ≤ k) := by
              intro h; have := hok_iff.mpr h; omega
            have hnot_next : ¬((mode = .oneSided → ∀ j : Fin q, j.1 < idx + 1 → Q.side j = false →
                (col j).1 ≠ 0) ∧
                (∑ j : Fin q, if j.1 < idx + 1 ∧ (col j).1 = 0 then Q.weight j else 0) ≤ k) := by
              intro ⟨hs, hw⟩
              rw [hsum_step, ite_eq_left hci0] at hw
              exact hnot_prev ⟨fun hm j hj => hs hm j (by omega), by omega⟩
            by_cases hall : Q.weight i ≤ k + 1 ∧ wSum ≤ k + 1 ∧ sLen < q ∧ wSum + Q.weight i ≤ k
            · obtain ⟨hr_s, hs_s⟩ := buildSplitStep_eval_write (ok := ok) (hci.trans hci0)
                hforb' hwi ⟨hall.1, hall.2.1, hall.2.2.1⟩ hall.2.2.2
              rw [hr_s, hs_s]
              dsimp only
              refine ⟨by omega, fun a ha => by
                rw [Function.update_of_ne (by omega)]; exact hfr a ha,
                hok_le, iff_of_false (by omega) hnot_next, fun h => absurd h (by omega)⟩
            · obtain ⟨hr_s, hs_s⟩ := buildSplitStep_eval_overflow (ok := ok) (hci.trans hci0)
                hforb' hwi hall
              rw [hr_s, hs_s]; dsimp only
              exact ⟨by omega, hfr, Nat.zero_le _, iff_of_false (by decide) hnot_next,
                fun h => absurd h (by decide)⟩
      · obtain ⟨hr_s, hs_s⟩ := buildSplitStep_eval_nonzero (k := k) (oneSided := oneSided)
          (ok := ok) (wSum := wSum) (sLen := sLen) (by rw [hci]; exact hci0)
        rw [hr_s, hs_s]
        have htail_list : [i].filter (fun j => (col j).1 == 0) = [] := by simp [hci0]
        rw [htake_s, htail_list, List.append_nil]
        have hsum_eq : (∑ j : Fin q, if j.1 < idx + 1 ∧ (col j).1 = 0 then Q.weight j else 0) =
            ∑ j : Fin q, if j.1 < idx ∧ (col j).1 = 0 then Q.weight j else 0 := by
          rw [hsum_step, ite_eq_right hci0, Nat.add_zero]
        have hiff' :
            ((mode = .oneSided → ∀ j : Fin q, j.1 < idx → Q.side j = false → (col j).1 ≠ 0) ∧
              (∑ j : Fin q, if j.1 < idx ∧ (col j).1 = 0 then Q.weight j else 0) ≤ k) ↔
            ((mode = .oneSided → ∀ j : Fin q, j.1 < idx + 1 → Q.side j = false → (col j).1 ≠ 0) ∧
              (∑ j : Fin q, if j.1 < idx + 1 ∧ (col j).1 = 0 then Q.weight j else 0) ≤ k) := by
          rw [hsum_eq]
          constructor
          · rintro ⟨hs, hw⟩
            refine ⟨fun hm j hj hF => ?_, hw⟩
            by_cases hje : j.1 = idx
            · have : j = i := Fin.ext hje; subst this; exact hci0
            · exact hs hm j (by omega) hF
          · rintro ⟨hs, hw⟩; exact ⟨fun hm j hj => hs hm j (by omega), hw⟩
        refine ⟨by omega, hfr, hok_le, hok_iff.trans hiff', fun h1 => ?_⟩
        rw [hsum_eq]; exact hok_data h1)
    (n := q) (a := (0, (1, (0, 0)))) (s := s)
    ⟨Nat.zero_add _, fun _ _ => rfl, le_rfl,
      iff_of_true rfl ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), by simp⟩,
      fun _ => ⟨by simp, by simp, fun _ h => by simp at h⟩⟩
  obtain ⟨hsum, hfr, hok_le, hok_iff, hok_data⟩ := hinv
  have hfst : ((Memory.spec 0).clientResult s
      (iterate buildSplitStep (((fb, q), k), oneSided) q (0, (1, (0, 0))))).1 = q := by omega
  have htake_all : (List.finRange q).take q = List.finRange q :=
    List.take_of_length_le (by simp)
  rw [hfst] at hok_iff hok_data
  obtain ⟨hres_eq, hs'_eq⟩ := buildSplitNodesProg_eval fb q k oneSided s
  change res = _ at hres_eq
  change s' = _ at hs'_eq
  rw [hres_eq, hs'_eq]
  have hval_iff : ((mode = .oneSided → ∀ i : Fin q, i.1 < q → Q.side i = false → (col i).1 ≠ 0) ∧
      (∑ i : Fin q, if i.1 < q ∧ (col i).1 = 0 then Q.weight i else 0) ≤ k) ↔
      ValidColoring mode k Q col := by
    rw [validColoring_iff]
    simp only [Fin.is_lt, true_and, forall_true_left]
  refine ⟨hcost, hfr, hok_le, hok_iff.trans hval_iff, fun h1 => ?_⟩
  obtain ⟨_, hsL_eq, hsn⟩ := hok_data h1
  rw [htake_all] at hsL_eq hsn
  have hvc : ValidColoring mode k Q col := (hok_iff.trans hval_iff).mp h1
  exact ⟨hsL_eq, hsL_eq ▸ length_splitCISList_le_q col, hsL_eq ▸ length_splitCISList_le hvc, hsn⟩

/-! ### Main Specification and Complexity Bound for `outerSearchProg` -/

/-- End-to-end correctness and `O((2k+1)^(6k) · (2k^2+1)^(2k) · (k+1)^3)` memory-cost bound for
`outerSearchProg` on a loaded `FPTQuotient q` with `1 ≤ k` and `1 ≤ q ≤ 6k`. -/
theorem outerSearchProg_spec_and_cost {q k fb : ℕ} {Q : FPTQuotient q} (mode : SplitMode)
    (hk : 1 ≤ k) (hq1 : 1 ≤ q) (hq : q ≤ 6 * k) {s : Memory.State}
    (hQ : QuotientTableLoaded Q fb k s) :
    let oneSided := if mode = .oneSided then 1 else 0
    let res := (Memory.spec 0).clientResult s (outerSearchProg (((fb, q), k), oneSided))
    memoryCost (outerSearchProg (((fb, q), k), oneSided)) s ≤
      450 * (2 * k + 1) ^ (6 * k) * (2 * k ^ 2 + 1) ^ (2 * k) * (k + 1) ^ 3 ∧
    res ≤ 1 ∧
    (res = 1 ↔ HasFPTWitness mode k Q) := by
  intro oneSided res
  -- Inner search specification for a fixed valid `col`
  have hinner_spec : ∀ (col : Fin q → Fin (2 * k + 1)) (t : Memory.State),
      QuotientTableLoaded Q fb k t →
      (∀ i : Fin q, t.mem (colBase fb q + i.1) = (col i).1) →
      ValidColoring mode k Q col →
      (∀ (r : ℕ) (hr : r < (splitCISList col).length),
        t.mem (splitNodesBase fb q + r) = ((splitCISList col)[r]).1) →
      let sLen := (splitCISList col).length
      let rI := (Memory.spec 0).clientResult t (innerSearchProg (((fb, q), k), sLen))
      memoryCost (innerSearchProg (((fb, q), k), sLen)) t ≤
        410 * (2 * k ^ 2 + 1) ^ (2 * k) * (k + 1) ^ 3 ∧
      rI ≤ 1 ∧
      (rI = 1 ↔ ∃ guess : Fin (2 * k) → Fin (sLen * (2 * k) + 1),
        (∀ i : Fin q, ∃ j : Fin (2 * k), fptInBiq col guess i j = true) ∧
        fptMatrixCost Q (fptInBiq col guess) ≤ k) := by
    intro col t htQ htcol hvc htsn sLen rI
    have hsLe_k : sLen ≤ k := length_splitCISList_le hvc
    have hsLe_q : sLen ≤ q := length_splitCISList_le_q col
    set B1 := sLen * (2 * k) + 1
    have hB1 : 1 ≤ B1 := by omega
    set t0 := (Memory.spec 0).clientState t (fillRange ((guessBase fb q, 0), 2 * k))
    have ht0 := fillRange_spec (guessBase fb q) 0 (2 * k) t
    have hc_fg := memoryCost_fillRange_le ((guessBase fb q, 0), 2 * k) t
    let InvI (u : Memory.State) : Prop :=
      QuotientTableLoaded Q fb k u ∧
      (∀ i : Fin q, u.mem (colBase fb q + i.1) = (col i).1) ∧
      (∀ (r : ℕ) (hr : r < sLen), u.mem (splitNodesBase fb q + r) = ((splitCISList col)[r]).1)
    have hInvI0 : InvI t0 := by
      refine ⟨quotientTableLoaded_of_agree htQ
          (fun a ha => ht0.2 a (Or.inl (by
            simp only [colBase_offset, guessBase_offset] at ha ⊢; omega)))
          (fun a ha _ => ht0.2 a (Or.inr (by
            simp only [guessBase_offset, qAdjBase_offset] at ha ⊢; omega))),
        fun i => (ht0.2 _ (Or.inl (by
          simp only [colBase_offset, guessBase_offset]; omega))).trans (htcol i),
        fun r hr => (ht0.2 _ (Or.inl (by
          simp only [splitNodesBase_offset, guessBase_offset]; omega))).trans
          (htsn r hr)⟩
    have hloopI := baseB_odom_loop innerSearchStep (evalCandidateProg (((fb, q), k), sLen))
      (((fb, q), k), sLen) (guessBase fb q) B1 (2 * k) (400 * (k + 1) ^ 3) hB1 InvI
      (fun guess => (∀ i : Fin q, ∃ j : Fin (2 * k), fptInBiq col guess i j = true) ∧
        fptMatrixCost Q (fptInBiq col guess) ≤ k)
      (fun fd u => by
        have h := (innerSearchStep_eval fb q k sLen fd u).1
        by_cases hf : fd = 0
        · simpa [hf, B1] using h
        · simp only [hf, ↓reduceIte] at h ⊢
          rw [clientResult_pure, clientState_pure]; exact h)
      (fun fd u => by
        have h := (innerSearchStep_eval fb q k sLen fd u).2.1
        by_cases hf : fd = 0
        · simpa [hf, B1] using h
        · simp only [hf, ↓reduceIte] at h ⊢; rw [clientState_pure]; exact h)
      (fun fd u => by
        have h := (innerSearchStep_eval fb q k sLen fd u).2.2
        by_cases hf : fd = 0
        · simp only [hf, ↓reduceIte] at h ⊢; dsimp only [B1]; omega
        · simp only [hf, ↓reduceIte] at h ⊢
          rw [memoryCost_pure, clientState_pure]; dsimp only [B1]; omega)
      (fun u ⟨huQ, hucol, husn⟩ hdig => by
        let gFin : Fin (2 * k) → Fin B1 := fun τ => ⟨u.mem (guessBase fb q + τ.1), hdig τ.1 τ.2⟩
        obtain ⟨hcE, hrE, hiffE⟩ :=
          evalCandidateProg_spec hk hq1 hq col hsLe_q gFin huQ hucol husn (fun _ => rfl)
        have hpres : ∀ a < inBiqBase fb q k,
            ((Memory.spec 0).clientState u (evalCandidateProg (((fb, q), k), sLen))).mem a =
              u.mem a := evalCandidateProg_preserves_below_inBiq u
        refine ⟨hcE, hrE, hiffE, ⟨quotientTableLoaded_of_agree huQ
            (fun a ha => hpres a (by simp only [colBase_offset, inBiqBase_offset] at ha ⊢; omega))
            (fun a _ ha2 => hpres a ha2),
          fun i => (hpres _ (by
            simp only [colBase_offset, inBiqBase_offset]; omega)).trans (hucol i),
          fun r hr => (hpres _ (by
            simp only [splitNodesBase_offset, inBiqBase_offset]; omega)).trans (husn r hr)⟩,
          fun i hi => hpres _ (by simp only [guessBase_offset, inBiqBase_offset]; omega)⟩)
      (fun u ⟨huQ, hucol, husn⟩ => by
        have hfr := (incBaseProg_spec hB1 (guessBase fb q) (2 * k) u).2.2.2.1
        exact ⟨quotientTableLoaded_of_agree huQ
            (fun a ha => hfr a (Or.inl (by
              simp only [colBase_offset, guessBase_offset] at ha ⊢; omega)))
            (fun a ha _ => hfr a (Or.inr (by
              simp only [guessBase_offset, qAdjBase_offset] at ha ⊢; omega))),
          fun i => (hfr _ (Or.inl (by
            simp only [colBase_offset, guessBase_offset]; omega))).trans (hucol i),
          fun r hr => (hfr _ (Or.inl (by
            simp only [splitNodesBase_offset, guessBase_offset]; omega))).trans
            (husn r hr)⟩)
      (B1 ^ (2 * k)) (0, 0) t0 hInvI0
      (fun i hi => by rw [ht0.1 i hi]; exact hB1)
      (Nat.zero_le _) (Nat.zero_le _)
      (fun _ => by rw [baseBAt_zero ht0.1, Nat.zero_add])
      (fun h => absurd h (by decide))
      (fun _ => by
        rw [baseBAt_zero ht0.1]
        exact iff_of_false (by decide) fun ⟨_, hlt, _⟩ => Nat.not_lt_zero _ hlt)
    have hpow_le : B1 ^ (2 * k) ≤ (2 * k ^ 2 + 1) ^ (2 * k) :=
      Nat.pow_le_pow_left (by dsimp [B1]; nlinarith) _
    obtain ⟨hrI_eq, hcI_eq⟩ := innerSearchProg_eval fb q k sLen t
    have hc_tot : memoryCost (innerSearchProg (((fb, q), k), sLen)) t ≤
        410 * (2 * k ^ 2 + 1) ^ (2 * k) * (k + 1) ^ 3 := by
      rw [hcI_eq]
      have h1 := hloopI.1
      have hB1_pos : 1 ≤ (2 * k ^ 2 + 1) ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
      have hk3 : 4 * k + 2 ≤ 6 * (k + 1) ^ 3 := by
        have : (k + 1) ^ 3 = k * k * k + 3 * k * k + 3 * k + 1 := by ring
        nlinarith
      have h2 : B1 ^ (2 * k) * (400 * (k + 1) ^ 3 + 2 * (2 * k) + 2) ≤
          (2 * k ^ 2 + 1) ^ (2 * k) * (406 * (k + 1) ^ 3) :=
        Nat.mul_le_mul hpow_le (by omega)
      dsimp only [t0, B1] at h1 h2; dsimp only at hc_fg
      nlinarith
    refine ⟨hc_tot, ?_, ?_⟩
    · dsimp only [rI]; rw [hrI_eq]; exact hloopI.2.1
    · dsimp only [rI]; rw [hrI_eq]; exact hloopI.2.2
  -- Outer search over all `(2k + 1)^q` colorings `col`
  set B2 := 2 * k + 1
  have hB2 : 1 ≤ B2 := by omega
  set s0 := (Memory.spec 0).clientState s (fillRange ((colBase fb q, 0), q))
  have hs0 := fillRange_spec (colBase fb q) 0 q s
  have hc_fc := memoryCost_fillRange_le ((colBase fb q, 0), q) s
  have hQ0 : QuotientTableLoaded Q fb k s0 :=
    quotientTableLoaded_of_agree hQ
      (fun a ha => hs0.2 a (Or.inl ha))
      (fun a ha _ => hs0.2 a (Or.inr (by simp only [colBase_offset] at ha ⊢; omega)))
  let outerEvalProg : Memory.Prog ℕ := do
    let (ok, sLen) ← buildSplitNodesProg (((fb, q), k), oneSided)
    if ok = 1 ∧ sLen ≤ q ∧ sLen ≤ k then innerSearchProg (((fb, q), k), sLen) else pure 0
  set M := (2 * k ^ 2 + 1) ^ (2 * k) * (k + 1) ^ 3
  set C_outer := 420 * M
  have hloopO := baseB_odom_loop outerSearchStep outerEvalProg
    (((fb, q), k), oneSided) (colBase fb q) B2 q C_outer hB2
    (fun u => QuotientTableLoaded Q fb k u)
    (fun col => ValidColoring mode k Q col ∧
      ∃ guess : Fin (2 * k) → Fin ((splitCISList col).length * (2 * k) + 1),
        (∀ i : Fin q, ∃ j : Fin (2 * k), fptInBiq col guess i j = true) ∧
        fptMatrixCost Q (fptInBiq col guess) ≤ k)
    (fun fd u => by
      have h := (outerSearchStep_eval fb q k oneSided fd u).1
      by_cases hf : fd = 0
      · simpa [hf, B2, outerEvalProg] using h
      · simp only [hf, ↓reduceIte] at h ⊢
        rw [clientResult_pure, clientState_pure]; exact h)
    (fun fd u => by
      have h := (outerSearchStep_eval fb q k oneSided fd u).2.1
      by_cases hf : fd = 0
      · simpa [hf, B2, outerEvalProg] using h
      · simp only [hf, ↓reduceIte] at h ⊢; rw [clientState_pure]; exact h)
    (fun fd u => by
      have h := (outerSearchStep_eval fb q k oneSided fd u).2.2
      by_cases hf : fd = 0
      · simp only [hf, ↓reduceIte] at h ⊢; dsimp only [B2, outerEvalProg]; omega
      · simp only [hf, ↓reduceIte] at h ⊢
        rw [memoryCost_pure, clientState_pure]; dsimp only [B2, outerEvalProg]; omega)
    (fun u huQ hdig => by
      let colFin : Fin q → Fin (2 * k + 1) := fun i => ⟨u.mem (colBase fb q + i.1), hdig i.1 i.2⟩
      obtain ⟨hcB, hfrB, hok_le, hok_iff, hok_data⟩ :=
        buildSplitNodesProg_spec mode colFin huQ (fun _ => rfl)
      change memoryCost (buildSplitNodesProg (((fb, q), k), oneSided)) u ≤ 4 * q at hcB
      set resB := (Memory.spec 0).clientResult u (buildSplitNodesProg (((fb, q), k), oneSided))
      set uB := (Memory.spec 0).clientState u (buildSplitNodesProg (((fb, q), k), oneSided))
      have huB_Q : QuotientTableLoaded Q fb k uB :=
        quotientTableLoaded_of_agree huQ
          (fun a ha => hfrB a (Or.inl (by
            simp only [colBase_offset, splitNodesBase_offset] at ha ⊢; omega)))
          (fun a ha _ => hfrB a (Or.inr (by
            simp only [splitNodesBase_offset, qAdjBase_offset] at ha ⊢; omega)))
      have huB_col : ∀ i : Fin q, uB.mem (colBase fb q + i.1) = (colFin i).1 := fun i =>
        hfrB _ (Or.inl (by simp only [colBase_offset, splitNodesBase_offset]; omega))
      have hpres_low : ∀ a < splitNodesBase fb q,
          ((Memory.spec 0).clientState u outerEvalProg).mem a = u.mem a :=
        outerBody_preserves_below_splitNodes u
      have hpres_qAdj : ∀ a, qAdjBase fb q k ≤ a → a < inBiqBase fb q k →
          ((Memory.spec 0).clientState u outerEvalProg).mem a = u.mem a := by
        intro a ha1 ha2
        dsimp only [outerEvalProg]
        rw [clientState_bind]
        split_ifs
        · rw [innerSearchProg_preserves_qAdj _ a ha1 ha2]
          exact hfrB a (Or.inr (by
            simp only [splitNodesBase_offset, qAdjBase_offset] at ha1 ⊢; omega))
        · rw [clientState_pure]
          exact hfrB a (Or.inr (by
            simp only [splitNodesBase_offset, qAdjBase_offset] at ha1 ⊢; omega))
      have hQ_after : QuotientTableLoaded Q fb k ((Memory.spec 0).clientState u outerEvalProg) :=
        quotientTableLoaded_of_agree huQ
          (fun a ha => hpres_low a (by
            simp only [colBase_offset, splitNodesBase_offset] at ha ⊢; omega))
          hpres_qAdj
      have hdig_after : ∀ i < q,
          ((Memory.spec 0).clientState u outerEvalProg).mem (colBase fb q + i) =
            u.mem (colBase fb q + i) := fun i hi =>
        hpres_low _ (by simp only [colBase_offset, splitNodesBase_offset]; omega)
      have hB1_pos : 1 ≤ (2 * k ^ 2 + 1) ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
      have h4q : 4 * q ≤ 10 * M := by
        have hk3 : (k + 1) ^ 3 = k * k * k + 3 * k * k + 3 * k + 1 := by ring
        have h1 : 4 * q ≤ 10 * (k + 1) ^ 3 := by nlinarith
        calc 4 * q ≤ 10 * (k + 1) ^ 3 := h1
          _ = 10 * (1 * (k + 1) ^ 3) := by ring
          _ ≤ 10 * M := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB1_pos)
      by_cases hok1 : resB.1 = 1
      · obtain ⟨hsL_eq, hsL_q, hsL_k, hsn_uB⟩ := hok_data hok1
        have hvc : ValidColoring mode k Q colFin := hok_iff.mp hok1
        obtain ⟨hcI, hrI, hiffI⟩ := hinner_spec colFin uB huB_Q huB_col hvc hsn_uB
        refine ⟨?_, ?_, ?_, hQ_after, hdig_after⟩
        · dsimp only [outerEvalProg]
          rw [memoryCost_bind', ite_eq_left ⟨hok1, hsL_q, hsL_k⟩]
          dsimp only [resB, uB] at hsL_eq hcI
          rw [hsL_eq]
          have hcI' : memoryCost (innerSearchProg (((fb, q), k), (splitCISList colFin).length)) uB ≤
              410 * M := by simpa [M, Nat.mul_assoc] using hcI
          dsimp only [uB] at hcI'
          dsimp only [C_outer]; omega
        · dsimp only [outerEvalProg]
          rw [clientResult_bind, ite_eq_left ⟨hok1, hsL_q, hsL_k⟩]
          dsimp only [resB, uB] at hsL_eq hrI
          rw [hsL_eq]; exact hrI
        · dsimp only [outerEvalProg]
          rw [clientResult_bind, ite_eq_left ⟨hok1, hsL_q, hsL_k⟩]
          dsimp only [resB, uB] at hsL_eq hiffI
          rw [hsL_eq, hiffI]
          exact ⟨fun h => ⟨hvc, h⟩, fun h => h.2⟩
      · have hnot_vc : ¬ValidColoring mode k Q colFin := fun h => hok1 (hok_iff.mpr h)
        refine ⟨?_, ?_, ?_, hQ_after, hdig_after⟩
        · dsimp only [outerEvalProg]
          rw [memoryCost_bind', ite_eq_right (fun h => hok1 h.1), memoryCost_pure]
          dsimp only [C_outer]; omega
        · dsimp only [outerEvalProg]
          rw [clientResult_bind, ite_eq_right (fun h => hok1 h.1), clientResult_pure]
          exact Nat.zero_le _
        · dsimp only [outerEvalProg]
          rw [clientResult_bind, ite_eq_right (fun h => hok1 h.1), clientResult_pure]
          exact iff_of_false (by decide) fun h => hnot_vc h.1)
    (fun u huQ => by
      have hfr := (incBaseProg_spec hB2 (colBase fb q) q u).2.2.2.1
      exact quotientTableLoaded_of_agree huQ
        (fun a ha => hfr a (Or.inl ha))
        (fun a ha _ => hfr a (Or.inr (by simp only [colBase_offset] at ha ⊢; omega))))
    (B2 ^ q) (0, 0) s0 hQ0
    (fun i hi => by rw [hs0.1 i hi]; exact hB2)
    (Nat.zero_le _) (Nat.zero_le _)
    (fun _ => by rw [baseBAt_zero hs0.1, Nat.zero_add])
    (fun h => absurd h (by decide))
    (fun _ => by
      rw [baseBAt_zero hs0.1]
      exact iff_of_false (by decide) fun ⟨_, hlt, _⟩ => Nat.not_lt_zero _ hlt)
  have hpow2 : B2 ^ q ≤ (2 * k + 1) ^ (6 * k) := Nat.pow_le_pow_right hB2 hq
  obtain ⟨hrO_eq, hcO_eq⟩ := outerSearchProg_eval fb q k oneSided s
  have hc_tot : memoryCost (outerSearchProg (((fb, q), k), oneSided)) s ≤
      450 * (2 * k + 1) ^ (6 * k) * (2 * k ^ 2 + 1) ^ (2 * k) * (k + 1) ^ 3 := by
    rw [hcO_eq]
    have h1 := hloopO.1
    have hB1_pos : 1 ≤ (2 * k ^ 2 + 1) ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
    have hB2_pos : 1 ≤ (2 * k + 1) ^ (6 * k) := Nat.one_le_pow _ _ (by omega)
    have hk3 : 2 * q + 2 ≤ 15 * M := by
      have hcub : (k + 1) ^ 3 = k * k * k + 3 * k * k + 3 * k + 1 := by ring
      have ha : 2 * q + 2 ≤ 15 * (k + 1) ^ 3 := by nlinarith
      calc 2 * q + 2 ≤ 15 * (k + 1) ^ 3 := ha
        _ = 15 * (1 * (k + 1) ^ 3) := by ring
        _ ≤ 15 * M := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB1_pos)
    have h2 : B2 ^ q * (C_outer + 2 * q + 2) ≤ (2 * k + 1) ^ (6 * k) * (435 * M) :=
      Nat.mul_le_mul hpow2 (by dsimp [C_outer]; omega)
    have hq_le_M : q ≤ 15 * ((2 * k + 1) ^ (6 * k) * M) := by
      calc q ≤ 2 * q + 2 := by omega
        _ ≤ 15 * M := hk3
        _ = 15 * (1 * M) := by ring
        _ ≤ 15 * ((2 * k + 1) ^ (6 * k) * M) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB2_pos)
    dsimp only [B2] at h1 h2; dsimp only at hc_fc
    calc memoryCost (fillRange ((colBase fb q, 0), q)) s +
          memoryCost (boundedWhile (fun _ st => st.1 = 0) outerSearchStep
            (((fb, q), k), oneSided) ((2 * k + 1) ^ q) (0, 0)) s0
        ≤ q + (2 * k + 1) ^ (6 * k) * (435 * M) := by omega
      _ ≤ 15 * ((2 * k + 1) ^ (6 * k) * M) + (2 * k + 1) ^ (6 * k) * (435 * M) := by omega
      _ = 450 * (2 * k + 1) ^ (6 * k) * (2 * k ^ 2 + 1) ^ (2 * k) * (k + 1) ^ 3 := by
        dsimp only [M]; ring
  refine ⟨hc_tot, ?_, ?_⟩
  · dsimp only [res]; rw [hrO_eq]; exact hloopO.2.1
  · dsimp only [res]; rw [hrO_eq]
    exact hloopO.2.2.trans ⟨fun ⟨col, hvc, guess, hcov, hc⟩ => ⟨col, guess, hvc, hcov, hc⟩,
      fun ⟨col, guess, hvc, hcov, hc⟩ => ⟨col, hvc, guess, hcov, hc⟩⟩

end Papers.arxiv_2505_05213
