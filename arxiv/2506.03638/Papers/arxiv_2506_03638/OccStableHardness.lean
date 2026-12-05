module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, J B Krishnashree,
   Girija Limaye, Meghana Nasre, "Stability Notions for Hospital Residents with Sizes",
   arXiv:2506.03638, https://arxiv.org/abs/2506.03638. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2506_03638.OccStableLemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Correctness and Theorem 4: NP-Hardness of Max-Size Occupancy-Stable Matching

This module proves the bidirectional correctness lemmas (`lem:wsm:ItoG`, `lem:wsm:GtoI`,
`main.tex:437-486`) for the Section 3 reduction `csmtiToOccHRSCore` and establishes **Theorem 4**
(`thm:occ_stable_hardness`): deciding whether a bounded HRS instance (`s ≤ 2`, `q ≤ 2`,
preference list lengths `≤ 4`) admits an $\mathcal{A}$-perfect (and hence max-occupancy)
occupancy-stable matching is NP-hard.

## Main results

* `Papers.arxiv_2506_03638.lem_wsm_ItoG` (Lemma `lem:wsm:ItoG`),
  `Papers.arxiv_2506_03638.lem_wsm_GtoI` (Lemma `lem:wsm:GtoI`): bidirectional correctness.
* `Papers.arxiv_2506_03638.csmtiToOccHRS_mem_iff`: membership equivalence for the total
  reduction `csmtiToOccHRS`.
* `Papers.arxiv_2506_03638.boundedAgentPerfectOccStableHRS_npHard`,
  `Papers.arxiv_2506_03638.theorem_occ_stable_hardness` (**Theorem 4**,
  `thm:occ_stable_hardness`).
-/

public section

namespace Papers.arxiv_2506_03638

open Cslib.Algorithms.Lean.StableMatching Cslib.Complexity Turing.MultiTapeTM

private theorem sum_pair_le_occupancy {m n : ℕ} {G : HRSInstance m n} {M : HRSMatching m n}
    {a₁ a₂ : Fin m} {h : Fin n} (hne : a₁ ≠ a₂) (h1 : M.hospital a₁ = some h)
    (h2 : M.hospital a₂ = some h) :
    G.agentSize a₁ + G.agentSize a₂ ≤ G.occupancy M h := by
  have hsub : ({a₁, a₂} : Finset (Fin m)) ⊆ M.residents h := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (ManyToOneMatching.mem_residents).2 h1
    · exact (ManyToOneMatching.mem_residents).2 h2
  have hle := G.sum_agentSize_le_occupancy M h hsub
  rwa [Finset.sum_pair hne] at hle


private theorem idxOf_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} {l : List α} (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y)
    {a : α} (ha : a ∈ l) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons]
    by_cases hax : x = a
    · subst hax; simp [List.idxOf_cons_self]
    · have hfx : f x ≠ f a := fun heq => hax (hinj x (List.mem_cons_self ..) a ha heq)
      have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left (Ne.symm hax)
      rw [List.idxOf_cons_ne _ hfx, List.idxOf_cons_ne _ hax]
      exact congrArg Nat.succ
        (ih (fun u hu v hv => hinj u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv)) ha')

private theorem fin_val_ne {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)


/-! ### Bidirectional Correctness (`lem:wsm:ItoG`, `lem:wsm:GtoI`) and Theorem 4 -/

private noncomputable def occDecompA (I : RawCSMTI)
    (a : Fin (csmtiToOccHRSCore I).numAgents) :
    { p : ℕ × ℕ // p.1 < I.manPref.length ∧ p.2 < manBlockSize 6 2 I p.1 ∧
        a.val = occAgentBase I p.1 + p.2 } := by
  have hex : ∃ p : ℕ × ℕ, p.1 < I.manPref.length ∧ p.2 < manBlockSize 6 2 I p.1 ∧
      a.val = occAgentBase I p.1 + p.2 := by
    obtain ⟨k, hk, r, hr, heq⟩ := exists_manBlock_of_lt 6 2 I le_rfl a.isLt
    exact ⟨(k, r), hk, hr, heq⟩
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private theorem occDecompA_eq (I : RawCSMTI) (a : Fin (csmtiToOccHRSCore I).numAgents)
    {k r : ℕ} (hk : k < I.manPref.length) (hr : r < manBlockSize 6 2 I k)
    (heq : a.val = occAgentBase I k + r) :
    (occDecompA I a).1 = (k, r) := by
  obtain ⟨⟨k', r'⟩, hk', hr', heq'⟩ := occDecompA I a
  obtain ⟨rfl, rfl⟩ := manBlock_unique 6 2 I hk' hk hr' hr (heq'.symm.trans heq)
  rfl

/-- **Lemma (`lem:wsm:ItoG`, `main.tex:437`)**: If `I` admits a complete stable matching `M`, then
the Section 3 reduced HRS instance `G` admits an $\mathcal{A}$-perfect occupancy-stable matching
`M'` (constructed via `T_j^a`, `T_j^b`, and `{(a_s, h_i), (a_{s,β}, h_{s,β})}`). -/
theorem lem_wsm_ItoG (I : RawCSMTI) (hI : I.IsValid) (hM : I.HasCompleteStableMatching) :
    ∃ M' : HRSMatching (csmtiToOccHRSCore I).numAgents (csmtiToOccHRSCore I).numHospitals,
      ((csmtiToOccHRSCore I).toHRSInstance (csmtiToOccHRSCore_isValid I hI)).IsOccupancyStable M' ∧
      HRSInstance.IsAgentPerfect M' := by
  classical
  set G := (csmtiToOccHRSCore I).toHRSInstance (csmtiToOccHRSCore_isValid I hI)
  obtain ⟨M, hbij, hacc, hstab⟩ := hM
  have hmlen : I.manPref.length = I.num := hI.manPref_length
  have hwlen : I.womanPref.length = I.num := hI.womanPref_length
  -- Construct M' according to main.tex:443-455 (T_j^a, T_j^b, and strict gadgets)
  let hospOfAux : (k r : ℕ) → k < I.manPref.length → Fin (csmtiToOccHRSCore I).numHospitals :=
    fun k r hk =>
      have hkN : k < I.num := by omega
      match hmp : I.manPref.getD k default with
      | .tied wa _ =>
        have hbh : manBlockSize 4 1 I k = 4 := manBlockSize_of_tied 4 1 I hmp
        if (M ⟨k, hkN⟩).val = wa then
          if r = 0 then occFinW I (by rw [hwlen]; exact (M ⟨k, hkN⟩).isLt)
          else if r = 1 then occFinH I hk (r := 1) (by omega)
          else if r = 2 then occFinH I hk (r := 0) (by omega)
          else if r = 3 then occFinH I hk (r := 0) (by omega)
          else if r = 4 then occFinH I hk (r := 2) (by omega)
          else occFinH I hk (r := 3) (by omega)
        else
          if r = 0 then occFinH I hk (r := 0) (by omega)
          else if r = 1 then occFinW I (by rw [hwlen]; exact (M ⟨k, hkN⟩).isLt)
          else if r = 2 then occFinH I hk (r := 1) (by omega)
          else if r = 3 then occFinH I hk (r := 1) (by omega)
          else if r = 4 then occFinH I hk (r := 2) (by omega)
          else occFinH I hk (r := 3) (by omega)
      | .strict _ _ _ =>
        have hbh : manBlockSize 4 1 I k = 1 := manBlockSize_of_strict 4 1 I hmp
        if r = 0 then occFinW I (by rw [hwlen]; exact (M ⟨k, hkN⟩).isLt)
        else occFinH I hk (r := 0) (by omega)
  have hhospAux_congr : ∀ {k₁ k₂ r₁ r₂ : ℕ} (hk₁ : k₁ < I.manPref.length)
      (hk₂ : k₂ < I.manPref.length), k₁ = k₂ → r₁ = r₂ →
      hospOfAux k₁ r₁ hk₁ = hospOfAux k₂ r₂ hk₂ := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  let hospOf : Fin (csmtiToOccHRSCore I).numAgents → Fin (csmtiToOccHRSCore I).numHospitals :=
    fun a => hospOfAux (occDecompA I a).1.1 (occDecompA I a).1.2 (occDecompA I a).2.1
  let M' : HRSMatching (csmtiToOccHRSCore I).numAgents (csmtiToOccHRSCore I).numHospitals :=
    ⟨fun a => some (hospOf a)⟩
  -- Explicit value characterizations of hospOf at any decomposed (k, r)
  have hhosp_val_tied : ∀ (a : Fin (csmtiToOccHRSCore I).numAgents) {k r wa wb : ℕ}
      (hk : k < I.manPref.length) (hr : r < manBlockSize 6 2 I k)
      (ha : a.val = occAgentBase I k + r) (hmp : I.manPref.getD k default = .tied wa wb),
      if (M ⟨k, by omega⟩).val = wa then
        (hospOf a).val =
          if r = 0 then wa else if r = 1 then occHospBase I k + 1
          else if r = 2 then occHospBase I k else if r = 3 then occHospBase I k
          else if r = 4 then occHospBase I k + 2 else occHospBase I k + 3
      else
        (hospOf a).val =
          if r = 0 then occHospBase I k else if r = 1 then wb
          else if r = 2 then occHospBase I k + 1 else if r = 3 then occHospBase I k + 1
          else if r = 4 then occHospBase I k + 2 else occHospBase I k + 3 := by
    intro a k r wa wb hk hr ha hmp
    have hd : (occDecompA I a).1 = (k, r) := occDecompA_eq I a hk hr ha
    have heq_h : hospOf a = hospOfAux k r hk :=
      hhospAux_congr _ hk (congrArg Prod.fst hd) (congrArg Prod.snd hd)
    rw [heq_h]; dsimp only [hospOfAux]
    have hacc_k := hacc ⟨k, by omega⟩
    rw [hmp] at hacc_k
    simp only [ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false] at hacc_k
    by_cases hMa : (M ⟨k, by omega⟩).val = wa
    · simp only [hMa, ↓reduceIte]
      split
      · rename_i wa' wb' heq
        rw [hmp] at heq; injection heq with hwa' hwb'; subst hwa' hwb'
        simp only [↓reduceIte]
        split_ifs <;> simp
      · rename_i we wf wg heq; rw [hmp] at heq; cases heq
    · simp only [hMa, ↓reduceIte]
      split
      · rename_i wa' wb' heq
        rw [hmp] at heq; injection heq with hwa' hwb'; subst hwa' hwb'
        simp only [hMa, ↓reduceIte]
        split_ifs <;> simp [hacc_k.resolve_left hMa]
      · rename_i we wf wg heq; rw [hmp] at heq; cases heq
  have hhosp_val_strict : ∀ (a : Fin (csmtiToOccHRSCore I).numAgents) {k r we wf wg : ℕ}
      (hk : k < I.manPref.length) (hr : r < manBlockSize 6 2 I k)
      (ha : a.val = occAgentBase I k + r) (hmp : I.manPref.getD k default = .strict we wf wg),
      (hospOf a).val = if r = 0 then (M ⟨k, by omega⟩).val else occHospBase I k := by
    intro a k r we wf wg hk hr ha hmp
    have hd : (occDecompA I a).1 = (k, r) := occDecompA_eq I a hk hr ha
    have heq_h : hospOf a = hospOfAux k r hk :=
      hhospAux_congr _ hk (congrArg Prod.fst hd) (congrArg Prod.snd hd)
    rw [heq_h]; dsimp only [hospOfAux]
    split
    · rename_i wa' wb' heq; rw [hmp] at heq; cases heq
    · split_ifs <;> simp
  -- Helper: when does a map to a woman hospital w < I.num?
  have hwoman_eq : ∀ (a : Fin (csmtiToOccHRSCore I).numAgents) (w : Fin I.num),
      (hospOf a).val = w.val ↔
        ∃ m : Fin I.num, M m = w ∧ a.val = manAgentForWoman 6 2 I w.val m.val := by
    intro a w
    obtain ⟨⟨k, r⟩, hk, hr, ha_eq⟩ := occDecompA I a
    dsimp only at hk hr ha_eq
    have hkN : k < I.num := by omega
    have hHge : I.num ≤ occHospBase I k := by have := occHospBase_ge_womanPref I k; omega
    have hmv := hI.manPref_valid k hkN
    constructor
    · intro heq
      cases hmp : I.manPref.getD k default with
      | tied wa wb =>
        have hhv := hhosp_val_tied a hk hr ha_eq hmp
        simp only [hmp, ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at hmv
        have hacc_k := hacc ⟨k, hkN⟩
        simp only [hmp, ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false] at hacc_k
        by_cases hMa : (M ⟨k, hkN⟩).val = wa
        · simp only [hMa, ↓reduceIte] at hhv
          have hr0 : r = 0 := by split_ifs at hhv <;> omega
          have hwa : w.val = wa := by simp only [hr0, ↓reduceIte] at hhv; omega
          refine ⟨⟨k, hkN⟩, Fin.ext (by omega), ?_⟩
          rw [ha_eq, hr0, Nat.add_zero, occAgentBase_eq_offset,
            manAgentForWoman_of_tied_left 6 2 I hmp hwa]
        · simp only [hMa, ↓reduceIte] at hhv
          have hr1 : r = 1 := by split_ifs at hhv <;> omega
          have hwb : w.val = wb := by simp only [hr1, ↓reduceIte, Nat.one_ne_zero] at hhv; omega
          have hMwb : (M ⟨k, hkN⟩).val = wb := hacc_k.resolve_left hMa
          have hne : w.val ≠ wa := by omega
          refine ⟨⟨k, hkN⟩, Fin.ext (by omega), ?_⟩
          rw [ha_eq, hr1, occAgentBase_eq_offset, manAgentForWoman_of_tied_right 6 2 I hmp hne]
      | strict we wf wg =>
        have hhv := hhosp_val_strict a hk hr ha_eq hmp
        have hr0 : r = 0 := by split_ifs at hhv <;> omega
        simp only [hr0, ↓reduceIte] at hhv
        refine ⟨⟨k, hkN⟩, Fin.ext (by omega), ?_⟩
        rw [ha_eq, hr0, Nat.add_zero, occAgentBase_eq_offset, manAgentForWoman_of_strict 6 2 I hmp]
    · rintro ⟨m, hMm, ham⟩
      have hm_lt : m.val < I.manPref.length := by omega
      have hdec_m : ∃ r' < manBlockSize 6 2 I m.val,
          manAgentForWoman 6 2 I w.val m.val = occAgentBase I m.val + r' ∧
          match I.manPref.getD m.val default with
          | .strict _ _ _ => r' = 0
          | .tied wa _ => (w.val = wa ∧ r' = 0) ∨ (w.val ≠ wa ∧ r' = 1) := by
        cases hmp' : I.manPref.getD m.val default with
        | strict _ _ _ =>
          exact ⟨0, by rw [manBlockSize_of_strict 6 2 I hmp']; omega,
            by rw [manAgentForWoman_of_strict 6 2 I hmp', occAgentBase_eq_offset]; simp, rfl⟩
        | tied wa _ =>
          by_cases h : w.val = wa
          · exact ⟨0, by rw [manBlockSize_of_tied 6 2 I hmp']; omega,
              by rw [manAgentForWoman_of_tied_left 6 2 I hmp' h, occAgentBase_eq_offset]; simp,
              Or.inl ⟨h, rfl⟩⟩
          · exact ⟨1, by rw [manBlockSize_of_tied 6 2 I hmp']; omega,
              by rw [manAgentForWoman_of_tied_right 6 2 I hmp' h, occAgentBase_eq_offset],
              Or.inr ⟨h, rfl⟩⟩
      obtain ⟨r', hr', hform, hcond⟩ := hdec_m
      have hu := manBlock_unique 6 2 I hk hm_lt hr hr' (ha_eq.symm.trans (ham.trans hform))
      have hkm : k = m.val := hu.1
      have hrr' : r = r' := hu.2
      have hMk : (M ⟨k, hkN⟩).val = w.val := by
        have : (⟨k, hkN⟩ : Fin I.num) = m := Fin.ext hkm
        rw [this, hMm]
      cases hmp : I.manPref.getD k default with
      | tied wa wb =>
        have hhv := hhosp_val_tied a hk hr ha_eq hmp
        rw [← hkm, hmp] at hcond
        rcases hcond with ⟨hwa, hr'0⟩ | ⟨hne, hr'1⟩
        · have hMa : (M ⟨k, hkN⟩).val = wa := hMk.trans hwa
          simp only [hMa, ↓reduceIte, hrr', hr'0] at hhv
          omega
        · have hMa : ¬ (M ⟨k, hkN⟩).val = wa := by omega
          have hacc_k := hacc ⟨k, hkN⟩
          simp only [hmp, ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false] at hacc_k
          have hwb : w.val = wb := by rcases hacc_k with h | h <;> omega
          simp only [hMa, ↓reduceIte, hrr', hr'1, Nat.one_ne_zero] at hhv
          omega
      | strict we wf wg =>
        have hhv := hhosp_val_strict a hk hr ha_eq hmp
        rw [← hkm, hmp] at hcond
        simp only [hrr', hcond, ↓reduceIte] at hhv
        omega
  -- Verify M' is valid (acceptable + capacity-feasible)
  have hvalidM' : G.IsMatching M' := by
    refine ⟨?_, ?_⟩
    · intro a h hh
      have hh' : h = hospOf a := Option.some.inj hh.symm
      subst hh'
      rw [RawHRS.mem_toHRSInstance_agentPref]
      obtain ⟨⟨k, r⟩, hk, hr, ha_eq⟩ := occDecompA I a
      dsimp only at hk hr ha_eq
      have hkN : k < I.num := by omega
      rw [ha_eq, occ_agentPref_getD I hk hr]
      cases hmp : I.manPref.getD k default with
      | tied wa wb =>
        rw [occManAgentPrefs_of_tied I hmp]
        have hhv := hhosp_val_tied a hk hr ha_eq hmp
        have hr6 : r < 6 := by rw [manBlockSize_of_tied 6 2 I hmp] at hr; exact hr
        by_cases hMa : (M ⟨k, hkN⟩).val = wa
        · simp only [hMa, ↓reduceIte] at hhv
          interval_cases r <;>
            (simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] at hhv; rw [hhv]; simp)
        · simp only [hMa, ↓reduceIte] at hhv
          interval_cases r <;>
            (simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] at hhv; rw [hhv]; simp)
      | strict we wf wg =>
        rw [occManAgentPrefs_of_strict I hmp]
        have hhv := hhosp_val_strict a hk hr ha_eq hmp
        have hr2 : r < 2 := by rw [manBlockSize_of_strict 6 2 I hmp] at hr; exact hr
        have hacc_k := hacc ⟨k, hkN⟩
        simp only [hmp, ManPref.women_strict, List.mem_cons, List.not_mem_nil, or_false] at hacc_k
        interval_cases r
        · simp only [↓reduceIte] at hhv; rw [hhv]
          simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false]
          rcases hacc_k with h1 | h2 | h3 <;> [exact Or.inl h1; exact Or.inr (Or.inl h2);
            exact Or.inr (Or.inr (Or.inl h3))]
        · simp only [Nat.one_ne_zero, ↓reduceIte] at hhv; rw [hhv]; simp
    · intro h
      have hq : G.hospCap h = 2 := by
        rw [RawHRS.hospCap_toHRSInstance]; exact occ_hospCap_getD I h.isLt
      rw [hq]
      by_cases hw : h.val < I.womanPref.length
      · -- Woman hospital h_w: at most one resident (the unique m with M m = w), size 2
        obtain ⟨m, hMm⟩ := hbij.2 ⟨h.val, by omega⟩
        have hsub : M'.residents h ⊆ {⟨manAgentForWoman 6 2 I h.val m.val,
            by
              have hlt := womanHospPref_lt 6 2 (by decide) (by decide) I hI (w := h.val) (by omega)
                (a := manAgentForWoman 6 2 I h.val m.val)
                (by
                  rw [womanHospPref_eq_map, List.mem_map]
                  exact ⟨m.val, (hI.mutual_accept m.val m.isLt h.val (by omega)).1
                    (by have := hacc m; rwa [hMm] at this), rfl⟩)
              rwa [csmtiToOccHRSCore_numAgents, hmlen]⟩} := by
          intro a ha
          simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton] at ha ⊢
          have heq : (hospOf a).val = h.val := congrArg Fin.val (Option.some.inj ha)
          obtain ⟨m', hm', ham'⟩ := (hwoman_eq a ⟨h.val, by omega⟩).1 heq
          have hmm' : m' = m := hbij.1 (hm'.trans hMm.symm)
          subst hmm'
          exact Fin.ext ham'
        calc G.occupancy M' h
            ≤ ∑ a ∈ ({⟨manAgentForWoman 6 2 I h.val m.val, _⟩} : Finset _), G.agentSize a :=
              Finset.sum_le_sum_of_subset hsub
          _ ≤ 2 := by
              rw [Finset.sum_singleton]
              exact (csmtiToOccHRSCore_isBounded24 I hI).1 _
      · -- Man-gadget hospital h = occHospBase I k + rh
        have hsub : h.val - I.womanPref.length < manOffset 4 1 I I.manPref.length := by
          have hlt := Nat.lt_of_lt_of_eq h.isLt (csmtiToOccHRSCore_numHospitals I); omega
        obtain ⟨k, hk, rh, hrh, heqh⟩ := exists_manBlock_of_lt 4 1 I le_rfl hsub
        have hh_eq : h.val = occHospBase I k + rh := by rw [occHospBase_eq_offset]; omega
        have hkN : k < I.num := by omega
        -- Every resident a ∈ M'.residents h belongs to man k's agent block
        have hblock : ∀ a ∈ M'.residents h, (occDecompA I a).1.1 = k := by
          intro a ha
          have heqa : (hospOf a).val = occHospBase I k + rh :=
            (congrArg Fin.val
              (Option.some.inj ((ManyToOneMatching.mem_residents).1 ha))).trans hh_eq
          have hk' : (occDecompA I a).1.1 < I.manPref.length := (occDecompA I a).2.1
          have hr' : (occDecompA I a).1.2 < manBlockSize 6 2 I (occDecompA I a).1.1 :=
            (occDecompA I a).2.2.1
          have ha' : a.val = occAgentBase I (occDecompA I a).1.1 + (occDecompA I a).1.2 :=
            (occDecompA I a).2.2.2
          have hmv' := hI.manPref_valid (occDecompA I a).1.1 (by omega)
          have hHge : I.num ≤ occHospBase I k := by rw [← hwlen]; exact occHospBase_ge_womanPref I k
          cases hmp' : I.manPref.getD (occDecompA I a).1.1 default with
          | tied wa wb =>
            have hhv := hhosp_val_tied a hk' hr' ha' hmp'
            simp only [hmp', ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq] at hmv'
            have hbh' : manBlockSize 4 1 I (occDecompA I a).1.1 = 4 :=
              manBlockSize_of_tied 4 1 I hmp'
            have hba' : manBlockSize 6 2 I (occDecompA I a).1.1 = 6 :=
              manBlockSize_of_tied 6 2 I hmp'
            have hrb' : (occDecompA I a).1.2 < 6 := by omega
            generalize (occDecompA I a).1.2 = r' at hrb' hhv
            by_cases hMa : (M ⟨(occDecompA I a).1.1, by omega⟩).val = wa
            · simp only [hMa, ↓reduceIte] at hhv
              interval_cases r' <;>
                simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] at hhv
              · omega
              · exact (manBlock_unique 4 1 I hk' hk (r₁ := 1) (by omega) hrh
                  (by rw [occHospBase_eq_offset] at heqa hhv; omega)).1
              · exact (manBlock_unique 4 1 I hk' hk (r₁ := 0) (by omega) hrh
                  (by rw [occHospBase_eq_offset] at heqa hhv; omega)).1
              · exact (manBlock_unique 4 1 I hk' hk (r₁ := 0) (by omega) hrh
                  (by rw [occHospBase_eq_offset] at heqa hhv; omega)).1
              · exact (manBlock_unique 4 1 I hk' hk (r₁ := 2) (by omega) hrh
                  (by rw [occHospBase_eq_offset] at heqa hhv; omega)).1
              · exact (manBlock_unique 4 1 I hk' hk (r₁ := 3) (by omega) hrh
                  (by rw [occHospBase_eq_offset] at heqa hhv; omega)).1
            · simp only [hMa, ↓reduceIte] at hhv
              interval_cases r' <;>
                simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] at hhv
              · exact (manBlock_unique 4 1 I hk' hk (r₁ := 0) (by omega) hrh
                  (by rw [occHospBase_eq_offset] at heqa hhv; omega)).1
              · omega
              · exact (manBlock_unique 4 1 I hk' hk (r₁ := 1) (by omega) hrh
                  (by rw [occHospBase_eq_offset] at heqa hhv; omega)).1
              · exact (manBlock_unique 4 1 I hk' hk (r₁ := 1) (by omega) hrh
                  (by rw [occHospBase_eq_offset] at heqa hhv; omega)).1
              · exact (manBlock_unique 4 1 I hk' hk (r₁ := 2) (by omega) hrh
                  (by rw [occHospBase_eq_offset] at heqa hhv; omega)).1
              · exact (manBlock_unique 4 1 I hk' hk (r₁ := 3) (by omega) hrh
                  (by rw [occHospBase_eq_offset] at heqa hhv; omega)).1
          | strict we wf wg =>
            have hhv := hhosp_val_strict a hk' hr' ha' hmp'
            have hbh' : manBlockSize 4 1 I (occDecompA I a).1.1 = 1 :=
              manBlockSize_of_strict 4 1 I hmp'
            split_ifs at hhv
            · have := (M ⟨(occDecompA I a).1.1, by omega⟩).isLt; omega
            · have hu := manBlock_unique 4 1 I hk' hk (r₁ := 0) (by omega) hrh
                (by rw [occHospBase_eq_offset] at heqa hhv; omega)
              exact hu.1
        cases hmp : I.manPref.getD k default with
        | tied wa wb =>
          have hba : manBlockSize 6 2 I k = 6 := manBlockSize_of_tied 6 2 I hmp
          have hbh : manBlockSize 4 1 I k = 4 := manBlockSize_of_tied 4 1 I hmp
          have hrh4 : rh < 4 := by omega
          let a1 := occFinA I hk (r := 0) (by omega)
          let a2 := occFinA I hk (r := 1) (by omega)
          let a3 := occFinA I hk (r := 2) (by omega)
          let a4 := occFinA I hk (r := 3) (by omega)
          let aa1 := occFinA I hk (r := 4) (by omega)
          let aa2 := occFinA I hk (r := 5) (by omega)
          have hsz : G.agentSize a1 = 2 ∧ G.agentSize a2 = 2 ∧ G.agentSize a3 = 1 ∧
              G.agentSize a4 = 1 ∧ G.agentSize aa1 = 1 ∧ G.agentSize aa2 = 1 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [RawHRS.agentSize_toHRSInstance, show a1.val = occAgentBase I k + 0 from rfl,
                occ_agentSize_getD I hk (by omega), occManAgentSizes_of_tied I hmp]; rfl
            all_goals
              rw [RawHRS.agentSize_toHRSInstance]; dsimp [a2, a3, a4, aa1, aa2]
              rw [occ_agentSize_getD I hk (by omega), occManAgentSizes_of_tied I hmp]
              rfl
          have hmv := hI.manPref_valid k hkN
          simp only [hmp, ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq] at hmv
          have hHge : I.num ≤ occHospBase I k := by rw [← hwlen]; exact occHospBase_ge_womanPref I k
          have hres_sub : ∀ a ∈ M'.residents h,
              (if (M ⟨k, hkN⟩).val = wa then
                if rh = 0 then a = a3 ∨ a = a4 else if rh = 1 then a = a2
                else if rh = 2 then a = aa1 else a = aa2
              else
                if rh = 0 then a = a1 else if rh = 1 then a = a3 ∨ a = a4
                else if rh = 2 then a = aa1 else a = aa2) := by
            intro a ha
            have hk_eq := hblock a ha
            have hr_lt : (occDecompA I a).1.2 < 6 := by
              have := (occDecompA I a).2.2.1; rw [hk_eq, hba] at this; exact this
            have ha_val : a.val = occAgentBase I k + (occDecompA I a).1.2 := by
              have := (occDecompA I a).2.2.2; rwa [hk_eq] at this
            have heqa : (hospOf a).val = occHospBase I k + rh :=
              (congrArg Fin.val (Option.some.inj ((ManyToOneMatching.mem_residents).1 ha))).trans
                hh_eq
            have hhv := hhosp_val_tied a hk (by omega) ha_val hmp
            generalize hr_def : (occDecompA I a).1.2 = ra at hr_lt ha_val hhv
            by_cases hMa : (M ⟨k, hkN⟩).val = wa
            · simp only [hMa, ↓reduceIte] at hhv ⊢
              interval_cases rh <;> interval_cases ra <;>
                simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] at hhv ⊢ <;>
                try omega
              · exact Or.inl (Fin.ext ha_val)
              · exact Or.inr (Fin.ext ha_val)
              · exact Fin.ext ha_val
              · exact Fin.ext ha_val
              · exact Fin.ext ha_val
            · simp only [hMa, ↓reduceIte] at hhv ⊢
              interval_cases rh <;> interval_cases ra <;>
                simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] at hhv ⊢ <;>
                try omega
              · exact Fin.ext ha_val
              · exact Or.inl (Fin.ext ha_val)
              · exact Or.inr (Fin.ext ha_val)
              · exact Fin.ext ha_val
              · exact Fin.ext ha_val
          by_cases hMa : (M ⟨k, hkN⟩).val = wa
          · interval_cases rh
            · have hs : M'.residents h ⊆ {a3, a4} := fun a ha => by
                have := hres_sub a ha; simp only [hMa, ↓reduceIte] at this
                rcases this with rfl | rfl <;> simp
              calc G.occupancy M' h ≤ ∑ a ∈ ({a3, a4} : Finset _), G.agentSize a :=
                    Finset.sum_le_sum_of_subset hs
                _ = 2 := by
                  rw [Finset.sum_pair (fin_val_ne (by simp only [a3, a4, occFinA_val]; omega))]
                  omega
            · have hs : M'.residents h ⊆ {a2} := fun a ha => by
                have := hres_sub a ha; simp only [hMa, ↓reduceIte, Nat.reduceEqDiff] at this
                simp [this]
              calc G.occupancy M' h ≤ ∑ a ∈ ({a2} : Finset _), G.agentSize a :=
                    Finset.sum_le_sum_of_subset hs
                _ = 2 := by simp [hsz.2.1]
            · have hs : M'.residents h ⊆ {aa1} := fun a ha => by
                have := hres_sub a ha; simp only [hMa, ↓reduceIte, Nat.reduceEqDiff] at this
                simp [this]
              calc G.occupancy M' h ≤ ∑ a ∈ ({aa1} : Finset _), G.agentSize a :=
                    Finset.sum_le_sum_of_subset hs
                _ ≤ 2 := by simp [hsz.2.2.2.2.1]
            · have hs : M'.residents h ⊆ {aa2} := fun a ha => by
                have := hres_sub a ha; simp only [hMa, ↓reduceIte, Nat.reduceEqDiff] at this
                simp [this]
              calc G.occupancy M' h ≤ ∑ a ∈ ({aa2} : Finset _), G.agentSize a :=
                    Finset.sum_le_sum_of_subset hs
                _ ≤ 2 := by simp [hsz.2.2.2.2.2]
          · interval_cases rh
            · have hs : M'.residents h ⊆ {a1} := fun a ha => by
                have := hres_sub a ha; simp only [hMa, ↓reduceIte] at this
                simp [this]
              calc G.occupancy M' h ≤ ∑ a ∈ ({a1} : Finset _), G.agentSize a :=
                    Finset.sum_le_sum_of_subset hs
                _ = 2 := by simp [hsz.1]
            · have hs : M'.residents h ⊆ {a3, a4} := fun a ha => by
                have := hres_sub a ha; simp only [hMa, ↓reduceIte, Nat.reduceEqDiff] at this
                rcases this with rfl | rfl <;> simp
              calc G.occupancy M' h ≤ ∑ a ∈ ({a3, a4} : Finset _), G.agentSize a :=
                    Finset.sum_le_sum_of_subset hs
                _ = 2 := by
                  rw [Finset.sum_pair (fin_val_ne (by simp only [a3, a4, occFinA_val]; omega))]
                  omega
            · have hs : M'.residents h ⊆ {aa1} := fun a ha => by
                have := hres_sub a ha; simp only [hMa, ↓reduceIte, Nat.reduceEqDiff] at this
                simp [this]
              calc G.occupancy M' h ≤ ∑ a ∈ ({aa1} : Finset _), G.agentSize a :=
                    Finset.sum_le_sum_of_subset hs
                _ ≤ 2 := by simp [hsz.2.2.2.2.1]
            · have hs : M'.residents h ⊆ {aa2} := fun a ha => by
                have := hres_sub a ha; simp only [hMa, ↓reduceIte, Nat.reduceEqDiff] at this
                simp [this]
              calc G.occupancy M' h ≤ ∑ a ∈ ({aa2} : Finset _), G.agentSize a :=
                    Finset.sum_le_sum_of_subset hs
                _ ≤ 2 := by simp [hsz.2.2.2.2.2]
        | strict we wf wg =>
          have hba : manBlockSize 6 2 I k = 2 := manBlockSize_of_strict 6 2 I hmp
          have hbh : manBlockSize 4 1 I k = 1 := manBlockSize_of_strict 4 1 I hmp
          have hrh0 : rh = 0 := by omega
          let asb := occFinA I hk (r := 1) (by omega)
          have hs : M'.residents h ⊆ {asb} := by
            intro a ha
            have hk_eq := hblock a ha
            have hr_lt : (occDecompA I a).1.2 < 2 := by
              have := (occDecompA I a).2.2.1; rw [hk_eq, hba] at this; exact this
            have ha_val : a.val = occAgentBase I k + (occDecompA I a).1.2 := by
              have := (occDecompA I a).2.2.2; rwa [hk_eq] at this
            have heqa : (hospOf a).val = occHospBase I k + rh :=
              (congrArg Fin.val (Option.some.inj ((ManyToOneMatching.mem_residents).1 ha))).trans
                hh_eq
            have hhv := hhosp_val_strict a hk (by omega) ha_val hmp
            have hHge : I.num ≤ occHospBase I k := by
              rw [← hwlen]; exact occHospBase_ge_womanPref I k
            have hMlt := (M ⟨k, hkN⟩).isLt
            have hr1 : (occDecompA I a).1.2 = 1 := by split_ifs at hhv <;> omega
            rw [Finset.mem_singleton]
            exact Fin.ext (by rw [ha_val, hr1]; rfl)
          calc G.occupancy M' h ≤ ∑ a ∈ ({asb} : Finset _), G.agentSize a :=
                Finset.sum_le_sum_of_subset hs
            _ ≤ 2 := by rw [Finset.sum_singleton]; exact (csmtiToOccHRSCore_isBounded24 I hI).1 asb
  -- Verify M' has no occupancy-blocking pairs
  refine ⟨M', ⟨hvalidM', ?_⟩, fun a => by simp [M']⟩
  intro a h hbp
  rcases hbp with ⟨hacc_ah, _, hpref_ah, X, hXsub, hXpref, hcap, _⟩
  rw [G.agentPrefers_iff] at hpref_ah
  have hidx_lt : ((csmtiToOccHRSCore I).agentPref.getD a.val []).idxOf h.val <
      ((csmtiToOccHRSCore I).agentPref.getD a.val []).idxOf (hospOf a).val := by
    have hlt := hpref_ah.2
    change (G.agentPref a).idxOf h < (G.agentPref a).idxOf (hospOf a) at hlt
    rwa [RawHRS.idxOf_toHRSInstance_agentPref, RawHRS.idxOf_toHRSInstance_agentPref] at hlt
  obtain ⟨⟨k, r⟩, hk, hr, ha_eq⟩ := occDecompA I a
  dsimp only at hk hr ha_eq
  have hkN : k < I.num := by omega
  have hq : G.hospCap h = 2 := by rw [RawHRS.hospCap_toHRSInstance]; exact occ_hospCap_getD I h.isLt
  rw [ha_eq, occ_agentPref_getD I hk hr] at hidx_lt
  cases hmp : I.manPref.getD k default with
  | tied wa wb =>
    have hba : manBlockSize 6 2 I k = 6 := manBlockSize_of_tied 6 2 I hmp
    have hbh : manBlockSize 4 1 I k = 4 := manBlockSize_of_tied 4 1 I hmp
    have hr6 : r < 6 := by omega
    have hhv := hhosp_val_tied a hk hr ha_eq hmp
    have hmv := hI.manPref_valid k hkN
    simp only [hmp, ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hmv
    have hHge : I.num ≤ occHospBase I k := by rw [← hwlen]; exact occHospBase_ge_womanPref I k
    -- Helper: if M'.hospital a' = some h and ¬ G.HospPrefers h a a', then a' ∈ M'.residents h \ X
    have hblock_h1_of_Ta : (M ⟨k, hkN⟩).val = wa → h.val = occHospBase I k → r = 0 → False := by
      intro hMa hh_eq hr0
      let a3 := occFinA I hk (r := 2) (by omega)
      let a4 := occFinA I hk (r := 3) (by omega)
      have ha3_res : a3 ∈ M'.residents h := by
        rw [ManyToOneMatching.mem_residents]; refine congrArg some (Fin.ext ?_)
        have h3 := hhosp_val_tied a3 hk (by omega) rfl hmp
        simp only [hMa, ↓reduceIte, Nat.reduceEqDiff] at h3; omega
      have ha4_res : a4 ∈ M'.residents h := by
        rw [ManyToOneMatching.mem_residents]; refine congrArg some (Fin.ext ?_)
        have h4 := hhosp_val_tied a4 hk (by omega) rfl hmp
        simp only [hMa, ↓reduceIte, Nat.reduceEqDiff] at h4; omega
      have ha4_notX : a4 ∉ X := by
        intro ha4X
        have hpr := (hXpref a4 ha4X).2.2
        change (G.hospPref h).idxOf a < (G.hospPref h).idxOf a4 at hpr
        rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref] at hpr
        have hp_h : (csmtiToOccHRSCore I).hospPref.getD h.val [] =
            [occAgentBase I k + 3, occAgentBase I k, occAgentBase I k + 2] := by
          rw [hh_eq, show occHospBase I k = occHospBase I k + 0 from rfl,
            occ_hospPref_getD_man I hk (by omega), occManHospPrefs_of_tied I hmp]; rfl
        rw [hp_h, show a4.val = occAgentBase I k + 3 from rfl, List.idxOf_cons_self] at hpr
        omega
      have hXle : ∑ b ∈ X, G.agentSize b + G.agentSize a4 ≤ G.occupancy M' h := by
        have hsub : insert a4 X ⊆ M'.residents h := Finset.insert_subset ha4_res hXsub
        have hle := G.sum_agentSize_le_occupancy M' h hsub
        rw [Finset.sum_insert ha4_notX] at hle; omega
      have hsza : G.agentSize a = 2 := by
        rw [RawHRS.agentSize_toHRSInstance, ha_eq, hr0, occ_agentSize_getD I hk (by omega),
          occManAgentSizes_of_tied I hmp]; rfl
      have hsz4 : G.agentSize a4 = 1 := by
        rw [RawHRS.agentSize_toHRSInstance]; dsimp [a4]
        rw [occ_agentSize_getD I hk (by omega), occManAgentSizes_of_tied I hmp]; rfl
      omega
    have hblock_h2_of_Ta : (M ⟨k, hkN⟩).val = wa → h.val = occHospBase I k + 1 → r = 3 → False := by
      intro hMa hh_eq hr3
      let a2 := occFinA I hk (r := 1) (by omega)
      have ha2_res : a2 ∈ M'.residents h := by
        rw [ManyToOneMatching.mem_residents]; refine congrArg some (Fin.ext ?_)
        have h2 := hhosp_val_tied a2 hk (by omega) rfl hmp
        simp only [hMa, ↓reduceIte, Nat.one_ne_zero] at h2; omega
      have ha2_notX : a2 ∉ X := by
        intro ha2X
        have hpr := (hXpref a2 ha2X).2.2
        change (G.hospPref h).idxOf a < (G.hospPref h).idxOf a2 at hpr
        rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref] at hpr
        have hp_h : (csmtiToOccHRSCore I).hospPref.getD h.val [] =
            [occAgentBase I k + 2, occAgentBase I k + 1, occAgentBase I k + 3] := by
          rw [hh_eq, occ_hospPref_getD_man I hk (by omega), occManHospPrefs_of_tied I hmp]; rfl
        rw [hp_h, ha_eq, hr3, show a2.val = occAgentBase I k + 1 from rfl] at hpr
        have hne1 : occAgentBase I k + 2 ≠ occAgentBase I k + 3 := by omega
        have hne2 : occAgentBase I k + 1 ≠ occAgentBase I k + 3 := by omega
        have hne3 : occAgentBase I k + 2 ≠ occAgentBase I k + 1 := by omega
        simp [List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2,
          List.idxOf_cons_ne _ hne3, List.idxOf_cons_self] at hpr
      have hXle : ∑ b ∈ X, G.agentSize b + G.agentSize a2 ≤ G.occupancy M' h := by
        have hsub : insert a2 X ⊆ M'.residents h := Finset.insert_subset ha2_res hXsub
        have hle := G.sum_agentSize_le_occupancy M' h hsub
        rw [Finset.sum_insert ha2_notX] at hle; omega
      have hsza : G.agentSize a = 1 := by
        rw [RawHRS.agentSize_toHRSInstance, ha_eq, hr3, occ_agentSize_getD I hk (by omega),
          occManAgentSizes_of_tied I hmp]; rfl
      have hsz2 : G.agentSize a2 = 2 := by
        rw [RawHRS.agentSize_toHRSInstance]; dsimp [a2]
        rw [occ_agentSize_getD I hk (by omega), occManAgentSizes_of_tied I hmp]; rfl
      omega
    have hblock_h2_of_Tb : ¬ (M ⟨k, hkN⟩).val = wa → h.val = occHospBase I k + 1 → r = 1 →
        False := by
      intro hMa hh_eq hr1
      let a3 := occFinA I hk (r := 2) (by omega)
      have ha3_res : a3 ∈ M'.residents h := by
        rw [ManyToOneMatching.mem_residents]; refine congrArg some (Fin.ext ?_)
        have h3 := hhosp_val_tied a3 hk (by omega) rfl hmp
        simp only [hMa, ↓reduceIte, Nat.reduceEqDiff] at h3; omega
      have ha3_notX : a3 ∉ X := by
        intro ha3X
        have hpr := (hXpref a3 ha3X).2.2
        change (G.hospPref h).idxOf a < (G.hospPref h).idxOf a3 at hpr
        rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref] at hpr
        have hp_h : (csmtiToOccHRSCore I).hospPref.getD h.val [] =
            [occAgentBase I k + 2, occAgentBase I k + 1, occAgentBase I k + 3] := by
          rw [hh_eq, occ_hospPref_getD_man I hk (by omega), occManHospPrefs_of_tied I hmp]; rfl
        rw [hp_h, show a3.val = occAgentBase I k + 2 from rfl, List.idxOf_cons_self] at hpr
        omega
      have hXle : ∑ b ∈ X, G.agentSize b + G.agentSize a3 ≤ G.occupancy M' h := by
        have hsub : insert a3 X ⊆ M'.residents h := Finset.insert_subset ha3_res hXsub
        have hle := G.sum_agentSize_le_occupancy M' h hsub
        rw [Finset.sum_insert ha3_notX] at hle; omega
      have hsza : G.agentSize a = 2 := by
        rw [RawHRS.agentSize_toHRSInstance, ha_eq, hr1, occ_agentSize_getD I hk (by omega),
          occManAgentSizes_of_tied I hmp]; rfl
      have hsz3 : G.agentSize a3 = 1 := by
        rw [RawHRS.agentSize_toHRSInstance]; dsimp [a3]
        rw [occ_agentSize_getD I hk (by omega), occManAgentSizes_of_tied I hmp]; rfl
      omega
    have hblock_h1_of_Tb : ¬ (M ⟨k, hkN⟩).val = wa → h.val = occHospBase I k → r = 2 → False := by
      intro hMa hh_eq hr2
      let a1 := occFinA I hk (r := 0) (by omega)
      have ha1_res : a1 ∈ M'.residents h := by
        rw [ManyToOneMatching.mem_residents]; refine congrArg some (Fin.ext ?_)
        have h1 := hhosp_val_tied a1 hk (by omega) rfl hmp
        simp only [hMa, ↓reduceIte] at h1; omega
      have ha1_notX : a1 ∉ X := by
        intro ha1X
        have hpr := (hXpref a1 ha1X).2.2
        change (G.hospPref h).idxOf a < (G.hospPref h).idxOf a1 at hpr
        rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref] at hpr
        have hp_h : (csmtiToOccHRSCore I).hospPref.getD h.val [] =
            [occAgentBase I k + 3, occAgentBase I k, occAgentBase I k + 2] := by
          rw [hh_eq, show occHospBase I k = occHospBase I k + 0 from rfl,
            occ_hospPref_getD_man I hk (by omega), occManHospPrefs_of_tied I hmp]; rfl
        rw [hp_h, ha_eq, hr2, show a1.val = occAgentBase I k from rfl] at hpr
        have hne1 : occAgentBase I k + 3 ≠ occAgentBase I k + 2 := by omega
        have hne2 : occAgentBase I k ≠ occAgentBase I k + 2 := by omega
        have hne3 : occAgentBase I k + 3 ≠ occAgentBase I k := by omega
        simp [List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2,
          List.idxOf_cons_ne _ hne3, List.idxOf_cons_self] at hpr
      have hXle : ∑ b ∈ X, G.agentSize b + G.agentSize a1 ≤ G.occupancy M' h := by
        have hsub : insert a1 X ⊆ M'.residents h := Finset.insert_subset ha1_res hXsub
        have hle := G.sum_agentSize_le_occupancy M' h hsub
        rw [Finset.sum_insert ha1_notX] at hle; omega
      have hsza : G.agentSize a = 1 := by
        rw [RawHRS.agentSize_toHRSInstance, ha_eq, hr2, occ_agentSize_getD I hk (by omega),
          occManAgentSizes_of_tied I hmp]; rfl
      have hsz1 : G.agentSize a1 = 2 := by
        rw [RawHRS.agentSize_toHRSInstance, show a1.val = occAgentBase I k + 0 from rfl,
          occ_agentSize_getD I hk (by omega), occManAgentSizes_of_tied I hmp]; rfl
      omega
    have hmem_ah := (RawHRS.mem_toHRSInstance_agentPref _ _ a h).1 hacc_ah
    rw [ha_eq, occ_agentPref_getD I hk hr] at hmem_ah
    rw [occManAgentPrefs_of_tied I hmp] at hidx_lt hmem_ah
    by_cases hMa : (M ⟨k, hkN⟩).val = wa
    · simp only [hMa, ↓reduceIte] at hhv
      generalize hr_def : r = rr at hr6 hhv hidx_lt hmem_ah
      interval_cases rr <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff] at hhv hidx_lt hmem_ah
      · rw [hhv] at hidx_lt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_ah
        rcases hmem_ah with hh_eq | hh_eq | hh_eq
        · exact hblock_h1_of_Ta hMa hh_eq hr_def
        · rw [hh_eq] at hidx_lt; exact lt_irrefl _ hidx_lt
        · rw [hh_eq] at hidx_lt
          have hne1 : occHospBase I k ≠ wa := by omega
          have hne2 : occHospBase I k ≠ occHospBase I k + 2 := by omega
          have hne3 : wa ≠ occHospBase I k + 2 := by omega
          simp [List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2,
            List.idxOf_cons_ne _ hne3, List.idxOf_cons_self] at hidx_lt
      · rw [hhv, List.idxOf_cons_self] at hidx_lt; omega
      · rw [hhv, List.idxOf_cons_self] at hidx_lt; omega
      · rw [hhv] at hidx_lt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_ah
        rcases hmem_ah with hh_eq | hh_eq
        · exact hblock_h2_of_Ta hMa hh_eq hr_def
        · rw [hh_eq] at hidx_lt; exact lt_irrefl _ hidx_lt
      · rw [hhv, List.idxOf_cons_self] at hidx_lt; omega
      · rw [hhv, List.idxOf_cons_self] at hidx_lt; omega
    · simp only [hMa, ↓reduceIte] at hhv
      generalize hr_def : r = rr at hr6 hhv hidx_lt hmem_ah
      interval_cases rr <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff] at hhv hidx_lt hmem_ah
      · rw [hhv, List.idxOf_cons_self] at hidx_lt; omega
      · rw [hhv] at hidx_lt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_ah
        rcases hmem_ah with hh_eq | hh_eq | hh_eq
        · exact hblock_h2_of_Tb hMa hh_eq hr_def
        · rw [hh_eq] at hidx_lt; exact lt_irrefl _ hidx_lt
        · rw [hh_eq] at hidx_lt
          have hne1 : occHospBase I k + 1 ≠ wb := by omega
          have hne2 : occHospBase I k + 1 ≠ occHospBase I k + 3 := by omega
          have hne3 : wb ≠ occHospBase I k + 3 := by omega
          simp [List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2,
            List.idxOf_cons_ne _ hne3, List.idxOf_cons_self] at hidx_lt
      · rw [hhv] at hidx_lt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_ah
        rcases hmem_ah with hh_eq | hh_eq
        · exact hblock_h1_of_Tb hMa hh_eq hr_def
        · rw [hh_eq] at hidx_lt; exact lt_irrefl _ hidx_lt
      · rw [hhv, List.idxOf_cons_self] at hidx_lt; omega
      · rw [hhv, List.idxOf_cons_self] at hidx_lt; omega
      · rw [hhv, List.idxOf_cons_self] at hidx_lt; omega
  | strict we wf wg =>
    have hba : manBlockSize 6 2 I k = 2 := manBlockSize_of_strict 6 2 I hmp
    have hr2 : r < 2 := by omega
    have hhv := hhosp_val_strict a hk hr ha_eq hmp
    have hmem_ah := (RawHRS.mem_toHRSInstance_agentPref _ _ a h).1 hacc_ah
    rw [ha_eq, occ_agentPref_getD I hk hr] at hmem_ah
    rw [occManAgentPrefs_of_strict I hmp] at hidx_lt hmem_ah
    generalize hr_def : r = rr at hr2 hhv hidx_lt hmem_ah
    interval_cases rr <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
        Nat.one_ne_zero] at hhv hidx_lt hmem_ah
    · -- a = a_s, matched to M k (woman hospital); h must be a woman hospital strictly preferred!
      have hacc_k := hacc ⟨k, hkN⟩
      simp only [hmp, ManPref.women_strict] at hacc_k
      have hmv := hI.manPref_valid k hkN
      simp only [hmp, ManPref.women_strict, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hmv
      have hHge : I.num ≤ occHospBase I k := by rw [← hwlen]; exact occHospBase_ge_womanPref I k
      have hne_H : h.val ≠ occHospBase I k := by
        intro hEq
        rw [hhv, hEq] at hidx_lt
        have hlt3 : [we, wf, wg].idxOf (M ⟨k, hkN⟩).val < 3 :=
          List.idxOf_lt_length_of_mem hacc_k
        have hidx3 : ([we, wf, wg, occHospBase I k].idxOf (occHospBase I k)) = 3 := by
          have h1 : we ≠ occHospBase I k := by omega
          have h2 : wf ≠ occHospBase I k := by omega
          have h3 : wg ≠ occHospBase I k := by omega
          simp [List.idxOf_cons_ne _ h1, List.idxOf_cons_ne _ h2, List.idxOf_cons_ne _ h3,
            List.idxOf_cons_self]
        have hnd := hmv.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at hnd
        have hidxM : [we, wf, wg, occHospBase I k].idxOf (M ⟨k, hkN⟩).val =
            [we, wf, wg].idxOf (M ⟨k, hkN⟩).val := by
          rcases List.mem_cons.1 hacc_k with h1 | h23
          · rw [h1]; simp [List.idxOf_cons_self]
          · rcases List.mem_cons.1 h23 with h2 | h3
            · rw [h2]; simp [List.idxOf_cons_ne _ hnd.1.1, List.idxOf_cons_self]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
              rw [h3]; simp [List.idxOf_cons_ne _ hnd.1.2, List.idxOf_cons_ne _ hnd.2]
        omega
      have hw_mem : h.val ∈ [we, wf, wg] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_ah ⊢
        rcases hmem_ah with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
        · exact absurd h4 hne_H
      have hw_lt : h.val < I.num := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_mem; omega
      -- So k strictly prefers h.val over (M k).val in I!
      have hk_pref : (I.manPref.getD k default).StrictPrefers h.val (M ⟨k, hkN⟩).val := by
        rw [hmp]
        refine ⟨hw_mem, hacc_k, ?_⟩
        rw [hhv] at hidx_lt
        have hpref_eq : ∀ u ∈ [we, wf, wg],
            [we, wf, wg, occHospBase I k].idxOf u = [we, wf, wg].idxOf u := by
          intro u hu
          have hnd := hmv.1
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true] at hnd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · simp [List.idxOf_cons_self]
          · simp [List.idxOf_cons_ne _ hnd.1.1, List.idxOf_cons_self]
          · simp [List.idxOf_cons_ne _ hnd.1.2, List.idxOf_cons_ne _ hnd.2]
        rwa [hpref_eq h.val hw_mem, hpref_eq (M ⟨k, hkN⟩).val hacc_k] at hidx_lt
      -- In M, woman h.val is matched to some man m'; its agent a' ∈ M'.residents h has size 2!
      obtain ⟨m', hm'⟩ := hbij.2 ⟨h.val, hw_lt⟩
      have hm'_acc : m'.val ∈ I.womanPref.getD h.val [] :=
        (hI.mutual_accept m'.val m'.isLt h.val hw_lt).1 (by have := hacc m'; rwa [hm'] at this)
      have ha'_lt : manAgentForWoman 6 2 I h.val m'.val < (csmtiToOccHRSCore I).numAgents := by
        have hlt := womanHospPref_lt 6 2 (by decide) (by decide) I hI hw_lt
          (by rw [womanHospPref_eq_map, List.mem_map]; exact ⟨m'.val, hm'_acc, rfl⟩)
        rw [csmtiToOccHRSCore_numAgents, hmlen]; exact hlt
      let a' : Fin (csmtiToOccHRSCore I).numAgents := ⟨manAgentForWoman 6 2 I h.val m'.val, ha'_lt⟩
      have ha'_res : a' ∈ M'.residents h := by
        rw [ManyToOneMatching.mem_residents]
        exact congrArg some (Fin.ext ((hwoman_eq a' ⟨h.val, hw_lt⟩).2 ⟨m', hm', rfl⟩))
      -- Since s(a) = 2, s(a') = 2, and q(h) = 2, we MUST have a' ∈ X!
      have hsza : G.agentSize a = 2 := by
        rw [RawHRS.agentSize_toHRSInstance, ha_eq, hr_def, occ_agentSize_getD I hk (by omega),
          occManAgentSizes_of_strict I hmp]; rfl
      have hsza' : G.agentSize a' = 2 := by
        rw [RawHRS.agentSize_toHRSInstance]
        have hm'_lt : m'.val < I.manPref.length := by omega
        dsimp [a']
        cases hmp' : I.manPref.getD m'.val default with
        | strict _ _ _ =>
          rw [manAgentForWoman_of_strict _ _ _ hmp', ← occAgentBase_eq_offset,
            show occAgentBase I m'.val = occAgentBase I m'.val + 0 from rfl,
            occ_agentSize_getD I hm'_lt (by rw [manBlockSize_of_strict _ _ _ hmp']; decide),
            occManAgentSizes_of_strict I hmp']; rfl
        | tied wa' wb' =>
          by_cases hwa' : h.val = wa'
          · rw [manAgentForWoman_of_tied_left _ _ _ hmp' hwa', ← occAgentBase_eq_offset,
              show occAgentBase I m'.val = occAgentBase I m'.val + 0 from rfl,
              occ_agentSize_getD I hm'_lt (by rw [manBlockSize_of_tied _ _ _ hmp']; decide),
              occManAgentSizes_of_tied I hmp']; rfl
          · rw [manAgentForWoman_of_tied_right _ _ _ hmp' hwa', ← occAgentBase_eq_offset,
              occ_agentSize_getD I hm'_lt (r := 1)
                (by rw [manBlockSize_of_tied _ _ _ hmp']; decide),
              occManAgentSizes_of_tied I hmp']; rfl
      have ha'_inX : a' ∈ X := by
        by_contra hnotX
        have hsub : insert a' X ⊆ M'.residents h := Finset.insert_subset ha'_res hXsub
        have hle := G.sum_agentSize_le_occupancy M' h hsub
        rw [Finset.sum_insert hnotX] at hle
        omega
      -- Therefore h prefers a over a', meaning woman h.val prefers k over m' in I!
      have hh_pref := (hXpref a' ha'_inX).2.2
      change (G.hospPref h).idxOf a < (G.hospPref h).idxOf a' at hh_pref
      rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref,
        occ_hospPref_getD_woman I (by omega)] at hh_pref
      have hk_in_w : k ∈ I.womanPref.getD h.val [] :=
        (hI.mutual_accept k hkN h.val hw_lt).1 (by rw [hmp]; exact hw_mem)
      have ha_is : a.val = manAgentForWoman 6 2 I h.val k := by
        rw [manAgentForWoman_of_strict _ _ _ hmp, ← occAgentBase_eq_offset, ha_eq, hr_def]; simp
      have hinj_w : ∀ x ∈ I.womanPref.getD h.val [], ∀ y ∈ I.womanPref.getD h.val [],
          manAgentForWoman 6 2 I h.val x = manAgentForWoman 6 2 I h.val y → x = y := by
        intro x hx y hy heq
        exact manAgentForWoman_inj 6 2 (by decide) (by decide) I h.val
          (by rw [hmlen]; exact (hI.womanPref_valid h.val hw_lt).2.2 x hx)
          (by rw [hmlen]; exact (hI.womanPref_valid h.val hw_lt).2.2 y hy) heq
      rw [ha_is, show a'.val = manAgentForWoman 6 2 I h.val m'.val from rfl, womanHospPref_eq_map,
        idxOf_map_inj hinj_w hk_in_w, idxOf_map_inj hinj_w hm'_acc] at hh_pref
      exact hstab ⟨k, hkN⟩ ⟨h.val, hw_lt⟩ (by rw [hmp]; exact hw_mem) hk_pref m' hm'
        ⟨hk_in_w, hm'_acc, hh_pref⟩
    · rw [hhv, List.idxOf_cons_self] at hidx_lt; omega

/-- **Lemma (`lem:wsm:GtoI`, `main.tex:460`)**: If the Section 3 reduced HRS instance `G` admits
an $\mathcal{A}$-perfect occupancy-stable matching `M'`, then `I` admits a complete stable
matching `M`. -/
theorem lem_wsm_GtoI (I : RawCSMTI) (hI : I.IsValid)
    (hG : ∃ M' : HRSMatching (csmtiToOccHRSCore I).numAgents (csmtiToOccHRSCore I).numHospitals,
      ((csmtiToOccHRSCore I).toHRSInstance (csmtiToOccHRSCore_isValid I hI)).IsOccupancyStable M' ∧
      HRSInstance.IsAgentPerfect M') :
    I.HasCompleteStableMatching := by
  classical
  set G := (csmtiToOccHRSCore I).toHRSInstance (csmtiToOccHRSCore_isValid I hI)
  obtain ⟨M', hM', hperf⟩ := hG
  have hmlen : I.manPref.length = I.num := hI.manPref_length
  have hwlen : I.womanPref.length = I.num := hI.womanPref_length
  have hnotLast := lem_aj1_aj2_notLastChoice I hI hM' hperf
  -- For every man m : Fin I.num, extract his unique acceptable woman w < I.num matched in M'
  have hman_woman : ∀ m : Fin I.num, ∃ w : Fin I.num,
      w.val ∈ (I.manPref.getD m.val default).women ∧
      ∃ (ha : manAgentForWoman 6 2 I w.val m.val < (csmtiToOccHRSCore I).numAgents),
        M'.hospital ⟨manAgentForWoman 6 2 I w.val m.val, ha⟩ =
          some (occFinW I (by rw [hwlen]; exact w.isLt)) := by
    intro m
    have hm' : m.val < I.manPref.length := by omega
    have hmv := hI.manPref_valid m.val m.isLt
    cases hmp : I.manPref.getD m.val default with
    | tied wa wb =>
      simp only [hmp, ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hmv
      have hba : manBlockSize 6 2 I m.val = 6 := manBlockSize_of_tied 6 2 I hmp
      have hbh : manBlockSize 4 1 I m.val = 4 := manBlockSize_of_tied 4 1 I hmp
      let a1 := occFinA I hm' (r := 0) (by omega)
      let a2 := occFinA I hm' (r := 1) (by omega)
      have hfc := lem_aj1_aj2_firstChoice I hI m.isLt hmp hM' hperf
      obtain ⟨hnl1, hnl2⟩ := hnotLast.1 m.isLt hmp
      rcases hfc with ⟨_, ha2_ne⟩ | ⟨ha1_ne, _⟩
      · -- a2 is matched to neither h_j^2 nor h_{j,α}^2, so M'.hospital a2 = some wb!
        obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 (hperf a2)
        have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ a2 h).1 (hM'.1.1 a2 h hh)
        have hp : (csmtiToOccHRSCore I).agentPref.getD a2.val [] =
            [occHospBase I m.val + 1, wb, occHospBase I m.val + 3] := by
          dsimp [a2]; rw [occ_agentPref_getD I hm' (by omega), occManAgentPrefs_of_tied I hmp]; rfl
        rw [hp] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        have hwb : h = occFinW I (w := wb) (by omega) := by
          rcases hmem with h1 | h2 | h3
          · have h1' : h = occFinH I hm' (r := 1) (by omega) := Fin.ext h1
            exact absurd (h1' ▸ hh) ha2_ne
          · exact Fin.ext h2
          · have h3' : h = occFinH I hm' (r := 3) (by omega) := Fin.ext h3
            exact absurd (h3' ▸ hh) hnl2
        have hne : wb ≠ wa := by omega
        have hma : manAgentForWoman 6 2 I wb m.val = a2.val := by
          rw [manAgentForWoman_of_tied_right _ _ _ hmp hne, ← occAgentBase_eq_offset]; rfl
        refine ⟨⟨wb, hmv.2.1.2⟩, by simp, by rw [hma]; exact a2.isLt, ?_⟩
        have hfin : (⟨manAgentForWoman 6 2 I wb m.val, by rw [hma]; exact a2.isLt⟩ :
            Fin (csmtiToOccHRSCore I).numAgents) = a2 := Fin.ext hma
        rw [hfin, hh, hwb]
      · -- a1 is matched to neither h_j^1 nor h_{j,α}^1, so M'.hospital a1 = some wa!
        obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 (hperf a1)
        have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ a1 h).1 (hM'.1.1 a1 h hh)
        have hp : (csmtiToOccHRSCore I).agentPref.getD a1.val [] =
            [occHospBase I m.val, wa, occHospBase I m.val + 2] := by
          rw [show a1.val = occAgentBase I m.val + 0 from rfl, occ_agentPref_getD I hm' (by omega),
            occManAgentPrefs_of_tied I hmp]; rfl
        rw [hp] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        have hwa : h = occFinW I (w := wa) (by omega) := by
          rcases hmem with h1 | h2 | h3
          · have h1' : h = occFinH I hm' (r := 0) (by omega) := Fin.ext h1
            exact absurd (h1' ▸ hh) ha1_ne
          · exact Fin.ext h2
          · have h3' : h = occFinH I hm' (r := 2) (by omega) := Fin.ext h3
            exact absurd (h3' ▸ hh) hnl1
        have hma : manAgentForWoman 6 2 I wa m.val = a1.val := by
          rw [manAgentForWoman_of_tied_left _ _ _ hmp rfl, ← occAgentBase_eq_offset]; rfl
        refine ⟨⟨wa, hmv.2.1.1⟩, by simp, by rw [hma]; exact a1.isLt, ?_⟩
        have hfin : (⟨manAgentForWoman 6 2 I wa m.val, by rw [hma]; exact a1.isLt⟩ :
            Fin (csmtiToOccHRSCore I).numAgents) = a1 := Fin.ext hma
        rw [hfin, hh, hwa]
    | strict we wf wg =>
      simp only [hmp, ManPref.women_strict, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hmv
      have hba : manBlockSize 6 2 I m.val = 2 := manBlockSize_of_strict 6 2 I hmp
      have hbh : manBlockSize 4 1 I m.val = 1 := manBlockSize_of_strict 4 1 I hmp
      let as0 := occFinA I hm' (r := 0) (by omega)
      have hnl := hnotLast.2 m.isLt hmp
      obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 (hperf as0)
      have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ as0 h).1 (hM'.1.1 as0 h hh)
      have hp : (csmtiToOccHRSCore I).agentPref.getD as0.val [] =
          [we, wf, wg, occHospBase I m.val] := by
        rw [show as0.val = occAgentBase I m.val + 0 from rfl, occ_agentPref_getD I hm' (by omega),
          occManAgentPrefs_of_strict I hmp]; rfl
      rw [hp] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hw_mem : h.val ∈ [we, wf, wg] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hmem with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
        · have h4' : h = occFinH I hm' (r := 0) (by omega) := Fin.ext h4
          exact absurd (h4' ▸ hh) hnl
      have hw_lt : h.val < I.num := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_mem; omega
      have hma : manAgentForWoman 6 2 I h.val m.val = as0.val := by
        rw [manAgentForWoman_of_strict _ _ _ hmp, ← occAgentBase_eq_offset]; rfl
      refine ⟨⟨h.val, hw_lt⟩, hw_mem, by rw [hma]; exact as0.isLt, ?_⟩
      have hfin : (⟨manAgentForWoman 6 2 I h.val m.val, by rw [hma]; exact as0.isLt⟩ :
          Fin (csmtiToOccHRSCore I).numAgents) = as0 := Fin.ext hma
      rw [hfin, hh]; congr 1
  choose M hM_spec using hman_woman
  -- Every agent representing a man at a woman hospital has size 2
  have hsz_manAgent : ∀ (w m : Fin I.num) (ha : manAgentForWoman 6 2 I w.val m.val <
      (csmtiToOccHRSCore I).numAgents),
      G.agentSize ⟨manAgentForWoman 6 2 I w.val m.val, ha⟩ = 2 := by
    intro w m ha
    rw [RawHRS.agentSize_toHRSInstance]
    have hm' : m.val < I.manPref.length := by omega
    dsimp only
    cases hmp : I.manPref.getD m.val default with
    | strict _ _ _ =>
      rw [manAgentForWoman_of_strict _ _ _ hmp, ← occAgentBase_eq_offset,
        show occAgentBase I m.val = occAgentBase I m.val + 0 from rfl,
        occ_agentSize_getD I hm' (by rw [manBlockSize_of_strict _ _ _ hmp]; decide),
        occManAgentSizes_of_strict I hmp]; rfl
    | tied wa wb =>
      by_cases hwa : w.val = wa
      · rw [manAgentForWoman_of_tied_left _ _ _ hmp hwa, ← occAgentBase_eq_offset,
          show occAgentBase I m.val = occAgentBase I m.val + 0 from rfl,
          occ_agentSize_getD I hm' (by rw [manBlockSize_of_tied _ _ _ hmp]; decide),
          occManAgentSizes_of_tied I hmp]; rfl
      · rw [manAgentForWoman_of_tied_right _ _ _ hmp hwa, ← occAgentBase_eq_offset,
          occ_agentSize_getD I hm' (r := 1) (by rw [manBlockSize_of_tied _ _ _ hmp]; decide),
          occManAgentSizes_of_tied I hmp]; rfl
  -- Injectivity (hence bijectivity) of M: two men matched to same w give occupancy ≥ 4 > 2!
  have hinj : Function.Injective M := by
    intro m₁ m₂ heq
    by_contra hne
    obtain ⟨_, ha₁, hM₁⟩ := hM_spec m₁
    obtain ⟨_, ha₂, hM₂⟩ := hM_spec m₂
    generalize hw_eq : M m₁ = w₁ at ha₁ hM₁ heq
    subst heq
    have hneA : (⟨manAgentForWoman 6 2 I (M m₂).val m₁.val, ha₁⟩ :
        Fin (csmtiToOccHRSCore I).numAgents) ≠
        ⟨manAgentForWoman 6 2 I (M m₂).val m₂.val, ha₂⟩ := by
      intro hEq
      have hv := congrArg Fin.val hEq
      exact hne (Fin.ext (manAgentForWoman_inj 6 2 (by decide) (by decide) I (M m₂).val
        (by omega) (by omega) hv))
    have hle := sum_pair_le_occupancy (G := G) hneA hM₁ hM₂
    have hs1 := hsz_manAgent (M m₂) m₁ ha₁
    have hs2 := hsz_manAgent (M m₂) m₂ ha₂
    have hcap := hM'.1.2 (occFinW I (by rw [hwlen]; exact (M m₂).isLt))
    have hq : G.hospCap (occFinW I (by rw [hwlen]; exact (M m₂).isLt)) = 2 := by
      rw [RawHRS.hospCap_toHRSInstance]
      exact occ_hospCap_getD I (occFinW I (by rw [hwlen]; exact (M m₂).isLt)).isLt
    omega
  refine ⟨M, Finite.injective_iff_bijective.1 hinj, fun m => (hM_spec m).1, ?_⟩
  -- Stability of M: only strict men can block, and any blocking pair (s, w) blocks M' in G!
  intro s w hw_acc hs_pref m' hm' hw_pref
  cases hmp : I.manPref.getD s.val default with
  | tied _ _ => rw [hmp] at hs_pref; exact hs_pref
  | strict we wf wg =>
    have hs' : s.val < I.manPref.length := by omega
    have hba : manBlockSize 6 2 I s.val = 2 := manBlockSize_of_strict 6 2 I hmp
    let as0 := occFinA I hs' (r := 0) (by omega)
    let hwH := occFinW I (by rw [hwlen]; exact w.isLt)
    obtain ⟨hMs_acc, ha_s, hM'_s⟩ := hM_spec s
    obtain ⟨hm'_acc, ha_m', hM'_m'⟩ := hM_spec m'
    have has0_eq : (⟨manAgentForWoman 6 2 I (M s).val s.val, ha_s⟩ :
        Fin (csmtiToOccHRSCore I).numAgents) = as0 :=
      Fin.ext (by
        change manAgentForWoman 6 2 I (M s).val s.val = as0.val
        rw [manAgentForWoman_of_strict _ _ _ hmp, ← occAgentBase_eq_offset]; rfl)
    rw [has0_eq] at hM'_s
    have ha_m'' : manAgentForWoman 6 2 I w.val m'.val < (csmtiToOccHRSCore I).numAgents := by
      rw [← hm']; exact ha_m'
    let am' : Fin (csmtiToOccHRSCore I).numAgents :=
      ⟨manAgentForWoman 6 2 I w.val m'.val, ha_m''⟩
    have hM'_m'' : M'.hospital am' = some hwH := by
      have heq_a : am' = ⟨manAgentForWoman 6 2 I (M m').val m'.val, ha_m'⟩ :=
        Fin.ext (by simp [am', hm'])
      have heq_h : hwH = occFinW I (by rw [hwlen]; exact (M m').isLt) :=
        Fin.ext (by simp [hwH, hm'])
      rw [heq_a, heq_h]; exact hM'_m'
    -- Every resident at hwH has size 2 and q(hwH) = 2, so M'.residents hwH = {am'}
    have hres_w : M'.residents hwH = {am'} := by
      ext x
      simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hne
        have hle := sum_pair_le_occupancy (G := G) hne hx hM'_m''
        have hsz_x : G.agentSize x = 2 := by
          have hmem := (RawHRS.mem_toHRSInstance_hospPref _ _ hwH x).1
            (G.mem_hospPref_of_isMatching hM'.1 hx)
          rw [show hwH.val = w.val from rfl, occ_hospPref_getD_woman I (by omega),
            womanHospPref_eq_map, List.mem_map] at hmem
          rcases hmem with ⟨u, hu, hux⟩
          have hu_lt : u < I.num := (hI.womanPref_valid w.val w.isLt).2.2 u hu
          have hx_eq : x = ⟨manAgentForWoman 6 2 I w.val u, by rw [hux]; exact x.isLt⟩ :=
            Fin.ext hux.symm
          rw [hx_eq]
          exact hsz_manAgent w ⟨u, hu_lt⟩ _
        have hsz_m' : G.agentSize am' = 2 := hsz_manAgent w m' ha_m''
        have hcap := hM'.1.2 hwH
        have hq : G.hospCap hwH = 2 := by
          rw [RawHRS.hospCap_toHRSInstance]; exact occ_hospCap_getD I hwH.isLt
        omega
      · rintro rfl; exact hM'_m''
    -- Show as0 prefers hwH over M'.hospital as0
    have hapref : G.AgentPrefers as0 hwH (M'.hospital as0) := by
      rw [hM'_s, G.agentPrefers_iff]
      have hp : (csmtiToOccHRSCore I).agentPref.getD as0.val [] =
          [we, wf, wg, occHospBase I s.val] := by
        rw [show as0.val = occAgentBase I s.val + 0 from rfl, occ_agentPref_getD I hs' (by omega),
          occManAgentPrefs_of_strict I hmp]; rfl
      rw [hmp] at hs_pref
      rcases hs_pref with ⟨hw3, hMs3, hidx3⟩
      have hnd := (hI.manPref_valid s.val s.isLt).1
      rw [hmp] at hnd
      simp only [ManPref.women_strict, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd
      have hpref_eq : ∀ u ∈ [we, wf, wg],
          [we, wf, wg, occHospBase I s.val].idxOf u = [we, wf, wg].idxOf u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · simp [List.idxOf_cons_self]
        · simp [List.idxOf_cons_ne _ hnd.1.1, List.idxOf_cons_self]
        · simp [List.idxOf_cons_ne _ hnd.1.2, List.idxOf_cons_ne _ hnd.2]
      refine ⟨(RawHRS.mem_toHRSInstance_agentPref _ _ as0 hwH).2
        (by rw [hp]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw3 ⊢; tauto), ?_⟩
      change (G.agentPref as0).idxOf hwH < (G.agentPref as0).idxOf (occFinW I _)
      rw [RawHRS.idxOf_toHRSInstance_agentPref, RawHRS.idxOf_toHRSInstance_agentPref, hp]
      change [we, wf, wg, occHospBase I s.val].idxOf w.val <
        [we, wf, wg, occHospBase I s.val].idxOf (M s).val
      rwa [hpref_eq w.val hw3, hpref_eq (M s).val hMs3]
    -- Show hwH prefers as0 over am'
    have hhpref : G.HospPrefers hwH as0 am' := by
      rcases hw_pref with ⟨hs_in, hm'_in, hidxw⟩
      have hinj_w : ∀ x ∈ I.womanPref.getD w.val [], ∀ y ∈ I.womanPref.getD w.val [],
          manAgentForWoman 6 2 I w.val x = manAgentForWoman 6 2 I w.val y → x = y := by
        intro x hx y hy heq
        exact manAgentForWoman_inj 6 2 (by decide) (by decide) I w.val
          (by rw [hmlen]; exact (hI.womanPref_valid w.val w.isLt).2.2 x hx)
          (by rw [hmlen]; exact (hI.womanPref_valid w.val w.isLt).2.2 y hy) heq
      have has0_val : as0.val = manAgentForWoman 6 2 I w.val s.val := by
        rw [manAgentForWoman_of_strict _ _ _ hmp, ← occAgentBase_eq_offset]; rfl
      refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ hwH as0).2
          (by rw [show hwH.val = w.val from rfl, occ_hospPref_getD_woman I (by omega),
                womanHospPref_eq_map, List.mem_map]; exact ⟨s.val, hs_in, has0_val.symm⟩),
        (RawHRS.mem_toHRSInstance_hospPref _ _ hwH am').2
          (by rw [show hwH.val = w.val from rfl, occ_hospPref_getD_woman I (by omega),
                womanHospPref_eq_map, List.mem_map]; exact ⟨m'.val, hm'_in, rfl⟩), ?_⟩
      change (G.hospPref hwH).idxOf as0 < (G.hospPref hwH).idxOf am'
      rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref,
        show hwH.val = w.val from rfl, occ_hospPref_getD_woman I (by omega), womanHospPref_eq_map,
        has0_val, show am'.val = manAgentForWoman 6 2 I w.val m'.val from rfl,
        idxOf_map_inj hinj_w hs_in, idxOf_map_inj hinj_w hm'_in]
      exact hidxw
    -- Thus (as0, hwH) occupancy-blocks M' via X = {am'}!
    have hsz_as0 : G.agentSize as0 = 2 := by
      rw [← has0_eq]; exact hsz_manAgent (M s) s ha_s
    have hsz_am' : G.agentSize am' = 2 := hsz_manAgent w m' ha_m''
    have hq : G.hospCap hwH = 2 := by
      rw [RawHRS.hospCap_toHRSInstance]; exact occ_hospCap_getD I hwH.isLt
    exact hM'.2 as0 hwH (G.isOccupancyBlockingPair_of_prefers hapref {am'}
      (by rw [hres_w]) (fun b hb => by rwa [Finset.mem_singleton.1 hb])
      (by rw [G.occupancy_of_residents_singleton hres_w, Finset.sum_singleton, hsz_as0, hsz_am',
        hq])
      (by simp [hsz_as0, hsz_am']))

/-- Exact membership equivalence for the total Section 3 reduction `csmtiToOccHRS`. -/
theorem csmtiToOccHRS_mem_iff (I : RawCSMTI) :
    I ∈ CSMTILanguage ↔ csmtiToOccHRS I ∈ BoundedAgentPerfectOccStableHRS := by
  by_cases hsyn : csmtiSyntaxCheck I = true
  · have hI : I.IsValid := (csmtiSyntaxCheck_iff I).1 hsyn
    rw [csmtiToOccHRS_of_check hsyn]
    rw [mem_csmtiLanguage_iff, mem_boundedAgentPerfectOccStableHRS_iff]
    simp only [hI, true_and]
    exact ⟨fun h => ⟨csmtiToOccHRSCore_isValid I hI, csmtiToOccHRSCore_isBounded24 I hI,
        lem_wsm_ItoG I hI h⟩,
      fun ⟨_, _, h⟩ => lem_wsm_GtoI I hI h⟩
  · have hfalse : csmtiSyntaxCheck I = false := Bool.eq_false_iff.2 hsyn
    have hnot : ¬ I.IsValid := fun h => hsyn ((csmtiSyntaxCheck_iff I).2 h)
    rw [csmtiToOccHRS_of_not_check hfalse, mem_csmtiLanguage_iff]
    simp only [hnot, false_and, false_iff]
    exact occNoInstance_not_mem

/-- **Section 3 NP-hardness (`main.tex:309`)**: Deciding whether a bounded HRS instance (`s ≤ 2`,
`q ≤ 2`, preference list lengths `≤ 4`) admits an $\mathcal{A}$-perfect occupancy-stable matching
is NP-hard under `encRawHRS`. -/
theorem boundedAgentPerfectOccStableHRS_npHard :
    NPHard encRawHRS BoundedAgentPerfectOccStableHRS :=
  csmti_npHard.trans ⟨csmtiToOccHRS, computableInPolyTime_csmtiToOccHRS, csmtiToOccHRS_mem_iff⟩

private theorem sum_agentSize_toHRSInstance (x : RawHRS) (hx : x.IsValid) :
    ∑ a : Fin x.numAgents, (x.toHRSInstance hx).agentSize a = x.agentSize.sum := by
  have hlen : x.agentSize.length = x.numAgents := hx.agentSize_length
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, RawHRS.agentSize_toHRSInstance]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

/-- **Theorem 4 (`thm:occ_stable_hardness`, `main.tex:204-206`, Section 3)**: Computing a
maximum-size (maximum total occupancy) occupancy-stable matching is NP-hard even when every agent
size and hospital capacity is at most `2` and every preference list has length at most `4`. -/
theorem theorem_occ_stable_hardness :
    NPHard (encPair encRawHRS encNat) BoundedMaxOccStableHRS := by
  refine boundedAgentPerfectOccStableHRS_npHard.trans
    ⟨fun x => (x, x.agentSize.sum), ?_, ?_⟩
  · exact ComputableInPolyTime.id'.prod
      (ComputableInPolyTime.binary_sum.comp computableInPolyTime_rawHRS_agentSize)
  · intro x
    rw [mem_boundedAgentPerfectOccStableHRS_iff, mem_boundedMaxOccStableHRS_iff]
    constructor
    · rintro ⟨hx, hb, M, hM, hperf⟩
      refine ⟨hx, hb, M, hM, ?_⟩
      dsimp only
      rw [← sum_agentSize_toHRSInstance x hx]
      exact le_of_eq ((HRSInstance.isAgentPerfect_iff_totalOccupancy_eq _ M).1 hperf).symm
    · rintro ⟨hx, hb, M, hM, hge⟩
      refine ⟨hx, hb, M, hM, ?_⟩
      dsimp only at hge
      rw [HRSInstance.isAgentPerfect_iff_totalOccupancy_eq (x.toHRSInstance hx)]
      have hle := (x.toHRSInstance hx).totalOccupancy_le_sum_agentSize M
      rw [← sum_agentSize_toHRSInstance x hx] at hge
      omega

end Papers.arxiv_2506_03638
