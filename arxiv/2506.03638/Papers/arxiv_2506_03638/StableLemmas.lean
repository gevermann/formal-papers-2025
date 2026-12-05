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

public import Papers.arxiv_2506_03638.StableReduction

/-!
# Section 4 Structural Lemmas for Non-Unit Degree-1 Stable HRS Hardness

This module proves all structural lemmas and corollaries of Section 4 (`main.tex:607-662`) for the
reduced HRS instance `csmtiToStableHRSCore I`:

* `lem_reducXpq` (`lem:reducXpq`): for a tied man `m_j` and `k ∈ {1, 2}`, every stable matching `N`
  avoids `(a_j^k, p_{j,1}^k)` and matches `a_j^k`.
* `lem_j_to_s` (`lem:j->s`): for a strict man `m_s`, every stable matching `N` avoids
  `(a_s, p_{s,1})` and matches `a_s`.
* `cor_proxy_edges` (Corollary at `main.tex:632`): every stable matching `N` contains the proxy
  edge sets `S_j^1`, `S_j^2`, and `S_s` (`eqn:tied12`, `eqn:strict`).
* `lem_reducXTj` (`lem:reducXTj`): for a tied man `m_j`, every stable matching `N` satisfies
  `T_j^a ⊆ N ∨ T_j^b ⊆ N`.
* `cor_reducXTj` (`cor:reducXTj`): exactly one of `{a_j^1, a_j^2}` is matched to its respective
  second-choice (woman) hospital in `N`.

## Main definitions

* `Papers.arxiv_2506_03638.stFinA`, `stFinH`, `stFinW`: typed `Fin` indices into the Section 4
  reduced HRS instance.

## Main results

* `Papers.arxiv_2506_03638.lem_reducXpq`, `lem_j_to_s`, `cor_proxy_edges`, `lem_reducXTj`,
  `cor_reducXTj`.
-/

public section

namespace Papers.arxiv_2506_03638

open Cslib.Algorithms.Lean.StableMatching

/-! ### `Fin` Indexing Helpers for the Section 4 Reduced Instance -/

/-- Agent index `stAgentBase I k + r` inside `Fin (csmtiToStableHRSCore I).numAgents`. -/
@[expose] def stFinA (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 12 4 I k) : Fin (csmtiToStableHRSCore I).numAgents :=
  ⟨stAgentBase I k + r, stAgentBase_add_lt I hk hr⟩

/-- Man-gadget hospital index `stHospBase I k + r` inside
`Fin (csmtiToStableHRSCore I).numHospitals`. -/
@[expose] def stFinH (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 8 3 I k) : Fin (csmtiToStableHRSCore I).numHospitals :=
  ⟨stHospBase I k + r, stHospBase_add_lt I hk hr⟩

/-- Woman hospital index `w` inside `Fin (csmtiToStableHRSCore I).numHospitals`. -/
@[expose] def stFinW (I : RawCSMTI) {w : ℕ} (hw : w < I.womanPref.length) :
    Fin (csmtiToStableHRSCore I).numHospitals :=
  ⟨w, by rw [csmtiToStableHRSCore_numHospitals]; omega⟩

/-- Value of `stFinA`. -/
@[simp] theorem stFinA_val (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 12 4 I k) : (stFinA I hk hr).val = stAgentBase I k + r := rfl

/-- Value of `stFinH`. -/
@[simp] theorem stFinH_val (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 8 3 I k) : (stFinH I hk hr).val = stHospBase I k + r := rfl

/-- Value of `stFinW`. -/
@[simp] theorem stFinW_val (I : RawCSMTI) {w : ℕ} (hw : w < I.womanPref.length) :
    (stFinW I hw).val = w := rfl

private theorem fin_val_ne {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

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

private theorem first_choice_agentPrefers {m n : ℕ} {G : HRSInstance m n} {a : Fin m} {h : Fin n}
    {o : Option (Fin n)} (hfirst : (G.agentPref a).idxOf h = 0) (hmem : h ∈ G.agentPref a)
    (hne : o ≠ some h) : G.AgentPrefers a h o := by
  rw [G.agentPrefers_iff]
  refine ⟨hmem, ?_⟩
  cases o with
  | none => trivial
  | some h' =>
    rw [hfirst]
    by_contra hnot
    have hz : (G.agentPref a).idxOf h' = 0 := by omega
    by_cases hm' : h' ∈ G.agentPref a
    · exact hne (congrArg some ((List.idxOf_inj hm').1 (hz.trans hfirst.symm)))
    · have hlen := List.idxOf_eq_length hm'
      have hpos : 0 < (G.agentPref a).length := List.length_pos_of_mem hmem
      omega

/-! ### Shared Proxy Subgadget Forcing Lemma -/

/-- Core forcing lemma for the 3-agent / 3-hospital proxy subgadget `(a, q1, q2, q3; p1, p2, p3)`
used in `lem:reducXpq`, `lem:j->s`, and the proxy-edge corollary (`main.tex:614-635`). -/
private theorem proxy_gadget_forces {m n : ℕ} {G : HRSInstance m n} {N : HRSMatching m n}
    (hN : G.IsStable N) {a q1 q2 q3 : Fin m} {p1 p2 p3 : Fin n}
    (hsz_a : G.agentSize a = 1) (hsz_q1 : G.agentSize q1 = 1)
    (hsz_q2 : G.agentSize q2 = 1) (hsz_q3 : G.agentSize q3 = 3)
    (hq_p1 : G.hospCap p1 = 1) (hq_p2 : G.hospCap p2 = 1) (hq_p3 : G.hospCap p3 = 3)
    (hne_aq1 : a ≠ q1) (hne_q12 : q1 ≠ q2) (hne_q13 : q1 ≠ q3) (hne_q23 : q2 ≠ q3)
    (hne_p12 : p1 ≠ p2) (hne_p13 : p1 ≠ p3) (hne_p23 : p2 ≠ p3)
    (ha_p1 : p1 ∈ G.agentPref a)
    (hq1_mem : ∀ h, h ∈ G.agentPref q1 ↔ h = p1 ∨ h = p2 ∨ h = p3)
    (hq1_idx : (G.agentPref q1).idxOf p1 = 0 ∧ (G.agentPref q1).idxOf p2 = 1 ∧
      (G.agentPref q1).idxOf p3 = 2)
    (hq2_mem : ∀ h, h ∈ G.agentPref q2 ↔ h = p3 ∨ h = p2)
    (hq2_idx : (G.agentPref q2).idxOf p3 = 0 ∧ (G.agentPref q2).idxOf p2 = 1)
    (hq3_mem : ∀ h, h ∈ G.agentPref q3 ↔ h = p3)
    (hp1_mem : ∀ x, x ∈ G.hospPref p1 ↔ x = a ∨ x = q1)
    (hp1_idx : (G.hospPref p1).idxOf a = 0 ∧ (G.hospPref p1).idxOf q1 = 1)
    (hp2_mem : ∀ x, x ∈ G.hospPref p2 ↔ x = q2 ∨ x = q1)
    (hp2_idx : (G.hospPref p2).idxOf q2 = 0 ∧ (G.hospPref p2).idxOf q1 = 1)
    (hp3_mem : ∀ x, x ∈ G.hospPref p3 ↔ x = q1 ∨ x = q3 ∨ x = q2)
    (hp3_idx : (G.hospPref p3).idxOf q1 = 0 ∧ (G.hospPref p3).idxOf q3 = 1 ∧
      (G.hospPref p3).idxOf q2 = 2) :
    N.hospital a ≠ some p1 ∧ (N.hospital a).isSome ∧
    N.hospital q1 = some p1 ∧ N.hospital q2 = some p2 ∧ N.hospital q3 = some p3 := by
  -- Helper: if N.hospital q3 ≠ some p3 then N.hospital q3 = none
  have hq3_none_of : N.hospital q3 ≠ some p3 → N.hospital q3 = none := by
    intro hne
    cases h : N.hospital q3 with
    | none => rfl
    | some h' => exact absurd ((hq3_mem h').1 (hN.1.1 q3 h' h) ▸ h) hne
  -- Step 1: N.hospital a ≠ some p1
  have ha_ne : N.hospital a ≠ some p1 := by
    intro ha1
    have hq1_ne1 : N.hospital q1 ≠ some p1 := by
      intro h1
      have hle := sum_pair_le_occupancy (G := G) hne_aq1 ha1 h1
      have hcap := hN.1.2 p1; omega
    by_cases hq3_3 : N.hospital q3 = some p3
    · have hq1_ne3 : N.hospital q1 ≠ some p3 := by
        intro h1
        have hle := sum_pair_le_occupancy (G := G) hne_q13 h1 hq3_3
        have hcap := hN.1.2 p3; omega
      have hq2_ne3 : N.hospital q2 ≠ some p3 := by
        intro h2
        have hle := sum_pair_le_occupancy (G := G) hne_q23 h2 hq3_3
        have hcap := hN.1.2 p3; omega
      have hres3 : N.residents p3 = {q3} := by
        ext x; simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton]
        constructor
        · intro hx
          rcases (hp3_mem x).1 (G.mem_hospPref_of_isMatching hN.1 hx) with rfl | rfl | rfl
          · exact absurd hx hq1_ne3
          · rfl
          · exact absurd hx hq2_ne3
        · rintro rfl; exact hq3_3
      have hq2_2 : N.hospital q2 = some p2 := by
        by_contra hne2
        have hq2_none : N.hospital q2 = none := by
          cases h : N.hospital q2 with
          | none => rfl
          | some h' =>
            rcases (hq2_mem h').1 (hN.1.1 q2 h' h) with rfl | rfl
            · exact absurd h hq2_ne3
            · exact absurd h hne2
        have hpref : G.AgentPrefers q2 p2 (N.hospital q2) := by
          rw [hq2_none]; exact G.agentPrefers_none_of_mem ((hq2_mem p2).2 (Or.inr rfl))
        refine hN.2 q2 p2 (G.isBlockingPair_of_prefers hpref (N.residents p2)
          (Finset.Subset.refl _) ?_ ?_)
        · intro x hx
          have hx' := (ManyToOneMatching.mem_residents).1 hx
          rcases (hp2_mem x).1 (G.mem_hospPref_of_isMatching hN.1 hx') with hx2 | hx1
          · exact absurd (hx2 ▸ hx') hne2
          · rw [hx1]
            exact ⟨(hp2_mem q2).2 (Or.inl rfl), (hp2_mem q1).2 (Or.inr rfl), by
              change (G.hospPref p2).idxOf q2 < (G.hospPref p2).idxOf q1; omega⟩
        · change G.occupancy N p2 - G.occupancy N p2 + G.agentSize q2 ≤ G.hospCap p2; omega
      have hq1_ne2 : N.hospital q1 ≠ some p2 := by
        intro h1
        have hle := sum_pair_le_occupancy (G := G) hne_q12 h1 hq2_2
        have hcap := hN.1.2 p2; omega
      have hq1_none : N.hospital q1 = none := by
        cases h : N.hospital q1 with
        | none => rfl
        | some h' =>
          rcases (hq1_mem h').1 (hN.1.1 q1 h' h) with rfl | rfl | rfl
          · exact absurd h hq1_ne1
          · exact absurd h hq1_ne2
          · exact absurd h hq1_ne3
      have hpref : G.AgentPrefers q1 p3 (N.hospital q1) := by
        rw [hq1_none]; exact G.agentPrefers_none_of_mem ((hq1_mem p3).2 (Or.inr (Or.inr rfl)))
      exact hN.2 q1 p3 (G.isBlockingPair_of_prefers hpref {q3} (by rw [hres3])
        (fun x hx => by
          rw [Finset.mem_singleton.1 hx]
          exact ⟨(hp3_mem q1).2 (Or.inl rfl), (hp3_mem q3).2 (Or.inr (Or.inl rfl)), by
            change (G.hospPref p3).idxOf q1 < (G.hospPref p3).idxOf q3; omega⟩)
        (by rw [G.occupancy_of_residents_singleton hres3, Finset.sum_singleton, hsz_q1, hsz_q3,
          hq_p3]; omega))
    · have hq3_none : N.hospital q3 = none := hq3_none_of hq3_3
      have hq1_3 : N.hospital q1 = some p3 := by
        by_contra hq1_ne3
        have hpref : G.AgentPrefers q3 p3 (N.hospital q3) := by
          rw [hq3_none]; exact G.agentPrefers_none_of_mem ((hq3_mem p3).2 rfl)
        refine hN.2 q3 p3 (G.isBlockingPair_of_prefers hpref (N.residents p3)
          (Finset.Subset.refl _) ?_ ?_)
        · intro x hx
          have hx' := (ManyToOneMatching.mem_residents).1 hx
          rcases (hp3_mem x).1 (G.mem_hospPref_of_isMatching hN.1 hx') with hx1 | hx3 | hx2
          · exact absurd (hx1 ▸ hx') hq1_ne3
          · exact absurd (hx3 ▸ hx') hq3_3
          · rw [hx2]
            exact ⟨(hp3_mem q3).2 (Or.inr (Or.inl rfl)), (hp3_mem q2).2 (Or.inr (Or.inr rfl)), by
              change (G.hospPref p3).idxOf q3 < (G.hospPref p3).idxOf q2; omega⟩
        · change G.occupancy N p3 - G.occupancy N p3 + G.agentSize q3 ≤ G.hospCap p3; omega
      by_cases hq2_3 : N.hospital q2 = some p3
      · have hres2 : N.residents p2 = ∅ := by
          ext x; simp only [ManyToOneMatching.mem_residents, Finset.notMem_empty, iff_false]
          intro hx
          rcases (hp2_mem x).1 (G.mem_hospPref_of_isMatching hN.1 hx) with rfl | rfl
          · exact hne_p23 (Option.some.inj (hx.symm.trans hq2_3))
          · exact hne_p23 (Option.some.inj (hx.symm.trans hq1_3))
        have hpref : G.AgentPrefers q1 p2 (N.hospital q1) := by
          rw [hq1_3, G.agentPrefers_iff]
          exact ⟨(hq1_mem p2).2 (Or.inr (Or.inl rfl)), by omega⟩
        exact hN.2 q1 p2 (G.isBlockingPair_of_prefers hpref ∅ (Finset.empty_subset _)
          (fun _ h => nomatch h)
          (by rw [G.occupancy_of_residents_empty hres2, hsz_q1, hq_p2]; simp))
      · have hres3 : N.residents p3 = {q1} := by
          ext x; simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton]
          constructor
          · intro hx
            rcases (hp3_mem x).1 (G.mem_hospPref_of_isMatching hN.1 hx) with rfl | rfl | rfl
            · rfl
            · exact absurd hx hq3_3
            · exact absurd hx hq2_3
          · rintro rfl; exact hq1_3
        have hpref : G.AgentPrefers q2 p3 (N.hospital q2) :=
          first_choice_agentPrefers hq2_idx.1 ((hq2_mem p3).2 (Or.inl rfl)) hq2_3
        exact hN.2 q2 p3 (G.isBlockingPair_of_prefers hpref ∅ (Finset.empty_subset _)
          (fun _ h => nomatch h)
          (by rw [G.occupancy_of_residents_singleton hres3, hsz_q1, hsz_q2, hq_p3]; simp))
  -- Step 2: (N.hospital a).isSome
  have ha_some : (N.hospital a).isSome := by
    by_contra hnot
    have ha_none : N.hospital a = none := Option.not_isSome_iff_eq_none.1 hnot
    have hpref : G.AgentPrefers a p1 (N.hospital a) := by
      rw [ha_none]; exact G.agentPrefers_none_of_mem ha_p1
    refine hN.2 a p1 (G.isBlockingPair_of_prefers hpref (N.residents p1)
      (Finset.Subset.refl _) ?_ ?_)
    · intro x hx
      have hx' := (ManyToOneMatching.mem_residents).1 hx
      rcases (hp1_mem x).1 (G.mem_hospPref_of_isMatching hN.1 hx') with hxa | hx1
      · exact absurd (hxa ▸ hx') ha_ne
      · rw [hx1]
        exact ⟨(hp1_mem a).2 (Or.inl rfl), (hp1_mem q1).2 (Or.inr rfl), by
          change (G.hospPref p1).idxOf a < (G.hospPref p1).idxOf q1; omega⟩
    · change G.occupancy N p1 - G.occupancy N p1 + G.agentSize a ≤ G.hospCap p1; omega
  -- Step 3: N.hospital q1 = some p1
  have hq1_1 : N.hospital q1 = some p1 := by
    by_contra hne1
    have hres1 : N.residents p1 = ∅ := by
      ext x; simp only [ManyToOneMatching.mem_residents, Finset.notMem_empty, iff_false]
      intro hx
      rcases (hp1_mem x).1 (G.mem_hospPref_of_isMatching hN.1 hx) with rfl | rfl
      · exact ha_ne hx
      · exact hne1 hx
    have hpref : G.AgentPrefers q1 p1 (N.hospital q1) :=
      first_choice_agentPrefers hq1_idx.1 ((hq1_mem p1).2 (Or.inl rfl)) hne1
    exact hN.2 q1 p1 (G.isBlockingPair_of_prefers hpref ∅ (Finset.empty_subset _)
      (fun _ h => nomatch h) (by rw [G.occupancy_of_residents_empty hres1, hsz_q1, hq_p1]; simp))
  -- Step 4: N.hospital q3 = some p3
  have hq3_3 : N.hospital q3 = some p3 := by
    by_contra hne3
    have hq3_none : N.hospital q3 = none := hq3_none_of hne3
    have hpref : G.AgentPrefers q3 p3 (N.hospital q3) := by
      rw [hq3_none]; exact G.agentPrefers_none_of_mem ((hq3_mem p3).2 rfl)
    refine hN.2 q3 p3 (G.isBlockingPair_of_prefers hpref (N.residents p3)
      (Finset.Subset.refl _) ?_ ?_)
    · intro x hx
      have hx' := (ManyToOneMatching.mem_residents).1 hx
      rcases (hp3_mem x).1 (G.mem_hospPref_of_isMatching hN.1 hx') with hx1 | hx3 | hx2
      · exact absurd (Option.some.inj (hq1_1.symm.trans (hx1 ▸ hx'))) hne_p13
      · exact absurd (hx3 ▸ hx') hne3
      · rw [hx2]
        exact ⟨(hp3_mem q3).2 (Or.inr (Or.inl rfl)), (hp3_mem q2).2 (Or.inr (Or.inr rfl)), by
          change (G.hospPref p3).idxOf q3 < (G.hospPref p3).idxOf q2; omega⟩
    · change G.occupancy N p3 - G.occupancy N p3 + G.agentSize q3 ≤ G.hospCap p3; omega
  -- Step 5: N.hospital q2 = some p2
  have hq2_2 : N.hospital q2 = some p2 := by
    by_contra hne2
    have hq2_ne3 : N.hospital q2 ≠ some p3 := by
      intro h2
      have hle := sum_pair_le_occupancy (G := G) hne_q23 h2 hq3_3
      have hcap := hN.1.2 p3; omega
    have hq2_none : N.hospital q2 = none := by
      cases h : N.hospital q2 with
      | none => rfl
      | some h' =>
        rcases (hq2_mem h').1 (hN.1.1 q2 h' h) with rfl | rfl
        · exact absurd h hq2_ne3
        · exact absurd h hne2
    have hres2 : N.residents p2 = ∅ := by
      ext x; simp only [ManyToOneMatching.mem_residents, Finset.notMem_empty, iff_false]
      intro hx
      rcases (hp2_mem x).1 (G.mem_hospPref_of_isMatching hN.1 hx) with rfl | rfl
      · exact hne2 hx
      · exact hne_p12 (Option.some.inj (hq1_1.symm.trans hx))
    have hpref : G.AgentPrefers q2 p2 (N.hospital q2) := by
      rw [hq2_none]; exact G.agentPrefers_none_of_mem ((hq2_mem p2).2 (Or.inr rfl))
    exact hN.2 q2 p2 (G.isBlockingPair_of_prefers hpref ∅ (Finset.empty_subset _)
      (fun _ h => nomatch h) (by rw [G.occupancy_of_residents_empty hres2, hsz_q2, hq_p2]; simp))
  exact ⟨ha_ne, ha_some, hq1_1, hq2_2, hq3_3⟩

/-! ### Instantiations for Tied and Strict Gadgets (`lem:reducXpq`, `lem:j->s`, Corollary) -/

private theorem proxy_gadget_forces_raw (I : RawCSMTI) (hI : I.IsValid)
    {N : HRSMatching (csmtiToStableHRSCore I).numAgents (csmtiToStableHRSCore I).numHospitals}
    (hN : ((csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)).IsStable N)
    (a q1 q2 q3 : Fin (csmtiToStableHRSCore I).numAgents)
    (p1 p2 p3 : Fin (csmtiToStableHRSCore I).numHospitals)
    (hsza : (csmtiToStableHRSCore I).agentSize.getD a.val 0 = 1)
    (hsz1 : (csmtiToStableHRSCore I).agentSize.getD q1.val 0 = 1)
    (hsz2 : (csmtiToStableHRSCore I).agentSize.getD q2.val 0 = 1)
    (hsz3 : (csmtiToStableHRSCore I).agentSize.getD q3.val 0 = 3)
    (hqp1 : (csmtiToStableHRSCore I).hospCap.getD p1.val 0 = 1)
    (hqp2 : (csmtiToStableHRSCore I).hospCap.getD p2.val 0 = 1)
    (hqp3 : (csmtiToStableHRSCore I).hospCap.getD p3.val 0 = 3)
    (hne_aq1 : a.val ≠ q1.val) (hne_q12 : q1.val ≠ q2.val) (hne_q13 : q1.val ≠ q3.val)
    (hne_q23 : q2.val ≠ q3.val) (hne_p12 : p1.val ≠ p2.val) (hne_p13 : p1.val ≠ p3.val)
    (hne_p23 : p2.val ≠ p3.val)
    (ha_p1 : p1.val ∈ (csmtiToStableHRSCore I).agentPref.getD a.val [])
    (hpq1 : (csmtiToStableHRSCore I).agentPref.getD q1.val [] = [p1.val, p2.val, p3.val])
    (hpq2 : (csmtiToStableHRSCore I).agentPref.getD q2.val [] = [p3.val, p2.val])
    (hpq3 : (csmtiToStableHRSCore I).agentPref.getD q3.val [] = [p3.val])
    (hpp1 : (csmtiToStableHRSCore I).hospPref.getD p1.val [] = [a.val, q1.val])
    (hpp2 : (csmtiToStableHRSCore I).hospPref.getD p2.val [] = [q2.val, q1.val])
    (hpp3 : (csmtiToStableHRSCore I).hospPref.getD p3.val [] = [q1.val, q3.val, q2.val]) :
    N.hospital a ≠ some p1 ∧ (N.hospital a).isSome ∧
    N.hospital q1 = some p1 ∧ N.hospital q2 = some p2 ∧ N.hospital q3 = some p3 := by
  set G := (csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)
  refine proxy_gadget_forces (G := G) hN (a := a) (q1 := q1) (q2 := q2) (q3 := q3)
    (p1 := p1) (p2 := p2) (p3 := p3)
    (by rw [RawHRS.agentSize_toHRSInstance]; exact hsza)
    (by rw [RawHRS.agentSize_toHRSInstance]; exact hsz1)
    (by rw [RawHRS.agentSize_toHRSInstance]; exact hsz2)
    (by rw [RawHRS.agentSize_toHRSInstance]; exact hsz3)
    (by rw [RawHRS.hospCap_toHRSInstance]; exact hqp1)
    (by rw [RawHRS.hospCap_toHRSInstance]; exact hqp2)
    (by rw [RawHRS.hospCap_toHRSInstance]; exact hqp3)
    (fin_val_ne hne_aq1) (fin_val_ne hne_q12) (fin_val_ne hne_q13) (fin_val_ne hne_q23)
    (fin_val_ne hne_p12) (fin_val_ne hne_p13) (fin_val_ne hne_p23)
    ((RawHRS.mem_toHRSInstance_agentPref _ _ a p1).2 ha_p1)
    (fun h => by
      rw [RawHRS.mem_toHRSInstance_agentPref, hpq1]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff])
    ⟨by rw [RawHRS.idxOf_toHRSInstance_agentPref, hpq1]; simp,
     by rw [RawHRS.idxOf_toHRSInstance_agentPref, hpq1, List.idxOf_cons_ne _ hne_p12]; simp,
     by rw [RawHRS.idxOf_toHRSInstance_agentPref, hpq1, List.idxOf_cons_ne _ hne_p13,
          List.idxOf_cons_ne _ hne_p23]; simp⟩
    (fun h => by
      rw [RawHRS.mem_toHRSInstance_agentPref, hpq2]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff])
    ⟨by rw [RawHRS.idxOf_toHRSInstance_agentPref, hpq2]; simp,
     by rw [RawHRS.idxOf_toHRSInstance_agentPref, hpq2, List.idxOf_cons_ne _ hne_p23.symm]; simp⟩
    (fun h => by
      rw [RawHRS.mem_toHRSInstance_agentPref, hpq3]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff])
    (fun x => by
      rw [RawHRS.mem_toHRSInstance_hospPref, hpp1]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff])
    ⟨by rw [RawHRS.idxOf_toHRSInstance_hospPref, hpp1]; simp,
     by rw [RawHRS.idxOf_toHRSInstance_hospPref, hpp1, List.idxOf_cons_ne _ hne_aq1]; simp⟩
    (fun x => by
      rw [RawHRS.mem_toHRSInstance_hospPref, hpp2]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff])
    ⟨by rw [RawHRS.idxOf_toHRSInstance_hospPref, hpp2]; simp,
     by rw [RawHRS.idxOf_toHRSInstance_hospPref, hpp2, List.idxOf_cons_ne _ hne_q12.symm]; simp⟩
    (fun x => by
      rw [RawHRS.mem_toHRSInstance_hospPref, hpp3]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff])
    ⟨by rw [RawHRS.idxOf_toHRSInstance_hospPref, hpp3]; simp,
     by rw [RawHRS.idxOf_toHRSInstance_hospPref, hpp3, List.idxOf_cons_ne _ hne_q13]; simp,
     by rw [RawHRS.idxOf_toHRSInstance_hospPref, hpp3, List.idxOf_cons_ne _ hne_q12,
          List.idxOf_cons_ne _ hne_q23.symm]; simp⟩

private theorem tied_proxy1_forces (I : RawCSMTI) (hI : I.IsValid) {j wa wb : ℕ}
    (hj : j < I.num) (hmp : I.manPref.getD j default = .tied wa wb)
    {N : HRSMatching (csmtiToStableHRSCore I).numAgents (csmtiToStableHRSCore I).numHospitals}
    (hN : ((csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)).IsStable
      N) :
    let hj' : j < I.manPref.length := by rw [hI.manPref_length]; exact hj
    let hba : manBlockSize 12 4 I j = 12 := manBlockSize_of_tied 12 4 I hmp
    let hbh : manBlockSize 8 3 I j = 8 := manBlockSize_of_tied 8 3 I hmp
    N.hospital (stFinA I hj' (r := 0) (by omega)) ≠ some (stFinH I hj' (r := 2) (by omega)) ∧
    (N.hospital (stFinA I hj' (r := 0) (by omega))).isSome ∧
    N.hospital (stFinA I hj' (r := 6) (by omega)) = some (stFinH I hj' (r := 2) (by omega)) ∧
    N.hospital (stFinA I hj' (r := 7) (by omega)) = some (stFinH I hj' (r := 3) (by omega)) ∧
    N.hospital (stFinA I hj' (r := 8) (by omega)) = some (stFinH I hj' (r := 4) (by omega)) := by
  intro hj' hba hbh
  refine proxy_gadget_forces_raw I hI hN
    (stFinA I hj' (r := 0) (by omega)) (stFinA I hj' (r := 6) (by omega))
    (stFinA I hj' (r := 7) (by omega)) (stFinA I hj' (r := 8) (by omega))
    (stFinH I hj' (r := 2) (by omega)) (stFinH I hj' (r := 3) (by omega))
    (stFinH I hj' (r := 4) (by omega))
    (by rw [stFinA_val, st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl)
    (by rw [stFinA_val, st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl)
    (by rw [stFinA_val, st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl)
    (by rw [stFinA_val, st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl)
    (by rw [stFinH_val, st_hospCap_getD_man I hj' (by omega), stManHospCaps_of_tied I hmp]; rfl)
    (by rw [stFinH_val, st_hospCap_getD_man I hj' (by omega), stManHospCaps_of_tied I hmp]; rfl)
    (by rw [stFinH_val, st_hospCap_getD_man I hj' (by omega), stManHospCaps_of_tied I hmp]; rfl)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by rw [stFinA_val, stFinH_val, st_agentPref_getD I hj' (by omega),
          stManAgentPrefs_of_tied I hmp]; simp)
    (by rw [stFinA_val, st_agentPref_getD I hj' (by omega), stManAgentPrefs_of_tied I hmp]; rfl)
    (by rw [stFinA_val, st_agentPref_getD I hj' (by omega), stManAgentPrefs_of_tied I hmp]; rfl)
    (by rw [stFinA_val, st_agentPref_getD I hj' (by omega), stManAgentPrefs_of_tied I hmp]; rfl)
    (by rw [stFinH_val, st_hospPref_getD_man I hj' (by omega), stManHospPrefs_of_tied I hmp]; rfl)
    (by rw [stFinH_val, st_hospPref_getD_man I hj' (by omega), stManHospPrefs_of_tied I hmp]; rfl)
    (by rw [stFinH_val, st_hospPref_getD_man I hj' (by omega), stManHospPrefs_of_tied I hmp]; rfl)

private theorem tied_proxy2_forces (I : RawCSMTI) (hI : I.IsValid) {j wa wb : ℕ}
    (hj : j < I.num) (hmp : I.manPref.getD j default = .tied wa wb)
    {N : HRSMatching (csmtiToStableHRSCore I).numAgents (csmtiToStableHRSCore I).numHospitals}
    (hN : ((csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)).IsStable
      N) :
    let hj' : j < I.manPref.length := by rw [hI.manPref_length]; exact hj
    let hba : manBlockSize 12 4 I j = 12 := manBlockSize_of_tied 12 4 I hmp
    let hbh : manBlockSize 8 3 I j = 8 := manBlockSize_of_tied 8 3 I hmp
    N.hospital (stFinA I hj' (r := 1) (by omega)) ≠ some (stFinH I hj' (r := 5) (by omega)) ∧
    (N.hospital (stFinA I hj' (r := 1) (by omega))).isSome ∧
    N.hospital (stFinA I hj' (r := 9) (by omega)) = some (stFinH I hj' (r := 5) (by omega)) ∧
    N.hospital (stFinA I hj' (r := 10) (by omega)) = some (stFinH I hj' (r := 6) (by omega)) ∧
    N.hospital (stFinA I hj' (r := 11) (by omega)) = some (stFinH I hj' (r := 7) (by omega)) := by
  intro hj' hba hbh
  refine proxy_gadget_forces_raw I hI hN
    (stFinA I hj' (r := 1) (by omega)) (stFinA I hj' (r := 9) (by omega))
    (stFinA I hj' (r := 10) (by omega)) (stFinA I hj' (r := 11) (by omega))
    (stFinH I hj' (r := 5) (by omega)) (stFinH I hj' (r := 6) (by omega))
    (stFinH I hj' (r := 7) (by omega))
    (by rw [stFinA_val, st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl)
    (by rw [stFinA_val, st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl)
    (by rw [stFinA_val, st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl)
    (by rw [stFinA_val, st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl)
    (by rw [stFinH_val, st_hospCap_getD_man I hj' (by omega), stManHospCaps_of_tied I hmp]; rfl)
    (by rw [stFinH_val, st_hospCap_getD_man I hj' (by omega), stManHospCaps_of_tied I hmp]; rfl)
    (by rw [stFinH_val, st_hospCap_getD_man I hj' (by omega), stManHospCaps_of_tied I hmp]; rfl)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by rw [stFinA_val, stFinH_val, st_agentPref_getD I hj' (by omega),
          stManAgentPrefs_of_tied I hmp]; simp)
    (by rw [stFinA_val, st_agentPref_getD I hj' (by omega), stManAgentPrefs_of_tied I hmp]; rfl)
    (by rw [stFinA_val, st_agentPref_getD I hj' (by omega), stManAgentPrefs_of_tied I hmp]; rfl)
    (by rw [stFinA_val, st_agentPref_getD I hj' (by omega), stManAgentPrefs_of_tied I hmp]; rfl)
    (by rw [stFinH_val, st_hospPref_getD_man I hj' (by omega), stManHospPrefs_of_tied I hmp]; rfl)
    (by rw [stFinH_val, st_hospPref_getD_man I hj' (by omega), stManHospPrefs_of_tied I hmp]; rfl)
    (by rw [stFinH_val, st_hospPref_getD_man I hj' (by omega), stManHospPrefs_of_tied I hmp]; rfl)

private theorem strict_proxy_forces (I : RawCSMTI) (hI : I.IsValid) {s we wf wg : ℕ}
    (hs : s < I.num) (hmp : I.manPref.getD s default = .strict we wf wg)
    {N : HRSMatching (csmtiToStableHRSCore I).numAgents (csmtiToStableHRSCore I).numHospitals}
    (hN : ((csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)).IsStable
      N) :
    let hs' : s < I.manPref.length := by rw [hI.manPref_length]; exact hs
    let hba : manBlockSize 12 4 I s = 4 := manBlockSize_of_strict 12 4 I hmp
    let hbh : manBlockSize 8 3 I s = 3 := manBlockSize_of_strict 8 3 I hmp
    N.hospital (stFinA I hs' (r := 0) (by omega)) ≠ some (stFinH I hs' (r := 0) (by omega)) ∧
    (N.hospital (stFinA I hs' (r := 0) (by omega))).isSome ∧
    N.hospital (stFinA I hs' (r := 1) (by omega)) = some (stFinH I hs' (r := 0) (by omega)) ∧
    N.hospital (stFinA I hs' (r := 2) (by omega)) = some (stFinH I hs' (r := 1) (by omega)) ∧
    N.hospital (stFinA I hs' (r := 3) (by omega)) = some (stFinH I hs' (r := 2) (by omega)) := by
  intro hs' hba hbh
  refine proxy_gadget_forces_raw I hI hN
    (stFinA I hs' (r := 0) (by omega)) (stFinA I hs' (r := 1) (by omega))
    (stFinA I hs' (r := 2) (by omega)) (stFinA I hs' (r := 3) (by omega))
    (stFinH I hs' (r := 0) (by omega)) (stFinH I hs' (r := 1) (by omega))
    (stFinH I hs' (r := 2) (by omega))
    (by rw [stFinA_val, st_agentSize_getD I hs' (by omega), stManAgentSizes_of_strict I hmp]; rfl)
    (by rw [stFinA_val, st_agentSize_getD I hs' (by omega), stManAgentSizes_of_strict I hmp]; rfl)
    (by rw [stFinA_val, st_agentSize_getD I hs' (by omega), stManAgentSizes_of_strict I hmp]; rfl)
    (by rw [stFinA_val, st_agentSize_getD I hs' (by omega), stManAgentSizes_of_strict I hmp]; rfl)
    (by rw [stFinH_val, st_hospCap_getD_man I hs' (by omega), stManHospCaps_of_strict I hmp]; rfl)
    (by rw [stFinH_val, st_hospCap_getD_man I hs' (by omega), stManHospCaps_of_strict I hmp]; rfl)
    (by rw [stFinH_val, st_hospCap_getD_man I hs' (by omega), stManHospCaps_of_strict I hmp]; rfl)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by rw [stFinA_val, stFinH_val, st_agentPref_getD I hs' (by omega),
          stManAgentPrefs_of_strict I hmp]; simp)
    (by rw [stFinA_val, st_agentPref_getD I hs' (by omega), stManAgentPrefs_of_strict I hmp]; rfl)
    (by rw [stFinA_val, st_agentPref_getD I hs' (by omega), stManAgentPrefs_of_strict I hmp]; rfl)
    (by rw [stFinA_val, st_agentPref_getD I hs' (by omega), stManAgentPrefs_of_strict I hmp]; rfl)
    (by rw [stFinH_val, st_hospPref_getD_man I hs' (by omega), stManHospPrefs_of_strict I hmp]; rfl)
    (by rw [stFinH_val, st_hospPref_getD_man I hs' (by omega), stManHospPrefs_of_strict I hmp]; rfl)
    (by rw [stFinH_val, st_hospPref_getD_man I hs' (by omega), stManHospPrefs_of_strict I hmp]; rfl)

/-- **Lemma (`lem:reducXpq`, `main.tex:614`)**: For a tied man `m_j`, any stable matching `N` of
the Section 4 reduced instance `G` avoids both `(a_j^1, p_{j,1}^1)` and `(a_j^2, p_{j,1}^2)`, and
leaves neither `a_j^1` nor `a_j^2` unmatched. -/
theorem lem_reducXpq (I : RawCSMTI) (hI : I.IsValid) {j wa wb : ℕ} (hj : j < I.num)
    (hmp : I.manPref.getD j default = .tied wa wb)
    {N : HRSMatching (csmtiToStableHRSCore I).numAgents (csmtiToStableHRSCore I).numHospitals}
    (hN : ((csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)).IsStable
      N) :
    let hj' : j < I.manPref.length := by rw [hI.manPref_length]; exact hj
    let hba : manBlockSize 12 4 I j = 12 := manBlockSize_of_tied 12 4 I hmp
    let hbh : manBlockSize 8 3 I j = 8 := manBlockSize_of_tied 8 3 I hmp
    N.hospital (stFinA I hj' (r := 0) (by omega)) ≠ some (stFinH I hj' (r := 2) (by omega)) ∧
    (N.hospital (stFinA I hj' (r := 0) (by omega))).isSome ∧
    N.hospital (stFinA I hj' (r := 1) (by omega)) ≠ some (stFinH I hj' (r := 5) (by omega)) ∧
    (N.hospital (stFinA I hj' (r := 1) (by omega))).isSome := by
  have h1 := tied_proxy1_forces I hI hj hmp hN
  have h2 := tied_proxy2_forces I hI hj hmp hN
  exact ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩

/-- **Lemma (`lem:j->s`, `main.tex:625`)**: For a strict man `m_s`, any stable matching `N` of the
Section 4 reduced instance `G` avoids `(a_s, p_{s,1})` and cannot leave `a_s` unmatched. -/
theorem lem_j_to_s (I : RawCSMTI) (hI : I.IsValid) {s we wf wg : ℕ} (hs : s < I.num)
    (hmp : I.manPref.getD s default = .strict we wf wg)
    {N : HRSMatching (csmtiToStableHRSCore I).numAgents (csmtiToStableHRSCore I).numHospitals}
    (hN : ((csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)).IsStable
      N) :
    let hs' : s < I.manPref.length := by rw [hI.manPref_length]; exact hs
    let hba : manBlockSize 12 4 I s = 4 := manBlockSize_of_strict 12 4 I hmp
    let hbh : manBlockSize 8 3 I s = 3 := manBlockSize_of_strict 8 3 I hmp
    N.hospital (stFinA I hs' (r := 0) (by omega)) ≠ some (stFinH I hs' (r := 0) (by omega)) ∧
    (N.hospital (stFinA I hs' (r := 0) (by omega))).isSome := by
  have h := strict_proxy_forces I hI hs hmp hN
  exact ⟨h.1, h.2.1⟩

/-- **Corollary (`main.tex:632`, Equations `eqn:tied12` and `eqn:strict`)**: Every stable matching
`N` of the Section 4 reduced instance `G` contains all proxy edges `S_j^1`, `S_j^2` for every tied
man `m_j` and `S_s` for every strict man `m_s`. -/
theorem cor_proxy_edges (I : RawCSMTI) (hI : I.IsValid)
    {N : HRSMatching (csmtiToStableHRSCore I).numAgents (csmtiToStableHRSCore I).numHospitals}
    (hN : ((csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)).IsStable
      N) :
    (∀ {j wa wb : ℕ} (hj : j < I.num) (hmp : I.manPref.getD j default = .tied wa wb),
      let hj' : j < I.manPref.length := by rw [hI.manPref_length]; exact hj
      let hba : manBlockSize 12 4 I j = 12 := manBlockSize_of_tied 12 4 I hmp
      let hbh : manBlockSize 8 3 I j = 8 := manBlockSize_of_tied 8 3 I hmp
      N.hospital (stFinA I hj' (r := 6) (by omega)) = some (stFinH I hj' (r := 2) (by omega)) ∧
      N.hospital (stFinA I hj' (r := 7) (by omega)) = some (stFinH I hj' (r := 3) (by omega)) ∧
      N.hospital (stFinA I hj' (r := 8) (by omega)) = some (stFinH I hj' (r := 4) (by omega)) ∧
      N.hospital (stFinA I hj' (r := 9) (by omega)) = some (stFinH I hj' (r := 5) (by omega)) ∧
      N.hospital (stFinA I hj' (r := 10) (by omega)) = some (stFinH I hj' (r := 6) (by omega)) ∧
      N.hospital (stFinA I hj' (r := 11) (by omega)) = some (stFinH I hj' (r := 7) (by omega))) ∧
    (∀ {s we wf wg : ℕ} (hs : s < I.num) (hmp : I.manPref.getD s default = .strict we wf wg),
      let hs' : s < I.manPref.length := by rw [hI.manPref_length]; exact hs
      let hba : manBlockSize 12 4 I s = 4 := manBlockSize_of_strict 12 4 I hmp
      let hbh : manBlockSize 8 3 I s = 3 := manBlockSize_of_strict 8 3 I hmp
      N.hospital (stFinA I hs' (r := 1) (by omega)) = some (stFinH I hs' (r := 0) (by omega)) ∧
      N.hospital (stFinA I hs' (r := 2) (by omega)) = some (stFinH I hs' (r := 1) (by omega)) ∧
      N.hospital (stFinA I hs' (r := 3) (by omega)) = some (stFinH I hs' (r := 2) (by omega))) := by
  refine ⟨fun hj hmp => ?_, fun hs hmp => ?_⟩
  · have h1 := tied_proxy1_forces I hI hj hmp hN
    have h2 := tied_proxy2_forces I hI hj hmp hN
    exact ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩
  · have h := strict_proxy_forces I hI hs hmp hN
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ### Tied-Man Dichotomy (`lem:reducXTj` and `cor:reducXTj`) -/

/-- **Lemma (`lem:reducXTj`, `main.tex:637`)**: For a tied man `m_j` with tied women `(w_a, w_b)`,
any stable matching `N` of the Section 4 reduced instance `G` contains either `T_j^a` or `T_j^b`. -/
theorem lem_reducXTj (I : RawCSMTI) (hI : I.IsValid) {j wa wb : ℕ} (hj : j < I.num)
    (hmp : I.manPref.getD j default = .tied wa wb)
    {N : HRSMatching (csmtiToStableHRSCore I).numAgents (csmtiToStableHRSCore I).numHospitals}
    (hN : ((csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)).IsStable
      N) :
    let hj' : j < I.manPref.length := by rw [hI.manPref_length]; exact hj
    let hba : manBlockSize 12 4 I j = 12 := manBlockSize_of_tied 12 4 I hmp
    let hbh : manBlockSize 8 3 I j = 8 := manBlockSize_of_tied 8 3 I hmp
    let hwa : wa < I.womanPref.length := by
      have hm := (hI.manPref_valid j hj).2.1
      rw [hmp] at hm; rw [hI.womanPref_length]
      exact hm wa (by simp)
    let hwb : wb < I.womanPref.length := by
      have hm := (hI.manPref_valid j hj).2.1
      rw [hmp] at hm; rw [hI.womanPref_length]
      exact hm wb (by simp)
    (N.hospital (stFinA I hj' (r := 0) (by omega)) = some (stFinW I hwa) ∧
     N.hospital (stFinA I hj' (r := 1) (by omega)) = some (stFinH I hj' (r := 1) (by omega)) ∧
     N.hospital (stFinA I hj' (r := 2) (by omega)) = some (stFinH I hj' (r := 1) (by omega)) ∧
     N.hospital (stFinA I hj' (r := 3) (by omega)) = some (stFinH I hj' (r := 1) (by omega)) ∧
     N.hospital (stFinA I hj' (r := 4) (by omega)) = some (stFinH I hj' (r := 0) (by omega))) ∨
    (N.hospital (stFinA I hj' (r := 0) (by omega)) = some (stFinH I hj' (r := 0) (by omega)) ∧
     N.hospital (stFinA I hj' (r := 1) (by omega)) = some (stFinW I hwb) ∧
     N.hospital (stFinA I hj' (r := 2) (by omega)) = some (stFinH I hj' (r := 0) (by omega)) ∧
     N.hospital (stFinA I hj' (r := 3) (by omega)) = some (stFinH I hj' (r := 0) (by omega)) ∧
     N.hospital (stFinA I hj' (r := 5) (by omega)) = some (stFinH I hj' (r := 1) (by omega))) := by
  intro hj' hba hbh hwa hwb
  set G := (csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)
  let a1 := stFinA I hj' (r := 0) (by omega)
  let a2 := stFinA I hj' (r := 1) (by omega)
  let a3 := stFinA I hj' (r := 2) (by omega)
  let a4 := stFinA I hj' (r := 3) (by omega)
  let a5 := stFinA I hj' (r := 4) (by omega)
  let a6 := stFinA I hj' (r := 5) (by omega)
  let h1 := stFinH I hj' (r := 0) (by omega)
  let h2 := stFinH I hj' (r := 1) (by omega)
  let p1 := stFinH I hj' (r := 2) (by omega)
  let p2 := stFinH I hj' (r := 5) (by omega)
  let fw_a := stFinW I hwa
  let fw_b := stFinW I hwb
  have hHge : I.womanPref.length ≤ stHospBase I j := stHospBase_ge_womanPref I j
  have hs1 : G.agentSize a1 = 1 := by
    rw [RawHRS.agentSize_toHRSInstance, show a1.val = stAgentBase I j + 0 from rfl,
      st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl
  have hs2 : G.agentSize a2 = 1 := by
    rw [RawHRS.agentSize_toHRSInstance]; dsimp [a2, stFinA]
    rw [st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl
  have hs3 : G.agentSize a3 = 1 := by
    rw [RawHRS.agentSize_toHRSInstance]; dsimp [a3, stFinA]
    rw [st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl
  have hs4 : G.agentSize a4 = 1 := by
    rw [RawHRS.agentSize_toHRSInstance]; dsimp [a4, stFinA]
    rw [st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl
  have hs5 : G.agentSize a5 = 3 := by
    rw [RawHRS.agentSize_toHRSInstance]; dsimp [a5, stFinA]
    rw [st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl
  have hs6 : G.agentSize a6 = 3 := by
    rw [RawHRS.agentSize_toHRSInstance]; dsimp [a6, stFinA]
    rw [st_agentSize_getD I hj' (by omega), stManAgentSizes_of_tied I hmp]; rfl
  have hq1 : G.hospCap h1 = 3 := by
    rw [RawHRS.hospCap_toHRSInstance, show h1.val = stHospBase I j + 0 from rfl,
      st_hospCap_getD_man I hj' (by omega), stManHospCaps_of_tied I hmp]; rfl
  have hq2 : G.hospCap h2 = 3 := by
    rw [RawHRS.hospCap_toHRSInstance]; dsimp [h2, stFinH]
    rw [st_hospCap_getD_man I hj' (by omega), stManHospCaps_of_tied I hmp]; rfl
  have hpa1 : (csmtiToStableHRSCore I).agentPref.getD a1.val [] =
      [stHospBase I j, wa, stHospBase I j + 2] := by
    rw [show a1.val = stAgentBase I j + 0 from rfl, st_agentPref_getD I hj' (by omega),
      stManAgentPrefs_of_tied I hmp]; rfl
  have hpa2 : (csmtiToStableHRSCore I).agentPref.getD a2.val [] =
      [stHospBase I j + 1, wb, stHospBase I j + 5] := by
    dsimp [a2, stFinA]; rw [st_agentPref_getD I hj' (by omega),
      stManAgentPrefs_of_tied I hmp]; rfl
  have hpa3 : (csmtiToStableHRSCore I).agentPref.getD a3.val [] =
      [stHospBase I j + 1, stHospBase I j] := by
    dsimp [a3, stFinA]; rw [st_agentPref_getD I hj' (by omega),
      stManAgentPrefs_of_tied I hmp]; rfl
  have hpa4 : (csmtiToStableHRSCore I).agentPref.getD a4.val [] =
      [stHospBase I j, stHospBase I j + 1] := by
    dsimp [a4, stFinA]; rw [st_agentPref_getD I hj' (by omega),
      stManAgentPrefs_of_tied I hmp]; rfl
  have hpa5 : (csmtiToStableHRSCore I).agentPref.getD a5.val [] = [stHospBase I j] := by
    dsimp [a5, stFinA]; rw [st_agentPref_getD I hj' (by omega),
      stManAgentPrefs_of_tied I hmp]; rfl
  have hpa6 : (csmtiToStableHRSCore I).agentPref.getD a6.val [] = [stHospBase I j + 1] := by
    dsimp [a6, stFinA]; rw [st_agentPref_getD I hj' (by omega),
      stManAgentPrefs_of_tied I hmp]; rfl
  have hph1 : (csmtiToStableHRSCore I).hospPref.getD h1.val [] =
      [stAgentBase I j + 2, stAgentBase I j + 4, stAgentBase I j, stAgentBase I j + 3] := by
    rw [show h1.val = stHospBase I j + 0 from rfl, st_hospPref_getD_man I hj' (by omega),
      stManHospPrefs_of_tied I hmp]; rfl
  have hph2 : (csmtiToStableHRSCore I).hospPref.getD h2.val [] =
      [stAgentBase I j + 3, stAgentBase I j + 5, stAgentBase I j + 1, stAgentBase I j + 2] := by
    dsimp [h2, stFinH]; rw [st_hospPref_getD_man I hj' (by omega),
      stManHospPrefs_of_tied I hmp]; rfl
  obtain ⟨ha1_nep1, ha1_some, ha2_nep2, ha2_some⟩ := lem_reducXpq I hI hj hmp hN
  have ha1_cases : N.hospital a1 = some fw_a ∨ N.hospital a1 = some h1 := by
    obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 ha1_some
    have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ a1 h).1 (hN.1.1 a1 h hh)
    rw [hpa1] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hv | hv | hv
    · exact Or.inr (by rw [hh]; exact congrArg some (Fin.ext hv))
    · exact Or.inl (by rw [hh]; exact congrArg some (Fin.ext hv))
    · exact absurd (by rw [hh]; exact congrArg some (Fin.ext hv)) ha1_nep1
  have ha2_cases : N.hospital a2 = some fw_b ∨ N.hospital a2 = some h2 := by
    obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 ha2_some
    have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ a2 h).1 (hN.1.1 a2 h hh)
    rw [hpa2] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hv | hv | hv
    · exact Or.inr (by rw [hh]; exact congrArg some (Fin.ext hv))
    · exact Or.inl (by rw [hh]; exact congrArg some (Fin.ext hv))
    · exact absurd (by rw [hh]; exact congrArg some (Fin.ext hv)) ha2_nep2
  rcases ha1_cases with ha1_wa | ha1_h1
  · -- Case 1: (a_j^1, h_a) ∈ N  ⟹  T_j^a ⊆ N
    left
    have ha5_h1 : N.hospital a5 = some h1 := by
      by_contra ha5_ne
      have ha1_ne1 : N.hospital a1 ≠ some h1 := by
        rw [ha1_wa]; intro h; have := congrArg Fin.val (Option.some.inj h)
        dsimp [fw_a, h1, stFinW, stFinH] at this; omega
      let X : Finset (Fin (csmtiToStableHRSCore I).numAgents) :=
        (N.residents h1).filter (fun x => x = a4)
      have hsub_rem : N.residents h1 \ X ⊆ {a3} := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_filter] at hx
        have hx' := (ManyToOneMatching.mem_residents).1 hx.1
        have hmem := (RawHRS.mem_toHRSInstance_hospPref _ _ h1 x).1
          (G.mem_hospPref_of_isMatching hN.1 hx')
        rw [hph1] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hv | hv | hv | hv
        · exact Finset.mem_singleton.2 (Fin.ext hv)
        · have hx5 : x = a5 := Fin.ext hv; exact absurd (hx5 ▸ hx') ha5_ne
        · have hx1 : x = a1 := Fin.ext hv; exact absurd (hx1 ▸ hx') ha1_ne1
        · exact absurd ⟨hx.1, Fin.ext hv⟩ hx.2
      have hocc_sub : G.occupancy N h1 - ∑ x ∈ X, G.agentSize x ≤ 1 := by
        have hsplit := Finset.sum_sdiff (s₁ := X) (s₂ := N.residents h1)
          (f := G.agentSize) (Finset.filter_subset _ _)
        have hle := Finset.sum_le_sum_of_subset (f := G.agentSize) hsub_rem
        simp only [Finset.sum_singleton, hs3] at hle
        change (∑ x ∈ N.residents h1, G.agentSize x) - ∑ x ∈ X, G.agentSize x ≤ 1
        omega
      have hpref : G.AgentPrefers a1 h1 (N.hospital a1) :=
        first_choice_agentPrefers
          (by rw [RawHRS.idxOf_toHRSInstance_agentPref, hpa1]; simp [h1, stFinH])
          ((RawHRS.mem_toHRSInstance_agentPref _ _ a1 h1).2 (by rw [hpa1]; simp [h1, stFinH]))
          ha1_ne1
      refine hN.2 a1 h1 (G.isBlockingPair_of_prefers hpref X (Finset.filter_subset _ _) ?_
        (by omega))
      intro x hx
      rw [(Finset.mem_filter.1 hx).2]
      refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ h1 a1).2 (by rw [hph1]; simp [a1, stFinA]),
        (RawHRS.mem_toHRSInstance_hospPref _ _ h1 a4).2 (by rw [hph1]; simp [a4, stFinA]), ?_⟩
      change (G.hospPref h1).idxOf a1 < (G.hospPref h1).idxOf a4
      rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph1]
      dsimp [a1, a4, stFinA]
      rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self,
        List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega),
        List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
      omega
    have ha3_ne1 : N.hospital a3 ≠ some h1 := by
      intro h3
      have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [a3, a5, stFinA]; omega))
        h3 ha5_h1
      have hcap := hN.1.2 h1; omega
    have ha4_ne1 : N.hospital a4 ≠ some h1 := by
      intro h4
      have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [a4, a5, stFinA]; omega))
        h4 ha5_h1
      have hcap := hN.1.2 h1; omega
    have hres1 : N.residents h1 = {a5} := by
      ext x; simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hne
        have hle := sum_pair_le_occupancy (G := G) hne hx ha5_h1
        have hpos := G.agentSize_pos x; have hcap := hN.1.2 h1; omega
      · rintro rfl; exact ha5_h1
    have ha3_h2 : N.hospital a3 = some h2 := by
      by_contra ha3_ne2
      have ha3_none : N.hospital a3 = none := by
        cases h : N.hospital a3 with
        | none => rfl
        | some h' =>
          have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ a3 h').1 (hN.1.1 a3 h' h)
          rw [hpa3] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hv | hv
          · exact absurd (by rw [h]; exact congrArg some (Fin.ext hv)) ha3_ne2
          · exact absurd (by rw [h]; exact congrArg some (Fin.ext hv)) ha3_ne1
      have hpref : G.AgentPrefers a3 h1 (N.hospital a3) := by
        rw [ha3_none]
        exact G.agentPrefers_none_of_mem
          ((RawHRS.mem_toHRSInstance_agentPref _ _ a3 h1).2 (by rw [hpa3]; simp [h1, stFinH]))
      refine hN.2 a3 h1 (G.isBlockingPair_of_prefers hpref {a5} (by rw [hres1]) ?_
        (by rw [G.occupancy_of_residents_singleton hres1, Finset.sum_singleton, hs3, hs5,
          hq1]; omega))
      intro x hx; rw [Finset.mem_singleton.1 hx]
      refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ h1 a3).2 (by rw [hph1]; simp [a3, stFinA]),
        (RawHRS.mem_toHRSInstance_hospPref _ _ h1 a5).2 (by rw [hph1]; simp [a5, stFinA]), ?_⟩
      change (G.hospPref h1).idxOf a3 < (G.hospPref h1).idxOf a5
      rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph1]
      dsimp [a3, a5, stFinA]
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
      omega
    have ha6_ne2 : N.hospital a6 ≠ some h2 := by
      intro h6
      have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [a3, a6, stFinA]; omega))
        ha3_h2 h6
      have hcap := hN.1.2 h2; omega
    have ha4_h2 : N.hospital a4 = some h2 := by
      by_contra ha4_ne2
      have ha4_none : N.hospital a4 = none := by
        cases h : N.hospital a4 with
        | none => rfl
        | some h' =>
          have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ a4 h').1 (hN.1.1 a4 h' h)
          rw [hpa4] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hv | hv
          · exact absurd (by rw [h]; exact congrArg some (Fin.ext hv)) ha4_ne1
          · exact absurd (by rw [h]; exact congrArg some (Fin.ext hv)) ha4_ne2
      have hpref : G.AgentPrefers a4 h2 (N.hospital a4) := by
        rw [ha4_none]
        exact G.agentPrefers_none_of_mem
          ((RawHRS.mem_toHRSInstance_agentPref _ _ a4 h2).2 (by rw [hpa4]; simp [h2, stFinH]))
      refine hN.2 a4 h2 (G.isBlockingPair_of_prefers hpref (N.residents h2)
        (Finset.Subset.refl _) ?_ ?_)
      · intro x hx
        have hx' := (ManyToOneMatching.mem_residents).1 hx
        have hne4 : x ≠ a4 := fun h => ha4_ne2 (h ▸ hx')
        have hmem_x := G.mem_hospPref_of_isMatching hN.1 hx'
        refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ h2 a4).2 (by rw [hph2]; simp [a4, stFinA]),
          hmem_x, ?_⟩
        change (G.hospPref h2).idxOf a4 < (G.hospPref h2).idxOf x
        have h0 : (G.hospPref h2).idxOf a4 = 0 := by
          rw [RawHRS.idxOf_toHRSInstance_hospPref, hph2]; simp [a4, stFinA]
        rw [h0]
        by_contra hnot
        have hz : (G.hospPref h2).idxOf x = 0 := by omega
        exact hne4 ((List.idxOf_inj hmem_x).1 (hz.trans h0.symm))
      · change G.occupancy N h2 - G.occupancy N h2 + G.agentSize a4 ≤ G.hospCap h2; omega
    have ha2_h2 : N.hospital a2 = some h2 := by
      by_contra ha2_ne2
      have hsub2 : N.residents h2 ⊆ {a3, a4} := by
        intro x hx
        have hx' := (ManyToOneMatching.mem_residents).1 hx
        have hmem := (RawHRS.mem_toHRSInstance_hospPref _ _ h2 x).1
          (G.mem_hospPref_of_isMatching hN.1 hx')
        rw [hph2] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hv | hv | hv | hv
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Fin.ext hv))
        · have hx6 : x = a6 := Fin.ext hv; exact absurd (hx6 ▸ hx') ha6_ne2
        · have hx2 : x = a2 := Fin.ext hv; exact absurd (hx2 ▸ hx') ha2_ne2
        · have hx3 : x = a3 := Fin.ext hv; rw [hx3]; exact Finset.mem_insert_self _ _
      have hocc2 : G.occupancy N h2 ≤ 2 := by
        have hle := Finset.sum_le_sum_of_subset (f := G.agentSize) hsub2
        rw [Finset.sum_pair (fin_val_ne (by dsimp [a3, a4, stFinA]; omega))] at hle
        change ∑ x ∈ N.residents h2, G.agentSize x ≤ 2; omega
      have hpref : G.AgentPrefers a2 h2 (N.hospital a2) :=
        first_choice_agentPrefers
          (by rw [RawHRS.idxOf_toHRSInstance_agentPref, hpa2]; simp [h2, stFinH])
          ((RawHRS.mem_toHRSInstance_agentPref _ _ a2 h2).2 (by rw [hpa2]; simp [h2, stFinH]))
          ha2_ne2
      exact hN.2 a2 h2 (G.isBlockingPair_of_prefers hpref ∅ (Finset.empty_subset _)
        (fun _ h => nomatch h) (by simp [hs2, hq2]; omega))
    exact ⟨ha1_wa, ha2_h2, ha3_h2, ha4_h2, ha5_h1⟩
  · -- Case 2: (a_j^1, h_j^1) ∈ N  ⟹  T_j^b ⊆ N
    right
    have ha5_ne1 : N.hospital a5 ≠ some h1 := by
      intro h5
      have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [a1, a5, stFinA]; omega))
        ha1_h1 h5
      have hcap := hN.1.2 h1; omega
    have ha5_none : N.hospital a5 = none := by
      cases h : N.hospital a5 with
      | none => rfl
      | some h' =>
        have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ a5 h').1 (hN.1.1 a5 h' h)
        rw [hpa5] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        exact absurd (by rw [h]; exact congrArg some (Fin.ext hmem)) ha5_ne1
    have ha3_h1 : N.hospital a3 = some h1 := by
      by_contra ha3_ne1
      have hpref : G.AgentPrefers a5 h1 (N.hospital a5) := by
        rw [ha5_none]
        exact G.agentPrefers_none_of_mem
          ((RawHRS.mem_toHRSInstance_agentPref _ _ a5 h1).2 (by rw [hpa5]; simp [h1, stFinH]))
      refine hN.2 a5 h1 (G.isBlockingPair_of_prefers hpref (N.residents h1)
        (Finset.Subset.refl _) ?_ ?_)
      · intro x hx
        have hx' := (ManyToOneMatching.mem_residents).1 hx
        have hmem := (RawHRS.mem_toHRSInstance_hospPref _ _ h1 x).1
          (G.mem_hospPref_of_isMatching hN.1 hx')
        rw [hph1] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hv | hv | hv | hv
        · have hx3 : x = a3 := Fin.ext hv; exact absurd (hx3 ▸ hx') ha3_ne1
        · have hx5 : x = a5 := Fin.ext hv; exact absurd (hx5 ▸ hx') ha5_ne1
        · have hx1 : x = a1 := Fin.ext hv; rw [hx1]
          refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ h1 a5).2 (by rw [hph1]; simp [a5, stFinA]),
            (RawHRS.mem_toHRSInstance_hospPref _ _ h1 a1).2 (by rw [hph1]; simp [a1, stFinA]), ?_⟩
          change (G.hospPref h1).idxOf a5 < (G.hospPref h1).idxOf a1
          rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph1]
          dsimp [a5, a1, stFinA]
          rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self,
            List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
          omega
        · have hx4 : x = a4 := Fin.ext hv; rw [hx4]
          refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ h1 a5).2 (by rw [hph1]; simp [a5, stFinA]),
            (RawHRS.mem_toHRSInstance_hospPref _ _ h1 a4).2 (by rw [hph1]; simp [a4, stFinA]), ?_⟩
          change (G.hospPref h1).idxOf a5 < (G.hospPref h1).idxOf a4
          rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph1]
          dsimp [a5, a4, stFinA]
          rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self,
            List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega),
            List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
          omega
      · change G.occupancy N h1 - G.occupancy N h1 + G.agentSize a5 ≤ G.hospCap h1; omega
    have ha4_h1 : N.hospital a4 = some h1 := by
      by_contra ha4_ne1
      have hsub1 : N.residents h1 ⊆ {a1, a3} := by
        intro x hx
        have hx' := (ManyToOneMatching.mem_residents).1 hx
        have hmem := (RawHRS.mem_toHRSInstance_hospPref _ _ h1 x).1
          (G.mem_hospPref_of_isMatching hN.1 hx')
        rw [hph1] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hv | hv | hv | hv
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Fin.ext hv))
        · have hx5 : x = a5 := Fin.ext hv; exact absurd (hx5 ▸ hx') ha5_ne1
        · have hx1 : x = a1 := Fin.ext hv; rw [hx1]; exact Finset.mem_insert_self _ _
        · have hx4 : x = a4 := Fin.ext hv; exact absurd (hx4 ▸ hx') ha4_ne1
      have hocc1 : G.occupancy N h1 ≤ 2 := by
        have hle := Finset.sum_le_sum_of_subset (f := G.agentSize) hsub1
        rw [Finset.sum_pair (fin_val_ne (by dsimp [a1, a3, stFinA]; omega))] at hle
        change ∑ x ∈ N.residents h1, G.agentSize x ≤ 2; omega
      have hpref : G.AgentPrefers a4 h1 (N.hospital a4) :=
        first_choice_agentPrefers
          (by rw [RawHRS.idxOf_toHRSInstance_agentPref, hpa4]; simp [h1, stFinH])
          ((RawHRS.mem_toHRSInstance_agentPref _ _ a4 h1).2 (by rw [hpa4]; simp [h1, stFinH]))
          ha4_ne1
      exact hN.2 a4 h1 (G.isBlockingPair_of_prefers hpref ∅ (Finset.empty_subset _)
        (fun _ h => nomatch h) (by simp [hs4, hq1]; omega))
    have ha6_h2 : N.hospital a6 = some h2 := by
      by_contra ha6_ne2
      have ha6_none : N.hospital a6 = none := by
        cases h : N.hospital a6 with
        | none => rfl
        | some h' =>
          have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ a6 h').1 (hN.1.1 a6 h' h)
          rw [hpa6] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          exact absurd (by rw [h]; exact congrArg some (Fin.ext hmem)) ha6_ne2
      have hpref : G.AgentPrefers a6 h2 (N.hospital a6) := by
        rw [ha6_none]
        exact G.agentPrefers_none_of_mem
          ((RawHRS.mem_toHRSInstance_agentPref _ _ a6 h2).2 (by rw [hpa6]; simp [h2, stFinH]))
      refine hN.2 a6 h2 (G.isBlockingPair_of_prefers hpref (N.residents h2)
        (Finset.Subset.refl _) ?_ ?_)
      · intro x hx
        have hx' := (ManyToOneMatching.mem_residents).1 hx
        have hmem := (RawHRS.mem_toHRSInstance_hospPref _ _ h2 x).1
          (G.mem_hospPref_of_isMatching hN.1 hx')
        rw [hph2] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hv | hv | hv | hv
        · have hx4 : x = a4 := Fin.ext hv
          have := congrArg Fin.val (Option.some.inj (ha4_h1.symm.trans (hx4 ▸ hx')))
          dsimp [h1, h2, stFinH] at this; omega
        · have hx6 : x = a6 := Fin.ext hv; exact absurd (hx6 ▸ hx') ha6_ne2
        · have hx2 : x = a2 := Fin.ext hv; rw [hx2]
          refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ h2 a6).2 (by rw [hph2]; simp [a6, stFinA]),
            (RawHRS.mem_toHRSInstance_hospPref _ _ h2 a2).2 (by rw [hph2]; simp [a2, stFinA]), ?_⟩
          change (G.hospPref h2).idxOf a6 < (G.hospPref h2).idxOf a2
          rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hph2]
          dsimp [a6, a2, stFinA]
          rw [List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self,
            List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega), List.idxOf_cons_self]
          omega
        · have hx3 : x = a3 := Fin.ext hv
          have := congrArg Fin.val (Option.some.inj (ha3_h1.symm.trans (hx3 ▸ hx')))
          dsimp [h1, h2, stFinH] at this; omega
      · change G.occupancy N h2 - G.occupancy N h2 + G.agentSize a6 ≤ G.hospCap h2; omega
    have ha2_ne2 : N.hospital a2 ≠ some h2 := by
      intro h2'
      have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [a2, a6, stFinA]; omega))
        h2' ha6_h2
      have hcap := hN.1.2 h2; omega
    have ha2_wb : N.hospital a2 = some fw_b := ha2_cases.resolve_right ha2_ne2
    exact ⟨ha1_h1, ha2_wb, ha3_h1, ha4_h1, ha6_h2⟩

/-- **Corollary (`cor:reducXTj`, `main.tex:658`)**: In any stable matching `N` of the Section 4
reduced instance `G`, for every tied man `m_j`, exactly one of `{a_j^1, a_j^2}` is matched to its
respective second-preferred (woman) hospital (`h_a` or `h_b`). -/
theorem cor_reducXTj (I : RawCSMTI) (hI : I.IsValid) {j wa wb : ℕ} (hj : j < I.num)
    (hmp : I.manPref.getD j default = .tied wa wb)
    {N : HRSMatching (csmtiToStableHRSCore I).numAgents (csmtiToStableHRSCore I).numHospitals}
    (hN : ((csmtiToStableHRSCore I).toHRSInstance (csmtiToStableHRSCore_isValid I hI)).IsStable
      N) :
    let hj' : j < I.manPref.length := by rw [hI.manPref_length]; exact hj
    let hba : manBlockSize 12 4 I j = 12 := manBlockSize_of_tied 12 4 I hmp
    let hwa : wa < I.womanPref.length := by
      have hm := (hI.manPref_valid j hj).2.1
      rw [hmp] at hm; rw [hI.womanPref_length]
      exact hm wa (by simp)
    let hwb : wb < I.womanPref.length := by
      have hm := (hI.manPref_valid j hj).2.1
      rw [hmp] at hm; rw [hI.womanPref_length]
      exact hm wb (by simp)
    (N.hospital (stFinA I hj' (r := 0) (by omega)) = some (stFinW I hwa) ∧
     N.hospital (stFinA I hj' (r := 1) (by omega)) ≠ some (stFinW I hwb)) ∨
    (N.hospital (stFinA I hj' (r := 0) (by omega)) ≠ some (stFinW I hwa) ∧
     N.hospital (stFinA I hj' (r := 1) (by omega)) = some (stFinW I hwb)) := by
  intro hj' hba hwa hwb
  have hHge : I.womanPref.length ≤ stHospBase I j := stHospBase_ge_womanPref I j
  rcases lem_reducXTj I hI hj hmp hN with ⟨h1, h2, _, _, _⟩ | ⟨h1, h2, _, _, _⟩
  · left; refine ⟨h1, fun hbad => ?_⟩
    have := congrArg Fin.val (Option.some.inj (h2.symm.trans hbad))
    dsimp [stFinH, stFinW] at this; omega
  · right; refine ⟨fun hbad => ?_, h2⟩
    have := congrArg Fin.val (Option.some.inj (h1.symm.trans hbad))
    dsimp [stFinH, stFinW] at this; omega

end Papers.arxiv_2506_03638
