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

public import Papers.arxiv_2506_03638.OccStableReduction

/-!
# Section 3 Structural Lemmas for Occupancy-Stable Hardness

This module proves the three structural lemmas of Section 3 (`main.tex:405-436`) for the reduced
HRS instance `csmtiToOccHRSCore I`: `lem_aj3_aj4` (`lem:aj3,4`), `lem_aj1_aj2_firstChoice`
(`lem:aj1,2:1`), and `lem_aj1_aj2_notLastChoice` (`lem:aj1,2:2`).

## Main definitions

* `Papers.arxiv_2506_03638.occFinA`, `occFinH`, `occFinW`: typed `Fin` indices into the
  reduced Section 3 HRS instance.

## Main results

* `Papers.arxiv_2506_03638.lem_aj3_aj4`: `a_j^3` and `a_j^4` have equal partners in any
  occupancy-stable matching.
* `Papers.arxiv_2506_03638.lem_aj1_aj2_firstChoice`: exactly one of `a_j^1, a_j^2` gets its
  first choice in any $\mathcal{A}$-perfect occupancy-stable matching.
* `Papers.arxiv_2506_03638.lem_aj1_aj2_notLastChoice`: none of `a_j^1, a_j^2, a_s` are matched
  to their last choice.
-/

public section

namespace Papers.arxiv_2506_03638

open Cslib.Algorithms.Lean.StableMatching

/-! ### `Fin` Indexing Helpers for the Section 3 Reduced Instance -/

/-- Agent index `occAgentBase I k + r` inside `Fin (csmtiToOccHRSCore I).numAgents`. -/
@[expose] def occFinA (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 6 2 I k) : Fin (csmtiToOccHRSCore I).numAgents :=
  ⟨occAgentBase I k + r, occAgentBase_add_lt I hk hr⟩

/-- Man-gadget hospital index `occHospBase I k + r` inside
`Fin (csmtiToOccHRSCore I).numHospitals`. -/
@[expose] def occFinH (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 4 1 I k) : Fin (csmtiToOccHRSCore I).numHospitals :=
  ⟨occHospBase I k + r, occHospBase_add_lt I hk hr⟩

/-- Woman hospital index `w` inside `Fin (csmtiToOccHRSCore I).numHospitals`. -/
@[expose] def occFinW (I : RawCSMTI) {w : ℕ} (hw : w < I.womanPref.length) :
    Fin (csmtiToOccHRSCore I).numHospitals :=
  ⟨w, by rw [csmtiToOccHRSCore_numHospitals]; omega⟩

/-- Value of `occFinA`. -/
@[simp] theorem occFinA_val (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 6 2 I k) : (occFinA I hk hr).val = occAgentBase I k + r := rfl

/-- Value of `occFinH`. -/
@[simp] theorem occFinH_val (I : RawCSMTI) {k r : ℕ} (hk : k < I.manPref.length)
    (hr : r < manBlockSize 4 1 I k) : (occFinH I hk hr).val = occHospBase I k + r := rfl

/-- Value of `occFinW`. -/
@[simp] theorem occFinW_val (I : RawCSMTI) {w : ℕ} (hw : w < I.womanPref.length) :
    (occFinW I hw).val = w := rfl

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

private theorem fin_val_ne {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

/-! ### Section 3 Structural Lemmas (`lem:aj3,4`, `lem:aj1,2:1`, `lem:aj1,2:2`) -/

/-- **Lemma (`lem:aj3,4`, `main.tex:405`)**: In any occupancy-stable matching `M` of the Section 3
reduced instance `G`, agents `a_j^3` and `a_j^4` of a tied man `m_j` are either matched to the
same hospital or both unmatched (`M.hospital a_j^3 = M.hospital a_j^4`). -/
theorem lem_aj3_aj4 (I : RawCSMTI) (hI : I.IsValid) {j wa wb : ℕ} (hj : j < I.num)
    (hmp : I.manPref.getD j default = .tied wa wb)
    {M : HRSMatching (csmtiToOccHRSCore I).numAgents (csmtiToOccHRSCore I).numHospitals}
    (hM : ((csmtiToOccHRSCore I).toHRSInstance (csmtiToOccHRSCore_isValid I hI)).IsOccupancyStable
      M) :
    M.hospital (occFinA I (k := j) (by rw [hI.manPref_length]; exact hj)
        (r := 2) (by rw [manBlockSize_of_tied _ _ _ hmp]; decide)) =
      M.hospital (occFinA I (k := j) (by rw [hI.manPref_length]; exact hj)
        (r := 3) (by rw [manBlockSize_of_tied _ _ _ hmp]; decide)) := by
  set G := (csmtiToOccHRSCore I).toHRSInstance (csmtiToOccHRSCore_isValid I hI)
  have hj' : j < I.manPref.length := by rw [hI.manPref_length]; exact hj
  have hba : manBlockSize 6 2 I j = 6 := manBlockSize_of_tied 6 2 I hmp
  have hbh : manBlockSize 4 1 I j = 4 := manBlockSize_of_tied 4 1 I hmp
  let a1 := occFinA I hj' (r := 0) (by omega)
  let a2 := occFinA I hj' (r := 1) (by omega)
  let a3 := occFinA I hj' (r := 2) (by omega)
  let a4 := occFinA I hj' (r := 3) (by omega)
  let h1 := occFinH I hj' (r := 0) (by omega)
  let h2 := occFinH I hj' (r := 1) (by omega)
  have hsz1 : G.agentSize a1 = 2 := by
    rw [RawHRS.agentSize_toHRSInstance, show a1.val = occAgentBase I j + 0 from rfl,
      occ_agentSize_getD I hj' (by omega), occManAgentSizes_of_tied I hmp]; rfl
  have hsz2 : G.agentSize a2 = 2 := by
    rw [RawHRS.agentSize_toHRSInstance]; dsimp [a2, occFinA]
    rw [occ_agentSize_getD I hj' (by omega), occManAgentSizes_of_tied I hmp]; rfl
  have hsz3 : G.agentSize a3 = 1 := by
    rw [RawHRS.agentSize_toHRSInstance]; dsimp [a3, occFinA]
    rw [occ_agentSize_getD I hj' (by omega), occManAgentSizes_of_tied I hmp]; rfl
  have hsz4 : G.agentSize a4 = 1 := by
    rw [RawHRS.agentSize_toHRSInstance]; dsimp [a4, occFinA]
    rw [occ_agentSize_getD I hj' (by omega), occManAgentSizes_of_tied I hmp]; rfl
  have hq1 : G.hospCap h1 = 2 := by
    rw [RawHRS.hospCap_toHRSInstance]; exact occ_hospCap_getD I h1.isLt
  have hq2 : G.hospCap h2 = 2 := by
    rw [RawHRS.hospCap_toHRSInstance]; exact occ_hospCap_getD I h2.isLt
  have hp_a1 : (csmtiToOccHRSCore I).agentPref.getD a1.val [] =
      [occHospBase I j, wa, occHospBase I j + 2] := by
    rw [show a1.val = occAgentBase I j + 0 from rfl, occ_agentPref_getD I hj' (by omega),
      occManAgentPrefs_of_tied I hmp]; rfl
  have hp_a2 : (csmtiToOccHRSCore I).agentPref.getD a2.val [] =
      [occHospBase I j + 1, wb, occHospBase I j + 3] := by
    dsimp [a2, occFinA]; rw [occ_agentPref_getD I hj' (by omega),
      occManAgentPrefs_of_tied I hmp]; rfl
  have hp_a3 : (csmtiToOccHRSCore I).agentPref.getD a3.val [] =
      [occHospBase I j, occHospBase I j + 1] := by
    dsimp [a3, occFinA]; rw [occ_agentPref_getD I hj' (by omega),
      occManAgentPrefs_of_tied I hmp]; rfl
  have hp_a4 : (csmtiToOccHRSCore I).agentPref.getD a4.val [] =
      [occHospBase I j + 1, occHospBase I j] := by
    dsimp [a4, occFinA]; rw [occ_agentPref_getD I hj' (by omega),
      occManAgentPrefs_of_tied I hmp]; rfl
  have hp_h1 : (csmtiToOccHRSCore I).hospPref.getD h1.val [] =
      [occAgentBase I j + 3, occAgentBase I j, occAgentBase I j + 2] := by
    rw [show h1.val = occHospBase I j + 0 from rfl, occ_hospPref_getD_man I hj' (by omega),
      occManHospPrefs_of_tied I hmp]; rfl
  have hp_h2 : (csmtiToOccHRSCore I).hospPref.getD h2.val [] =
      [occAgentBase I j + 2, occAgentBase I j + 1, occAgentBase I j + 3] := by
    dsimp [h2, occFinH]; rw [occ_hospPref_getD_man I hj' (by omega),
      occManHospPrefs_of_tied I hmp]; rfl
  -- Helper: if M.hospital a3 = some h1 then M.hospital a4 = some h1
  have h31_imp_41 : M.hospital a3 = some h1 → M.hospital a4 = some h1 := by
    intro h31
    by_contra h41
    have h11 : M.hospital a1 ≠ some h1 := by
      intro heq
      have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [a1, a3, occFinA]; omega))
        heq h31
      have hcap := hM.1.2 h1; omega
    have hres : M.residents h1 = {a3} := by
      ext x
      simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton]
      constructor
      · intro hx
        have hmem := (RawHRS.mem_toHRSInstance_hospPref _ _ h1 x).1
          (G.mem_hospPref_of_isMatching hM.1 hx)
        rw [hp_h1] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · have hx' : x = a4 := Fin.ext h; exact absurd (hx' ▸ hx) h41
        · have hx' : x = a1 := Fin.ext h; exact absurd (hx' ▸ hx) h11
        · exact Fin.ext h
      · rintro rfl; exact h31
    have hocc : G.occupancy M h1 = 1 := by rw [G.occupancy_of_residents_singleton hres, hsz3]
    have hpref : G.AgentPrefers a1 h1 (M.hospital a1) :=
      first_choice_agentPrefers
        (by rw [RawHRS.idxOf_toHRSInstance_agentPref, hp_a1]; simp [h1, occFinH])
        ((RawHRS.mem_toHRSInstance_agentPref _ _ a1 h1).2 (by rw [hp_a1]; simp [h1, occFinH]))
        h11
    refine hM.2 a1 h1 (G.isOccupancyBlockingPair_of_prefers hpref {a3}
      (by rw [hres]) ?_ ?_ ?_)
    · intro b hb; rw [Finset.mem_singleton.1 hb]
      refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ h1 a1).2 (by rw [hp_h1]; simp [a1, occFinA]),
        (RawHRS.mem_toHRSInstance_hospPref _ _ h1 a3).2 (by rw [hp_h1]; simp [a3, occFinA]), ?_⟩
      change (G.hospPref h1).idxOf a1 < (G.hospPref h1).idxOf a3
      rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hp_h1]
      have hne1 : occAgentBase I j + 3 ≠ occAgentBase I j := by omega
      have hne2 : occAgentBase I j + 3 ≠ occAgentBase I j + 2 := by omega
      have hne3 : occAgentBase I j ≠ occAgentBase I j + 2 := by omega
      simp [a1, a3, occFinA, List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2,
        List.idxOf_cons_ne _ hne3, List.idxOf_cons_self]
    · simp [hocc, hsz1, hsz3, hq1]
    · simp [hsz1, hsz3]
  -- Helper: if M.hospital a3 = some h2 then M.hospital a4 = some h2
  have h32_imp_42 : M.hospital a3 = some h2 → M.hospital a4 = some h2 := by
    intro h32
    by_contra h42
    have h22 : M.hospital a2 ≠ some h2 := by
      intro heq
      have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [a2, a3, occFinA]; omega))
        heq h32
      have hcap := hM.1.2 h2; omega
    have hres : M.residents h2 = {a3} := by
      ext x
      simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton]
      constructor
      · intro hx
        have hmem := (RawHRS.mem_toHRSInstance_hospPref _ _ h2 x).1
          (G.mem_hospPref_of_isMatching hM.1 hx)
        rw [hp_h2] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · exact Fin.ext h
        · have hx' : x = a2 := Fin.ext h; exact absurd (hx' ▸ hx) h22
        · have hx' : x = a4 := Fin.ext h; exact absurd (hx' ▸ hx) h42
      · rintro rfl; exact h32
    have hocc : G.occupancy M h2 = 1 := by rw [G.occupancy_of_residents_singleton hres, hsz3]
    have hpref : G.AgentPrefers a4 h2 (M.hospital a4) :=
      first_choice_agentPrefers
        (by rw [RawHRS.idxOf_toHRSInstance_agentPref, hp_a4]; simp [h2, occFinH])
        ((RawHRS.mem_toHRSInstance_agentPref _ _ a4 h2).2 (by rw [hp_a4]; simp [h2, occFinH]))
        h42
    refine hM.2 a4 h2 (G.isOccupancyBlockingPair_of_prefers hpref ∅
      (Finset.empty_subset _) (fun _ h => nomatch h) ?_ ?_)
    · simp [hocc, hsz4, hq2]
    · simp
  -- Helper: if M.hospital a4 = some h2 then M.hospital a3 = some h2
  have h42_imp_32 : M.hospital a4 = some h2 → M.hospital a3 = some h2 := by
    intro h42
    by_contra h32
    have h22 : M.hospital a2 ≠ some h2 := by
      intro heq
      have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [a2, a4, occFinA]; omega))
        heq h42
      have hcap := hM.1.2 h2; omega
    have hres : M.residents h2 = {a4} := by
      ext x
      simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton]
      constructor
      · intro hx
        have hmem := (RawHRS.mem_toHRSInstance_hospPref _ _ h2 x).1
          (G.mem_hospPref_of_isMatching hM.1 hx)
        rw [hp_h2] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · have hx' : x = a3 := Fin.ext h; exact absurd (hx' ▸ hx) h32
        · have hx' : x = a2 := Fin.ext h; exact absurd (hx' ▸ hx) h22
        · exact Fin.ext h
      · rintro rfl; exact h42
    have hocc : G.occupancy M h2 = 1 := by rw [G.occupancy_of_residents_singleton hres, hsz4]
    have hpref : G.AgentPrefers a2 h2 (M.hospital a2) :=
      first_choice_agentPrefers
        (by rw [RawHRS.idxOf_toHRSInstance_agentPref, hp_a2]; simp [h2, occFinH])
        ((RawHRS.mem_toHRSInstance_agentPref _ _ a2 h2).2 (by rw [hp_a2]; simp [h2, occFinH]))
        h22
    refine hM.2 a2 h2 (G.isOccupancyBlockingPair_of_prefers hpref {a4}
      (by rw [hres]) ?_ ?_ ?_)
    · intro b hb; rw [Finset.mem_singleton.1 hb]
      refine ⟨(RawHRS.mem_toHRSInstance_hospPref _ _ h2 a2).2 (by rw [hp_h2]; simp [a2, occFinA]),
        (RawHRS.mem_toHRSInstance_hospPref _ _ h2 a4).2 (by rw [hp_h2]; simp [a4, occFinA]), ?_⟩
      change (G.hospPref h2).idxOf a2 < (G.hospPref h2).idxOf a4
      rw [RawHRS.idxOf_toHRSInstance_hospPref, RawHRS.idxOf_toHRSInstance_hospPref, hp_h2]
      have hne1 : occAgentBase I j + 2 ≠ occAgentBase I j + 1 := by omega
      have hne2 : occAgentBase I j + 2 ≠ occAgentBase I j + 3 := by omega
      have hne3 : occAgentBase I j + 1 ≠ occAgentBase I j + 3 := by omega
      simp [a2, a4, occFinA, List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2,
        List.idxOf_cons_ne _ hne3, List.idxOf_cons_self]
    · simp [hocc, hsz2, hsz4, hq2]
    · simp [hsz2, hsz4]
  -- Helper: if M.hospital a4 = some h1 then M.hospital a3 = some h1
  have h41_imp_31 : M.hospital a4 = some h1 → M.hospital a3 = some h1 := by
    intro h41
    by_contra h31
    have h11 : M.hospital a1 ≠ some h1 := by
      intro heq
      have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [a1, a4, occFinA]; omega))
        heq h41
      have hcap := hM.1.2 h1; omega
    have hres : M.residents h1 = {a4} := by
      ext x
      simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton]
      constructor
      · intro hx
        have hmem := (RawHRS.mem_toHRSInstance_hospPref _ _ h1 x).1
          (G.mem_hospPref_of_isMatching hM.1 hx)
        rw [hp_h1] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · exact Fin.ext h
        · have hx' : x = a1 := Fin.ext h; exact absurd (hx' ▸ hx) h11
        · have hx' : x = a3 := Fin.ext h; exact absurd (hx' ▸ hx) h31
      · rintro rfl; exact h41
    have hocc : G.occupancy M h1 = 1 := by rw [G.occupancy_of_residents_singleton hres, hsz4]
    have hpref : G.AgentPrefers a3 h1 (M.hospital a3) :=
      first_choice_agentPrefers
        (by rw [RawHRS.idxOf_toHRSInstance_agentPref, hp_a3]; simp [h1, occFinH])
        ((RawHRS.mem_toHRSInstance_agentPref _ _ a3 h1).2 (by rw [hp_a3]; simp [h1, occFinH]))
        h31
    refine hM.2 a3 h1 (G.isOccupancyBlockingPair_of_prefers hpref ∅
      (Finset.empty_subset _) (fun _ h => nomatch h) ?_ ?_)
    · simp [hocc, hsz3, hq1]
    · simp
  cases ha3 : M.hospital a3 with
  | some h =>
    have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ a3 h).1 (hM.1.1 a3 h ha3)
    rw [hp_a3] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq
    · have hh : h = h1 := Fin.ext heq; subst hh
      exact (h31_imp_41 ha3).symm
    · have hh : h = h2 := Fin.ext heq; subst hh
      exact (h32_imp_42 ha3).symm
  | none =>
    cases ha4 : M.hospital a4 with
    | none => rfl
    | some h =>
      exfalso
      have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ a4 h).1 (hM.1.1 a4 h ha4)
      rw [hp_a4] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with heq | heq
      · have hh : h = h2 := Fin.ext heq; subst hh
        have := h42_imp_32 ha4; rw [ha3] at this; cases this
      · have hh : h = h1 := Fin.ext heq; subst hh
        have := h41_imp_31 ha4; rw [ha3] at this; cases this

/-- **Lemma (`lem:aj1,2:1`, `main.tex:413`)**: In any $\mathcal{A}$-perfect occupancy-stable
matching `M` of `G`, for every tied man `m_j`, exactly one of `{a_j^1, a_j^2}` is matched to
its first-choice hospital (`h_j^1`, `h_j^2`). -/
theorem lem_aj1_aj2_firstChoice (I : RawCSMTI) (hI : I.IsValid) {j wa wb : ℕ} (hj : j < I.num)
    (hmp : I.manPref.getD j default = .tied wa wb)
    {M : HRSMatching (csmtiToOccHRSCore I).numAgents (csmtiToOccHRSCore I).numHospitals}
    (hM : ((csmtiToOccHRSCore I).toHRSInstance (csmtiToOccHRSCore_isValid I hI)).IsOccupancyStable
      M)
    (hperf : HRSInstance.IsAgentPerfect M) :
    let hj' : j < I.manPref.length := by rw [hI.manPref_length]; exact hj
    let a1 := occFinA I hj' (r := 0) (by rw [manBlockSize_of_tied _ _ _ hmp]; decide)
    let a2 := occFinA I hj' (r := 1) (by rw [manBlockSize_of_tied _ _ _ hmp]; decide)
    let h1 := occFinH I hj' (r := 0) (by rw [manBlockSize_of_tied _ _ _ hmp]; decide)
    let h2 := occFinH I hj' (r := 1) (by rw [manBlockSize_of_tied _ _ _ hmp]; decide)
    (M.hospital a1 = some h1 ∧ M.hospital a2 ≠ some h2) ∨
    (M.hospital a1 ≠ some h1 ∧ M.hospital a2 = some h2) := by
  set G := (csmtiToOccHRSCore I).toHRSInstance (csmtiToOccHRSCore_isValid I hI)
  have hj' : j < I.manPref.length := by rw [hI.manPref_length]; exact hj
  have hba : manBlockSize 6 2 I j = 6 := manBlockSize_of_tied 6 2 I hmp
  have hbh : manBlockSize 4 1 I j = 4 := manBlockSize_of_tied 4 1 I hmp
  let a1 := occFinA I hj' (r := 0) (by omega)
  let a2 := occFinA I hj' (r := 1) (by omega)
  let a3 := occFinA I hj' (r := 2) (by omega)
  let a4 := occFinA I hj' (r := 3) (by omega)
  let h1 := occFinH I hj' (r := 0) (by omega)
  let h2 := occFinH I hj' (r := 1) (by omega)
  have hsz1 : G.agentSize a1 = 2 := by
    rw [RawHRS.agentSize_toHRSInstance, show a1.val = occAgentBase I j + 0 from rfl,
      occ_agentSize_getD I hj' (by omega), occManAgentSizes_of_tied I hmp]; rfl
  have hsz2 : G.agentSize a2 = 2 := by
    rw [RawHRS.agentSize_toHRSInstance]; dsimp [a2, occFinA]
    rw [occ_agentSize_getD I hj' (by omega), occManAgentSizes_of_tied I hmp]; rfl
  have hsz3 : G.agentSize a3 = 1 := by
    rw [RawHRS.agentSize_toHRSInstance]; dsimp [a3, occFinA]
    rw [occ_agentSize_getD I hj' (by omega), occManAgentSizes_of_tied I hmp]; rfl
  have hq1 : G.hospCap h1 = 2 := by
    rw [RawHRS.hospCap_toHRSInstance]; exact occ_hospCap_getD I h1.isLt
  have hq2 : G.hospCap h2 = 2 := by
    rw [RawHRS.hospCap_toHRSInstance]; exact occ_hospCap_getD I h2.isLt
  have hp_a1 : (csmtiToOccHRSCore I).agentPref.getD a1.val [] =
      [occHospBase I j, wa, occHospBase I j + 2] := by
    rw [show a1.val = occAgentBase I j + 0 from rfl, occ_agentPref_getD I hj' (by omega),
      occManAgentPrefs_of_tied I hmp]; rfl
  have hp_a2 : (csmtiToOccHRSCore I).agentPref.getD a2.val [] =
      [occHospBase I j + 1, wb, occHospBase I j + 3] := by
    dsimp [a2, occFinA]; rw [occ_agentPref_getD I hj' (by omega),
      occManAgentPrefs_of_tied I hmp]; rfl
  have hp_a3 : (csmtiToOccHRSCore I).agentPref.getD a3.val [] =
      [occHospBase I j, occHospBase I j + 1] := by
    dsimp [a3, occFinA]; rw [occ_agentPref_getD I hj' (by omega),
      occManAgentPrefs_of_tied I hmp]; rfl
  have hp_h1 : (csmtiToOccHRSCore I).hospPref.getD h1.val [] =
      [occAgentBase I j + 3, occAgentBase I j, occAgentBase I j + 2] := by
    rw [show h1.val = occHospBase I j + 0 from rfl, occ_hospPref_getD_man I hj' (by omega),
      occManHospPrefs_of_tied I hmp]; rfl
  have hp_h2 : (csmtiToOccHRSCore I).hospPref.getD h2.val [] =
      [occAgentBase I j + 2, occAgentBase I j + 1, occAgentBase I j + 3] := by
    dsimp [h2, occFinH]; rw [occ_hospPref_getD_man I hj' (by omega),
      occManHospPrefs_of_tied I hmp]; rfl
  obtain ⟨ha3_h, ha3_eq⟩ := Option.isSome_iff_exists.1 (hperf a3)
  have ha3_mem := (RawHRS.mem_toHRSInstance_agentPref _ _ a3 ha3_h).1 (hM.1.1 a3 ha3_h ha3_eq)
  rw [hp_a3] at ha3_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha3_mem
  have h34 : M.hospital a3 = M.hospital a4 := lem_aj3_aj4 I hI hj hmp hM
  by_cases h11 : M.hospital a1 = some h1
  · refine Or.inl ⟨h11, fun h22 => ?_⟩
    change M.hospital a2 = some h2 at h22
    rcases ha3_mem with hh | hh
    · have : ha3_h = h1 := Fin.ext hh; subst this
      have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [a1, a3, occFinA]; omega))
        h11 ha3_eq
      have hcap := hM.1.2 h1; omega
    · have : ha3_h = h2 := Fin.ext hh; subst this
      have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [a2, a3, occFinA]; omega))
        h22 ha3_eq
      have hcap := hM.1.2 h2; omega
  · refine Or.inr ⟨h11, ?_⟩
    by_contra h22
    change M.hospital a2 ≠ some h2 at h22
    rcases ha3_mem with hh | hh
    · have : ha3_h = h1 := Fin.ext hh; subst this
      have ha4_eq : M.hospital a4 = some h1 := h34.symm.trans ha3_eq
      have hres2 : M.residents h2 = ∅ := by
        ext x
        simp only [ManyToOneMatching.mem_residents, Finset.notMem_empty, iff_false]
        intro hx
        have hmem := (RawHRS.mem_toHRSInstance_hospPref _ _ h2 x).1
          (G.mem_hospPref_of_isMatching hM.1 hx)
        rw [hp_h2] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · have hx' : x = a3 := Fin.ext h; subst hx'
          rw [ha3_eq] at hx; have := congrArg Fin.val (Option.some.inj hx)
          dsimp [h1, h2, occFinH] at this; omega
        · have hx' : x = a2 := Fin.ext h; exact h22 (hx' ▸ hx)
        · have hx' : x = a4 := Fin.ext h; subst hx'
          rw [ha4_eq] at hx; have := congrArg Fin.val (Option.some.inj hx)
          dsimp [h1, h2, occFinH] at this; omega
      have hpref : G.AgentPrefers a2 h2 (M.hospital a2) :=
        first_choice_agentPrefers
          (by rw [RawHRS.idxOf_toHRSInstance_agentPref, hp_a2]; simp [h2, occFinH])
          ((RawHRS.mem_toHRSInstance_agentPref _ _ a2 h2).2 (by rw [hp_a2]; simp [h2, occFinH]))
          h22
      exact hM.2 a2 h2 (G.isOccupancyBlockingPair_of_prefers hpref ∅
        (Finset.empty_subset _) (fun _ h => nomatch h)
        (by rw [G.occupancy_of_residents_empty hres2, hsz2, hq2]; simp) (by simp))
    · have : ha3_h = h2 := Fin.ext hh; subst this
      have ha4_eq : M.hospital a4 = some h2 := h34.symm.trans ha3_eq
      have hres1 : M.residents h1 = ∅ := by
        ext x
        simp only [ManyToOneMatching.mem_residents, Finset.notMem_empty, iff_false]
        intro hx
        have hmem := (RawHRS.mem_toHRSInstance_hospPref _ _ h1 x).1
          (G.mem_hospPref_of_isMatching hM.1 hx)
        rw [hp_h1] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · have hx' : x = a4 := Fin.ext h; subst hx'
          rw [ha4_eq] at hx; have := congrArg Fin.val (Option.some.inj hx)
          dsimp [h1, h2, occFinH] at this; omega
        · have hx' : x = a1 := Fin.ext h; exact h11 (hx' ▸ hx)
        · have hx' : x = a3 := Fin.ext h; subst hx'
          rw [ha3_eq] at hx; have := congrArg Fin.val (Option.some.inj hx)
          dsimp [h1, h2, occFinH] at this; omega
      have hpref : G.AgentPrefers a1 h1 (M.hospital a1) :=
        first_choice_agentPrefers
          (by rw [RawHRS.idxOf_toHRSInstance_agentPref, hp_a1]; simp [h1, occFinH])
          ((RawHRS.mem_toHRSInstance_agentPref _ _ a1 h1).2 (by rw [hp_a1]; simp [h1, occFinH]))
          h11
      exact hM.2 a1 h1 (G.isOccupancyBlockingPair_of_prefers hpref ∅
        (Finset.empty_subset _) (fun _ h => nomatch h)
        (by rw [G.occupancy_of_residents_empty hres1, hsz1, hq1]; simp) (by simp))

/-- **Lemma (`lem:aj1,2:2`, `main.tex:422`)**: In any $\mathcal{A}$-perfect occupancy-stable
matching `M` of `G`, none of `{a_j^1, a_j^2, a_s}` are matched to their last-choice hospital
(`h_{j,α}^1`, `h_{j,α}^2`, `h_{s,β}`). -/
theorem lem_aj1_aj2_notLastChoice (I : RawCSMTI) (hI : I.IsValid)
    {M : HRSMatching (csmtiToOccHRSCore I).numAgents (csmtiToOccHRSCore I).numHospitals}
    (hM : ((csmtiToOccHRSCore I).toHRSInstance (csmtiToOccHRSCore_isValid I hI)).IsOccupancyStable
      M)
    (hperf : HRSInstance.IsAgentPerfect M) :
    (∀ {j wa wb : ℕ} (hj : j < I.num) (hmp : I.manPref.getD j default = .tied wa wb),
      let hj' : j < I.manPref.length := by rw [hI.manPref_length]; exact hj
      M.hospital (occFinA I hj' (r := 0) (by rw [manBlockSize_of_tied _ _ _ hmp]; decide)) ≠
        some (occFinH I hj' (r := 2) (by rw [manBlockSize_of_tied _ _ _ hmp]; decide)) ∧
      M.hospital (occFinA I hj' (r := 1) (by rw [manBlockSize_of_tied _ _ _ hmp]; decide)) ≠
        some (occFinH I hj' (r := 3) (by rw [manBlockSize_of_tied _ _ _ hmp]; decide))) ∧
    (∀ {s we wf wg : ℕ} (hs : s < I.num) (hmp : I.manPref.getD s default = .strict we wf wg),
      let hs' : s < I.manPref.length := by rw [hI.manPref_length]; exact hs
      M.hospital (occFinA I hs' (r := 0) (by rw [manBlockSize_of_strict _ _ _ hmp]; decide)) ≠
        some (occFinH I hs' (r := 0) (by rw [manBlockSize_of_strict _ _ _ hmp]; decide))) := by
  set G := (csmtiToOccHRSCore I).toHRSInstance (csmtiToOccHRSCore_isValid I hI)
  constructor
  · intro j wa wb hj hmp hj'
    have hba : manBlockSize 6 2 I j = 6 := manBlockSize_of_tied 6 2 I hmp
    have hbh : manBlockSize 4 1 I j = 4 := manBlockSize_of_tied 4 1 I hmp
    constructor
    · intro hbad
      let a1 := occFinA I hj' (r := 0) (by omega)
      let aa1 := occFinA I hj' (r := 4) (by omega)
      let ha1 := occFinH I hj' (r := 2) (by omega)
      change M.hospital a1 = some ha1 at hbad
      obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.1 (hperf aa1)
      have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ aa1 h').1 (hM.1.1 aa1 h' hh')
      have hp : (csmtiToOccHRSCore I).agentPref.getD aa1.val [] = [occHospBase I j + 2] := by
        dsimp [aa1, occFinA]; rw [occ_agentPref_getD I hj' (by omega),
          occManAgentPrefs_of_tied I hmp]; rfl
      rw [hp] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hh'eq : h' = ha1 := Fin.ext hmem
      subst hh'eq
      have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [a1, aa1, occFinA]; omega))
        hbad hh'
      have hs1 : G.agentSize a1 = 2 := by
        rw [RawHRS.agentSize_toHRSInstance, show a1.val = occAgentBase I j + 0 from rfl,
          occ_agentSize_getD I hj' (by omega), occManAgentSizes_of_tied I hmp]; rfl
      have hs4 : G.agentSize aa1 = 1 := by
        rw [RawHRS.agentSize_toHRSInstance]; dsimp [aa1, occFinA]
        rw [occ_agentSize_getD I hj' (by omega), occManAgentSizes_of_tied I hmp]; rfl
      have hq : G.hospCap ha1 = 2 := by
        rw [RawHRS.hospCap_toHRSInstance]; exact occ_hospCap_getD I ha1.isLt
      have hcap := hM.1.2 ha1; omega
    · intro hbad
      let a2 := occFinA I hj' (r := 1) (by omega)
      let aa2 := occFinA I hj' (r := 5) (by omega)
      let ha2 := occFinH I hj' (r := 3) (by omega)
      change M.hospital a2 = some ha2 at hbad
      obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.1 (hperf aa2)
      have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ aa2 h').1 (hM.1.1 aa2 h' hh')
      have hp : (csmtiToOccHRSCore I).agentPref.getD aa2.val [] = [occHospBase I j + 3] := by
        dsimp [aa2, occFinA]; rw [occ_agentPref_getD I hj' (by omega),
          occManAgentPrefs_of_tied I hmp]; rfl
      rw [hp] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hh'eq : h' = ha2 := Fin.ext hmem
      subst hh'eq
      have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [a2, aa2, occFinA]; omega))
        hbad hh'
      have hs2 : G.agentSize a2 = 2 := by
        rw [RawHRS.agentSize_toHRSInstance]; dsimp [a2, occFinA]
        rw [occ_agentSize_getD I hj' (by omega), occManAgentSizes_of_tied I hmp]; rfl
      have hs5 : G.agentSize aa2 = 1 := by
        rw [RawHRS.agentSize_toHRSInstance]; dsimp [aa2, occFinA]
        rw [occ_agentSize_getD I hj' (by omega), occManAgentSizes_of_tied I hmp]; rfl
      have hq : G.hospCap ha2 = 2 := by
        rw [RawHRS.hospCap_toHRSInstance]; exact occ_hospCap_getD I ha2.isLt
      have hcap := hM.1.2 ha2; omega
  · intro s we wf wg hs hmp hs' hbad
    have hba : manBlockSize 6 2 I s = 2 := manBlockSize_of_strict 6 2 I hmp
    have hbh : manBlockSize 4 1 I s = 1 := manBlockSize_of_strict 4 1 I hmp
    let as0 := occFinA I hs' (r := 0) (by omega)
    let asb := occFinA I hs' (r := 1) (by omega)
    let hsb := occFinH I hs' (r := 0) (by omega)
    change M.hospital as0 = some hsb at hbad
    obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.1 (hperf asb)
    have hmem := (RawHRS.mem_toHRSInstance_agentPref _ _ asb h').1 (hM.1.1 asb h' hh')
    have hp : (csmtiToOccHRSCore I).agentPref.getD asb.val [] = [occHospBase I s] := by
      dsimp [asb, occFinA]; rw [occ_agentPref_getD I hs' (by omega),
        occManAgentPrefs_of_strict I hmp]; rfl
    rw [hp] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hh'eq : h' = hsb := Fin.ext hmem
    subst hh'eq
    have hle := sum_pair_le_occupancy (G := G) (fin_val_ne (by dsimp [as0, asb, occFinA]; omega))
      hbad hh'
    have hs0 : G.agentSize as0 = 2 := by
      rw [RawHRS.agentSize_toHRSInstance, show as0.val = occAgentBase I s + 0 from rfl,
        occ_agentSize_getD I hs' (by omega), occManAgentSizes_of_strict I hmp]; rfl
    have hs1 : G.agentSize asb = 1 := by
      rw [RawHRS.agentSize_toHRSInstance]; dsimp [asb, occFinA]
      rw [occ_agentSize_getD I hs' (by omega), occManAgentSizes_of_strict I hmp]; rfl
    have hq : G.hospCap hsb = 2 := by
      rw [RawHRS.hospCap_toHRSInstance]; exact occ_hospCap_getD I hsb.isLt
    have hcap := hM.1.2 hsb; omega


end Papers.arxiv_2506_03638
