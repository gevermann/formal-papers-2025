module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CatalyticHashCompressPhases

/-!
# Full Simulation Proof for `hashCompMachine`

This module proves `hashCompMachine_run_spec`, showing that the concrete 13-phase implicit-query
catalytic machine `hashCompMachine c ℓFn ΔFn` (`CatalyticHashCompressQuery.lean`) faithfully
executes the forward compression loop, optional greedy free-pool search, oracle evaluation, and
reverse rank-unranking catalytic restoration on every input `x` and initial catalytic tape `τ`,
within `O(log |x|)` workspace and `poly(|x|)` outer steps.
-/

public section

namespace Papers.arxiv_2512_09374

open Turing.MultiTapeTM

namespace HCCtx

/-! ### 4. Forward Loop, Middle/Greedy/Eval, and Reverse Restoration -/

private def stepF (C : HCCtx) (st : (Fin C.c1 → Bool) × List (Option Bool) × List ℕ) (k : ℕ) :=
  let τc := st.1; let mask := st.2.1; let hs := st.2.2
  if hs.length < C.q then
    let h := readBits τc (k * C.b) C.b
    if C.good hs h then (τc, mask ++ [some true], hs ++ [h])
    else
      let idx := badRank (fun u => !C.good hs u) h
      (writeBits τc (k * C.b) (C.b - C.s) idx, mask ++ [some false], hs)
  else (τc, mask ++ [none], hs)

private theorem forward_spec (C : HCCtx) :
    ∀ k ≤ C.t,
      let st := (List.range k).foldl C.stepF (C.τ, [], [])
      ∃ (d : ℕ) (maskN : List ℕ),
        d ≤ k * (2 ^ C.b + 2 * C.b + 4) ∧
        maskN.length = k ∧
        decodeMask maskN = st.2.1 ∧
        (∀ v ∈ maskN, v ≤ 2) ∧
        st.2.2.length ≤ C.q ∧
        IsGoodHashPrefix C.good C.b st.2.2 ∧
        st.2.2 = goodPrefixFromTape C.τ st.2.1 C.b k ∧
        (st.2.2.length < C.q →
          ((List.range k).filter fun j => st.2.1.getD j none == some false).length +
            st.2.2.length = k) ∧
        (∀ i : Fin C.c1, k * C.b ≤ i.val → st.1 i = C.τ i) ∧
        (∀ j < k, st.2.1.getD j none ≠ some false →
          ∀ i : Fin C.c1, j * C.b ≤ i.val → i.val < (j + 1) * C.b → st.1 i = C.τ i) ∧
        (∀ j < k, st.2.1.getD j none = some false →
          let hsj := goodPrefixFromTape C.τ st.2.1 C.b j
          hsj.length < C.q ∧ IsGoodHashPrefix C.good C.b hsj ∧
          C.good hsj (readBits C.τ (j * C.b) C.b) = false ∧
          readBits st.1 (j * C.b) (C.b - C.s) =
            badRank (fun u => !C.good hsj u) (readBits C.τ (j * C.b) C.b)) ∧
        C.Seg ⟨(C.P, (1, 0, 0, 0, 0, 1, 0, 0), [], false, false), C.τ, []⟩
          ⟨(C.P, (1, k, st.2.2.length, 0, 0, 1, 0, 0), maskN, false, false), st.1, []⟩ d := by
  classical
  have h1pow : 1 ≤ 2 ^ C.b := Nat.one_le_two_pow
  have hctb := C.hcat_tb
  intro k hk
  induction k with
  | zero =>
    exact ⟨0, [], by omega, rfl, rfl, by simp, Nat.zero_le _, isGoodHashPrefix_nil C.good C.b,
      rfl, fun _ => rfl, fun _ _ => rfl, fun _ h => by omega, fun _ h => by omega, HCSeg.refl _⟩
  | succ k ih =>
    obtain ⟨d0, maskN, hd0, hmlen, hdec, hmvs, hhslen, hpref, hhseq, hbadcnt, htail, hgoodB,
      hbadB, hseg0⟩ := ih (by omega)
    set st := (List.range k).foldl C.stepF (C.τ, [], [])
    have hstep_eq : (List.range (k + 1)).foldl C.stepF (C.τ, [], []) = C.stepF st k := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hstep_eq]
    dsimp only [stepF]
    have hmask_len : st.2.1.length = k := by rw [← hdec, decodeMask_length, hmlen]
    have hpref_ext : ∀ (v : Option Bool) (j : ℕ), j ≤ k →
        goodPrefixFromTape C.τ (st.2.1 ++ [v]) C.b j = goodPrefixFromTape C.τ st.2.1 C.b j :=
      fun v j hj => by
        dsimp only [goodPrefixFromTape_eq]; congr 1
        refine List.filter_congr fun u hu => ?_
        have hu_lt : u < st.2.1.length := by
          rw [hmask_len]; exact lt_of_lt_of_le (List.mem_range.mp hu) hj
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hu_lt]
    have hmask_lt : ∀ (v : Option Bool) (j : ℕ), j < k →
        (st.2.1 ++ [v]).getD j none = st.2.1.getD j none := fun v j hj => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < st.2.1.length)]
    have hmask_eq : ∀ v : Option Bool, (st.2.1 ++ [v]).getD k none = v := fun v => by
      simp [List.getD_eq_getElem?_getD, hmask_len]
    have hgp := goodPrefix_congr_tau (by omega : k ≤ maskN.length) (by rwa [hdec])
    have hhs_map : (List.range st.2.2.length).map
        (fun slot => readBits st.1 (nthValIdx 2 maskN slot * C.b) C.b) = st.2.2 := by
      rw [hhseq, ← hdec, ← hgp.2.2.1]; exact hgp.2.1
    have hnv_lt : ∀ slot < st.2.2.length, nthValIdx 2 maskN slot < maskN.length := by
      rw [hhseq, ← hdec, ← hgp.2.2.1]; exact hgp.2.2.2
    have hhsb : ∀ h ∈ st.2.2, h < 2 ^ C.b := isGoodHashPrefix_mem_lt hpref
    have hread_eq : readBits st.1 (k * C.b) C.b = readBits C.τ (k * C.b) C.b :=
      readBits_congr fun i h1 _ => htail i h1
    by_cases hltq : st.2.2.length < C.q
    · simp only [hltq, ↓reduceIte]
      set hval := readBits st.1 (k * C.b) C.b
      have hval_lt : hval < 2 ^ C.b := readBits_lt_pow st.1 (k * C.b) C.b
      have hread := C.phase1Read_spec k st.2.2.length maskN st.1 (by omega) hltq (by omega) hmvs
      have hmeta2 : hcQueryMeta (C.P, (2, k, st.2.2.length, 0, hval, 1, 0, 0),
          maskN, false, false) = (false, false, st.2.2.length, hval) := by
        simp [hcQueryMeta_eq]
      have hq2_eq : hcVirtualQuery C.x (C.P, (2, k, st.2.2.length, 0, hval, 1, 0, 0),
          maskN, false, false) st.1 = hashCompQuery false C.x C.Δ C.b st.2.2 hval := by
        dsimp only [hcVirtualQuery_eq]; rw [hmeta2]
        simp only [Bool.false_eq_true, ↓reduceIte, hhs_map]
      have hA2 : (hcVirtualQuery C.x (C.P, (2, k, st.2.2.length, 0, hval, 1, 0, 0),
          maskN, false, false) st.1 ∈ C.A) ↔ C.good st.2.2 hval = true := by
        rw [hq2_eq]; exact C.hA_good st.2.2 hval hltq hhsb
      have hstep2 := C.mkQueryStep 2 k st.2.2.length 0 hval 1 0 0 maskN false false st.1 []
        rfl (by simp [hashCompMachine_eq, hcStepOp_eq])
        (by omega) (by omega) hltq.le (by omega) hval_lt.le h1pow (by omega) (by omega)
        (by omega) hmvs (by rw [hmeta2]; exact hltq.le) (by rw [hmeta2]; exact hval_lt.le)
        (by rw [hmeta2]; simpa using hnv_lt)
      have hdec2 : decide (hcVirtualQuery C.x (C.P, (2, k, st.2.2.length, 0, hval, 1, 0, 0),
          maskN, false, false) st.1 ∈ C.A) = C.good st.2.2 hval := by
        cases hg : C.good st.2.2 hval <;> simp [hA2, hg]
      cases hgood : C.good st.2.2 hval
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hgood] at hdec2
        have hnext2 : C.M.next ((C.P, (2, k, st.2.2.length, 0, hval, 1, 0, 0),
              maskN, false, false),
            some (decide (hcVirtualQuery C.x (C.P, (2, k, st.2.2.length, 0, hval, 1, 0, 0),
              maskN, false, false) st.1 ∈ C.A))) =
            (C.P, (3, k, st.2.2.length, 0, hval, 1, 0, 0), maskN, false, false) := by
          rw [hdec2]; simp [hashCompMachine_eq, hcNext_eq]
        rw [hnext2] at hstep2
        have hPh3Loop : ∀ m ≤ hval, C.Seg
            ⟨(C.P, (3, k, st.2.2.length, 0, hval, 1, 0, 0), maskN, false, false), st.1, []⟩
            ⟨(C.P, (3, k, st.2.2.length, 0, hval, 1, m,
                ((List.range m).filter fun u => !C.good st.2.2 u).length),
              maskN, false, false), st.1, []⟩ m := by
          intro m hm
          induction m with
          | zero => simpa using HCSeg.refl _
          | succ m ihm =>
            have hprev := ihm (by omega)
            set cm := ((List.range m).filter fun u => !C.good st.2.2 u).length
            have hcm_le : cm ≤ 2 ^ C.b :=
              (List.length_filter_le _ _).trans (by rw [List.length_range]; omega)
            have hmeta3 : hcQueryMeta (C.P, (3, k, st.2.2.length, 0, hval, 1, m, cm),
                maskN, false, false) = (false, false, st.2.2.length, m) := by
              simp [hcQueryMeta_eq]
            have hq3_eq : hcVirtualQuery C.x (C.P, (3, k, st.2.2.length, 0, hval, 1, m, cm),
                maskN, false, false) st.1 = hashCompQuery false C.x C.Δ C.b st.2.2 m := by
              dsimp only [hcVirtualQuery_eq]; rw [hmeta3]
              simp only [Bool.false_eq_true, ↓reduceIte, hhs_map]
            have hA3 : (hcVirtualQuery C.x (C.P, (3, k, st.2.2.length, 0, hval, 1, m, cm),
                maskN, false, false) st.1 ∈ C.A) ↔ C.good st.2.2 m = true := by
              rw [hq3_eq]; exact C.hA_good st.2.2 m hltq hhsb
            have hdec3 : decide (hcVirtualQuery C.x (C.P, (3, k, st.2.2.length, 0, hval, 1, m, cm),
                maskN, false, false) st.1 ∈ C.A) = C.good st.2.2 m := by
              cases hg : C.good st.2.2 m <;> simp [hA3, hg]
            have hstep3 := C.mkQueryStep 3 k st.2.2.length 0 hval 1 m cm maskN false false st.1 []
              rfl (by simp [hashCompMachine_eq, hcStepOp_eq, show m < hval by omega])
              (by omega) (by omega) hltq.le (by omega) hval_lt.le h1pow (by omega) hcm_le
              (by omega) hmvs (by rw [hmeta3]; exact hltq.le) (by rw [hmeta3]; dsimp only; omega)
              (by rw [hmeta3]; simpa using hnv_lt)
            have hcm_succ : (if C.good st.2.2 m then cm else cm + 1) =
                ((List.range (m + 1)).filter fun u => !C.good st.2.2 u).length := by
              rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
              cases C.good st.2.2 m <;> simp [cm]
            have hnext3 : C.M.next ((C.P, (3, k, st.2.2.length, 0, hval, 1, m, cm),
                  maskN, false, false),
                some (decide (hcVirtualQuery C.x (C.P, (3, k, st.2.2.length, 0, hval, 1, m, cm),
                  maskN, false, false) st.1 ∈ C.A))) =
                (C.P, (3, k, st.2.2.length, 0, hval, 1, m + 1,
                  ((List.range (m + 1)).filter fun u => !C.good st.2.2 u).length),
                  maskN, false, false) := by
              rw [hdec3]
              simp [hashCompMachine_eq, hcNext_eq, show m < hval by omega, hcm_succ]
            rw [hnext3] at hstep3
            exact hprev.trans hstep3
        have hph3_pre := hPh3Loop hval le_rfl
        set idx := badRank (fun u => !C.good st.2.2 u) hval
        have hidx_lt : idx < 2 ^ (C.b - C.s) := by
          have hlt1 : idx < ((List.range (2 ^ C.b)).filter fun u => !C.good st.2.2 u).length :=
            badRank_lt_of_lt_and_bad hval_lt (by simp [hgood])
          have hdn := C.hdens st.2.2 hltq hpref
          exact lt_of_lt_of_le hlt1 hdn
        have hidx_le : idx ≤ 2 ^ C.b :=
          hidx_lt.le.trans (Nat.pow_le_pow_right two_pos (by omega))
        have hSb3E := C.hS_helper C.P 3 k st.2.2.length 0 hval 1 hval idx maskN false false
          (Or.inl rfl) (by omega) (by omega) hltq.le (by omega) hval_lt.le h1pow
          hval_lt.le hidx_le (by omega) hmvs
        have hstep3E := C.mkOpStep (C.P, (3, k, st.2.2.length, 0, hval, 1, hval, idx),
            maskN, false, false) st.1 [] .nop rfl
          (by simp [hashCompMachine_eq, hcStepOp_eq]) trivial (Nat.zero_le _)
          hSb3E.1 (hSb3E.2.1 0 (Nat.zero_le _))
        have hnext3E : C.M.next ((C.P, (3, k, st.2.2.length, 0, hval, 1, hval, idx),
            maskN, false, false), none) =
            (C.P, (4, k, st.2.2.length, 0, hval, 1, 0, idx), maskN, false, false) := by
          simp [hashCompMachine_eq, hcNext_eq]
        simp only [execCatOpSem_eq, hnext3E] at hstep3E
        have hph4 := C.phase4_spec k st.2.2.length hval idx maskN st.1 (by omega) hltq.le hval_lt.le
          hidx_le (by omega) hmvs
        have hseg := ((((hseg0.trans hread).trans hstep2).trans hph3_pre).trans hstep3E).trans hph4
        refine ⟨d0 + C.b + 1 + hval + 1 + (C.b - C.s + 1), maskN ++ [1],
          by rw [Nat.add_mul, one_mul]; omega, by simp [hmlen],
          by rw [decodeMask_append_singleton, hdec]; simp,
          fun v hv => by rcases List.mem_append.mp hv with h1 | h2
                         · exact hmvs v h1
                         · simp at h2; omega,
          hhslen, hpref, ?_, ?_, ?_, ?_, ?_, hseg⟩
        · dsimp only [goodPrefixFromTape_eq]
          rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
            hmask_eq (some false)]
          have hbf : (some false == some true) = false := rfl
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          rw [hhseq]; exact (hpref_ext (some false) k le_rfl).symm
        · intro _
          rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
            hmask_eq (some false), beq_self_eq_true]
          simp only [↓reduceIte, List.length_append, List.length_singleton]
          have hfl : (List.range k).filter (fun j => (st.2.1 ++ [some false]).getD j none ==
              some false) =
              (List.range k).filter fun j => st.2.1.getD j none == some false :=
            List.filter_congr fun j hj => by rw [hmask_lt _ j (List.mem_range.mp hj)]
          rw [hfl]; have := hbadcnt hltq; omega
        · intro i hi
          have hkb : k * C.b + (C.b - C.s) ≤ i.val := by
            have : (k + 1) * C.b = k * C.b + C.b := by rw [Nat.add_mul, one_mul]
            omega
          rw [writeBits_apply_of_ge st.1 hkb]
          exact htail i (by
            have : k * C.b ≤ (k + 1) * C.b := Nat.mul_le_mul_right C.b (Nat.le_succ k); omega)
        · intro j hj hne i h1 h2
          by_cases hjk : j < k
          · rw [hmask_lt _ j hjk] at hne
            have hlt_kb : i.val < k * C.b := by
              have : (j + 1) * C.b ≤ k * C.b := Nat.mul_le_mul_right C.b hjk; omega
            rw [writeBits_apply_of_lt st.1 hlt_kb]
            exact hgoodB j hjk hne i h1 h2
          · have hjeq : j = k := by omega
            subst hjeq
            rw [hmask_eq] at hne; exact absurd rfl hne
        · intro j hj hbj
          by_cases hjk : j < k
          · rw [hmask_lt _ j hjk] at hbj
            rw [hpref_ext _ j hjk.le]
            have hrc : readBits (writeBits st.1 (k * C.b) (C.b - C.s) idx) (j * C.b) (C.b - C.s) =
                readBits st.1 (j * C.b) (C.b - C.s) :=
              readBits_congr fun i _ h2 => writeBits_apply_of_lt st.1 (by
                have : (j + 1) * C.b ≤ k * C.b := Nat.mul_le_mul_right C.b hjk
                rw [Nat.add_mul, one_mul] at this; omega)
            rw [hrc]; exact hbadB j hjk hbj
          · have hjeq : j = k := by omega
            subst hjeq
            rw [hpref_ext _ j le_rfl, ← hhseq, ← hread_eq]
            have hbd : j * C.b + (C.b - C.s) ≤ C.c1 := by
              have : (j + 1) * C.b ≤ C.t * C.b := Nat.mul_le_mul_right C.b hk
              rw [Nat.add_mul, one_mul] at this; omega
            exact ⟨hltq, hpref, hgood, readBits_writeBits st.1 hidx_lt hbd⟩
      · simp only [↓reduceIte]
        rw [hgood] at hdec2
        have hnext2 : C.M.next ((C.P, (2, k, st.2.2.length, 0, hval, 1, 0, 0),
              maskN, false, false),
            some (decide (hcVirtualQuery C.x (C.P, (2, k, st.2.2.length, 0, hval, 1, 0, 0),
              maskN, false, false) st.1 ∈ C.A))) =
            (C.P, (1, k + 1, st.2.2.length + 1, 0, 0, 1, 0, 0), maskN ++ [2], false, false) := by
          rw [hdec2]; simp [hashCompMachine_eq, hcNext_eq]
        rw [hnext2] at hstep2
        have hseg := (hseg0.trans hread).trans hstep2
        refine ⟨d0 + C.b + 1, maskN ++ [2], by rw [Nat.add_mul, one_mul]; omega,
          by simp [hmlen], by rw [decodeMask_append_singleton, hdec]; simp,
          fun v hv => by rcases List.mem_append.mp hv with h1 | h2
                         · exact hmvs v h1
                         · simp at h2; omega,
          by simp; omega, isGoodHashPrefix_append_singleton hpref hval_lt hgood,
          ?_, ?_,
          fun i hi => htail i (by
            have : k * C.b ≤ (k + 1) * C.b := Nat.mul_le_mul_right C.b (Nat.le_succ k); omega),
          ?_, ?_, by simpa [List.length_append] using hseg⟩
        · dsimp only [goodPrefixFromTape_eq]
          rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
            hmask_eq (some true), beq_self_eq_true]
          simp only [↓reduceIte, List.map_append, List.map_cons, List.map_nil, hhseq, hread_eq]
          congr 1; exact (hpref_ext (some true) k le_rfl).symm
        · intro _
          rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
            hmask_eq (some true)]
          have hbf : (some true == some false) = false := rfl
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.length_append,
            List.length_singleton]
          have hfl : (List.range k).filter (fun j => (st.2.1 ++ [some true]).getD j none ==
              some false) =
              (List.range k).filter fun j => st.2.1.getD j none == some false :=
            List.filter_congr fun j hj => by rw [hmask_lt _ j (List.mem_range.mp hj)]
          rw [hfl]; have := hbadcnt hltq; omega
        · intro j hj hne i h1 h2
          by_cases hjk : j < k
          · rw [hmask_lt _ j hjk] at hne; exact hgoodB j hjk hne i h1 h2
          · have hjeq : j = k := by omega
            subst hjeq
            exact htail i h1
        · intro j hj hbj
          by_cases hjk : j < k
          · rw [hmask_lt _ j hjk] at hbj
            rw [hpref_ext _ j hjk.le]; exact hbadB j hjk hbj
          · have hjeq : j = k := by omega
            subst hjeq
            rw [hmask_eq] at hbj; simp at hbj
    · simp only [hltq, ↓reduceIte]
      have hSb1 := C.hS_helper C.P 1 k st.2.2.length 0 0 1 0 0 maskN false false (Or.inl rfl)
        (by omega) (by omega) hhslen (by omega) (by omega) h1pow (by omega) (by omega)
        (by omega) hmvs
      have hstep1 := C.mkOpStep (C.P, (1, k, st.2.2.length, 0, 0, 1, 0, 0), maskN, false, false)
        st.1 [] .nop rfl
        (by simp [hashCompMachine_eq, hcStepOp_eq, show k < C.t by omega, hltq])
        trivial (Nat.zero_le _) hSb1.1 (hSb1.2.1 0 (Nat.zero_le _))
      have hnext1 : C.M.next ((C.P, (1, k, st.2.2.length, 0, 0, 1, 0, 0), maskN, false, false),
          none) = (C.P, (1, k + 1, st.2.2.length, 0, 0, 1, 0, 0), maskN ++ [0], false, false) := by
        simp [hashCompMachine_eq, hcNext_eq, show k < C.t by omega, hltq]
      simp only [execCatOpSem_eq, hnext1] at hstep1
      refine ⟨d0 + 1, maskN ++ [0], by rw [Nat.add_mul, one_mul]; omega,
        by simp [hmlen], by rw [decodeMask_append_singleton, hdec]; simp,
        fun v hv => by rcases List.mem_append.mp hv with h1 | h2
                       · exact hmvs v h1
                       · simp at h2; omega,
        hhslen, hpref, ?_, False.elim,
        fun i hi => htail i (by
          have : k * C.b ≤ (k + 1) * C.b := Nat.mul_le_mul_right C.b (Nat.le_succ k); omega),
        ?_, ?_, hseg0.trans hstep1⟩
      · dsimp only [goodPrefixFromTape_eq]
        rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, hmask_eq none]
        have hbf : (none == some true) = false := rfl
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [hhseq]; exact (hpref_ext none k le_rfl).symm
      · intro j hj hne i h1 h2
        by_cases hjk : j < k
        · rw [hmask_lt _ j hjk] at hne; exact hgoodB j hjk hne i h1 h2
        · have hjeq : j = k := by omega
          subst hjeq
          exact htail i h1
      · intro j hj hbj
        by_cases hjk : j < k
        · rw [hmask_lt _ j hjk] at hbj
          rw [hpref_ext _ j hjk.le]; exact hbadB j hjk hbj
        · have hjeq : j = k := by omega
          subst hjeq
          rw [hmask_eq] at hbj; simp at hbj

private theorem midAndEval_spec (C : HCCtx) (maskN : List ℕ) (τ1 : Fin C.c1 → Bool) (hs1 : List ℕ)
    (hmlenT : maskN.length = C.t) (hmvsT : ∀ v ∈ maskN, v ≤ 2)
    (hhslenT : hs1.length ≤ C.q) (hprefT : IsGoodHashPrefix C.good C.b hs1)
    (hhseqT : hs1 = goodPrefixFromTape C.τ (decodeMask maskN) C.b C.t)
    (hbadcntT : hs1.length < C.q →
      ((List.range C.t).filter fun j => (decodeMask maskN).getD j none == some false).length +
        hs1.length = C.t)
    (htailT : ∀ i : Fin C.c1, C.t * C.b ≤ i.val → τ1 i = C.τ i)
    (hgoodBT : ∀ j < C.t, (decodeMask maskN).getD j none ≠ some false →
      ∀ i : Fin C.c1, j * C.b ≤ i.val → i.val < (j + 1) * C.b → τ1 i = C.τ i)
    (hbadBT : ∀ j < C.t, (decodeMask maskN).getD j none = some false →
      let hsj := goodPrefixFromTape C.τ (decodeMask maskN) C.b j
      hsj.length < C.q ∧ IsGoodHashPrefix C.good C.b hsj ∧
      C.good hsj (readBits C.τ (j * C.b) C.b) = false ∧
      readBits τ1 (j * C.b) (C.b - C.s) =
        badRank (fun u => !C.good hsj u) (readBits C.τ (j * C.b) C.b)) :
    ∃ (dPre : ℕ) (useFree : Bool) (hsGood : List ℕ) (τEval : Fin C.c1 → Bool),
      dPre + 1 ≤ C.q * (2 ^ C.b + C.b + 3) + 4 ∧
      hsGood.length = C.q ∧
      IsGoodHashPrefix C.good C.b hsGood ∧
      hsGood = (List.range C.q).map (fun slot =>
        if useFree then readFreeWord τEval (decodeMask maskN) C.b C.s slot
        else readBits τEval (nthValIdx 2 maskN slot * C.b) C.b) ∧
      (if useFree then
        C.q * C.b ≤ ((List.range maskN.length).filter fun j =>
          (decodeMask maskN).getD j none == some false).length * C.s
      else ∀ slot < C.q, nthValIdx 2 maskN slot < maskN.length) ∧
      (∀ i : Fin C.c1, C.t * C.b ≤ i.val → τEval i = C.τ i) ∧
      (∀ j < C.t, (decodeMask maskN).getD j none ≠ some false →
        ∀ i : Fin C.c1, j * C.b ≤ i.val → i.val < (j + 1) * C.b → τEval i = C.τ i) ∧
      (∀ j < C.t, (decodeMask maskN).getD j none = some false →
        let hsj := goodPrefixFromTape C.τ (decodeMask maskN) C.b j
        hsj.length < C.q ∧ IsGoodHashPrefix C.good C.b hsj ∧
        C.good hsj (readBits C.τ (j * C.b) C.b) = false ∧
        readBits τEval (j * C.b) (C.b - C.s) =
          badRank (fun u => !C.good hsj u) (readBits C.τ (j * C.b) C.b)) ∧
      C.Seg ⟨(C.P, (1, C.t, hs1.length, 0, 0, 1, 0, 0), maskN, false, false), τ1, []⟩
        ⟨(C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, useFree), τEval, []⟩ dPre ∧
      C.Seg ⟨(C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, useFree), τEval, []⟩
        ⟨(C.P, (8, C.t, hs1.length, 0, 0, 1, 0, 0), maskN, C.eval hsGood, useFree),
          τEval, []⟩ 1 := by
  classical
  have h1pow : 1 ≤ 2 ^ C.b := Nat.one_le_two_pow
  have hctb := C.hcat_tb
  by_cases hfull : hs1.length = C.q
  · have hSb1E := C.hS_helper C.P 1 C.t hs1.length 0 0 1 0 0 maskN false false (Or.inl rfl)
      (by omega) (by omega) hhslenT (by omega) (by omega) h1pow (by omega) (by omega)
      (by omega) hmvsT
    have hstep1E := C.mkOpStep (C.P, (1, C.t, hs1.length, 0, 0, 1, 0, 0), maskN, false, false)
      τ1 [] .nop rfl (by simp [hashCompMachine_eq, hcStepOp_eq]) trivial (Nat.zero_le _)
      hSb1E.1 (hSb1E.2.1 0 (Nat.zero_le _))
    have hnext1E : C.M.next ((C.P, (1, C.t, hs1.length, 0, 0, 1, 0, 0), maskN, false, false),
        none) = (C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, false) := by
      simp [hashCompMachine_eq, hcNext_eq, hfull]
    simp only [execCatOpSem_eq, hnext1E] at hstep1E
    have hgpT := goodPrefix_congr_tau (by omega : C.t ≤ maskN.length) hgoodBT
    have hhs1_map : (List.range C.q).map
        (fun slot => readBits τ1 (nthValIdx 2 maskN slot * C.b) C.b) = hs1 := by
      rw [← hfull, hhseqT, ← hgpT.2.2.1]; exact hgpT.2.1
    have hnvT : ∀ slot < C.q, nthValIdx 2 maskN slot < maskN.length := by
      rw [← hfull, hhseqT, ← hgpT.2.2.1]; exact hgpT.2.2.2
    have hhs1b : ∀ h ∈ hs1, h < 2 ^ C.b := isGoodHashPrefix_mem_lt hprefT
    have hmeta7 : hcQueryMeta (C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, false) =
        (true, false, C.q, 0) := by simp [hcQueryMeta_eq]
    have hq7_eq : hcVirtualQuery C.x (C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, false)
        τ1 = hashCompQuery true C.x C.Δ C.b hs1 0 := by
      dsimp only [hcVirtualQuery_eq]; rw [hmeta7]
      simp only [Bool.false_eq_true, ↓reduceIte, hhs1_map]
    have hA7 : (hcVirtualQuery C.x (C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, false)
        τ1 ∈ C.A) ↔ C.eval hs1 = true := by
      rw [hq7_eq]; exact C.hA_eval hs1 hfull hhs1b
    have hdec7 : decide (hcVirtualQuery C.x (C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0),
        maskN, false, false) τ1 ∈ C.A) = C.eval hs1 := by
      cases he : C.eval hs1 <;> simp [hA7, he]
    have hstep7 := C.mkQueryStep 7 0 hs1.length 0 0 1 0 0 maskN false false τ1 []
      rfl (by simp [hashCompMachine_eq, hcStepOp_eq])
      (by omega) (by omega) hhslenT (by omega) (by omega) h1pow (by omega) (by omega)
      (by omega) hmvsT (by rw [hmeta7]) (by rw [hmeta7]; exact Nat.zero_le _)
      (by rw [hmeta7]; simpa using hnvT)
    have hnext7 : C.M.next ((C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, false),
          some (decide (hcVirtualQuery C.x (C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0),
            maskN, false, false) τ1 ∈ C.A))) =
        (C.P, (8, C.t, hs1.length, 0, 0, 1, 0, 0), maskN, C.eval hs1, false) := by
      rw [hdec7]; simp [hashCompMachine_eq, hcNext_eq]
    rw [hnext7] at hstep7
    exact ⟨1, false, hs1, τ1, by omega, hfull, hprefT, by simpa using hhs1_map.symm,
      by simpa using hnvT, htailT, hgoodBT, hbadBT, hstep1E, hstep7⟩
  · have hltq : hs1.length < C.q := lt_of_le_of_ne hhslenT hfull
    have hbad_ge : C.t - C.q ≤ ((List.range maskN.length).filter fun j =>
        (decodeMask maskN).getD j none == some false).length := by
      rw [hmlenT]; have := hbadcntT hltq; omega
    have hfree_tot : C.q * C.b ≤ ((List.range maskN.length).filter fun j =>
        (decodeMask maskN).getD j none == some false).length * C.s :=
      C.hfree_cap.trans (Nat.mul_le_mul_right C.s hbad_ge)
    have hSb1E := C.hS_helper C.P 1 C.t hs1.length 0 0 1 0 0 maskN false false (Or.inl rfl)
      (by omega) (by omega) hhslenT (by omega) (by omega) h1pow (by omega) (by omega)
      (by omega) hmvsT
    have hstep1E := C.mkOpStep (C.P, (1, C.t, hs1.length, 0, 0, 1, 0, 0), maskN, false, false)
      τ1 [] .nop rfl (by simp [hashCompMachine_eq, hcStepOp_eq]) trivial (Nat.zero_le _)
      hSb1E.1 (hSb1E.2.1 0 (Nat.zero_le _))
    have hnext1E : C.M.next ((C.P, (1, C.t, hs1.length, 0, 0, 1, 0, 0), maskN, false, false),
        none) = (C.P, (5, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, true) := by
      simp [hashCompMachine_eq, hcNext_eq, hfull]
    simp only [execCatOpSem_eq, hnext1E] at hstep1E
    have hGreedy : ∀ m ≤ C.q, ∃ (dG : ℕ) (hsm : List ℕ) (τm : Fin C.c1 → Bool),
        dG ≤ m * (2 ^ C.b + C.b + 3) ∧
        hsm.length = m ∧
        IsGoodHashPrefix C.good C.b hsm ∧
        hsm = (List.range m).map (fun slot => readFreeWord τm (decodeMask maskN) C.b C.s slot) ∧
        (∀ i : Fin C.c1, C.t * C.b ≤ i.val → τm i = C.τ i) ∧
        (∀ j < C.t, (decodeMask maskN).getD j none ≠ some false →
          ∀ i : Fin C.c1, j * C.b ≤ i.val → i.val < (j + 1) * C.b → τm i = C.τ i) ∧
        (∀ j < C.t, (decodeMask maskN).getD j none = some false →
          let hsj := goodPrefixFromTape C.τ (decodeMask maskN) C.b j
          hsj.length < C.q ∧ IsGoodHashPrefix C.good C.b hsj ∧
          C.good hsj (readBits C.τ (j * C.b) C.b) = false ∧
          readBits τm (j * C.b) (C.b - C.s) =
            badRank (fun u => !C.good hsj u) (readBits C.τ (j * C.b) C.b)) ∧
        C.Seg ⟨(C.P, (5, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, true), τ1, []⟩
          ⟨(C.P, (5, m, hs1.length, 0, 0, 1, 0, 0), maskN, false, true), τm, []⟩ dG := by
      intro m hm
      induction m with
      | zero =>
        exact ⟨0, [], τ1, by omega, rfl, isGoodHashPrefix_nil C.good C.b, rfl, htailT,
          hgoodBT, hbadBT, HCSeg.refl _⟩
      | succ m ih =>
        obtain ⟨d0, hsm, τm, hd0, hml, hpref_m, hread_m, hgtail, hggood, hgbad, hsegm⟩ :=
          ih (by omega)
        have hsmb : ∀ h ∈ hsm, h < 2 ^ C.b := isGoodHashPrefix_mem_lt hpref_m
        obtain ⟨candG, hcand_lt, hcand_good, hcand_min⟩ :=
          exists_least_good C.hs_pos C.hsb
            (C.hdens hsm (show hsm.length < C.q by omega) hpref_m)
        have hfree_m : m * C.b ≤ ((List.range maskN.length).filter fun j =>
            (decodeMask maskN).getD j none == some false).length * C.s :=
          (Nat.mul_le_mul_right C.b (by omega)).trans hfree_tot
        have hfree_m1 : (m + 1) * C.b ≤ ((List.range maskN.length).filter fun j =>
            (decodeMask maskN).getD j none == some false).length * C.s :=
          (Nat.mul_le_mul_right C.b hm).trans hfree_tot
        have hPh5Loop : ∀ u ≤ candG, C.Seg
            ⟨(C.P, (5, m, hs1.length, 0, 0, 1, 0, 0), maskN, false, true), τm, []⟩
            ⟨(C.P, (5, m, hs1.length, 0, 0, 1, u, 0), maskN, false, true), τm, []⟩ u := by
          intro u hu
          induction u with
          | zero => exact HCSeg.refl _
          | succ u ihu =>
            have hprev := ihu (by omega)
            have hmeta5 : hcQueryMeta (C.P, (5, m, hs1.length, 0, 0, 1, u, 0),
                maskN, false, true) = (false, true, m, u) := by simp [hcQueryMeta_eq]
            have hq5_eq : hcVirtualQuery C.x (C.P, (5, m, hs1.length, 0, 0, 1, u, 0),
                maskN, false, true) τm = hashCompQuery false C.x C.Δ C.b hsm u := by
              dsimp only [hcVirtualQuery_eq]; rw [hmeta5]
              simp only [↓reduceIte, ← hread_m]
            have hA5 : (hcVirtualQuery C.x (C.P, (5, m, hs1.length, 0, 0, 1, u, 0),
                maskN, false, true) τm ∈ C.A) ↔ C.good hsm u = true := by
              rw [hq5_eq]; exact C.hA_good hsm u (show hsm.length < C.q by omega) hsmb
            have hdec5 : decide (hcVirtualQuery C.x (C.P, (5, m, hs1.length, 0, 0, 1, u, 0),
                maskN, false, true) τm ∈ C.A) = false := by
              simp [hA5, hcand_min u (by omega)]
            have hstep5 := C.mkQueryStep 5 m hs1.length 0 0 1 u 0 maskN false true τm []
              rfl (by simp [hashCompMachine_eq, hcStepOp_eq, show m < C.q by omega])
              (by omega) (by omega) hhslenT (by omega) (by omega) h1pow (by omega) (by omega)
              (by omega) hmvsT (by rw [hmeta5]; dsimp only; omega)
              (by rw [hmeta5]; dsimp only; omega)
              (by rw [hmeta5]; simpa using hfree_m)
            have hnext5 : C.M.next ((C.P, (5, m, hs1.length, 0, 0, 1, u, 0), maskN, false, true),
                  some (decide (hcVirtualQuery C.x (C.P, (5, m, hs1.length, 0, 0, 1, u, 0),
                    maskN, false, true) τm ∈ C.A))) =
                (C.P, (5, m, hs1.length, 0, 0, 1, u + 1, 0), maskN, false, true) := by
              rw [hdec5]; simp [hashCompMachine_eq, hcNext_eq, show m < C.q by omega]
            rw [hnext5] at hstep5
            exact hprev.trans hstep5
        have hpre5 := hPh5Loop candG le_rfl
        have hmeta5G : hcQueryMeta (C.P, (5, m, hs1.length, 0, 0, 1, candG, 0),
            maskN, false, true) = (false, true, m, candG) := by simp [hcQueryMeta_eq]
        have hq5G_eq : hcVirtualQuery C.x (C.P, (5, m, hs1.length, 0, 0, 1, candG, 0),
            maskN, false, true) τm = hashCompQuery false C.x C.Δ C.b hsm candG := by
          dsimp only [hcVirtualQuery_eq]; rw [hmeta5G]
          simp only [↓reduceIte, ← hread_m]
        have hA5G : (hcVirtualQuery C.x (C.P, (5, m, hs1.length, 0, 0, 1, candG, 0),
            maskN, false, true) τm ∈ C.A) ↔ C.good hsm candG = true := by
          rw [hq5G_eq]; exact C.hA_good hsm candG (show hsm.length < C.q by omega) hsmb
        have hdec5G : decide (hcVirtualQuery C.x (C.P, (5, m, hs1.length, 0, 0, 1, candG, 0),
            maskN, false, true) τm ∈ C.A) = true := by
          simp [hA5G, hcand_good]
        have hstep5G := C.mkQueryStep 5 m hs1.length 0 0 1 candG 0 maskN false true τm []
          rfl (by simp [hashCompMachine_eq, hcStepOp_eq, show m < C.q by omega])
          (by omega) (by omega) hhslenT (by omega) (by omega) h1pow hcand_lt.le (by omega)
          (by omega) hmvsT (by rw [hmeta5G]; dsimp only; omega)
          (by rw [hmeta5G]; exact hcand_lt.le)
          (by rw [hmeta5G]; simpa using hfree_m)
        have hnext5G : C.M.next ((C.P, (5, m, hs1.length, 0, 0, 1, candG, 0), maskN, false, true),
              some (decide (hcVirtualQuery C.x (C.P, (5, m, hs1.length, 0, 0, 1, candG, 0),
                maskN, false, true) τm ∈ C.A))) =
            (C.P, (6, m, hs1.length, 0, candG, 1, 0, 0), maskN, false, true) := by
          rw [hdec5G]; simp [hashCompMachine_eq, hcNext_eq, show m < C.q by omega]
        rw [hnext5G] at hstep5G
        have hph6 := C.phase6_spec m hs1.length candG maskN τm (by omega) hhslenT hcand_lt.le
          hmlenT hmvsT hfree_m1
        set τm1 := writeFreeWord τm (decodeMask maskN) C.b C.s m candG
        have hdiv_m : ∀ u < C.b, (m * C.b + u) / C.s <
            ((List.range (decodeMask maskN).length).filter fun k =>
              (decodeMask maskN).getD k none == some false).length := fun u hu =>
          Nat.div_lt_of_lt_mul (by
            rw [decodeMask_length, Nat.mul_comm C.s]
            have : m * C.b + u < (m + 1) * C.b := by rw [Nat.add_mul, one_mul]; omega
            exact lt_of_lt_of_le this hfree_m1)
        refine ⟨d0 + candG + 1 + (C.b + 1), hsm ++ [candG], τm1,
          by rw [Nat.add_mul, one_mul]; omega, by simp [hml],
          isGoodHashPrefix_append_singleton hpref_m hcand_lt hcand_good, ?_, ?_, ?_, ?_,
          ((hsegm.trans hpre5).trans hstep5G).trans hph6⟩
        · rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, hread_m]
          congr 1
          · refine List.map_congr_left fun slot hslot => ?_
            have hsl : slot < m := List.mem_range.mp hslot
            refine (readFreeWord_congr fun u hu _ =>
              writeFreeWord_apply_of_ne τm (decodeMask maskN) C.b C.s m candG fun u' hu' heq =>
                ?_).symm
            have hdiv_s : (slot * C.b + u) / C.s <
                ((List.range (decodeMask maskN).length).filter fun k =>
                  (decodeMask maskN).getD k none == some false).length :=
              Nat.div_lt_of_lt_mul (by
                rw [decodeMask_length, Nat.mul_comm C.s]
                have h1 : slot * C.b + u < (slot + 1) * C.b := by rw [Nat.add_mul, one_mul]; omega
                have h2 : (slot + 1) * C.b ≤ (m + 1) * C.b := Nat.mul_le_mul_right C.b (by omega)
                exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hfree_m1)
            have hinj := freeBitPos_injective C.hs_pos C.hsb.le (hdiv_m u' hu') hdiv_s heq
            have h1 : (slot + 1) * C.b ≤ m * C.b := Nat.mul_le_mul_right C.b hsl
            rw [Nat.add_mul, one_mul] at h1; omega
          · congr 1
            exact (readFreeWord_writeFreeWord τm C.hs_pos C.hsb.le hcand_lt
              (by rwa [decodeMask_length]) (by rw [decodeMask_length, hmlenT]; exact hctb)).symm
        · intro i hi
          dsimp only [τm1]
          rw [writeFreeWord_apply_of_ne τm (decodeMask maskN) C.b C.s m candG fun u hu heq => ?_]
          · exact hgtail i hi
          · have hlt := freeBitPos_lt C.hs_pos C.hsb.le (hdiv_m u hu)
            rw [decodeMask_length, hmlenT] at hlt; omega
        · intro j hj hgj i h1 h2
          dsimp only [τm1]
          rw [writeFreeWord_apply_of_ne τm (decodeMask maskN) C.b C.s m candG fun u hu =>
            freeBitPos_disjoint_good_and_rank C.hs_pos C.hsb.le (hdiv_m u hu) ⟨h1, h2⟩ (Or.inl hgj)]
          exact hggood j hj hgj i h1 h2
        · intro j hj hbj
          obtain ⟨h1, h2, h3, h4⟩ := hgbad j hj hbj
          refine ⟨h1, h2, h3, ?_⟩
          have hrc : readBits τm1 (j * C.b) (C.b - C.s) = readBits τm (j * C.b) (C.b - C.s) :=
            readBits_congr fun i hi1 hi2 =>
              writeFreeWord_apply_of_ne τm (decodeMask maskN) C.b C.s m candG fun u hu =>
                freeBitPos_disjoint_good_and_rank C.hs_pos C.hsb.le (hdiv_m u hu)
                  ⟨hi1, by rw [Nat.add_mul, one_mul]; omega⟩ (Or.inr hi2)
          rw [hrc, h4]
    obtain ⟨dG, hsq, τq, hdG, hqlen, hqpref, hqread, hqtail, hqgood, hqbad, hsegG⟩ :=
      hGreedy C.q le_rfl
    have hsqb : ∀ h ∈ hsq, h < 2 ^ C.b := isGoodHashPrefix_mem_lt hqpref
    have hSb5E := C.hS_helper C.P 5 C.q hs1.length 0 0 1 0 0 maskN false true (Or.inl rfl)
      (by omega) (by omega) hhslenT (by omega) (by omega) h1pow (by omega) (by omega)
      (by omega) hmvsT
    have hstep5E := C.mkOpStep (C.P, (5, C.q, hs1.length, 0, 0, 1, 0, 0), maskN, false, true)
      τq [] .nop rfl (by simp [hashCompMachine_eq, hcStepOp_eq]) trivial (Nat.zero_le _)
      hSb5E.1 (hSb5E.2.1 0 (Nat.zero_le _))
    have hnext5E : C.M.next ((C.P, (5, C.q, hs1.length, 0, 0, 1, 0, 0), maskN, false, true), none) =
        (C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, true) := by
      simp [hashCompMachine_eq, hcNext_eq]
    simp only [execCatOpSem_eq, hnext5E] at hstep5E
    have hmeta7 : hcQueryMeta (C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, true) =
        (true, true, C.q, 0) := by simp [hcQueryMeta_eq]
    have hq7_eq : hcVirtualQuery C.x (C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, true)
        τq = hashCompQuery true C.x C.Δ C.b hsq 0 := by
      dsimp only [hcVirtualQuery_eq]; rw [hmeta7]
      simp only [↓reduceIte, ← hqread]
    have hA7 : (hcVirtualQuery C.x (C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, true)
        τq ∈ C.A) ↔ C.eval hsq = true := by
      rw [hq7_eq]; exact C.hA_eval hsq hqlen hsqb
    have hdec7 : decide (hcVirtualQuery C.x (C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0),
        maskN, false, true) τq ∈ C.A) = C.eval hsq := by
      cases he : C.eval hsq <;> simp [hA7, he]
    have hstep7 := C.mkQueryStep 7 0 hs1.length 0 0 1 0 0 maskN false true τq []
      rfl (by simp [hashCompMachine_eq, hcStepOp_eq])
      (by omega) (by omega) hhslenT (by omega) (by omega) h1pow (by omega) (by omega)
      (by omega) hmvsT (by rw [hmeta7]) (by rw [hmeta7]; exact Nat.zero_le _)
      (by rw [hmeta7]; simpa using hfree_tot)
    have hnext7 : C.M.next ((C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0), maskN, false, true),
          some (decide (hcVirtualQuery C.x (C.P, (7, 0, hs1.length, 0, 0, 1, 0, 0),
            maskN, false, true) τq ∈ C.A))) =
        (C.P, (8, C.t, hs1.length, 0, 0, 1, 0, 0), maskN, C.eval hsq, true) := by
      rw [hdec7]; simp [hashCompMachine_eq, hcNext_eq]
    rw [hnext7] at hstep7
    exact ⟨1 + dG + 1, true, hsq, τq, by omega, hqlen, hqpref, by simpa using hqread,
      by simpa using hfree_tot, hqtail, hqgood, hqbad, (hstep1E.trans hsegG).trans hstep5E, hstep7⟩

private theorem restore_spec (C : HCCtx) (maskN : List ℕ) (mG : ℕ) (ansBit useFree : Bool)
    (hmlenT : maskN.length = C.t) (hmvsT : ∀ v ∈ maskN, v ≤ 2) (hmG : mG ≤ C.q) :
    ∀ k ≤ C.t, ∀ (τc : Fin C.c1 → Bool),
      (∀ i : Fin C.c1, k * C.b ≤ i.val → τc i = C.τ i) →
      (∀ j < k, (decodeMask maskN).getD j none ≠ some false →
        ∀ i : Fin C.c1, j * C.b ≤ i.val → i.val < (j + 1) * C.b → τc i = C.τ i) →
      (∀ j < k, (decodeMask maskN).getD j none = some false →
        let hsj := goodPrefixFromTape C.τ (decodeMask maskN) C.b j
        hsj.length < C.q ∧ IsGoodHashPrefix C.good C.b hsj ∧
        C.good hsj (readBits C.τ (j * C.b) C.b) = false ∧
        readBits τc (j * C.b) (C.b - C.s) =
          badRank (fun u => !C.good hsj u) (readBits C.τ (j * C.b) C.b)) →
      ∃ dR ≤ k * (2 ^ C.b + 2 * C.b + 5),
        C.Seg ⟨(C.P, (8, k, mG, 0, 0, 1, 0, 0), maskN, ansBit, useFree), τc, []⟩
          ⟨(C.P, (8, 0, mG, 0, 0, 1, 0, 0), maskN, ansBit, useFree), C.τ, []⟩ dR := by
  classical
  have h1pow : 1 ≤ 2 ^ C.b := Nat.one_le_two_pow
  have hctb := C.hcat_tb
  intro k hk
  induction k with
  | zero =>
    intro τc htail0 _ _
    have heq : τc = C.τ := funext fun i => htail0 i (by omega)
    subst heq
    exact ⟨0, by omega, HCSeg.refl _⟩
  | succ k ih =>
    intro τc htailk hgoodk hbadk
    have hSb8 := C.hS_helper C.P 8 (k + 1) mG 0 0 1 0 0 maskN ansBit useFree
      (Or.inl rfl) (by omega) (by omega) hmG (by omega) (by omega) h1pow (by omega)
      (by omega) (by omega) hmvsT
    have hstep8 := C.mkOpStep
      (C.P, (8, k + 1, mG, 0, 0, 1, 0, 0), maskN, ansBit, useFree)
      τc [] .nop rfl (by simp [hashCompMachine_eq, hcStepOp_eq]) trivial (Nat.zero_le _)
      hSb8.1 (hSb8.2.1 0 (Nat.zero_le _))
    by_cases hbad1 : maskN.getD k 0 = 1
    · have hdm_k : (decodeMask maskN).getD k none = some false := by
        rw [decodeMask_getD (by omega : k < maskN.length), hbad1]; rfl
      have hbad1' : maskN[k]?.getD 0 = 1 := by simpa [List.getD_eq_getElem?_getD] using hbad1
      have hnext8 : C.M.next ((C.P, (8, k + 1, mG, 0, 0, 1, 0, 0), maskN, ansBit, useFree), none) =
          (C.P, (9, k, mG, 0, 0, 1, 0, 0), maskN, ansBit, useFree) := by
        simp [hashCompMachine_eq, hcNext_eq, hbad1']
      simp only [execCatOpSem_eq, hnext8] at hstep8
      have hph9 := C.phase9Read_spec k mG maskN ansBit useFree τc (by omega) hmG (by omega) hmvsT
      obtain ⟨hsk_lt, hsk_pref, hsk_bad, hrank_eq⟩ := hbadk k (Nat.lt_succ_self k) hdm_k
      set hsk := goodPrefixFromTape C.τ (decodeMask maskN) C.b k
      set hOrig := readBits C.τ (k * C.b) C.b
      set rank := badRank (fun u => !C.good hsk u) hOrig
      have hOrig_lt : hOrig < 2 ^ C.b := readBits_lt_pow C.τ (k * C.b) C.b
      have hrank_le : rank ≤ 2 ^ C.b :=
        (List.length_filter_le _ _).trans (by rw [List.length_range]; exact hOrig_lt.le)
      have hsk_b : ∀ h ∈ hsk, h < 2 ^ C.b := isGoodHashPrefix_mem_lt hsk_pref
      have hgpk := goodPrefix_congr_tau (by omega : k ≤ maskN.length)
        (fun j hj => hgoodk j (Nat.lt_trans hj (Nat.lt_succ_self k)))
      have hPh10Loop : ∀ m ≤ hOrig, C.Seg
          ⟨(C.P, (10, k, mG, 0, rank, 1, 0, 0), maskN, ansBit, useFree), τc, []⟩
          ⟨(C.P, (10, k, mG, 0, rank, 1, m,
              ((List.range m).filter fun u => !C.good hsk u).length),
            maskN, ansBit, useFree), τc, []⟩ m := by
        intro m hm
        induction m with
        | zero => simpa using HCSeg.refl _
        | succ m ihm =>
          have hprev := ihm (by omega)
          set cm := ((List.range m).filter fun u => !C.good hsk u).length
          have hcm_le : cm ≤ 2 ^ C.b :=
            (List.length_filter_le _ _).trans (by rw [List.length_range]; omega)
          have hmeta10 : hcQueryMeta (C.P, (10, k, mG, 0, rank, 1, m, cm),
              maskN, ansBit, useFree) = (false, false, countGoodBefore maskN k, m) := by
            simp [hcQueryMeta_eq]
          have hq10_eq : hcVirtualQuery C.x (C.P, (10, k, mG, 0, rank, 1, m, cm),
              maskN, ansBit, useFree) τc = hashCompQuery false C.x C.Δ C.b hsk m := by
            dsimp only [hcVirtualQuery_eq]; rw [hmeta10]
            simp only [Bool.false_eq_true, ↓reduceIte, hgpk.2.1, hsk]
          have hA10 : (hcVirtualQuery C.x (C.P, (10, k, mG, 0, rank, 1, m, cm),
              maskN, ansBit, useFree) τc ∈ C.A) ↔ C.good hsk m = true := by
            rw [hq10_eq]; exact C.hA_good hsk m hsk_lt hsk_b
          have hdec10 : decide (hcVirtualQuery C.x (C.P, (10, k, mG, 0, rank, 1, m, cm),
              maskN, ansBit, useFree) τc ∈ C.A) = C.good hsk m := by
            cases hg : C.good hsk m <;> simp [hA10, hg]
          have hstep10 := C.mkQueryStep 10 k mG 0 rank 1 m cm maskN ansBit useFree
            τc [] rfl (by simp [hashCompMachine_eq, hcStepOp_eq])
            (by omega) (by omega) hmG (by omega) hrank_le h1pow (by omega) hcm_le
            (by omega) hmvsT (by rw [hmeta10]; dsimp only; rw [hgpk.2.2.1]; exact hsk_lt.le)
            (by rw [hmeta10]; dsimp only; omega)
            (by rw [hmeta10]; simpa using hgpk.2.2.2)
          have hnext10 : C.M.next ((C.P, (10, k, mG, 0, rank, 1, m, cm), maskN, ansBit, useFree),
                some (decide (hcVirtualQuery C.x (C.P, (10, k, mG, 0, rank, 1, m, cm),
                  maskN, ansBit, useFree) τc ∈ C.A))) =
              (C.P, (10, k, mG, 0, rank, 1, m + 1,
                ((List.range (m + 1)).filter fun u => !C.good hsk u).length),
                maskN, ansBit, useFree) := by
            rw [hdec10]
            rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
            cases hgm : C.good hsk m
            · have hne : cm ≠ rank :=
                Nat.ne_of_lt (badRank_lt_of_lt_and_bad (by omega) (by simp [hgm]))
              simp [hashCompMachine_eq, hcNext_eq, hne, cm]
            · simp [hashCompMachine_eq, hcNext_eq, cm]
          rw [hnext10] at hstep10
          exact hprev.trans hstep10
      have hpre10 := hPh10Loop hOrig le_rfl
      have hmeta10E : hcQueryMeta (C.P, (10, k, mG, 0, rank, 1, hOrig, rank),
          maskN, ansBit, useFree) = (false, false, countGoodBefore maskN k, hOrig) := by
        simp [hcQueryMeta_eq]
      have hq10E_eq : hcVirtualQuery C.x (C.P, (10, k, mG, 0, rank, 1, hOrig, rank),
          maskN, ansBit, useFree) τc = hashCompQuery false C.x C.Δ C.b hsk hOrig := by
        dsimp only [hcVirtualQuery_eq]; rw [hmeta10E]
        simp only [Bool.false_eq_true, ↓reduceIte, hgpk.2.1, hsk]
      have hA10E : (hcVirtualQuery C.x (C.P, (10, k, mG, 0, rank, 1, hOrig, rank),
          maskN, ansBit, useFree) τc ∈ C.A) ↔ C.good hsk hOrig = true := by
        rw [hq10E_eq]; exact C.hA_good hsk hOrig hsk_lt hsk_b
      have hdec10E : decide (hcVirtualQuery C.x (C.P, (10, k, mG, 0, rank, 1, hOrig, rank),
          maskN, ansBit, useFree) τc ∈ C.A) = false := by
        simp [hA10E, hsk_bad]
      have hstep10E := C.mkQueryStep 10 k mG 0 rank 1 hOrig rank maskN ansBit useFree
        τc [] rfl (by simp [hashCompMachine_eq, hcStepOp_eq])
        (by omega) (by omega) hmG (by omega) hrank_le h1pow hOrig_lt.le hrank_le
        (by omega) hmvsT (by rw [hmeta10E]; dsimp only; rw [hgpk.2.2.1]; exact hsk_lt.le)
        (by rw [hmeta10E]; exact hOrig_lt.le) (by rw [hmeta10E]; simpa using hgpk.2.2.2)
      have hnext10E : C.M.next ((C.P, (10, k, mG, 0, rank, 1, hOrig, rank), maskN, ansBit, useFree),
            some (decide (hcVirtualQuery C.x (C.P, (10, k, mG, 0, rank, 1, hOrig, rank),
              maskN, ansBit, useFree) τc ∈ C.A))) =
          (C.P, (11, k, mG, 0, rank, 1, hOrig, rank), maskN, ansBit, useFree) := by
        rw [hdec10E]; simp [hashCompMachine_eq, hcNext_eq]
      rw [hnext10E] at hstep10E
      have hph11 := C.phase11_spec k mG rank hOrig rank maskN ansBit useFree τc
        (by omega) hmG hrank_le hOrig_lt.le hrank_le (by omega) hmvsT
      rw [hrank_eq] at hph9
      set τc' := writeBits τc (k * C.b) C.b hOrig
      have hkbd : k * C.b + C.b ≤ C.c1 := by
        have : (k + 1) * C.b ≤ C.t * C.b := Nat.mul_le_mul_right C.b hk
        rw [Nat.add_mul, one_mul] at this; omega
      have htailk' : ∀ i : Fin C.c1, k * C.b ≤ i.val → τc' i = C.τ i := fun i hi => by
        dsimp only [τc']
        by_cases hlt : i.val < k * C.b + C.b
        · exact writeBits_readBits_at τc C.τ hi hlt hkbd
        · rw [writeBits_apply_of_ge τc (by omega)]
          exact htailk i (by rw [Nat.add_mul, one_mul]; omega)
      have hgoodk' : ∀ j < k, (decodeMask maskN).getD j none ≠ some false →
          ∀ i : Fin C.c1, j * C.b ≤ i.val → i.val < (j + 1) * C.b → τc' i = C.τ i :=
        fun j hj hne i h1 h2 => by
          dsimp only [τc']
          have hlt : i.val < k * C.b := by
            have : (j + 1) * C.b ≤ k * C.b := Nat.mul_le_mul_right C.b hj; omega
          rw [writeBits_apply_of_lt τc hlt]
          exact hgoodk j (Nat.lt_trans hj (Nat.lt_succ_self k)) hne i h1 h2
      have hbadk' : ∀ j < k, (decodeMask maskN).getD j none = some false →
          let hsj := goodPrefixFromTape C.τ (decodeMask maskN) C.b j
          hsj.length < C.q ∧ IsGoodHashPrefix C.good C.b hsj ∧
          C.good hsj (readBits C.τ (j * C.b) C.b) = false ∧
          readBits τc' (j * C.b) (C.b - C.s) =
            badRank (fun u => !C.good hsj u) (readBits C.τ (j * C.b) C.b) := fun j hj hbj => by
        have hrc : readBits τc' (j * C.b) (C.b - C.s) = readBits τc (j * C.b) (C.b - C.s) :=
          readBits_congr fun i _ h2 => writeBits_apply_of_lt τc (by
            have : (j + 1) * C.b ≤ k * C.b := Nat.mul_le_mul_right C.b hj
            rw [Nat.add_mul, one_mul] at this; omega)
        rw [hrc]; exact hbadk j (Nat.lt_trans hj (Nat.lt_succ_self k)) hbj
      obtain ⟨dR, hdR, hsegR⟩ := ih (by omega) τc' htailk' hgoodk' hbadk'
      refine ⟨1 + (C.b - C.s + 1) + hOrig + 1 + (C.b + 1) + dR, ?_,
        (((((hstep8.trans hph9).trans hpre10).trans hstep10E).trans hph11).trans hsegR)⟩
      rw [Nat.add_mul, one_mul]; omega
    · have hdm_ne : (decodeMask maskN).getD k none ≠ some false := by
        rw [decodeMask_getD (by omega : k < maskN.length)]
        simp only [hbad1, ↓reduceIte]
        split_ifs <;> decide
      have hbad1' : ¬ maskN[k]?.getD 0 = 1 := by simpa [List.getD_eq_getElem?_getD] using hbad1
      have hnext8 : C.M.next ((C.P, (8, k + 1, mG, 0, 0, 1, 0, 0), maskN, ansBit, useFree), none) =
          (C.P, (8, k, mG, 0, 0, 1, 0, 0), maskN, ansBit, useFree) := by
        simp [hashCompMachine_eq, hcNext_eq, hbad1']
      simp only [execCatOpSem_eq, hnext8] at hstep8
      have htailk' : ∀ i : Fin C.c1, k * C.b ≤ i.val → τc i = C.τ i := fun i hi => by
        by_cases hlt : i.val < (k + 1) * C.b
        · exact hgoodk k (Nat.lt_succ_self k) hdm_ne i hi hlt
        · exact htailk i (by omega)
      obtain ⟨dR, hdR, hsegR⟩ := ih (by omega) τc htailk'
        (fun j hj => hgoodk j (Nat.lt_trans hj (Nat.lt_succ_self k)))
        (fun j hj => hbadk j (Nat.lt_trans hj (Nat.lt_succ_self k)))
      exact ⟨1 + dR, by rw [Nat.add_mul, one_mul]; omega, hstep8.trans hsegR⟩

end HCCtx

/-! ### 5. Master End-to-End Execution Theorem (`hashCompMachine_run_spec`) -/

/-- Master execution theorem for `hashCompMachine c ℓFn ΔFn` on a single input `x` and catalytic
tape `τ : Fin c1 → Bool`. -/
theorem hashCompMachine_run_spec (c dL : ℕ) (ℓFn ΔFn : ℕ → ℕ)
    (good : List ℕ → ℕ → Bool) (eval : List ℕ → Bool) (A : Set (List Bool))
    (x : List Bool) {c1 : ℕ} (τ : Fin c1 → Bool)
    (hc : 2 ≤ c) (hdL : 1 ≤ dL)
    (hℓ1 : 1 ≤ ℓFn x.length) (hℓle : ℓFn x.length ≤ dL * (Nat.log2 x.length + 1))
    (hΔ1 : 1 ≤ ΔFn x.length)
    (hA_good : ∀ hs cand, hs.length < (ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
        min (ℓFn x.length) (ΔFn x.length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 x.length + 1))) →
      (hashCompQuery false x (min (ℓFn x.length) (ΔFn x.length))
        (c * (Nat.log2 x.length + 1)) hs cand ∈ A ↔ good hs cand = true))
    (hA_eval : ∀ hs, hs.length = (ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
        min (ℓFn x.length) (ΔFn x.length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 x.length + 1))) →
      (hashCompQuery true x (min (ℓFn x.length) (ΔFn x.length))
        (c * (Nat.log2 x.length + 1)) hs 0 ∈ A ↔ eval hs = true))
    (hcat : (c + 1) * ((ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
        min (ℓFn x.length) (ΔFn x.length)) * (c * (Nat.log2 x.length + 1)) ≤ c1)
    (hdens : ∀ hs, hs.length < (ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
        min (ℓFn x.length) (ΔFn x.length) →
      IsGoodHashPrefix good (c * (Nat.log2 x.length + 1)) hs →
      ((List.range (2 ^ (c * (Nat.log2 x.length + 1)))).filter fun h => !good hs h).length ≤
        2 ^ (c * (Nat.log2 x.length + 1) - (Nat.log2 x.length + 1))) :
    let M := hashCompMachine c ℓFn ΔFn
    let L := Nat.log2 x.length + 1
    let b := c * L
    let Δ := min (ℓFn x.length) (ΔFn x.length)
    let q := (ℓFn x.length + Δ - 1) / Δ
    let t := (c + 1) * q
    let Smax := (4000 * (c + 2) * (dL + 1) + 4000) * L
    let PosMax := x.length + c1
    let QlenMax := (2 * (300 * (c + 2) * (dL + 1) * L) + 1) + x.length + q * b
    ∃ (T : ℕ) (hsGood : List ℕ),
      T ≤ (x.length + 1) + (2 * t + q + 4) * (2 ^ b + 2 * b + 8) ∧
      hsGood.length = q ∧
      IsGoodHashPrefix good b hsGood ∧
      M.halted (M.run A (hcVirtualQuery x) x τ T).state = true ∧
      (∀ j < T, M.halted (M.run A (hcVirtualQuery x) x τ j).state = false) ∧
      (M.run A (hcVirtualQuery x) x τ T).output = encBool (eval hsGood) ∧
      (M.run A (hcVirtualQuery x) x τ T).catTape = τ ∧
      (∀ j ≤ T, (encHCState (M.run A (hcVirtualQuery x) x τ j).state).length ≤ Smax ∧
        (encHCQState (M.qInit ((M.run A (hcVirtualQuery x) x τ j).state, 0))).length ≤ Smax) ∧
      (∀ j < T, ∀ op, M.stepOp (M.run A (hcVirtualQuery x) x τ j).state = some op →
        op.IsOuterAllowed c1 ∧ op.scanPos ≤ PosMax) ∧
      (∀ j < T, M.stepOp (M.run A (hcVirtualQuery x) x τ j).state = none →
        (hcVirtualQuery x (M.run A (hcVirtualQuery x) x τ j).state
          (M.run A (hcVirtualQuery x) x τ j).catTape).length ≤ QlenMax ∧
        M.QReaderSpecAt encHCQState x (hcVirtualQuery x)
          (M.run A (hcVirtualQuery x) x τ j).state
          (M.run A (hcVirtualQuery x) x τ j).catTape 1 Smax PosMax) := by
  let C : HCCtx := ⟨c, dL, ℓFn, ΔFn, good, eval, A, x, c1, τ, hc, hdL, hℓ1, hℓle, hΔ1,
    hA_good, hA_eval, hcat, hdens⟩
  have h1pow : 1 ≤ 2 ^ C.b := Nat.one_le_two_pow
  have hPh0 := C.phase0_spec
  obtain ⟨dFwd, maskN, hdFwd, hmlenT, hdecT, hmvsT, hhslenT, hprefT, hhseqT, hbadcntT, htailT,
    hgoodBT, hbadBT, hsegFwd⟩ := C.forward_spec C.t le_rfl
  obtain ⟨dPre, useFree, hsGood, τEval, hdMid, hlenGood, hprefGood, _, _, htailE, hgoodE, hbadE,
    hsegPre, hstep7⟩ := C.midAndEval_spec maskN _ _ hmlenT hmvsT hhslenT hprefT (by rwa [hdecT])
      (by rwa [hdecT]) htailT (by rwa [hdecT]) (by rwa [hdecT])
  set dMid := dPre + 1
  have hsegMid := hsegPre.trans hstep7
  obtain ⟨dRest, hdRest, hsegRest⟩ :=
    C.restore_spec maskN _ (eval hsGood) useFree hmlenT hmvsT hhslenT C.t le_rfl τEval
      htailE hgoodE hbadE
  set mG := ((List.range C.t).foldl C.stepF (C.τ, [], [])).2.2.length
  have hSb8E := C.hS_helper C.P 8 0 mG 0 0 1 0 0 maskN (eval hsGood) useFree (Or.inl rfl)
    (by omega) (by omega) hhslenT (by omega) (by omega) h1pow (by omega) (by omega)
    (by omega) hmvsT
  have hstep8E := C.mkOpStep (C.P, (8, 0, mG, 0, 0, 1, 0, 0), maskN, eval hsGood, useFree)
    C.τ [] .nop rfl (by simp [hashCompMachine_eq, hcStepOp_eq]) trivial (Nat.zero_le _)
    hSb8E.1 (hSb8E.2.1 0 (Nat.zero_le _))
  have hnext8E : C.M.next ((C.P, (8, 0, mG, 0, 0, 1, 0, 0), maskN, eval hsGood, useFree), none) =
      (C.P, (12, 0, mG, 0, 0, 1, 0, 0), maskN, eval hsGood, useFree) := by
    simp [hashCompMachine_eq, hcNext_eq]
  simp only [execCatOpSem_eq, hnext8E] at hstep8E
  have hSb12 := C.hS_helper C.P 12 0 mG 0 0 1 0 0 maskN (eval hsGood) useFree (Or.inl rfl)
    (by omega) (by omega) hhslenT (by omega) (by omega) h1pow (by omega) (by omega)
    (by omega) hmvsT
  have hstep12 := C.mkOpStep (C.P, (12, 0, mG, 0, 0, 1, 0, 0), maskN, eval hsGood, useFree)
    C.τ [] (.emitBit (eval hsGood)) rfl (by simp [hashCompMachine_eq, hcStepOp_eq]) trivial
    (Nat.zero_le _) hSb12.1 (hSb12.2.1 0 (Nat.zero_le _))
  have hnext12 : C.M.next ((C.P, (12, 0, mG, 0, 0, 1, 0, 0), maskN, eval hsGood, useFree), none) =
      (C.P, (13, 0, mG, 0, 0, 1, 0, 0), maskN, eval hsGood, useFree) := by
    simp [hashCompMachine_eq, hcNext_eq]
  simp only [execCatOpSem_eq, List.nil_append, hnext12] at hstep12
  have hAll := ((((hPh0.trans hsegFwd).trans hsegMid).trans hsegRest).trans hstep8E).trans hstep12
  have hSbFin := C.hS_helper C.P 13 0 mG 0 0 1 0 0 maskN (eval hsGood) useFree (Or.inl rfl)
    (by omega) (by omega) hhslenT (by omega) (by omega) h1pow (by omega) (by omega)
    (by omega) hmvsT
  set T := x.length + 1 + dFwd + dMid + dRest + 1 + 1
  have hT_le : T ≤ (x.length + 1) + (2 * C.t + C.q + 4) * (2 ^ C.b + 2 * C.b + 8) := by
    have h1 : C.t * (2 ^ C.b + 2 * C.b + 4) ≤ C.t * (2 ^ C.b + 2 * C.b + 8) :=
      Nat.mul_le_mul_left C.t (by omega)
    have h2 : C.q * (2 ^ C.b + C.b + 3) ≤ C.q * (2 ^ C.b + 2 * C.b + 8) :=
      Nat.mul_le_mul_left C.q (by omega)
    have h3 : C.t * (2 ^ C.b + 2 * C.b + 5) ≤ C.t * (2 ^ C.b + 2 * C.b + 8) :=
      Nat.mul_le_mul_left C.t (by omega)
    have h4 : (2 * C.t + C.q + 4) * (2 ^ C.b + 2 * C.b + 8) =
        C.t * (2 ^ C.b + 2 * C.b + 8) + C.t * (2 ^ C.b + 2 * C.b + 8) +
        C.q * (2 ^ C.b + 2 * C.b + 8) + 4 * (2 ^ C.b + 2 * C.b + 8) := by ring
    omega
  refine ⟨T, hsGood, hT_le, hlenGood, hprefGood, ?_, fun j hj => (hAll.2 j hj).1, ?_, ?_,
    fun j hj => ?_, fun j hj => (hAll.2 j hj).2.2.2.1, fun j hj => (hAll.2 j hj).2.2.2.2⟩
  · change C.M.halted ((C.M.step C.A (hcVirtualQuery C.x) C.x)^[T] ⟨C.M.init, C.τ, []⟩).state = true
    rw [hAll.1]; rfl
  · change ((C.M.step C.A (hcVirtualQuery C.x) C.x)^[T] ⟨C.M.init, C.τ, []⟩).output =
        encBool (eval hsGood)
    rw [hAll.1]; rfl
  · change ((C.M.step C.A (hcVirtualQuery C.x) C.x)^[T] ⟨C.M.init, C.τ, []⟩).catTape = C.τ
    rw [hAll.1]
  · rcases lt_or_eq_of_le hj with hlt | rfl
    · exact ⟨(hAll.2 j hlt).2.1, (hAll.2 j hlt).2.2.1⟩
    · change (encHCState ((C.M.step C.A (hcVirtualQuery C.x) C.x)^[T]
          ⟨C.M.init, C.τ, []⟩).state).length ≤ C.Smax ∧
        (encHCQState (C.M.qInit (((C.M.step C.A (hcVirtualQuery C.x) C.x)^[T]
          ⟨C.M.init, C.τ, []⟩).state, 0))).length ≤ C.Smax
      rw [hAll.1]
      exact ⟨hSbFin.1, hSbFin.2.1 0 (Nat.zero_le _)⟩

private theorem hcNext_ge_eight (c : ℕ) (ℓFn ΔFn : ℕ → ℕ) (st : HCState) (rep : Option Bool)
    (h : 8 ≤ st.2.1.1) : 8 ≤ (hcNext c ℓFn ΔFn (st, rep)).2.1.1 := by
  rcases st with ⟨P, ⟨ph, k, mG, bit, val, p2, cand, cnt⟩, mask, ans, uf⟩
  dsimp only at h ⊢
  have hne : ph ≠ 0 ∧ ph ≠ 1 ∧ ph ≠ 2 ∧ ph ≠ 3 ∧ ph ≠ 4 ∧ ph ≠ 5 ∧ ph ≠ 6 ∧ ph ≠ 7 := by omega
  dsimp only [hcNext_eq]
  simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
    hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2, ↓reduceIte]
  split_ifs <;> dsimp only <;> omega

private theorem hcNext_ge_twelve (c : ℕ) (ℓFn ΔFn : ℕ → ℕ) (st : HCState) (rep : Option Bool)
    (h : 12 ≤ st.2.1.1) : 12 ≤ (hcNext c ℓFn ΔFn (st, rep)).2.1.1 := by
  rcases st with ⟨P, ⟨ph, k, mG, bit, val, p2, cand, cnt⟩, mask, ans, uf⟩
  dsimp only at h ⊢
  have hne1 : ph ≠ 0 ∧ ph ≠ 1 ∧ ph ≠ 2 ∧ ph ≠ 3 ∧ ph ≠ 4 ∧ ph ≠ 5 := by omega
  have hne2 : ph ≠ 6 ∧ ph ≠ 7 ∧ ph ≠ 8 ∧ ph ≠ 9 ∧ ph ≠ 10 ∧ ph ≠ 11 := by omega
  dsimp only [hcNext_eq]
  simp only [hne1.1, hne1.2.1, hne1.2.2.1, hne1.2.2.2.1, hne1.2.2.2.2.1, hne1.2.2.2.2.2,
    hne2.1, hne2.2.1, hne2.2.2.1, hne2.2.2.2.1, hne2.2.2.2.2.1, hne2.2.2.2.2.2, ↓reduceIte]
  split_ifs <;> dsimp only <;> omega

private theorem hcStep_ge_phase {c : ℕ} {ℓFn ΔFn : ℕ → ℕ} {A : Set (List Bool)} {x : List Bool}
    {c1 : ℕ} {p0 : ℕ} (hinv : ∀ st rep, p0 ≤ st.2.1.1 → p0 ≤ (hcNext c ℓFn ΔFn (st, rep)).2.1.1)
    {cfg : CatalyticImplicitOracleMachine.Cfg HCState c1} (h : p0 ≤ cfg.state.2.1.1) (m : ℕ) :
    p0 ≤ (((hashCompMachine c ℓFn ΔFn).step A (hcVirtualQuery x) x)^[m] cfg).state.2.1.1 := by
  induction m generalizing cfg with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    refine ih ?_
    dsimp only [CatalyticImplicitOracleMachine.step_eq]
    split_ifs with hh
    · exact h
    · cases hop : (hashCompMachine c ℓFn ΔFn).stepOp cfg.state with
      | none => exact hinv cfg.state _ h
      | some op => exact hinv cfg.state _ h

/-- Phase-split execution specification of `hashCompMachine c ℓFn ΔFn`, exposing the exact
pre-evaluation state `s7` (`phase = 7`) where `hsGood` resides verbatim on `τEval` (accessible via
`hcQInit (s7, hlen7 + x.length + emIdx)`), strictly before evaluation and catalytic restoration
`s7 → s12`. -/
theorem hashCompMachine_run_phases_spec (c dL : ℕ) (ℓFn ΔFn : ℕ → ℕ)
    (good : List ℕ → ℕ → Bool) (eval : List ℕ → Bool) (A : Set (List Bool))
    (x : List Bool) {c1 : ℕ} (τ : Fin c1 → Bool)
    (hc : 2 ≤ c) (hdL : 1 ≤ dL)
    (hℓ1 : 1 ≤ ℓFn x.length) (hℓle : ℓFn x.length ≤ dL * (Nat.log2 x.length + 1))
    (hΔ1 : 1 ≤ ΔFn x.length)
    (hA_good : ∀ hs cand, hs.length < (ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
        min (ℓFn x.length) (ΔFn x.length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 x.length + 1))) →
      (hashCompQuery false x (min (ℓFn x.length) (ΔFn x.length))
        (c * (Nat.log2 x.length + 1)) hs cand ∈ A ↔ good hs cand = true))
    (hA_eval : ∀ hs, hs.length = (ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
        min (ℓFn x.length) (ΔFn x.length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 x.length + 1))) →
      (hashCompQuery true x (min (ℓFn x.length) (ΔFn x.length))
        (c * (Nat.log2 x.length + 1)) hs 0 ∈ A ↔ eval hs = true))
    (hcat : (c + 1) * ((ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
        min (ℓFn x.length) (ΔFn x.length)) * (c * (Nat.log2 x.length + 1)) ≤ c1)
    (hdens : ∀ hs, hs.length < (ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
        min (ℓFn x.length) (ΔFn x.length) →
      IsGoodHashPrefix good (c * (Nat.log2 x.length + 1)) hs →
      ((List.range (2 ^ (c * (Nat.log2 x.length + 1)))).filter fun h => !good hs h).length ≤
        2 ^ (c * (Nat.log2 x.length + 1) - (Nat.log2 x.length + 1))) :
    let M := hashCompMachine c ℓFn ΔFn
    let L := Nat.log2 x.length + 1
    let b := c * L
    let Δ := min (ℓFn x.length) (ΔFn x.length)
    let q := (ℓFn x.length + Δ - 1) / Δ
    let t := (c + 1) * q
    let Smax := (4000 * (c + 2) * (dL + 1) + 4000) * L
    let PosMax := x.length + c1
    let QlenMax := (2 * (300 * (c + 2) * (dL + 1) * L) + 1) + x.length + q * b
    ∃ (Tpre Tpost : ℕ) (s7 s12 s13 : HCState) (τEval : Fin c1 → Bool) (hsGood : List ℕ),
      Tpre + Tpost + 1 ≤ (x.length + 1) + (2 * t + q + 4) * (2 ^ b + 2 * b + 8) ∧
      hsGood.length = q ∧
      IsGoodHashPrefix good b hsGood ∧
      s7.1 = (x.length, b, L, Δ, q, t) ∧
      s7.2.1.1 = 7 ∧ s12.2.1.1 = 12 ∧ s12.2.2.2.1 = eval hsGood ∧
      M.stepOp s12 = some (.emitBit (eval hsGood)) ∧
      M.next (s12, none) = s13 ∧ M.halted s12 = false ∧ M.halted s13 = true ∧
      (encHCState s7).length ≤ Smax ∧ (encHCQState (M.qInit (s7, 0))).length ≤ Smax ∧
      (encHCState s12).length ≤ Smax ∧ (encHCQState (M.qInit (s12, 0))).length ≤ Smax ∧
      (encHCState s13).length ≤ Smax ∧ (encHCQState (M.qInit (s13, 0))).length ≤ Smax ∧
      HCSeg M A (hcVirtualQuery x) x Smax PosMax QlenMax ⟨M.init, τ, []⟩ ⟨s7, τEval, []⟩ Tpre ∧
      (∀ j < Tpre, ((M.step A (hcVirtualQuery x) x)^[j] ⟨M.init, τ, []⟩).state.2.1.1 ≠ 7) ∧
      HCSeg M A (hcVirtualQuery x) x Smax PosMax QlenMax ⟨s7, τEval, []⟩ ⟨s12, τ, []⟩ Tpost ∧
      (∀ j < Tpost, ((M.step A (hcVirtualQuery x) x)^[j] ⟨s7, τEval, []⟩).state.2.1.1 < 12) ∧
      (∀ (emIdx : ℕ), emIdx < q * b →
        let hlen7 := (frame (encHCHdr (true, x.length, Δ, b, q, 0))).length
        ∃ (idx : ℕ) (hlt : idx < c1),
          (hcQInit (s7, hlen7 + x.length + emIdx)).2.2 = some (.readCat idx) ∧
          (encodeHashList b hsGood)[emIdx]? = some (τEval ⟨idx, hlt⟩)) := by
  let C : HCCtx := ⟨c, dL, ℓFn, ΔFn, good, eval, A, x, c1, τ, hc, hdL, hℓ1, hℓle, hΔ1,
    hA_good, hA_eval, hcat, hdens⟩
  have h1pow : 1 ≤ 2 ^ C.b := Nat.one_le_two_pow
  have hPh0 := C.phase0_spec
  obtain ⟨dFwd, maskN, hdFwd, hmlenT, hdecT, hmvsT, hhslenT, hprefT, hhseqT, hbadcntT, htailT,
    hgoodBT, hbadBT, hsegFwd⟩ := C.forward_spec C.t le_rfl
  obtain ⟨dPre, useFree, hsGood, τEval, hdMid, hlenGood, hprefGood, hhsTape, hreadOk,
    htailE, hgoodE, hbadE, hsegMidPre, hstep7⟩ :=
    C.midAndEval_spec maskN _ _ hmlenT hmvsT hhslenT hprefT (by rwa [hdecT])
      (by rwa [hdecT]) htailT (by rwa [hdecT]) (by rwa [hdecT])
  obtain ⟨dRest, hdRest, hsegRest⟩ :=
    C.restore_spec maskN _ (eval hsGood) useFree hmlenT hmvsT hhslenT C.t le_rfl τEval
      htailE hgoodE hbadE
  set mG := ((List.range C.t).foldl C.stepF (C.τ, [], [])).2.2.length
  set s7 : HCState := (C.P, (7, 0, mG, 0, 0, 1, 0, 0), maskN, false, useFree)
  set s8E : HCState := (C.P, (8, 0, mG, 0, 0, 1, 0, 0), maskN, eval hsGood, useFree)
  set s12 : HCState := (C.P, (12, 0, mG, 0, 0, 1, 0, 0), maskN, eval hsGood, useFree)
  set s13 : HCState := (C.P, (13, 0, mG, 0, 0, 1, 0, 0), maskN, eval hsGood, useFree)
  have hSb7 := C.hS_helper C.P 7 0 mG 0 0 1 0 0 maskN false useFree (Or.inl rfl)
    (by omega) (by omega) hhslenT (by omega) (by omega) h1pow (by omega) (by omega)
    (by omega) hmvsT
  have hSb8E := C.hS_helper C.P 8 0 mG 0 0 1 0 0 maskN (eval hsGood) useFree (Or.inl rfl)
    (by omega) (by omega) hhslenT (by omega) (by omega) h1pow (by omega) (by omega)
    (by omega) hmvsT
  have hstep8E := C.mkOpStep s8E C.τ [] .nop rfl (by simp [s8E, hashCompMachine_eq, hcStepOp_eq])
    trivial (Nat.zero_le _) hSb8E.1 (hSb8E.2.1 0 (Nat.zero_le _))
  have hnext8E : C.M.next (s8E, none) = s12 := by simp [s8E, s12, hashCompMachine_eq, hcNext_eq]
  simp only [execCatOpSem_eq, hnext8E] at hstep8E
  have hSb12 := C.hS_helper C.P 12 0 mG 0 0 1 0 0 maskN (eval hsGood) useFree (Or.inl rfl)
    (by omega) (by omega) hhslenT (by omega) (by omega) h1pow (by omega) (by omega)
    (by omega) hmvsT
  have hSb13 := C.hS_helper C.P 13 0 mG 0 0 1 0 0 maskN (eval hsGood) useFree (Or.inl rfl)
    (by omega) (by omega) hhslenT (by omega) (by omega) h1pow (by omega) (by omega)
    (by omega) hmvsT
  have hPre7 := (hPh0.trans hsegFwd).trans hsegMidPre
  have hPost12 := (hstep7.trans hsegRest).trans hstep8E
  set Tpre := x.length + 1 + dFwd + dPre
  set Tpost := 1 + dRest + 1
  have hT_le :
      Tpre + Tpost + 1 ≤ (x.length + 1) + (2 * C.t + C.q + 4) * (2 ^ C.b + 2 * C.b + 8) := by
    have h1 : C.t * (2 ^ C.b + 2 * C.b + 4) ≤ C.t * (2 ^ C.b + 2 * C.b + 8) :=
      Nat.mul_le_mul_left C.t (by omega)
    have h2 : C.q * (2 ^ C.b + C.b + 3) ≤ C.q * (2 ^ C.b + 2 * C.b + 8) :=
      Nat.mul_le_mul_left C.q (by omega)
    have h3 : C.t * (2 ^ C.b + 2 * C.b + 5) ≤ C.t * (2 ^ C.b + 2 * C.b + 8) :=
      Nat.mul_le_mul_left C.t (by omega)
    have h4 : (2 * C.t + C.q + 4) * (2 ^ C.b + 2 * C.b + 8) =
        C.t * (2 ^ C.b + 2 * C.b + 8) + C.t * (2 ^ C.b + 2 * C.b + 8) +
        C.q * (2 ^ C.b + 2 * C.b + 8) + 4 * (2 ^ C.b + 2 * C.b + 8) := by ring
    dsimp only [Tpre, Tpost]; omega
  refine ⟨Tpre, Tpost, s7, s12, s13, τEval, hsGood, hT_le, hlenGood, hprefGood, rfl, rfl, rfl, rfl,
    by simp [s12, hashCompMachine_eq, hcStepOp_eq], by simp [s12, s13, hashCompMachine_eq,
      hcNext_eq],
    rfl, rfl, hSb7.1, hSb7.2.1 0 (Nat.zero_le _), hSb12.1, hSb12.2.1 0 (Nat.zero_le _),
    hSb13.1, hSb13.2.1 0 (Nat.zero_le _), hPre7, ?_, hPost12, ?_, ?_⟩
  · intro j hj heq7
    have hstep1 : 8 ≤ ((C.M.step C.A (hcVirtualQuery C.x) C.x)^[j + 1]
        ⟨C.M.init, C.τ, []⟩).state.2.1.1 := by
      rw [Function.iterate_succ_apply']
      set cj := (C.M.step C.A (hcVirtualQuery C.x) C.x)^[j] ⟨C.M.init, C.τ, []⟩
      have hnh : C.M.halted cj.state = false := by
        change decide (cj.state.2.1.1 = 13) = false; simp [heq7]
      dsimp only [CatalyticImplicitOracleMachine.step_eq]
      simp only [hnh, Bool.false_eq_true, ↓reduceIte]
      have hop : hcStepOp cj.state = none := by
        simp [hcStepOp_eq, heq7]
      simp only [hashCompMachine_eq, hop, hcNext_eq, heq7, Nat.reduceEqDiff, ↓reduceIte]
      omega
    have hfin := hcStep_ge_phase (A := C.A) (x := C.x) (hcNext_ge_eight c ℓFn ΔFn) hstep1
      (Tpre - (j + 1))
    rw [← Function.iterate_add_apply, show Tpre - (j + 1) + (j + 1) = Tpre by omega,
      hPre7.1] at hfin
    change 8 ≤ 7 at hfin; omega
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · change 7 < 12; omega
    · by_contra hge
      have h12 : 12 ≤ ((C.M.step C.A (hcVirtualQuery C.x) C.x)^[j] ⟨s7, τEval, []⟩).state.2.1.1 :=
        Nat.le_of_not_lt hge
      have hfin := hcStep_ge_phase (A := C.A) (x := C.x) (hcNext_ge_twelve c ℓFn ΔFn) h12
        (1 + dRest - j)
      rw [← Function.iterate_add_apply, show 1 + dRest - j + j = 1 + dRest by omega,
        (hstep7.trans hsegRest).1] at hfin
      change 12 ≤ 8 at hfin; omega
  · intro emIdx hem
    have hbpos : 0 < C.b := lt_of_lt_of_le C.hs_pos C.hsb.le
    have hdiv_lt : emIdx / C.b < C.q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hem)
    have hmod_lt : emIdx % C.b < C.b := Nat.mod_lt emIdx hbpos
    have hcatM : maskN.length * C.b ≤ C.c1 := by rw [hmlenT]; exact C.hcat_tb
    set idx := if useFree then hcFreeBitPos maskN C.b C.s emIdx
      else nthValIdx 2 maskN (emIdx / C.b) * C.b + emIdx % C.b
    have hlt : idx < C.c1 := by
      dsimp only [idx]
      cases huf : useFree
      · simp only [huf, Bool.false_eq_true, ↓reduceIte] at hreadOk ⊢
        have hnv := hreadOk (emIdx / C.b) hdiv_lt
        have hmul : (nthValIdx 2 maskN (emIdx / C.b) + 1) * C.b ≤ maskN.length * C.b :=
          Nat.mul_le_mul_right C.b hnv
        rw [Nat.add_mul, one_mul] at hmul; omega
      · simp only [huf, ↓reduceIte] at hreadOk ⊢
        have hdiv0 : emIdx / C.s < ((List.range maskN.length).filter fun k =>
            (decodeMask maskN).getD k none == some false).length :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm C.s]; exact lt_of_lt_of_le hem hreadOk)
        rw [hcFreeBitPos_eq_freeBitPos hdiv0]
        have hlt' := freeBitPos_lt C.hs_pos C.hsb.le (by rwa [decodeMask_length])
        rw [decodeMask_length] at hlt'; omega
    refine ⟨idx, hlt, ?_, ?_⟩
    · set hlen7 := (frame (encHCHdr (true, C.x.length, C.Δ, C.b, C.q, 0))).length
      have hmeta7 : hcQueryMeta s7 = (true, useFree, C.q, 0) := by simp [s7, hcQueryMeta_eq]
      have hem' : emIdx < C.q * C.b := hem
      change (hcQInit (s7, hlen7 + C.x.length + emIdx)).2.2 = some (.readCat idx)
      dsimp only [hcQInit_eq]; rw [hmeta7]; dsimp only [s7]
      have h1 : ¬ (hlen7 + C.x.length + emIdx < hlen7) := by omega
      have h2 : ¬ (hlen7 + C.x.length + emIdx < hlen7 + C.x.length) := by omega
      have h3 : hlen7 + C.x.length + emIdx < hlen7 + C.x.length + C.q * C.b := by omega
      have hsub : hlen7 + C.x.length + emIdx - (hlen7 + C.x.length) = emIdx := by omega
      dsimp only [hlen7] at h1 h2 h3 hsub ⊢
      simp only [h1, h2, h3, ↓reduceIte, hsub, idx]
    · rw [getElem?_encodeHashList hbpos (by rw [hlenGood]; exact hem)]
      congr 1
      have hget : hsGood.getD (emIdx / C.b) 0 =
          if useFree then readFreeWord τEval (decodeMask maskN) C.b C.s (emIdx / C.b)
          else readBits τEval (nthValIdx 2 maskN (emIdx / C.b) * C.b) C.b := by
        rw [hhsTape]; simp [List.getD_eq_getElem?_getD, hdiv_lt]
      rw [hget]
      dsimp only [idx] at hlt ⊢
      revert hlt
      cases huf : useFree <;> intro hlt
      · simp only [huf, Bool.false_eq_true, ↓reduceIte] at hreadOk ⊢
        have hnv := hreadOk (emIdx / C.b) hdiv_lt
        have hbd : nthValIdx 2 maskN (emIdx / C.b) * C.b + C.b ≤ C.c1 := by
          have hmul : (nthValIdx 2 maskN (emIdx / C.b) + 1) * C.b ≤ maskN.length * C.b :=
            Nat.mul_le_mul_right C.b hnv
          rw [Nat.add_mul, one_mul] at hmul; omega
        exact testBit_readBits τEval hmod_lt hbd
      · simp only [huf, ↓reduceIte] at hreadOk ⊢
        have hcap : (emIdx / C.b + 1) * C.b ≤
            ((List.range maskN.length).filter fun k =>
              (decodeMask maskN).getD k none == some false).length * C.s :=
          (Nat.mul_le_mul_right C.b hdiv_lt).trans hreadOk
        have hdiv0 : emIdx / C.s < ((List.range maskN.length).filter fun k =>
            (decodeMask maskN).getD k none == some false).length :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm C.s]; exact lt_of_lt_of_le hem hreadOk)
        have hjeq : emIdx / C.b * C.b + emIdx % C.b = emIdx := by
          rw [Nat.mul_comm, Nat.div_add_mod]
        have htb := readFreeWord_testBit_eq τEval C.hs_pos C.hsb.le hmod_lt hcap hcatM
        rw [htb]
        congr 1
        exact Fin.ext (by dsimp only; rw [hjeq, hcFreeBitPos_eq_freeBitPos hdiv0])

end Papers.arxiv_2512_09374
