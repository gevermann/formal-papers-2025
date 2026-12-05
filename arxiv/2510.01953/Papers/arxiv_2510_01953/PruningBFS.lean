module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.ConstGapBQP

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared BFS Prefix-Pruning Circuit & CNF Gadgets for Theorem 4

This module provides the shared infrastructure used by both parts of Theorem 4 (`NP ⊈ BQP` and
`QSETH`):
1. SAT/BQP equivalence bridges and binary logarithm helpers (`SAT_mem_BQP_of_encCNF_image`,
   `bits_length_eq_log_add_one`, `computableInPolyTime_natLog2`).
2. CNF prefix assignment (`unitClauses`, `assignPrefix`), strict lexicographic order `lexLt`, and
   existence of the lexicographically maximum satisfying assignment (`exists_lexMaxSatAssign`),
   together with quadratic length bounds (`satPadLen`) and `numVars` bounds on `padCNFTo`.
3. Shifted classical-run / reversible-circuit evaluation lemmas (`classicalRun_map_shift`,
   `readBit_classicalRun_revShiftCodes`) and shared classical copy/gather/unary-prefix gadgets.
4. Opaque-offset single-round BFS quantum pruning circuit (`roundStepCodes`) and its exact
   probabilistic correctness theorem (`roundStep_prob`).
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM GateCode Finset

/-! ### Section 1: SAT Bridges & Binary Logarithm Helpers -/

theorem SAT_mem_BQP_of_encCNF_image (h : (encCNF '' SAT) ∈ BQP encBits) :
    SAT ∈ BQP encCNF := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F, fun φ => ?_⟩
  have heq : (encCNF φ ∈ encCNF '' SAT) ↔ φ ∈ SAT :=
    ⟨fun ⟨ψ, hψ, hpe⟩ => encCNF.injective hpe ▸ hψ, fun hφ => ⟨φ, hφ, rfl⟩⟩
  constructor
  · intro hφ
    simpa only [encBits_apply] using (hF (encCNF φ)).1 (heq.mpr hφ)
  · intro hφ
    simpa only [encBits_apply] using (hF (encCNF φ)).2 (mt heq.mp hφ)

theorem encCNF_image_not_mem_BQP_of_not_NP_subset_BQP
    (hNP : ¬ NP encBits ⊆ BQP encBits) :
    (encCNF '' SAT) ∉ BQP encBits :=
  fun h => hNP (SAT_mem_BQP_implies_NP_subset_BQP (SAT_mem_BQP_of_encCNF_image h))

theorem bits_length_eq_log_add_one {m : ℕ} (hm : 0 < m) :
    m.bits.length = Nat.log 2 m + 1 := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hn
    · decide
    · have hhalf : 0 < n / 2 := Nat.div_pos (by omega) (by omega)
      have hih := ih (n / 2) (Nat.div_lt_self hm (by omega)) hhalf
      have hn_eq : n = Nat.bit (decide (n % 2 = 1)) (n / 2) := by
        rw [Nat.bit_val]
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · simp [h0]; omega
        · simp [h1]; omega
      have hbits : n.bits = (decide (n % 2 = 1)) :: (n / 2).bits := by
        conv_lhs => rw [hn_eq]
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · simp [h0, Nat.bit0_bits _ hhalf.ne']
        · simp [h1, Nat.bit1_bits]
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by omega) (by omega)
      rw [hbits, List.length_cons, hih, hlog]

theorem computableInPolyTime_natLog2 {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hpos : ∀ a, 0 < f a) :
    ComputableInPolyTime (fun a => Nat.log 2 (f a)) enc encUnary := by
  have hbin : ComputableInPolyTime f enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hf
  have hbits : ComputableInPolyTime (fun a => (f a).bits) enc encBits :=
    (ComputableInPolyTime.encoding_comp hbin).of_enc_eq fun _ => rfl
  have hlen : ComputableInPolyTime (fun a => (f a).bits.length - 1) enc encUnary :=
    (ComputableInPolyTime.length_bits.comp hbits).unary_sub' (.const 1)
  convert hlen using 1
  funext a
  rw [bits_length_eq_log_add_one (hpos a)]
  omega

/-! ### Section 2: Prefix-Assignment CNF Gadget & Lexicographic-Max Assignment -/

/-- Unit clauses constraining each variable in `vars` to the corresponding bit of `b`. -/
@[expose] def unitClauses (vars : List ℕ) (b : List Bool) : CNF ℕ :=
  (vars.zip b).map fun p => [(p.1, p.2)]

/-- Conjoin unit clauses fixing the prefix `b` on `φ.distinctVars` to `φ`. -/
@[expose] def assignPrefix (φ : CNF ℕ) (b : List Bool) : CNF ℕ :=
  φ ++ unitClauses φ.distinctVars b

theorem mem_SAT_assignPrefix_iff (φ : CNF ℕ) (b : List Bool) :
    assignPrefix φ b ∈ SAT ↔
      ∃ σ : ℕ → Bool, φ.eval σ = true ∧
        ∀ i (hi : i < min φ.distinctVars.length b.length), σ (φ.distinctVars[i]) = b[i] := by
  simp only [mem_SAT, CNF.Satisfiable, assignPrefix, CNF.eval_append, Bool.and_eq_true,
    unitClauses, CNF.eval_map_eq_true_iff]
  constructor
  · rintro ⟨σ, hφ, hunit⟩
    refine ⟨σ, hφ, fun i hi => ?_⟩
    have hz : (φ.distinctVars[i], b[i]) ∈ φ.distinctVars.zip b := by
      rw [← List.getElem_zip (h := by simp; omega)]
      exact List.getElem_mem _
    simpa [Clause.eval] using hunit _ hz
  · rintro ⟨σ, hφ, hbits⟩
    refine ⟨σ, hφ, fun p hp => ?_⟩
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hp
    have hmin : i < min φ.distinctVars.length b.length := by simpa using hi
    have hpair : p = (φ.distinctVars[i], b[i]) := by
      rw [← heq, List.getElem_zip]
    have hbit := hbits i hmin
    simp [Clause.eval, hpair, hbit]

theorem assignPrefix_nil (φ : CNF ℕ) : assignPrefix φ [] = φ := by
  simp [assignPrefix, unitClauses]

theorem computableInPolyTime_assignPrefix {α : Type} {enc : α ↪ List Bool}
    {φ : α → CNF ℕ} {b : α → List Bool}
    (hφ : ComputableInPolyTime φ enc encCNF) (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun a => assignPrefix (φ a) (b a)) enc encCNF := by
  have hvars : ComputableInPolyTime (fun a => (φ a).distinctVars) enc (encList encNat) :=
    _root_.Cslib.Complexity.SAT.computableInPolyTime_distinctVars.comp hφ
  have hbl : ComputableInPolyTime b enc (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp hb
  have hzip : ComputableInPolyTime (fun a => (φ a).distinctVars.zip (b a)) enc
      (encList (encPair encNat encBool)) :=
    (ComputableInPolyTime.zip encNat encBool).comp (hvars.prod hbl)
  have hunit : ComputableInPolyTime (fun a => unitClauses (φ a).distinctVars (b a)) enc encCNF :=
    (ComputableInPolyTime.map (encA := encPair encNat encBool)
      (encB := encList (encPair encNat encBool))
      ((ComputableInPolyTime.cons (encPair encNat encBool)).comp
        (.prod .id' (.const [])))).comp hzip
  have happ : ComputableInPolyTime
      (fun p : CNF ℕ × CNF ℕ => p.1 ++ p.2) (encPair encCNF encCNF) encCNF :=
    (ComputableInDegree.listAppend (encList (encPair encNat encBool))).computableInPolyTime
  exact (happ.comp (hφ.prod hunit)).of_enc_eq fun _ => rfl

/-- Strict lexicographic order on equal-length bitstrings (`false < true`, MSB at index 0). -/
@[expose] def lexLt : List Bool → List Bool → Bool
  | [], [] => false
  | false :: _, true :: _ => true
  | true :: _, false :: _ => false
  | _ :: xs, _ :: ys => lexLt xs ys
  | _, _ => false

theorem lexLt_irrefl (xs : List Bool) : lexLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [lexLt, ih]

theorem lexLt_trans {xs ys zs : List Bool}
    (hxy : lexLt xs ys = true) (hyz : lexLt ys zs = true) :
    lexLt xs zs = true := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> simp [lexLt] at hxy
  | cons a xs ih =>
    cases ys with
    | nil => simp [lexLt] at hxy
    | cons b ys =>
      cases zs with
      | nil => simp [lexLt] at hyz
      | cons c zs =>
        cases a <;> cases b <;> cases c <;> simp only [lexLt] at hxy hyz ⊢ <;>
          first | exact absurd hxy Bool.false_ne_true | exact absurd hyz Bool.false_ne_true |
            exact ih hxy hyz

theorem lexLt_trichotomous {xs ys : List Bool} (hlen : xs.length = ys.length) :
    lexLt xs ys = true ∨ xs = ys ∨ lexLt ys xs = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => simp at hlen
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      cases a <;> cases b
      · rcases ih (by simpa using hlen) with h | h | h
        · exact Or.inl (by simpa [lexLt] using h)
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inr (by simpa [lexLt] using h))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · rcases ih (by simpa using hlen) with h | h | h
        · exact Or.inl (by simpa [lexLt] using h)
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inr (by simpa [lexLt] using h))

theorem lexLt_append_of_lexLt {b₁ b₂ e₁ e₂ : List Bool} (hlen : b₁.length = b₂.length)
    (h : lexLt b₁ b₂ = true) :
    lexLt (b₁ ++ e₁) (b₂ ++ e₂) = true := by
  induction b₁ generalizing b₂ with
  | nil => cases b₂ <;> cases h
  | cons a xs ih =>
    cases b₂ with
    | nil => simp at hlen
    | cons b ys =>
      cases a <;> cases b <;> simp only [lexLt, List.cons_append] at h ⊢ <;>
        first | exact h | exact ih (by simpa using hlen) h

theorem exists_lexMaxSatAssign (φ : CNF ℕ) (hφ : φ.Satisfiable) :
    ∃ b : List Bool, b.length = φ.distinctVars.length ∧ (assignPrefix φ b).Satisfiable ∧
      ∀ k ≤ b.length, ∀ b' : List Bool, b'.length = k →
        lexLt (b.take k) b' = true → ¬(assignPrefix φ b').Satisfiable := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := hφ
  let v := φ.distinctVars.length
  let S₀ : Finset (Fin v → Bool) :=
    Finset.univ.filter fun f => (assignPrefix φ (List.ofFn f)).Satisfiable
  have hS₀_ne : S₀.Nonempty := by
    refine ⟨fun i => σ₀ (φ.distinctVars[i.1]), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact (mem_SAT_assignPrefix_iff φ _).mpr ⟨σ₀, hσ₀, fun i hi => by
      have hiv : i < v := lt_of_lt_of_le hi (min_le_left _ _)
      simp only [List.getElem_ofFn]⟩
  have hex : ∀ S : Finset (Fin v → Bool), S.Nonempty →
      ∃ f ∈ S, ∀ f' ∈ S, lexLt (List.ofFn f) (List.ofFn f') = false := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | insert a s ha ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · exact ⟨a, Finset.mem_singleton_self a, fun f' hf' => by
          obtain rfl := Finset.mem_singleton.mp hf'
          exact lexLt_irrefl _⟩
      · obtain ⟨m, hm_mem, hm_max⟩ := ih hs_ne
        by_cases hlt : lexLt (List.ofFn m) (List.ofFn a) = true
        · refine ⟨a, Finset.mem_insert_self a s, fun f' hf' => ?_⟩
          rcases Finset.mem_insert.mp hf' with rfl | hf's
          · exact lexLt_irrefl _
          · by_cases hf : lexLt (List.ofFn a) (List.ofFn f') = true
            · have hmf := lexLt_trans hlt hf
              rw [hm_max f' hf's] at hmf
              cases hmf
            · exact Bool.eq_false_iff.mpr hf
        · refine ⟨m, Finset.mem_insert_of_mem hm_mem, fun f' hf' => ?_⟩
          rcases Finset.mem_insert.mp hf' with rfl | hf's
          · exact Bool.eq_false_iff.mpr hlt
          · exact hm_max f' hf's
  obtain ⟨f, hf_mem, hf_max⟩ := hex S₀ hS₀_ne
  have hfsat : (assignPrefix φ (List.ofFn f)).Satisfiable := (Finset.mem_filter.mp hf_mem).2
  refine ⟨List.ofFn f, List.length_ofFn, hfsat, fun k hk b' hb' hlt hsat => ?_⟩
  obtain ⟨σ', hφ', hbits'⟩ := (mem_SAT_assignPrefix_iff φ b').mp hsat
  let f' : Fin v → Bool := fun i => σ' (φ.distinctVars[i.1])
  have hf'_mem : f' ∈ S₀ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_SAT_assignPrefix_iff φ _).mpr ?_⟩
    refine ⟨σ', hφ', fun i hi => ?_⟩
    have hi' : i < v := lt_of_lt_of_le hi (min_le_left _ _)
    simp only [List.getElem_ofFn, f']
  have hkv : k ≤ v := by simpa using hk
  have htake : (List.ofFn f').take k = b' := by
    refine List.ext_getElem (by simp [hkv, hb']) fun i hi1 hi2 => ?_
    have hik : i < k := by simpa [hkv] using hi1
    have hiv : i < v := lt_of_lt_of_le hik hkv
    simp only [List.getElem_take, List.getElem_ofFn, f']
    exact hbits' i (lt_min hiv (by omega))
  have hlex_full : lexLt (List.ofFn f) (List.ofFn f') = true := by
    rw [← List.take_append_drop k (List.ofFn f), ← List.take_append_drop k (List.ofFn f'), htake]
    exact lexLt_append_of_lexLt (by simp [hkv, hb']) hlt
  have hf_false := hf_max f' hf'_mem
  rw [hlex_full] at hf_false
  cases hf_false

/-- Uniform quadratic padding length for prefix assignments of an `n`-bit CNF formula. -/
@[expose] def satPadLen (n : ℕ) : ℕ := 10 * (n + 1) ^ 2 + 231

private theorem length_enc_le_of_mem_encList {α : Type} (enc : α ↪ List Bool) {x : α}
    {l : List α} (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxl
    · omega
    · exact (ih hxl).trans (Nat.le_add_left _ _)

private theorem length_encNat_le_of_mem_vars {u : ℕ} {φ : CNF ℕ} (hu : u ∈ φ.vars) :
    (encNat u).length ≤ (encCNF φ).length := by
  obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hu
  have h1 : (encNat u).length ≤ (encPair encNat encBool (u, b)).length := by
    simp only [encPair_apply, List.length_append, length_frame, encBool_apply,
      List.length_singleton]
    omega
  have h2 : (encPair encNat encBool (u, b)).length ≤ (encList (encPair encNat encBool) c).length :=
    length_enc_le_of_mem_encList _ hb
  have h3 : (encList (encPair encNat encBool) c).length ≤ (encCNF φ).length :=
    length_enc_le_of_mem_encList _ hc
  omega

theorem length_encCNF_assignPrefix_le (φ : CNF ℕ) (b : List Bool) :
    (encCNF (assignPrefix φ b)).length + 231 ≤ satPadLen (encCNF φ).length := by
  classical
  set n := (encCNF φ).length
  have hu_le : ∀ p ∈ φ.distinctVars.zip b,
      2 * (encList (encPair encNat encBool) [(p.1, p.2)]).length + 1 ≤ 8 * n + 11 := by
    intro p hp
    have hp1 : p.1 ∈ φ.distinctVars := (List.of_mem_zip hp).1
    have hp_vars : p.1 ∈ φ.vars := (CNF.mem_distinctVars.mp hp1)
    have hulen := length_encNat_le_of_mem_vars hp_vars
    have hcl : (encList (encPair encNat encBool) [(p.1, p.2)]).length =
        4 * (encNat p.1).length + 5 := by
      simp [encList_cons, encList_nil, encPair_apply, length_frame]
      omega
    omega
  have hunit_len : (encCNF (unitClauses φ.distinctVars b)).length ≤
      (φ.distinctVars.zip b).length * (8 * n + 11) := by
    rw [unitClauses, encCNF, length_encList, List.map_map, Function.comp_def]
    refine (List.sum_le_length_nsmul _ (8 * n + 11) fun x hx => ?_).trans (by simp)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact hu_le p hp
  have hzip_len : (φ.distinctVars.zip b).length ≤ n := by
    have h1 : (φ.distinctVars.zip b).length ≤ φ.distinctVars.length := by simp
    have hsub : φ.distinctVars.toFinset ⊆ φ.vars.toFinset := fun v hv =>
      List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv))
    have h2 : φ.distinctVars.length ≤ φ.vars.length := by
      rw [← List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ)]
      exact (Finset.card_le_card hsub).trans (List.toFinset_card_le φ.vars)
    have h3 : φ.vars.length ≤ n := SAT.length_vars_le φ
    omega
  have hassign : (encCNF (assignPrefix φ b)).length =
      (encCNF φ).length + (encCNF (unitClauses φ.distinctVars b)).length := by
    simp [assignPrefix, encCNF, length_encList]
  have hmul : (φ.distinctVars.zip b).length * (8 * n + 11) ≤ n * (8 * n + 11) :=
    Nat.mul_le_mul_right _ hzip_len
  dsimp only [satPadLen]
  nlinarith

theorem numVars_padCNFTo_assignPrefix_le (φ : CNF ℕ) (b : List Bool) (M : ℕ) :
    (padCNFTo (assignPrefix φ b) M).numVars ≤ φ.numVars + 1 := by
  classical
  have hsub : (padCNFTo (assignPrefix φ b) M).distinctVars.toFinset ⊆
      insert 0 φ.distinctVars.toFinset := by
    intro v hv
    rw [List.mem_toFinset, CNF.mem_distinctVars] at hv
    have hv_or : v = 0 ∨ v ∈ (assignPrefix φ b).vars := by
      rw [padCNFTo_eq] at hv
      split_ifs at hv with hpad
      · simp only [CNF.vars, List.flatten_append, List.flatten_cons, List.map_append] at hv
        rcases List.mem_append.mp hv with hv_r | hv_ext
        · obtain ⟨k, hk⟩ : ∃ r : ℕ, v ∈ (List.replicate r tautClause).flatten.map Prod.fst :=
            ⟨_, hv_r⟩
          clear hv_r
          induction k with
          | zero => simp at hk
          | succ k ih =>
            simp only [List.replicate_succ, List.flatten_cons, List.map_append,
              List.mem_append, tautClause_eq, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hk
            rcases hk with (rfl | rfl) | hk
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact ih hk
        · simp only [List.mem_append, tautClauseExt_eq, tautClause_eq] at hv_ext
          rcases hv_ext with hv_t | hv_rest
          · simp only [List.map_append, List.mem_append, List.mem_map, List.mem_cons,
              List.not_mem_nil, or_false, List.mem_replicate] at hv_t
            rcases hv_t with ⟨_, rfl | rfl, rfl⟩ | ⟨_, ⟨_, rfl⟩, rfl⟩ <;> exact Or.inl rfl
          · exact Or.inr hv_rest
      · exact Or.inr hv
    rcases hv_or with rfl | hv_asg
    · exact Finset.mem_insert_self _ _
    · have hv_u : v ∈ φ.vars ∨ v ∈ (unitClauses φ.distinctVars b).vars := by
        simpa [assignPrefix, CNF.vars, List.flatten_append, List.map_append] using hv_asg
      rcases hv_u with hv1 | hv2
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr hv1))
      · obtain ⟨c, hc, pol, hmem⟩ := CNF.mem_vars.mp hv2
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_cons.mp hmem with hhead | hnil
        · obtain rfl : v = p.1 := congrArg Prod.fst hhead
          exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.of_mem_zip hp).1)
        · cases hnil
  have h1 : (padCNFTo (assignPrefix φ b) M).numVars =
      (padCNFTo (assignPrefix φ b) M).distinctVars.toFinset.card := by
    rw [← CNF.length_distinctVars, ← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)]
  have h2 : φ.numVars = φ.distinctVars.toFinset.card := by
    rw [← CNF.length_distinctVars, ← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)]
  rw [h1, h2]
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-! ### Section 3: Shifted Classical Runs & Copy/Gather/Unary-Prefix Gadgets -/

private theorem classicalStep_shift {w o N : ℕ} (h : o + w ≤ N) {g : GateCode}
    (hg : g.1 = false ∧ g.WellFormed w) (X : Fin N → Bool) :
    (∀ i : Fin w, classicalStep (GateCode.shift o g) X (blockEmb o h i) =
      classicalStep g (X ∘ blockEmb o h) i) ∧
    (∀ q : ℕ, (q < o ∨ o + w ≤ q) →
      readBit (classicalStep (GateCode.shift o g) X) q = readBit X q) := by
  obtain ⟨hb, hwf⟩ := hg
  rcases g with ⟨b, t, cs⟩
  dsimp only at hb
  subst hb
  have ht_lt : t < w := hwf.2.2 t List.mem_cons_self
  have hcs_lt : ∀ c ∈ cs, c < w := fun c hc => hwf.2.2 c (List.mem_cons_of_mem _ hc)
  have hctl_aux : ∀ l : List ℕ, (∀ c ∈ l, c < w) →
      (l.map (· + o)).all (readBit X) = l.all (readBit (X ∘ blockEmb o h)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c cs' ih =>
      have hc_lt : c < w := hl c List.mem_cons_self
      have hc_N : o + c < N := by omega
      have ih' := ih fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')
      simp only [List.map_cons, List.all_cons] at ih' ⊢
      have hbc : blockEmb o h ⟨c, hc_lt⟩ = ⟨o + c, hc_N⟩ := by
        apply Fin.ext
        rw [blockEmb_apply_val]
        dsimp only
        omega
      have heqb : readBit X (c + o) = readBit (X ∘ blockEmb o h) c := by
        rw [Nat.add_comm c o, readBit_of_lt _ hc_N, readBit_of_lt _ hc_lt, Function.comp_apply,
          hbc]
      rw [heqb, ih']
  have hctl := hctl_aux cs hcs_lt
  refine ⟨fun i => ?_, fun q hq => ?_⟩
  · have hi_N : o + i.1 < N := by omega
    have hbi : blockEmb o h i = ⟨o + i.1, hi_N⟩ := by
      apply Fin.ext
      rw [blockEmb_apply_val]
      dsimp only
      omega
    rw [← readBit_fin (classicalStep (GateCode.shift o (false, t, cs)) X) (blockEmb o h i),
      ← readBit_fin (classicalStep (false, t, cs) (X ∘ blockEmb o h)) i,
      blockEmb_apply_val, Nat.add_comm i.1 o,
      readBit_classicalStep, readBit_classicalStep]
    simp only [GateCode.shift, GateCode.target, GateCode.controls]
    rw [hctl, readBit_of_lt _ hi_N, readBit_of_lt _ i.2, Function.comp_apply,
      show (⟨i.1, i.2⟩ : Fin w) = i from rfl, hbi]
    by_cases hit : i.1 = t
    · have htN : o + t < N := by omega
      simp [hit, htN, ht_lt, Nat.add_comm]
    · have hoit : o + i.1 ≠ t + o := by omega
      simp [hit, hoit]
  · rw [readBit_classicalStep]
    simp only [GateCode.shift, GateCode.target]
    have hne : q ≠ t + o := by omega
    simp [hne]

theorem classicalRun_map_shift {w o N : ℕ} (h : o + w ≤ N) {gs : List GateCode}
    (hgs : IsClassical w gs) (X : Fin N → Bool) :
    (∀ i : Fin w, classicalRun (gs.map (shift o)) X (blockEmb o h i) =
      classicalRun gs (X ∘ blockEmb o h) i) ∧
    (∀ q : ℕ, (q < o ∨ o + w ≤ q) →
      readBit (classicalRun (gs.map (shift o)) X) q = readBit X q) := by
  induction gs generalizing X with
  | nil => simp
  | cons g gs ih =>
    have hg := hgs g List.mem_cons_self
    have hgs' : IsClassical w gs := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    obtain ⟨hstep_in, hstep_out⟩ := classicalStep_shift h hg X
    have hcomp : classicalStep (GateCode.shift o g) X ∘ blockEmb o h =
        classicalStep g (X ∘ blockEmb o h) := funext hstep_in
    obtain ⟨ih_in, ih_out⟩ := ih hgs' (classicalStep (GateCode.shift o g) X)
    refine ⟨fun i => ?_, fun q hq => ?_⟩
    · simp only [List.map_cons, classicalRun_cons]
      rw [ih_in i, hcomp]
    · simp only [List.map_cons, classicalRun_cons]
      rw [ih_out q hq, hstep_out q hq]

theorem isClassical_revShiftCodes {o inW z N : ℕ} {gates : List (Op × List ℕ)}
    (hz : inW + gates.length ≤ z) (hN : o + z + 1 ≤ N) :
    IsClassical N ((Reversible.codes inW z gates).map (shift o)) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  have h0 := Reversible.isClassical_codes (W := z + 1) hz (Nat.lt_succ_self z) g₀ hg₀
  exact ⟨h0.1, GateCode.WellFormed.shift (m := z + 1) (N := N) (o := o) hN h0.2⟩

theorem readBit_classicalRun_revShiftCodes {o inW z N : ℕ} {gates : List (Op × List ℕ)}
    (hz : inW + gates.length ≤ z) (hN : o + z + 1 ≤ N)
    {xs : List Bool} (hxs : xs.length = inW)
    {X : Fin N → Bool}
    (hX_in : ∀ i < inW, readBit X (o + i) = xs.getD i false)
    (hX_zero : ∀ q, inW ≤ q → q < z + 1 → readBit X (o + q) = false) :
    (∀ p < z + 1,
      readBit (classicalRun ((Reversible.codes inW z gates).map (shift o)) X) (o + p) =
        (evalCode interpretation false xs gates).getD p false) ∧
    (∀ q, (q < o ∨ o + z + 1 ≤ q) →
      readBit (classicalRun ((Reversible.codes inW z gates).map (shift o)) X) q = readBit X q) := by
  have hcl : IsClassical (z + 1) (Reversible.codes inW z gates) :=
    Reversible.isClassical_codes hz (Nat.lt_succ_self z)
  obtain ⟨h_in, h_out⟩ := classicalRun_map_shift (w := z + 1) hN hcl X
  refine ⟨fun p hp => ?_, h_out⟩
  have hXp : ∀ q, readBit (X ∘ blockEmb o hN) q = xs.getD q false := fun q => by
    by_cases hqz : q < z + 1
    · rw [readBit_of_lt _ hqz, Function.comp_apply]
      have heq_f : blockEmb o hN ⟨q, hqz⟩ = ⟨o + q, by omega⟩ := by
        apply Fin.ext
        rw [blockEmb_apply_val]
        dsimp only
        omega
      rw [heq_f, ← readBit_of_lt X (by omega)]
      by_cases hqin : q < inW
      · exact hX_in q hqin
      · rw [hX_zero q (Nat.le_of_not_lt hqin) hqz, List.getD_eq_default _ _ (by omega)]
    · rw [readBit_of_le _ (Nat.le_of_not_lt hqz), List.getD_eq_default _ _ (by omega)]
  have hrev := Reversible.readBit_classicalRun_codes (W := z + 1) hz (Nat.lt_succ_self z) hxs hXp p
  rw [← hrev, readBit_of_lt _ (by omega), readBit_of_lt _ hp]
  have heq_f : (⟨o + p, by omega⟩ : Fin N) = blockEmb o hN ⟨p, hp⟩ := by
    apply Fin.ext
    rw [blockEmb_apply_val]
    dsimp only
    omega
  rw [heq_f, h_in ⟨p, hp⟩]

/-- Copy `len` contiguous qubits starting at `src` onto zeroed qubits starting at `dst`. -/
@[expose] def copyRangeCodes (src dst len : ℕ) : List GateCode :=
  (List.range len).map fun i => (false, dst + i, [src + i])

theorem computableInPolyTime_copyRangeCodes {α : Type} {enc : α ↪ List Bool}
    {src dst len : α → ℕ}
    (hsrc : ComputableInPolyTime src enc encUnary)
    (hdst : ComputableInPolyTime dst enc encUnary)
    (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun a => copyRangeCodes (src a) (dst a) (len a))
      enc (encList encGateCode) := by
  have hrng := ComputableInPolyTime.range.comp hlen
  refine (ComputableInPolyTime.mapWithInput hrng ?_).of_enc_eq fun _ => rfl
  have ha := ComputableInPolyTime.fst enc encUnary
  have hi := ComputableInPolyTime.snd enc encUnary
  have ht := (hdst.comp ha).unary_add' hi
  have hc := ((hsrc.comp ha).unary_add' hi).cons' (.const [])
  exact ((ComputableInPolyTime.const false).prod (ht.prod hc)).of_enc_eq fun _ => rfl

theorem target_ge_copyRangeCodes {src dst len : ℕ} :
    ∀ g ∈ copyRangeCodes src dst len, dst ≤ g.target := by
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  simp [GateCode.target]

theorem isClassical_copyRangeCodes {N src dst len : ℕ}
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (hsrc : src + len ≤ N) (hdst : dst + len ≤ N) :
    IsClassical N (copyRangeCodes src dst len) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' := List.mem_range.mp hi
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true]
    omega
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> omega

theorem readBit_classicalRun_copyRangeCodes {N src dst len : ℕ}
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (_hsrc : src + len ≤ N) (hdst : dst + len ≤ N)
    (X : Fin N → Bool) (hzero : ∀ i < len, readBit X (dst + i) = false) :
    (∀ i < len, readBit (classicalRun (copyRangeCodes src dst len) X) (dst + i) =
      readBit X (src + i)) ∧
    (∀ q, (∀ i < len, q ≠ dst + i) →
      readBit (classicalRun (copyRangeCodes src dst len) X) q = readBit X q) := by
  have hnodup : ((copyRangeCodes src dst len).map GateCode.target).Nodup := by
    rw [copyRangeCodes, List.map_map]
    exact List.nodup_range.map fun i j h => Nat.add_left_cancel h
  have hnoread : ∀ g ∈ copyRangeCodes src dst len, ∀ g' ∈ copyRangeCodes src dst len,
      g.target ∉ g'.controls := by
    intro g hg g' hg'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    simp only [GateCode.target, GateCode.controls, List.mem_singleton]
    omega
  have hlt : ∀ g ∈ copyRangeCodes src dst len, g.target < N := fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    simp only [GateCode.target]; omega
  refine ⟨fun i hi => ?_, fun q hq => ?_⟩
  · have hg_mem : ((false, dst + i, [src + i]) : GateCode) ∈ copyRangeCodes src dst len :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have hm := readBit_classicalRun_of_mem hlt hnodup hnoread X hg_mem
    simpa [GateCode.target, GateCode.controls, hzero i hi] using hm
  · refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    exact (hq i (List.mem_range.mp hi)).symm

/-- Write `k` leading `true` bits at `[base, base + k)` via unconditional NOT gates. -/
@[expose] def unaryPrefixCodes (base k : ℕ) : List GateCode :=
  (List.range k).map fun i => (false, base + i, [])

theorem target_ge_unaryPrefixCodes {base k : ℕ} :
    ∀ g ∈ unaryPrefixCodes base k, base ≤ g.target := by
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  simp [GateCode.target]

theorem isClassical_unaryPrefixCodes {N base k : ℕ} (hN : base + k ≤ N) :
    IsClassical N (unaryPrefixCodes base k) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' := List.mem_range.mp hi
  exact ⟨rfl, by simp, by simp, fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    omega⟩

theorem readBit_classicalRun_unaryPrefixCodes {N base k : ℕ} (hN : base + k ≤ N)
    (X : Fin N → Bool) (hzero : ∀ i < k, readBit X (base + i) = false) :
    (∀ i < k, readBit (classicalRun (unaryPrefixCodes base k) X) (base + i) = true) ∧
    (∀ q, (∀ i < k, q ≠ base + i) →
      readBit (classicalRun (unaryPrefixCodes base k) X) q = readBit X q) := by
  have hnodup : ((unaryPrefixCodes base k).map GateCode.target).Nodup := by
    rw [unaryPrefixCodes, List.map_map]
    exact List.nodup_range.map fun i j h => Nat.add_left_cancel h
  have hlt : ∀ g ∈ unaryPrefixCodes base k, g.target < N := fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    simp [GateCode.target]; omega
  refine ⟨fun i hi => ?_, fun q hq => ?_⟩
  · have hm := readBit_classicalRun_of_mem hlt hnodup (fun _ _ _ hg' => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg'; simp [GateCode.controls]) X
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    simpa [GateCode.target, GateCode.controls, hzero i hi] using hm
  · refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    exact (hq i (List.mem_range.mp hi)).symm

/-- Gather qubit `0` of `count` blocks starting at `srcBase` with stride `stride` into
`[dstBase, dstBase + count)`. -/
@[expose] def gatherStrideCodes (srcBase stride dstBase count : ℕ) : List GateCode :=
  (List.range count).map fun q => (false, dstBase + q, [srcBase + q * stride])

theorem computableInPolyTime_gatherStrideCodes {α : Type} {enc : α ↪ List Bool}
    {srcBase stride dstBase count : α → ℕ}
    (hsrc : ComputableInPolyTime srcBase enc encUnary)
    (hstr : ComputableInPolyTime stride enc encUnary)
    (hdst : ComputableInPolyTime dstBase enc encUnary)
    (hcnt : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime
      (fun a => gatherStrideCodes (srcBase a) (stride a) (dstBase a) (count a))
      enc (encList encGateCode) := by
  have hrng := ComputableInPolyTime.range.comp hcnt
  refine (ComputableInPolyTime.mapWithInput hrng ?_).of_enc_eq fun _ => rfl
  have ha := ComputableInPolyTime.fst enc encUnary
  have hq := ComputableInPolyTime.snd enc encUnary
  have ht := (hdst.comp ha).unary_add' hq
  have hc := ((hsrc.comp ha).unary_add' (hq.unary_mul' (hstr.comp ha))).cons' (.const [])
  exact ((ComputableInPolyTime.const false).prod (ht.prod hc)).of_enc_eq fun _ => rfl

theorem target_ge_gatherStrideCodes {srcBase stride dstBase count : ℕ} :
    ∀ g ∈ gatherStrideCodes srcBase stride dstBase count, dstBase ≤ g.target := by
  intro g hg
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
  simp [GateCode.target]

theorem isClassical_gatherStrideCodes {N srcBase stride dstBase count : ℕ}
    (hsrc_dst : srcBase + count * stride ≤ dstBase) (hw : 0 < stride) (hdst : dstBase + count ≤ N) :
    IsClassical N (gatherStrideCodes srcBase stride dstBase count) := by
  intro g hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
  have hq' := List.mem_range.mp hq
  have hq_mul : q * stride < count * stride := by
    have := Nat.mul_le_mul_right stride (show q + 1 ≤ count by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true]
    omega
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> omega

theorem readBit_classicalRun_gatherStrideCodes {N srcBase stride dstBase count : ℕ}
    (hsrc_dst : srcBase + count * stride ≤ dstBase) (hw : 0 < stride) (hdst : dstBase + count ≤ N)
    (X : Fin N → Bool) (hzero : ∀ q < count, readBit X (dstBase + q) = false) :
    (∀ q < count, readBit (classicalRun (gatherStrideCodes srcBase stride dstBase count) X)
      (dstBase + q) = readBit X (srcBase + q * stride)) ∧
    (∀ u, (∀ q < count, u ≠ dstBase + q) →
      readBit (classicalRun (gatherStrideCodes srcBase stride dstBase count) X) u =
        readBit X u) := by
  have hnodup : ((gatherStrideCodes srcBase stride dstBase count).map GateCode.target).Nodup := by
    rw [gatherStrideCodes, List.map_map]
    exact List.nodup_range.map fun i j h => Nat.add_left_cancel h
  have hnoread : ∀ g ∈ gatherStrideCodes srcBase stride dstBase count,
      ∀ g' ∈ gatherStrideCodes srcBase stride dstBase count, g.target ∉ g'.controls := by
    intro g hg g' hg'
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hg'
    have hq'' := List.mem_range.mp hq'
    have hmul : q' * stride < count * stride := by
      have := Nat.mul_le_mul_right stride (show q' + 1 ≤ count by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    simp only [GateCode.target, GateCode.controls, List.mem_singleton]
    omega
  have hlt : ∀ g ∈ gatherStrideCodes srcBase stride dstBase count, g.target < N := fun g hg => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
    have hq' := List.mem_range.mp hq
    simp only [GateCode.target]; omega
  refine ⟨fun q hq => ?_, fun u hu => ?_⟩
  · have hm := readBit_classicalRun_of_mem hlt hnodup hnoread X
      (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)
    simpa [GateCode.target, GateCode.controls, hzero q hq] using hm
  · refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
    exact (hu q (List.mem_range.mp hq)).symm

/-- Copy `outLen` reversible outputs from `rBase + Reversible.outQubit Z (outs.getD idx 0)`
to `[outBuf, outBuf + outLen)`. -/
@[expose] def revBufOutCodes (rBase Z outBuf outLen : ℕ) (outs : List ℕ) : List GateCode :=
  (List.range outLen).map fun idx =>
    (false, outBuf + idx, [rBase + Reversible.outQubit Z (outs.getD idx 0)])

theorem computableInPolyTime_revBufOutCodes {α : Type} {enc : α ↪ List Bool}
    {rBase Z outBuf outLen : α → ℕ} {outs : α → List ℕ}
    (hr : ComputableInPolyTime rBase enc encUnary)
    (hZ : ComputableInPolyTime Z enc encUnary)
    (ho : ComputableInPolyTime outBuf enc encUnary)
    (hl : ComputableInPolyTime outLen enc encUnary)
    (hout : ComputableInPolyTime outs enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => revBufOutCodes (rBase a) (Z a) (outBuf a) (outLen a) (outs a))
      enc (encList encGateCode) := by
  have hrng := ComputableInPolyTime.range.comp hl
  refine (ComputableInPolyTime.mapWithInput hrng ?_).of_enc_eq fun _ => rfl
  have ha := ComputableInPolyTime.fst enc encUnary
  have hi := ComputableInPolyTime.snd enc encUnary
  have hoq : ComputableInPolyTime (fun q : α × ℕ =>
      Reversible.outQubit (Z q.1) ((outs q.1).getD q.2 0))
      (encPair enc encUnary) encUnary := by
    unfold Reversible.outQubit
    exact ComputableInPolyTime.binary_min_unary' (hZ.comp ha)
      (ComputableInPolyTime.listGetDWithInput (hout.comp ha) hi 0)
  have ht := (ho.comp ha).unary_add' hi
  have hc := ((hr.comp ha).unary_add' hoq).cons' (.const [])
  exact ((ComputableInPolyTime.const false).prod (ht.prod hc)).of_enc_eq fun _ => rfl

theorem target_ge_revBufOutCodes {rBase Z outBuf outLen : ℕ} {outs : List ℕ} :
    ∀ g ∈ revBufOutCodes rBase Z outBuf outLen outs, outBuf ≤ g.target := by
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  simp [GateCode.target]

theorem isClassical_revBufOutCodes {N rBase Z outBuf outLen : ℕ} {outs : List ℕ}
    (hz : rBase + Z + 1 ≤ outBuf) (hN : outBuf + outLen ≤ N) :
    IsClassical N (revBufOutCodes rBase Z outBuf outLen outs) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' := List.mem_range.mp hi
  have hoq : Reversible.outQubit Z (outs.getD i 0) ≤ Z := Nat.min_le_left _ _
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true]
    omega
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> omega

theorem readBit_classicalRun_revBufOutCodes {N rBase Z outBuf outLen : ℕ} {outs : List ℕ}
    (hz : rBase + Z + 1 ≤ outBuf) (hN : outBuf + outLen ≤ N)
    (X : Fin N → Bool) (hzero : ∀ i < outLen, readBit X (outBuf + i) = false) :
    (∀ i < outLen, readBit (classicalRun (revBufOutCodes rBase Z outBuf outLen outs) X)
      (outBuf + i) = readBit X (rBase + Reversible.outQubit Z (outs.getD i 0))) ∧
    (∀ q, (∀ i < outLen, q ≠ outBuf + i) →
      readBit (classicalRun (revBufOutCodes rBase Z outBuf outLen outs) X) q = readBit X q) := by
  have hnodup : ((revBufOutCodes rBase Z outBuf outLen outs).map GateCode.target).Nodup := by
    rw [revBufOutCodes, List.map_map]
    exact List.nodup_range.map fun i j h => Nat.add_left_cancel h
  have hnoread : ∀ g ∈ revBufOutCodes rBase Z outBuf outLen outs,
      ∀ g' ∈ revBufOutCodes rBase Z outBuf outLen outs, g.target ∉ g'.controls := by
    intro g hg g' hg'
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg'
    have hoq : Reversible.outQubit Z (outs.getD j 0) ≤ Z := Nat.min_le_left _ _
    simp only [GateCode.target, GateCode.controls, List.mem_singleton]
    omega
  have hlt : ∀ g ∈ revBufOutCodes rBase Z outBuf outLen outs, g.target < N := fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    simp only [GateCode.target]; omega
  refine ⟨fun i hi => ?_, fun q hq => ?_⟩
  · have hm := readBit_classicalRun_of_mem hlt hnodup hnoread X
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    simpa [GateCode.target, GateCode.controls, hzero i hi] using hm
  · refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    exact (hq i (List.mem_range.mp hi)).symm

/-! ### Section 4: Single-Round Quantum BFS Pruning Step (`roundStepCodes`, `roundStep_prob`) -/

/-- Classical prefix of one BFS round: loads `(x, k_sel, L_in)` into `[rBase, rBase + inW)`,
computes all `Q * base` query-simulation bits via `prepCode` into `outBuf`, and copies them
into the first `parCopiesCodes` block `o₁`. -/
@[expose] def roundPreCodes (n stateLen inOff rBase k inW Z_prep outBuf o₁ w₀ base Q : ℕ)
    (prepCode : List (Op × List ℕ) × List ℕ) : List GateCode :=
  copyRangeCodes 0 rBase n ++
    unaryPrefixCodes (rBase + n) k ++
    copyRangeCodes inOff (rBase + 2 * n) stateLen ++
    (Reversible.codes inW Z_prep prepCode.1).map (shift rBase) ++
    revBufOutCodes rBase Z_prep outBuf (Q * base) prepCode.2 ++
    copyBlocksCodes outBuf o₁ w₀ base Q

/-- Classical selection suffix of one BFS round: gathers `(x, k_sel, L_in, confBits, ansBits)`
into `[selectIn, selectIn + selInW)`, computes `L_out` via `selCode`, and copies it to
`[outOff, outOff + stateLen)`. -/
@[expose] def roundPostCodes (inW stateLen rBase o₁ o₂ w₀ Q selectIn selInW Z_sel outOff : ℕ)
    (selCode : List (Op × List ℕ) × List ℕ) : List GateCode :=
  copyRangeCodes rBase selectIn inW ++
    gatherStrideCodes o₁ w₀ (selectIn + inW) Q ++
    gatherStrideCodes o₂ w₀ (selectIn + inW + Q) Q ++
    (Reversible.codes selInW Z_sel selCode.1).map (shift selectIn) ++
    revBufOutCodes selectIn Z_sel outOff stateLen selCode.2

/-- Full gate list of one BFS pruning round with `Q` parallel queries on `(W, K, r)`. -/
@[expose] def roundStepCodes (n stateLen inOff rBase k inW Z_prep outBuf o₁ o₂ w₀ base Q
    W K r selectIn selInW Z_sel outOff : ℕ)
    (prepCode selCode : List (Op × List ℕ) × List ℕ) : List GateCode :=
  roundPreCodes n stateLen inOff rBase k inW Z_prep outBuf o₁ w₀ base Q prepCode ++
    parCopiesCodes o₁ w₀ Q (simConfCodes W K r) ++
    copyBlocksCodes outBuf o₂ w₀ base Q ++
    parCopiesCodes o₂ w₀ Q (simAnsCodes W K r) ++
    roundPostCodes inW stateLen rBase o₁ o₂ w₀ Q selectIn selInW Z_sel outOff selCode

theorem target_ge_roundStepCodes {n stateLen inOff rBase k inW Z_prep outBuf o₁ o₂ w₀ base Q
    W K r selectIn selInW Z_sel outOff : ℕ}
    {prepCode selCode : List (Op × List ℕ) × List ℕ}
    (hrBase_outBuf : rBase + Z_prep + 1 ≤ outBuf)
    (houtBuf_o₁ : outBuf + Q * base ≤ o₁)
    (ho₁_o₂ : o₁ + Q * w₀ ≤ o₂)
    (ho₂_sel : o₂ + Q * w₀ ≤ selectIn)
    (hsel_out : selectIn + Z_sel + 1 ≤ outOff) :
    ∀ g ∈ roundStepCodes n stateLen inOff rBase k inW Z_prep outBuf o₁ o₂ w₀ base Q
      W K r selectIn selInW Z_sel outOff prepCode selCode, rBase ≤ g.target := by
  intro g hg
  have h1 : ∀ g ∈ (Reversible.codes inW Z_prep prepCode.1).map (shift rBase),
      rBase ≤ g.target := by
    intro g' hg'
    obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg'
    simp [GateCode.target, GateCode.shift]
  have h2 : ∀ g ∈ (Reversible.codes selInW Z_sel selCode.1).map (shift selectIn),
      selectIn ≤ g.target := by
    intro g' hg'
    obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg'
    simp [GateCode.target, GateCode.shift]
  unfold roundStepCodes at hg
  simp only [List.mem_append] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · simp only [roundPreCodes, List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
    · exact target_ge_copyRangeCodes g hg
    · exact (Nat.le_add_right rBase n).trans (target_ge_unaryPrefixCodes g hg)
    · exact (Nat.le_add_right rBase (2 * n)).trans (target_ge_copyRangeCodes g hg)
    · exact h1 g hg
    · exact (by omega : rBase ≤ outBuf).trans (target_ge_revBufOutCodes g hg)
    · exact (by omega : rBase ≤ o₁).trans (target_ge_copyBlocksCodes g hg)
  · exact (by omega : rBase ≤ o₁).trans (target_ge_parCopiesCodes g hg)
  · exact (by omega : rBase ≤ o₂).trans (target_ge_copyBlocksCodes g hg)
  · exact (by omega : rBase ≤ o₂).trans (target_ge_parCopiesCodes g hg)
  · simp only [roundPostCodes, List.mem_append] at hg
    rcases hg with (((hg | hg) | hg) | hg) | hg
    · exact (by omega : rBase ≤ selectIn).trans (target_ge_copyRangeCodes g hg)
    · exact (by omega : rBase ≤ selectIn + inW).trans (target_ge_gatherStrideCodes g hg)
    · exact (by omega : rBase ≤ selectIn + inW + Q).trans (target_ge_gatherStrideCodes g hg)
    · exact (by omega : rBase ≤ selectIn).trans (h2 g hg)
    · exact (by omega : rBase ≤ outOff).trans (target_ge_revBufOutCodes g hg)

theorem wellFormed_roundStepCodes {N n stateLen inOff rBase k inW Z_prep outBuf o₁ o₂ w₀ base Q
    W K r selectIn selInW Z_sel outOff : ℕ}
    {prepCode selCode : List (Op × List ℕ) × List ℕ}
    (hk : k ≤ n) (hbase_le : base ≤ w₀) (hw₀_pos : 0 < w₀) (hw₀_eq : w₀ = simQueryWidth W K r)
    (hinOff_rBase : inOff + stateLen ≤ rBase) (hn_inOff : n ≤ inOff)
    (hinW : inW = 2 * n + stateLen) (hZ_prep : Z_prep = inW + prepCode.1.length)
    (hrBase_outBuf : rBase + Z_prep + 1 ≤ outBuf)
    (houtBuf_o₁ : outBuf + Q * base ≤ o₁)
    (ho₁_o₂ : o₁ + Q * w₀ ≤ o₂) (ho₂_sel : o₂ + Q * w₀ ≤ selectIn)
    (hselInW : selInW = inW + 2 * Q) (hZ_sel : Z_sel = selInW + selCode.1.length)
    (hsel_out : selectIn + Z_sel + 1 ≤ outOff) (hout_N : outOff + stateLen ≤ N) :
    ∀ g ∈ roundStepCodes n stateLen inOff rBase k inW Z_prep outBuf o₁ o₂ w₀ base Q
      W K r selectIn selInW Z_sel outOff prepCode selCode, g.WellFormed N := by
  intro g hg
  unfold roundStepCodes at hg
  simp only [List.mem_append] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · simp only [roundPreCodes, List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
    · exact (isClassical_copyRangeCodes (Or.inl (by omega)) (by omega) (by omega) g hg).2
    · exact (isClassical_unaryPrefixCodes (N := N) (by omega) g hg).2
    · exact (isClassical_copyRangeCodes (Or.inl (by omega)) (by omega) (by omega) g hg).2
    · exact (isClassical_revShiftCodes (inW := inW) (z := Z_prep) (N := N)
        (by omega) (by omega) g hg).2
    · exact (isClassical_revBufOutCodes (rBase := rBase) (Z := Z_prep) (outBuf := outBuf)
        (outLen := Q * base) hrBase_outBuf (by omega) g hg).2
    · exact (isClassical_copyBlocksCodes (by omega) hbase_le (by omega) g hg).2
  · exact wellFormed_parCopiesCodes (o := o₁) (w := w₀) (S := Q) (N := N) (by omega)
      (hw₀_eq ▸ wellFormed_simConfCodes W K r) g hg
  · exact (isClassical_copyBlocksCodes (by omega) hbase_le (by omega) g hg).2
  · exact wellFormed_parCopiesCodes (o := o₂) (w := w₀) (S := Q) (N := N) (by omega)
      (hw₀_eq ▸ wellFormed_simAnsCodes W K r) g hg
  · simp only [roundPostCodes, List.mem_append] at hg
    rcases hg with (((hg | hg) | hg) | hg) | hg
    · exact (isClassical_copyRangeCodes (Or.inl (by omega)) (by omega) (by omega) g hg).2
    · exact (isClassical_gatherStrideCodes (N := N) (by omega) hw₀_pos (by omega) g hg).2
    · exact (isClassical_gatherStrideCodes (N := N) (by omega) hw₀_pos (by omega) g hg).2
    · exact (isClassical_revShiftCodes (inW := selInW) (z := Z_sel) (N := N)
        (by omega) (by omega) g hg).2
    · exact (isClassical_revBufOutCodes (rBase := selectIn) (Z := Z_sel) (outBuf := outOff)
        (outLen := stateLen) hsel_out hout_N g hg).2

theorem target_lt_roundStepCodes {N n stateLen inOff rBase k inW Z_prep outBuf o₁ o₂ w₀ base Q
    W K r selectIn selInW Z_sel outOff : ℕ}
    {prepCode selCode : List (Op × List ℕ) × List ℕ}
    (hk : k ≤ n) (hbase_le : base ≤ w₀) (hw₀_pos : 0 < w₀) (hw₀_eq : w₀ = simQueryWidth W K r)
    (hinOff_rBase : inOff + stateLen ≤ rBase) (hn_inOff : n ≤ inOff)
    (hinW : inW = 2 * n + stateLen) (hZ_prep : Z_prep = inW + prepCode.1.length)
    (hrBase_outBuf : rBase + Z_prep + 1 ≤ outBuf)
    (houtBuf_o₁ : outBuf + Q * base ≤ o₁)
    (ho₁_o₂ : o₁ + Q * w₀ ≤ o₂) (ho₂_sel : o₂ + Q * w₀ ≤ selectIn)
    (hselInW : selInW = inW + 2 * Q) (hZ_sel : Z_sel = selInW + selCode.1.length)
    (hsel_out : selectIn + Z_sel + 1 ≤ outOff) (_hout_N : outOff + stateLen ≤ N) :
    ∀ g ∈ roundStepCodes n stateLen inOff rBase k inW Z_prep outBuf o₁ o₂ w₀ base Q
      W K r selectIn selInW Z_sel outOff prepCode selCode, g.target < outOff + stateLen := by
  intro g hg
  have hwf := wellFormed_roundStepCodes (N := outOff + stateLen) hk hbase_le hw₀_pos hw₀_eq
    hinOff_rBase hn_inOff hinW hZ_prep hrBase_outBuf houtBuf_o₁ ho₁_o₂ ho₂_sel
    hselInW hZ_sel hsel_out le_rfl g hg
  rcases g with ⟨_ | _, tgt, cs⟩
  · exact hwf.2.2 tgt List.mem_cons_self
  · exact hwf.1

/-- Opaque-offset single-round BFS probabilistic theorem: if `X` holds `x` in `[0, n)`, holds
`L_in` in `[inOff, inOff + stateLen)`, and is `false` from `rBase` onward, then executing
`roundStepCodes` produces a quantum state supported on `< outOff + stateLen` that succeeds
on predicate `P_out` with probability at least `(1 - |M_conf| * err) * (1 - |M_ans| * err)`. -/
theorem roundStep_prob {N n stateLen inOff rBase k inW Z_prep outBuf o₁ o₂ w₀ base Q
    W K r selectIn selInW Z_sel outOff : ℕ}
    (prepCirc : Circuits.Circuit signature inW (Q * base))
    (selCirc : Circuits.Circuit signature selInW stateLen)
    (hk : k ≤ n) (_hQ_pos : 0 < Q) (hbase_le : base ≤ w₀) (hw₀_pos : 0 < w₀)
    (hw₀_eq : w₀ = simQueryWidth W K r)
    (hn_inOff : n ≤ inOff) (hinOff_rBase : inOff + stateLen ≤ rBase)
    (hinW : inW = 2 * n + stateLen) (hZ_prep : Z_prep = inW + prepCirc.code.1.length)
    (hrBase_outBuf : rBase + Z_prep + 1 ≤ outBuf)
    (houtBuf_o₁ : outBuf + Q * base ≤ o₁)
    (ho₁_o₂ : o₁ + Q * w₀ ≤ o₂) (ho₂_sel : o₂ + Q * w₀ ≤ selectIn)
    (hselInW : selInW = inW + 2 * Q) (hZ_sel : Z_sel = selInW + selCirc.code.1.length)
    (hsel_out : selectIn + Z_sel + 1 ≤ outOff) (hout_N : outOff + stateLen ≤ N)
    (X : Fin N → Bool)
    (hX_ge : ∀ q, rBase ≤ q → readBit X q = false)
    (inBits : List Bool)
    (hinBits_eq : inBits = (List.ofFn fun i : Fin n => readBit X i.1) ++ bitSelector n k ++
      (List.ofFn fun i : Fin stateLen => readBit X (inOff + i.1)))
    (prepFn : List Bool → List Bool)
    (hprepEval : ∀ (v : Fin inW → Bool) (j : Fin (Q * base)),
      prepCirc.eval interpretation v j = (prepFn (List.ofFn v)).getD j.1 false)
    (selFn : List Bool → List Bool)
    (hselEval : ∀ (v : Fin selInW → Bool) (j : Fin stateLen),
      selCirc.eval interpretation v j = (selFn (List.ofFn v)).getD j.1 false)
    (inp : Fin Q → List Bool)
    (hprep_inp : ∀ q : Fin Q, ∀ i < base,
      (prepFn inBits).getD (q.1 * base + i) false = (inp q).getD i false)
    (hinp_len : ∀ q : Fin Q, (inp q).length ≤ base)
    (M_conf M_ans : Finset (Fin Q)) (goodConf goodAns : Fin Q → Bool) {err : ℝ}
    (hM_ans_le : (M_ans.card : ℝ) * err ≤ 1)
    (hconf_err : ∀ q ∈ M_conf,
      (if goodConf q then acceptProb w₀ (simConfCodes W K r) (inp q)
       else 1 - acceptProb w₀ (simConfCodes W K r) (inp q)) ≥ 1 - err)
    (hans_err : ∀ q ∈ M_ans,
      (if goodAns q then acceptProb w₀ (simAnsCodes W K r) (inp q)
       else 1 - acceptProb w₀ (simAnsCodes W K r) (inp q)) ≥ 1 - err)
    (P_out : (Fin N → Bool) → Prop) [DecidablePred P_out]
    (hP_out : ∀ (cBits aBits : Fin Q → Bool),
      (∀ q ∈ M_conf, cBits q = goodConf q) →
      (∀ q ∈ M_ans, aBits q = goodAns q) →
      ∀ Z : Fin N → Bool,
        (∀ i < rBase, readBit Z i = readBit X i) →
        (∀ j < stateLen, readBit Z (outOff + j) =
          (selFn (inBits ++ List.ofFn cBits ++ List.ofFn aBits)).getD j false) →
        (∀ q, outOff + stateLen ≤ q → readBit Z q = false) →
        P_out Z) :
    (∀ Y : Fin N → Bool, (∃ j : Fin N, outOff + stateLen ≤ j.1 ∧ Y j = true) →
      (Circuit.eval (Circuit.ofCodes N (roundStepCodes n stateLen inOff rBase k inW Z_prep
        outBuf o₁ o₂ w₀ base Q W K r selectIn selInW Z_sel outOff prepCirc.code selCirc.code))
        (ket X)).ofLp Y = 0) ∧
    (1 - (M_conf.card : ℝ) * err) * (1 - (M_ans.card : ℝ) * err) ≤
      measureProb (Circuit.eval (Circuit.ofCodes N (roundStepCodes n stateLen inOff rBase k
        inW Z_prep outBuf o₁ o₂ w₀ base Q W K r selectIn selInW Z_sel outOff
        prepCirc.code selCirc.code)) (ket X)) (univ.filter P_out) := by
  have htgt_lt := target_lt_roundStepCodes (N := N) (prepCode := prepCirc.code)
    (selCode := selCirc.code) hk hbase_le hw₀_pos hw₀_eq hinOff_rBase hn_inOff hinW hZ_prep
    hrBase_outBuf houtBuf_o₁ ho₁_o₂ ho₂_sel hselInW hZ_sel hsel_out hout_N
  refine ⟨fun Y hY => eval_ofCodes_eq_zero_of_target_lt htgt_lt (ket X) (fun Y' hY' => ?_) hY,
    ?_⟩
  · obtain ⟨j, hj, hYt⟩ := hY'
    have hX_j : X j = false := by
      rw [← readBit_fin X j]
      exact hX_ge j.1 (by omega)
    have hne : Y' ≠ X := fun heq => by rw [heq, hX_j] at hYt; cases hYt
    simp [ket_apply, hne]
  let pre := roundPreCodes n stateLen inOff rBase k inW Z_prep outBuf o₁ w₀ base Q prepCirc.code
  let stage1 := parCopiesCodes o₁ w₀ Q (simConfCodes W K r)
  let blk2 := copyBlocksCodes outBuf o₂ w₀ base Q
  let stage2_ans := parCopiesCodes o₂ w₀ Q (simAnsCodes W K r)
  let post := roundPostCodes inW stateLen rBase o₁ o₂ w₀ Q selectIn selInW Z_sel outOff selCirc.code
  let stage2 := blk2 ++ stage2_ans ++ post
  have hpre_cl : IsClassical N pre := by
    refine IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨IsClassical.append.mpr
      ⟨IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact isClassical_copyRangeCodes (Or.inl (by omega)) (by omega) (by omega)
    · exact isClassical_unaryPrefixCodes (by omega)
    · exact isClassical_copyRangeCodes (Or.inl (by omega)) (by omega) (by omega)
    · exact isClassical_revShiftCodes (by rw [hZ_prep, Circuits.Circuit.length_code_fst]) (by omega)
    · exact isClassical_revBufOutCodes hrBase_outBuf (by omega)
    · exact isClassical_copyBlocksCodes (by omega) hbase_le (by omega)
  have hpost_cl : IsClassical N post := by
    refine IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨IsClassical.append.mpr
      ⟨IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact isClassical_copyRangeCodes (Or.inl (by omega)) (by omega) (by omega)
    · exact isClassical_gatherStrideCodes (by omega) hw₀_pos (by omega)
    · exact isClassical_gatherStrideCodes (by omega) hw₀_pos (by omega)
    · exact isClassical_revShiftCodes (by rw [hZ_sel, Circuits.Circuit.length_code_fst]) (by omega)
    · exact isClassical_revBufOutCodes hsel_out hout_N
  have hblk2_cl : IsClassical N blk2 := isClassical_copyBlocksCodes (by omega) hbase_le (by omega)
  have hround_eq : roundStepCodes n stateLen inOff rBase k inW Z_prep outBuf o₁ o₂ w₀ base Q
      W K r selectIn selInW Z_sel outOff prepCirc.code selCirc.code =
      pre ++ (stage1 ++ stage2) := by
    simp only [roundStepCodes, pre, stage1, stage2, blk2, stage2_ans, post, List.append_assoc]
  rw [hround_eq, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
    Circuit.eval_ofCodes_ket hpre_cl]
  set X_cp1 := classicalRun (copyRangeCodes 0 rBase n) X
  set X_k := classicalRun (unaryPrefixCodes (rBase + n) k) X_cp1
  set X_cp2 := classicalRun (copyRangeCodes inOff (rBase + 2 * n) stateLen) X_k
  set X_rev := classicalRun ((Reversible.codes inW Z_prep prepCirc.code.1).map (shift rBase)) X_cp2
  set X_buf := classicalRun (revBufOutCodes rBase Z_prep outBuf (Q * base) prepCirc.code.2) X_rev
  set X1 := classicalRun pre X
  have hX1_eq : X1 = classicalRun (copyBlocksCodes outBuf o₁ w₀ base Q) X_buf := by
    simp only [X1, pre, roundPreCodes, classicalRun_append, X_cp1, X_k, X_cp2, X_rev, X_buf]
  have hcp1_res := readBit_classicalRun_copyRangeCodes (N := N) (src := 0) (dst := rBase) (len := n)
    (Or.inl (by omega)) (by omega) (by omega) X (fun i hi => hX_ge (rBase + i) (by omega))
  have hk_res := readBit_classicalRun_unaryPrefixCodes (N := N) (base := rBase + n) (k := k)
    (by omega) X_cp1 (fun i hi => by
      rw [hcp1_res.2 (rBase + n + i) (fun j hj => by omega), hX_ge _ (by omega)])
  have hcp2_res := readBit_classicalRun_copyRangeCodes (N := N) (src := inOff)
    (dst := rBase + 2 * n) (len := stateLen) (Or.inl (by omega)) (by omega) (by omega) X_k
    (fun i hi => by
      rw [hk_res.2 (rBase + 2 * n + i) (fun j hj => by omega),
        hcp1_res.2 (rBase + 2 * n + i) (fun j hj => by omega), hX_ge _ (by omega)])
  have hinBits_len : inBits.length = inW := by
    rw [hinBits_eq]
    simp [bitSelector_eq, hinW]
    omega
  have hXcp2_lt : ∀ q < rBase, readBit X_cp2 q = readBit X q := fun q hq => by
    rw [hcp2_res.2 q (fun _ _ => by omega), hk_res.2 q (fun _ _ => by omega),
      hcp1_res.2 q (fun _ _ => by omega)]
  have hXcp2_in : ∀ i < inW, readBit X_cp2 (rBase + i) = inBits.getD i false := fun i hi => by
    rw [hinBits_eq]
    by_cases hi1 : i < n
    · rw [hcp2_res.2 (rBase + i) (fun _ _ => by omega), hk_res.2 (rBase + i) (fun _ _ => by omega),
        hcp1_res.1 i hi1, List.getD_append _ _ _ _ (by simp [bitSelector_eq]; omega),
        List.getD_append _ _ _ _ (by simp only [List.length_ofFn]; exact hi1)]
      simp [hi1]
    · by_cases hi2 : i < 2 * n
      · have hik : i - n < n := by omega
        rw [hcp2_res.2 (rBase + i) (fun _ _ => by omega)]
        rw [show rBase + i = rBase + n + (i - n) by omega]
        by_cases hik2 : i - n < k
        · rw [hk_res.1 (i - n) hik2, List.getD_append _ _ _ _ (by simp [bitSelector_eq]; omega),
            List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn,
            bitSelector_eq n k,
            List.getD_append _ _ _ _ (by simp only [List.length_replicate]; exact hik2),
            List.getD_replicate]
          simp [hik2]
        · rw [hk_res.2 (rBase + n + (i - n)) (fun j hj => by omega),
            hcp1_res.2 (rBase + n + (i - n)) (fun j hj => by omega), hX_ge _ (by omega),
            List.getD_append _ _ _ _ (by simp [bitSelector_eq]; omega),
            List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn]
          have hdef : (bitSelector n k).getD (i - n) false = false := by
            simp only [bitSelector_eq, List.getD_eq_getElem?_getD, List.getElem?_append,
              List.length_replicate]
            split_ifs
            simp
          exact hdef.symm
      · rw [show rBase + i = rBase + 2 * n + (i - 2 * n) by omega,
          hcp2_res.1 (i - 2 * n) (by omega),
          hk_res.2 (inOff + (i - 2 * n)) (fun _ _ => by omega),
          hcp1_res.2 (inOff + (i - 2 * n)) (fun _ _ => by omega),
          List.getD_append_right _ _ _ _ (by simp [bitSelector_eq]; omega),
          List.length_append, List.length_ofFn]
        have hlen_bs : (bitSelector n k).length = n := by
          simp [bitSelector_eq]; omega
        rw [hlen_bs, show i - (n + n) = i - 2 * n by omega]
        simp [show i - 2 * n < stateLen by omega]
  have hXcp2_ge : ∀ q, rBase + inW ≤ q → readBit X_cp2 q = false := fun q hq => by
    rw [hcp2_res.2 q (fun i hi => by omega), hk_res.2 q (fun i hi => by omega),
      hcp1_res.2 q (fun i hi => by omega), hX_ge q (by omega)]
  have hrev_res := readBit_classicalRun_revShiftCodes (o := rBase) (inW := inW) (z := Z_prep)
    (N := N) (gates := prepCirc.code.1) (by rw [hZ_prep, Circuits.Circuit.length_code_fst])
    (by omega) hinBits_len hXcp2_in fun q hq1 _ => hXcp2_ge (rBase + q) (by omega)
  have hXrev_out : ∀ idx < Q * base,
      readBit X_rev (rBase + Reversible.outQubit Z_prep (prepCirc.code.2.getD idx 0)) =
        (prepFn inBits).getD idx false := fun idx hidx => by
    have hltz : Reversible.outQubit Z_prep (prepCirc.code.2.getD idx 0) < Z_prep + 1 :=
      Nat.lt_succ_of_le (Nat.min_le_left _ _)
    rw [show X_rev = _ from rfl, hrev_res.1 _ hltz]
    let j : Fin (Q * base) := ⟨idx, hidx⟩
    have hev := hprepEval (fun i => inBits[i.1]'(by omega)) j
    have hout : prepCirc.code.2.getD idx 0 = (prepCirc.outputs j).toNat := by
      simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD, j, hidx]
    have houtz : (prepCirc.outputs j).toNat ≤ Z_prep := by
      rw [hZ_prep, Circuits.Circuit.length_code_fst]
      exact (prepCirc.outputs j).toNat_lt.le
    rw [hout, Reversible.outQubit, min_eq_right houtz]
    have hlist : List.ofFn (fun i : Fin inW => inBits[i.1]'(by omega)) = inBits :=
      List.ext_getElem (by simp [hinBits_len]) (fun _ _ _ => by simp)
    rw [Circuits.Circuit.eval_eq_getD _ _ false, hlist] at hev
    exact hev
  have hXrev_ge : ∀ q, rBase + Z_prep + 1 ≤ q → readBit X_rev q = false := fun q hq => by
    rw [show X_rev = _ from rfl, hrev_res.2 q (Or.inr hq), hXcp2_ge q (by omega)]
  have hbuf_res := readBit_classicalRun_revBufOutCodes (N := N) (rBase := rBase) (Z := Z_prep)
    (outBuf := outBuf) (outLen := Q * base) (outs := prepCirc.code.2) hrBase_outBuf (by omega)
    X_rev (fun i hi => hXrev_ge (outBuf + i) (by omega))
  have hXbuf_val : ∀ idx < Q * base, readBit X_buf (outBuf + idx) =
    (prepFn inBits).getD idx false :=
    fun idx hidx => by rw [show X_buf = _ from rfl, hbuf_res.1 idx hidx, hXrev_out idx hidx]
  have hXbuf_ge : ∀ q, o₁ ≤ q → readBit X_buf q = false := fun q hq => by
    rw [show X_buf = _ from rfl, hbuf_res.2 q (fun i hi => by omega), hXrev_ge q (by omega)]
  have hblk1_res := readBit_classicalRun_copyBlocksCodes (N := N) (srcBase := outBuf)
    (dstBase := o₁) (stride := w₀) (blockLen := base) (count := Q)
    (by omega) hbase_le (by omega) X_buf (fun s hs i hi => hXbuf_ge _ (by omega))
  have hX1_lt : ∀ q < o₁, readBit X1 q = readBit X_buf q := fun q hq => by
    rw [hX1_eq, hblk1_res.2 q (fun s hs i hi => by omega)]
  have hX1_lt_rBase : ∀ q < rBase, readBit X1 q = readBit X q := fun q hq => by
    rw [hX1_lt q (by omega), show X_buf = _ from rfl, hbuf_res.2 q (fun i hi => by omega),
      show X_rev = _ from rfl, hrev_res.2 q (Or.inl hq), hXcp2_lt q hq]
  have hX1_in : ∀ i < inW, readBit X1 (rBase + i) = inBits.getD i false := fun i hi => by
    rw [hX1_lt (rBase + i) (by omega), show X_buf = _ from rfl,
      hbuf_res.2 (rBase + i) (fun j hj => by omega)]
    rw [show X_rev = _ from rfl, hrev_res.1 i (by omega)]
    obtain ⟨rest, hrest⟩ := prefix_evalCode interpretation false inBits prepCirc.code.1
    rw [← hrest, List.getD_append _ _ _ _ (by omega)]
  have hX1_ge : ∀ q, o₂ ≤ q → readBit X1 q = false := fun q hq => by
    rw [hX1_eq, hblk1_res.2 q (fun s hs i hi => by
      have hmul := Nat.mul_le_mul_right w₀ (show s + 1 ≤ Q by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega), hXbuf_ge q (by omega)]
  have hX1_buf : ∀ idx < Q * base, readBit X1 (outBuf + idx) = (prepFn inBits).getD idx false :=
    fun idx hidx => by rw [hX1_lt (outBuf + idx) (by omega), hXbuf_val idx hidx]
  have hmul_w : ∀ q < Q, q * w₀ + w₀ ≤ Q * w₀ := fun q hq => by
    have := Nat.mul_le_mul_right w₀ (show q + 1 ≤ Q by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hX1_blk1 : ∀ q : Fin Q,
      X1 ∘ parBlock o₁ w₀ Q N (by omega) q = inputState w₀ (inp q) := fun q => by
    funext i
    have hidx_lt : o₁ + q.1 * w₀ + i.1 < N := by have := hmul_w q.1 q.2; omega
    rw [Function.comp_apply, parBlock_apply,
      show parBlocksEmb o₁ w₀ Q N (by omega) (q, i) = ⟨o₁ + q.1 * w₀ + i.1, hidx_lt⟩ from
        Fin.ext (by simp),
      ← readBit_fin X1 ⟨o₁ + q.1 * w₀ + i.1, hidx_lt⟩]
    dsimp only [inputState]
    change readBit X1 (o₁ + q.1 * w₀ + i.1) = (inp q).getD i.1 false
    by_cases hi : i.1 < base
    · rw [hX1_eq, hblk1_res.1 q.1 q.2 i.1 hi, add_assoc, hXbuf_val (q.1 * base + i.1) (by
        have := Nat.mul_le_mul_right base (show q.1 + 1 ≤ Q by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega), hprep_inp q i.1 hi]
    · rw [hX1_eq, hblk1_res.2 (o₁ + q.1 * w₀ + i.1) (fun q' hq' i' hi' => by
        rcases lt_trichotomy q.1 q' with hlt | rfl | hgt
        · have := Nat.mul_le_mul_right w₀ (show q.1 + 1 ≤ q' by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        · omega
        · have := Nat.mul_le_mul_right w₀ (show q' + 1 ≤ q.1 by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega), hXbuf_ge _ (by omega),
        List.getD_eq_default (inp q) false ((hinp_len q).trans (Nat.le_of_not_lt hi))]
  have hpar1 := measureProb_parallel_copies_on (o := o₁) (w := w₀) (S := Q) (N := N)
    hw₀_pos (by omega) (hw₀_eq ▸ wellFormed_simConfCodes W K r) X1 inp hX1_blk1
    M_conf goodConf hconf_err
  have hsupp1 : ∀ Y : Fin N → Bool, (∃ j : Fin N, o₂ ≤ j.1 ∧ Y j = true) →
      (Circuit.eval (Circuit.ofCodes N stage1) (ket X1)).ofLp Y = 0 := by
    intro Y ⟨j, hj, hYt⟩
    refine hpar1.1 Y ⟨j, fun p heq => ?_, ?_⟩
    · have hv := congrArg Fin.val heq
      rw [parBlocksEmb_apply_val] at hv
      have := hmul_w p.1.1 p.1.2
      omega
    · rw [hYt]; have := hX1_ge j.1 hj; rw [readBit_fin] at this; simp [this]
  let S1 : Finset (Fin N → Bool) :=
    univ.filter fun Y : Fin N → Bool =>
      AgreeOff (parBlocksEmb o₁ w₀ Q N (by omega)) Y X1 ∧
      ∀ q ∈ M_conf, Y (parBlock o₁ w₀ Q N (by omega) q ⟨0, hw₀_pos⟩) = goodConf q
  have hS1_zero : ∀ Y ∈ S1, ∀ j : Fin N, o₂ ≤ j.1 → Y j = false := by
    intro Y hY j hj
    have hag := (mem_filter.mp hY).2.1 j fun p heq => by
      have hv := congrArg Fin.val heq
      rw [parBlocksEmb_apply_val] at hv
      have := hmul_w p.1.1 p.1.2
      omega
    rw [hag]; have := hX1_ge j.1 hj; rwa [readBit_fin] at this
  have htgt2 : ∀ g ∈ stage2, o₂ ≤ g.target := by
    intro g hg
    simp only [stage2, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact target_ge_copyBlocksCodes g hg
    · exact target_ge_parCopiesCodes g hg
    · simp only [post, roundPostCodes, List.mem_append] at hg
      rcases hg with (((hg | hg) | hg) | hg) | hg
      · exact (by omega : o₂ ≤ selectIn).trans (target_ge_copyRangeCodes g hg)
      · exact (by omega : o₂ ≤ selectIn + inW).trans (target_ge_gatherStrideCodes g hg)
      · exact (by omega : o₂ ≤ selectIn + inW + Q).trans (target_ge_gatherStrideCodes g hg)
      · obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
        simp only [GateCode.target, GateCode.shift]; omega
      · exact (by omega : o₂ ≤ outOff).trans (target_ge_revBufOutCodes g hg)
  have hstage2_prob : ∀ Y ∈ S1, 1 - (M_ans.card : ℝ) * err ≤
      measureProb (Circuit.eval (Circuit.ofCodes N stage2) (ket Y)) (univ.filter P_out) := by
    intro Y hY
    have hY_ag := (mem_filter.mp hY).2.1
    have hY_conf := (mem_filter.mp hY).2.2
    have hY_lt_o₁ : ∀ q < o₁, readBit Y q = readBit X1 q := fun q hq => by
      have hltN : q < N := by omega
      have hnotin : ∀ p : Fin Q × Fin w₀, parBlocksEmb o₁ w₀ Q N (by omega) p ≠ ⟨q, hltN⟩ := by
        intro p heq; have hv := congrArg Fin.val heq
        rw [parBlocksEmb_apply_val] at hv; dsimp only at hv; omega
      rw [readBit_of_lt _ hltN, hY_ag ⟨q, hltN⟩ hnotin, ← readBit_fin X1 ⟨q, hltN⟩]
    have hY_ge : ∀ q, o₂ ≤ q → readBit Y q = false := fun q hq => by
      by_cases hqN : q < N
      · rw [readBit_of_lt _ hqN]; exact hS1_zero Y hY ⟨q, hqN⟩ hq
      · exact readBit_of_le _ (Nat.le_of_not_lt hqN)
    let Y2 := classicalRun blk2 Y
    have hblk2_res := readBit_classicalRun_copyBlocksCodes (N := N) (srcBase := outBuf)
      (dstBase := o₂) (stride := w₀) (blockLen := base) (count := Q)
      (by omega) hbase_le (by omega) Y (fun s hs i hi => hY_ge (o₂ + s * w₀ + i) (by omega))
    have hY2_blk2 : ∀ q : Fin Q,
        Y2 ∘ parBlock o₂ w₀ Q N (by omega) q = inputState w₀ (inp q) := fun q => by
      funext i
      have hidx_lt : o₂ + q.1 * w₀ + i.1 < N := by have := hmul_w q.1 q.2; omega
      rw [Function.comp_apply, parBlock_apply,
        show parBlocksEmb o₂ w₀ Q N (by omega) (q, i) = ⟨o₂ + q.1 * w₀ + i.1, hidx_lt⟩ from
          Fin.ext (by simp),
        ← readBit_fin Y2 ⟨o₂ + q.1 * w₀ + i.1, hidx_lt⟩]
      dsimp only [inputState]
      change readBit Y2 (o₂ + q.1 * w₀ + i.1) = (inp q).getD i.1 false
      by_cases hi : i.1 < base
      · rw [show Y2 = classicalRun blk2 Y from rfl, hblk2_res.1 q.1 q.2 i.1 hi,
          add_assoc, hY_lt_o₁ _ (by
            have := Nat.mul_le_mul_right base (show q.1 + 1 ≤ Q by omega)
            rw [Nat.add_mul, Nat.one_mul] at this
            omega),
          hX1_buf (q.1 * base + i.1) (by
            have := Nat.mul_le_mul_right base (show q.1 + 1 ≤ Q by omega)
            rw [Nat.add_mul, Nat.one_mul] at this
            omega),
          hprep_inp q i.1 hi]
      · rw [show Y2 = classicalRun blk2 Y from rfl,
          hblk2_res.2 (o₂ + q.1 * w₀ + i.1) (fun q' hq' i' hi' => by
            rcases lt_trichotomy q.1 q' with hlt | rfl | hgt
            · have := Nat.mul_le_mul_right w₀ (show q.1 + 1 ≤ q' by omega)
              rw [Nat.add_mul, Nat.one_mul] at this
              omega
            · omega
            · have := Nat.mul_le_mul_right w₀ (show q' + 1 ≤ q.1 by omega)
              rw [Nat.add_mul, Nat.one_mul] at this
              omega),
          hY_ge _ (by omega),
          List.getD_eq_default (inp q) false ((hinp_len q).trans (Nat.le_of_not_lt hi))]
    have hpar2 := measureProb_parallel_copies_on (o := o₂) (w := w₀) (S := Q) (N := N)
      hw₀_pos (by omega) (hw₀_eq ▸ wellFormed_simAnsCodes W K r) Y2 inp hY2_blk2 M_ans goodAns
      hans_err
    rw [show stage2 = (blk2 ++ stage2_ans) ++ post from rfl, Circuit.ofCodes_append,
      Circuit.ofCodes_append, Quantum.Circuit.eval_append, Quantum.Circuit.eval_append,
      Circuit.eval_ofCodes_ket hblk2_cl, show classicalRun blk2 Y = Y2 from rfl,
      Circuit.measureProb_eval_ofCodes hpost_cl, ← sum_filter, ← measureProb]
    have hsub :
        (univ.filter fun Z : Fin N → Bool =>
          AgreeOff (parBlocksEmb o₂ w₀ Q N (by omega)) Z Y2 ∧
          ∀ q ∈ M_ans, Z (parBlock o₂ w₀ Q N (by omega) q ⟨0, hw₀_pos⟩) = goodAns q) ⊆
        (univ.filter fun Z : Fin N → Bool => classicalRun post Z ∈ univ.filter P_out) := by
      intro Z hZ
      obtain ⟨hZag, hZans⟩ := (mem_filter.mp hZ).2
      have hZ_lt_o₂ : ∀ q < o₂, readBit Z q = readBit Y q := fun q hq => by
        have hltN : q < N := by omega
        have hnotin : ∀ p : Fin Q × Fin w₀, parBlocksEmb o₂ w₀ Q N (by omega) p ≠ ⟨q, hltN⟩ := by
          intro p heq; have hv := congrArg Fin.val heq
          rw [parBlocksEmb_apply_val] at hv; dsimp only at hv; omega
        rw [readBit_of_lt _ hltN, hZag ⟨q, hltN⟩ hnotin, ← readBit_fin Y2 ⟨q, hltN⟩,
          hblk2_res.2 q (fun s hs i hi => by omega)]
      have hZ_ge : ∀ q, selectIn ≤ q → readBit Z q = false := fun q hq => by
        by_cases hqN : q < N
        · have hnotin : ∀ p : Fin Q × Fin w₀,
              parBlocksEmb o₂ w₀ Q N (by omega) p ≠ ⟨q, hqN⟩ := by
            intro p heq; have hv := congrArg Fin.val heq
            rw [parBlocksEmb_apply_val] at hv; dsimp only at hv
            have := hmul_w p.1.1 p.1.2; omega
          rw [readBit_of_lt _ hqN, hZag ⟨q, hqN⟩ hnotin, ← readBit_fin Y2 ⟨q, hqN⟩,
            hblk2_res.2 q (fun s hs i hi => by have := hmul_w s hs; omega), hY_ge q (by omega)]
        · exact readBit_of_le _ (Nat.le_of_not_lt hqN)
      let cBits : Fin Q → Bool := fun q => readBit Z (o₁ + q.1 * w₀)
      let aBits : Fin Q → Bool := fun q => readBit Z (o₂ + q.1 * w₀)
      have hcBits_good : ∀ q ∈ M_conf, cBits q = goodConf q := fun q hq => by
        have hltc : o₁ + q.1 * w₀ < o₂ := by have := hmul_w q.1 q.2; omega
        have hltN : o₁ + q.1 * w₀ < N := by omega
        have hc := hY_conf q hq
        rw [parBlock_apply, show parBlocksEmb o₁ w₀ Q N (by omega) (q, ⟨0, hw₀_pos⟩) =
          ⟨o₁ + q.1 * w₀, hltN⟩ from Fin.ext (by simp)] at hc
        rw [show cBits q = readBit Z (o₁ + q.1 * w₀) from rfl, hZ_lt_o₂ _ hltc,
          readBit_of_lt _ hltN, hc]
      have haBits_good : ∀ q ∈ M_ans, aBits q = goodAns q := fun q hq => by
        have hltN : o₂ + q.1 * w₀ < N := by have := hmul_w q.1 q.2; omega
        have ha := hZans q hq
        rw [parBlock_apply, show parBlocksEmb o₂ w₀ Q N (by omega) (q, ⟨0, hw₀_pos⟩) =
          ⟨o₂ + q.1 * w₀, hltN⟩ from Fin.ext (by simp)] at ha
        rw [show aBits q = readBit Z (o₂ + q.1 * w₀) from rfl, readBit_of_lt _ hltN, ha]
      set Z_cp := classicalRun (copyRangeCodes rBase selectIn inW) Z
      set Z_g1 := classicalRun (gatherStrideCodes o₁ w₀ (selectIn + inW) Q) Z_cp
      set Z_g2 := classicalRun (gatherStrideCodes o₂ w₀ (selectIn + inW + Q) Q) Z_g1
      set Z_rev := classicalRun
        ((Reversible.codes selInW Z_sel selCirc.code.1).map (shift selectIn)) Z_g2
      set Z_out := classicalRun post Z
      have hZout_eq : Z_out =
          classicalRun (revBufOutCodes selectIn Z_sel outOff stateLen selCirc.code.2) Z_rev := by
        simp only [Z_out, post, roundPostCodes, classicalRun_append, Z_cp, Z_g1, Z_g2, Z_rev]
      have hcp_r := readBit_classicalRun_copyRangeCodes (N := N) (src := rBase) (dst := selectIn)
        (len := inW) (Or.inl (by omega)) (by omega) (by omega) Z
        (fun i hi => hZ_ge _ (by omega))
      have hg1_r := readBit_classicalRun_gatherStrideCodes (N := N) (srcBase := o₁)
        (stride := w₀) (dstBase := selectIn + inW) (count := Q)
        (by omega) hw₀_pos (by omega) Z_cp (fun q hq => by
          rw [show Z_cp = _ from rfl, hcp_r.2 _ (fun i hi => by omega), hZ_ge _ (by omega)])
      have hg2_r := readBit_classicalRun_gatherStrideCodes (N := N) (srcBase := o₂)
        (stride := w₀) (dstBase := selectIn + inW + Q) (count := Q)
        (by omega) hw₀_pos (by omega) Z_g1 (fun q hq => by
          rw [show Z_g1 = _ from rfl, hg1_r.2 _ (fun q' hq' => by omega),
            show Z_cp = _ from rfl, hcp_r.2 _ (fun i hi => by omega), hZ_ge _ (by omega)])
      let selIn : List Bool := inBits ++ List.ofFn cBits ++ List.ofFn aBits
      have hselIn_len : selIn.length = selInW := by
        simp [selIn, hinBits_len, hselInW]
        omega
      have hZg2_in : ∀ i < selInW, readBit Z_g2 (selectIn + i) = selIn.getD i false := by
        intro i hi
        by_cases hi1 : i < inW
        · rw [show Z_g2 = _ from rfl, hg2_r.2 (selectIn + i) (fun q hq => by omega),
            show Z_g1 = _ from rfl, hg1_r.2 (selectIn + i) (fun q hq => by omega),
            show Z_cp = _ from rfl, hcp_r.1 i hi1,
            hZ_lt_o₂ (rBase + i) (by omega), hY_lt_o₁ (rBase + i) (by omega), hX1_in i hi1]
          simp only [selIn, List.append_assoc]
          rw [List.getD_append _ _ _ _ (by rw [hinBits_len]; exact hi1)]
        · by_cases hi2 : i < inW + Q
          · have hqi : i - inW < Q := by omega
            rw [show selectIn + i = selectIn + inW + (i - inW) by omega,
              show Z_g2 = _ from rfl, hg2_r.2 _ (fun q hq => by omega),
              show Z_g1 = _ from rfl, hg1_r.1 (i - inW) hqi,
              show Z_cp = _ from rfl, hcp_r.2 (o₁ + (i - inW) * w₀) (fun j hj => by
                have := hmul_w (i - inW) hqi; omega)]
            simp only [selIn, List.append_assoc]
            rw [List.getD_append_right _ _ _ _ (by rw [hinBits_len]; omega),
              List.getD_append _ _ _ _ (by rw [List.length_ofFn, hinBits_len]; exact hqi)]
            simp [hinBits_len, cBits, hqi]
          · have hqi : i - (inW + Q) < Q := by omega
            rw [show selectIn + i = selectIn + inW + Q + (i - (inW + Q)) by omega,
              show Z_g2 = _ from rfl, hg2_r.1 (i - (inW + Q)) hqi,
              show Z_g1 = _ from rfl,
              hg1_r.2 (o₂ + (i - (inW + Q)) * w₀) (fun q hq => by
                have := hmul_w (i - (inW + Q)) hqi; omega),
              show Z_cp = _ from rfl,
              hcp_r.2 (o₂ + (i - (inW + Q)) * w₀) (fun j hj => by
                have := hmul_w (i - (inW + Q)) hqi; omega)]
            simp only [selIn, List.append_assoc]
            rw [List.getD_append_right _ _ _ _ (by rw [hinBits_len]; omega),
              List.getD_append_right _ _ _ _ (by rw [List.length_ofFn, hinBits_len]; omega)]
            simp [hinBits_len, aBits, hqi, show i - inW - Q = i - (inW + Q) by omega]
      have hZg2_ge : ∀ q, selectIn + selInW ≤ q → readBit Z_g2 q = false := fun q hq => by
        rw [show Z_g2 = _ from rfl, hg2_r.2 q (fun q' hq' => by omega),
          show Z_g1 = _ from rfl, hg1_r.2 q (fun q' hq' => by omega),
          show Z_cp = _ from rfl, hcp_r.2 q (fun i hi => by omega),
          hZ_ge q (by omega)]
      have hZg2_lt : ∀ q < selectIn, readBit Z_g2 q = readBit Z q := fun q hq => by
        rw [show Z_g2 = _ from rfl, hg2_r.2 q (fun q' hq' => by omega),
          show Z_g1 = _ from rfl, hg1_r.2 q (fun q' hq' => by omega),
          show Z_cp = _ from rfl, hcp_r.2 q (fun i hi => by omega)]
      have hsel_rev := readBit_classicalRun_revShiftCodes (o := selectIn) (inW := selInW) (z :=
        Z_sel)
        (N := N) (gates := selCirc.code.1) (by rw [hZ_sel, Circuits.Circuit.length_code_fst])
        (by omega) hselIn_len hZg2_in fun q hq1 _ => hZg2_ge (selectIn + q) (by omega)
      have hZrev_out : ∀ j < stateLen,
          readBit Z_rev (selectIn + Reversible.outQubit Z_sel (selCirc.code.2.getD j 0)) =
            (selFn selIn).getD j false := fun j hj => by
        have hltz : Reversible.outQubit Z_sel (selCirc.code.2.getD j 0) < Z_sel + 1 :=
          Nat.lt_succ_of_le (Nat.min_le_left _ _)
        rw [show Z_rev = _ from rfl, hsel_rev.1 _ hltz]
        let jf : Fin stateLen := ⟨j, hj⟩
        have hev := hselEval (fun i => selIn[i.1]'(by omega)) jf
        have hout : selCirc.code.2.getD j 0 = (selCirc.outputs jf).toNat := by
          simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD, jf, hj]
        have houtz : (selCirc.outputs jf).toNat ≤ Z_sel := by
          rw [hZ_sel, Circuits.Circuit.length_code_fst]
          exact (selCirc.outputs jf).toNat_lt.le
        rw [hout, Reversible.outQubit, min_eq_right houtz]
        have hlist : List.ofFn (fun i : Fin selInW => selIn[i.1]'(by omega)) = selIn :=
          List.ext_getElem (by simp [hselIn_len]) (fun _ _ _ => by simp)
        rw [Circuits.Circuit.eval_eq_getD _ _ false, hlist] at hev
        exact hev
      have hZrev_ge : ∀ q, selectIn + Z_sel + 1 ≤ q → readBit Z_rev q = false := fun q hq => by
        rw [show Z_rev = _ from rfl, hsel_rev.2 q (Or.inr hq), hZg2_ge q (by omega)]
      have hbuf2_res := readBit_classicalRun_revBufOutCodes (N := N) (rBase := selectIn)
        (Z := Z_sel) (outBuf := outOff) (outLen := stateLen) (outs := selCirc.code.2)
        hsel_out hout_N Z_rev (fun i hi => hZrev_ge (outOff + i) (by omega))
      refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
        hP_out cBits aBits hcBits_good haBits_good Z_out ?_ ?_ ?_⟩⟩
      · intro i hi
        rw [hZout_eq, hbuf2_res.2 i (fun j hj => by omega),
          show Z_rev = _ from rfl, hsel_rev.2 i (Or.inl (by omega)),
          hZg2_lt i (by omega), hZ_lt_o₂ i (by omega), hY_lt_o₁ i (by omega), hX1_lt_rBase i hi]
      · intro j hj
        rw [hZout_eq, hbuf2_res.1 j hj, hZrev_out j hj]
      · intro q hq
        rw [hZout_eq, hbuf2_res.2 q (fun j hj => by omega), hZrev_ge q (by omega)]
    exact le_trans hpar2.2 (measureProb_mono _ hsub)
  exact measureProb_append_zeroAbove (k := o₂) (N := N)
    (c1 := stage1) (c2 := stage2) (X := X1) hsupp1 htgt2 S1 hS1_zero P_out
    hpar1.2 hstage2_prob (by linarith)

/-- Equation lemma for `lexLt` on empty lists. -/
theorem lexLt_nil_left (ys : List Bool) : lexLt [] ys = false := by cases ys <;> rfl

/-- Equation lemma for `lexLt` on `cons`. -/
theorem lexLt_cons (x y : Bool) (xs ys : List Bool) :
    lexLt (x :: xs) (y :: ys) =
      match x, y with
      | false, true => true
      | true, false => false
      | _, _ => lexLt xs ys := by cases x <;> cases y <;> rfl

/-- Equation lemma for `satPadLen`. -/
theorem satPadLen_eq (n : ℕ) : satPadLen n = 10 * (n + 1) ^ 2 + 231 := rfl

/-- Equation lemma for `unaryPrefixCodes`. -/
theorem unaryPrefixCodes_eq (base k : ℕ) :
    unaryPrefixCodes base k = (List.range k).map fun i => (false, base + i, []) := rfl

/-- Equation lemma for `roundPreCodes`. -/
theorem roundPreCodes_eq (n stateLen inOff rBase k inW Z_prep outBuf o₁ w₀ base Q : ℕ)
    (prepCode : List (Op × List ℕ) × List ℕ) :
    roundPreCodes n stateLen inOff rBase k inW Z_prep outBuf o₁ w₀ base Q prepCode =
      copyRangeCodes 0 rBase n ++ unaryPrefixCodes (rBase + n) k ++
        copyRangeCodes inOff (rBase + 2 * n) stateLen ++
        (Reversible.codes inW Z_prep prepCode.1).map (shift rBase) ++
        revBufOutCodes rBase Z_prep outBuf (Q * base) prepCode.2 ++
        copyBlocksCodes outBuf o₁ w₀ base Q := rfl

/-- Equation lemma for `roundPostCodes`. -/
theorem roundPostCodes_eq (inW stateLen rBase o₁ o₂ w₀ Q selectIn selInW Z_sel outOff : ℕ)
    (selCode : List (Op × List ℕ) × List ℕ) :
    roundPostCodes inW stateLen rBase o₁ o₂ w₀ Q selectIn selInW Z_sel outOff selCode =
      copyRangeCodes rBase selectIn inW ++ gatherStrideCodes o₁ w₀ (selectIn + inW) Q ++
        gatherStrideCodes o₂ w₀ (selectIn + inW + Q) Q ++
        (Reversible.codes selInW Z_sel selCode.1).map (shift selectIn) ++
        revBufOutCodes selectIn Z_sel outOff stateLen selCode.2 := rfl

/-- Equation lemma for `roundStepCodes`. -/
theorem roundStepCodes_eq (n stateLen inOff rBase k inW Z_prep outBuf o₁ o₂ w₀ base Q
    W K r selectIn selInW Z_sel outOff : ℕ) (prepCode selCode : List (Op × List ℕ) × List ℕ) :
    roundStepCodes n stateLen inOff rBase k inW Z_prep outBuf o₁ o₂ w₀ base Q W K r selectIn
        selInW Z_sel outOff prepCode selCode =
      roundPreCodes n stateLen inOff rBase k inW Z_prep outBuf o₁ w₀ base Q prepCode ++
        parCopiesCodes o₁ w₀ Q (simConfCodes W K r) ++ copyBlocksCodes outBuf o₂ w₀ base Q ++
        parCopiesCodes o₂ w₀ Q (simAnsCodes W K r) ++
        roundPostCodes inW stateLen rBase o₁ o₂ w₀ Q selectIn selInW Z_sel outOff selCode := rfl

end Papers.arxiv_2510_01953

