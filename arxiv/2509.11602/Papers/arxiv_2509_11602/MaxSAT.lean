module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11602.MaxSATComplete
public import Papers.arxiv_2509_11602.MaxSATCounterexamples

import Mathlib.Tactic.Linarith

/-!
# Soundness and Main Theorem for Section 4 Partial MAX-SAT Formulation (Theorem 5)

This module proves the soundness direction (`validRefStructure_of_icsMaxSAT`) of the sharp
repaired Partial MAX-SAT formulation `icsMaxSAT` and combines it with `MaxSATComplete` to obtain
**Theorem 5** (`theo_maxsat`, `main.tex:616-652`).

## Main results

* `Papers.arxiv_2509_11602.validRefStructure_of_icsMaxSAT`: soundness of `icsMaxSAT`.
* `Papers.arxiv_2509_11602.theo_maxsat`: Theorem 5.
-/

public section

namespace Papers.arxiv_2509_11602

open Cslib.Logic.PL

section Soundness

variable {α : Type*}

private theorem foldl_max_congr {ι : Type*} (L : List ι) (f g : ι → ℕ)
    (hfg : ∀ x ∈ L, f x = g x) (init : ℕ) :
    L.foldl (fun acc x => max acc (f x)) init =
      L.foldl (fun acc x => max acc (g x)) init := by
  induction L generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons, hfg a List.mem_cons_self]
    exact ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx)) _

private theorem le_foldl_max {ι : Type*} (L : List ι) (f : ι → ℕ) (init : ℕ) :
    init ≤ L.foldl (fun acc x => max acc (f x)) init ∧
    ∀ x ∈ L, f x ≤ L.foldl (fun acc x => max acc (f x)) init := by
  induction L generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f a))
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases hx with rfl | htl
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x htl

private def cleanDepthAux {h : ℕ} (F : List (List α)) (hF : F.length = h)
    (ref : Fin h → FactorRef) : ℕ → Fin h → ℕ
  | 0, _ => 0
  | b + 1, k =>
      if (F[k.1]'(by omega)).length = 1 then 0
      else 1 + ((List.finRange h).filter fun t =>
        decide ((ref k).leftIdx ≤ t.1 ∧ t.1 ≤ (ref k).rightIdx k.1)).foldl
          (fun acc t => max acc (cleanDepthAux F hF ref b t)) 0

private theorem cleanDepthAux_indep {h : ℕ} (F : List (List α)) (hF : F.length = h)
    (hne : ∀ k : Fin h, 0 < (F[k.1]'(by omega)).length)
    (ref : Fin h → FactorRef) (raw : Fin h → ℕ)
    (hstrict : ∀ k : Fin h, 1 < (F[k.1]'(by omega)).length →
      ∀ t : Fin h, (ref k).leftIdx ≤ t.1 → t.1 ≤ (ref k).rightIdx k.1 → raw t < raw k) :
    ∀ d (k : Fin h), raw k ≤ d → ∀ b₁ b₂, d < b₁ → d < b₂ →
      cleanDepthAux F hF ref b₁ k = cleanDepthAux F hF ref b₂ k := by
  intro d
  induction d with
  | zero =>
    intro k hk b₁ b₂ hb1 hb2
    rcases b₁ with _ | b₁; · omega
    rcases b₂ with _ | b₂; · omega
    unfold cleanDepthAux
    split_ifs with h1
    · rfl
    · congr 1
      apply foldl_max_congr
      intro t ht
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ht
      have hpos := hne k
      have hlt := hstrict k (by omega) t ht.1 ht.2
      omega
  | succ d ih =>
    intro k hk b₁ b₂ hb1 hb2
    rcases b₁ with _ | b₁; · omega
    rcases b₂ with _ | b₂; · omega
    unfold cleanDepthAux
    split_ifs with h1
    · rfl
    · congr 1
      apply foldl_max_congr
      intro t ht
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ht
      have hpos := hne k
      have hlt := hstrict k (by omega) t ht.1 ht.2
      exact ih t (by omega) b₁ b₂ (by omega) (by omega)

/-- Decode the boundary and Eq. (1) clauses into a factorization `F` of `T`. -/
private theorem maxsat_decode_factorization {T : List α} (hT : T ≠ []) {σ : ICSVar → Bool}
    (h0 : (clausesBoundary T.length).eval σ = true)
    (h1 : (clausesEq1 T.length).eval σ = true) :
    ∃ F : List (List α),
      IsFactorization T F ∧
      (∀ i ≤ T.length, σ (.p i) = true ↔ ∃ k ≤ F.length, factorStarts F k = i) ∧
      (∀ k : Fin F.length, σ (.f (factorStarts F k.1) F[k.1].length) = true) := by
  set n := T.length
  have hn : 0 < n := List.length_pos_of_ne_nil hT
  have hp0 : σ (.p 0) = true := ((eval_clausesBoundary_iff n σ).mp h0).1
  have hpn : σ (.p n) = true := ((eval_clausesBoundary_iff n σ).mp h0).2
  let starts : List ℕ := (List.range (n + 1)).filter fun i => σ (.p i)
  have hstarts_mem : ∀ i, i ∈ starts ↔ i ≤ n ∧ σ (.p i) = true := by
    intro i; simp [starts]
  have hstarts_pw : starts.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hstarts_lt : ∀ i j (hi : i < starts.length) (hj : j < starts.length),
      i < j → starts[i] < starts[j] :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hstarts_pw i j hi hj hij
  have hstarts_le : ∀ i j (hi : i < starts.length) (hj : j < starts.length),
      i ≤ j → starts[i] ≤ starts[j] := by
    intro i j hi hj hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hstarts_lt i j hi hj hlt)
  have h0_mem : 0 ∈ starts := (hstarts_mem 0).mpr ⟨Nat.zero_le _, hp0⟩
  have hn_mem : n ∈ starts := (hstarts_mem n).mpr ⟨le_rfl, hpn⟩
  have hstarts_len_ge2 : 2 ≤ starts.length := by
    by_contra hlt; push Not at hlt
    obtain ⟨i₀, hi0, hget0⟩ := List.getElem_of_mem h0_mem
    obtain ⟨i₁, hi1, hget1⟩ := List.getElem_of_mem hn_mem
    have : i₀ = i₁ := by omega
    subst this; omega
  have hstarts_zero : starts[0]'(by omega) = 0 := by
    obtain ⟨i₀, hi0, hget0⟩ := List.getElem_of_mem h0_mem
    have hle := hstarts_le 0 i₀ (by omega) hi0 (Nat.zero_le _)
    omega
  have hstarts_last : starts[starts.length - 1]'(by omega) = n := by
    obtain ⟨i₁, hi1, hget1⟩ := List.getElem_of_mem hn_mem
    have hle1 := hstarts_le i₁ (starts.length - 1) hi1 (by omega) (by omega)
    have hle2 := ((hstarts_mem _).mp (List.getElem_mem (show starts.length - 1 < starts.length by
      omega))).1
    omega
  have hstarts_le_n : ∀ k (hk : k < starts.length), starts[k] ≤ n :=
    fun k hk => ((hstarts_mem _).mp (List.getElem_mem hk)).1
  set h := starts.length - 1
  have hh_pos : 0 < h := by omega
  let F : List (List α) :=
    (List.range h).map fun k =>
      if hk : k < h then slice T (starts[k]'(by omega)) (starts[k + 1]'(by omega)) else []
  have hF_len : F.length = h := by simp [F]
  have hF_get : ∀ k (hk : k < h),
      F[k]'(by omega) = slice T (starts[k]'(by omega)) (starts[k + 1]'(by omega)) := by
    intro k hk; simp [F, hk]
  have hF_take_flat : ∀ k (hk : k ≤ h), (F.take k).flatten = slice T 0 (starts[k]'(by omega)) := by
    intro k hk
    induction k with
    | zero => simp [hstarts_zero]
    | succ k ih =>
      have hk_lt : k < F.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
        List.flatten_append, List.flatten_singleton, ih (by omega), hF_get k (by omega)]
      have h1' : starts[k]'(by omega) ≤ starts[k + 1]'(by omega) :=
        hstarts_le k (k + 1) (by omega) (by omega) (Nat.le_succ k)
      exact slice_append_slice (Nat.zero_le _) h1'
  have hF_fac : IsFactorization T F := by
    rw [isFactorization_iff]
    refine ⟨?_, ?_, ?_⟩
    · have h1' := hF_take_flat h le_rfl
      have htake : F.take h = F := by rw [← hF_len, List.take_length]
      rw [htake] at h1'
      rw [h1', hstarts_last, slice_zero_length]
    · intro hem; have := congrArg List.length hem; simp [hF_len] at this; omega
    · intro w hw
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      rw [hF_get k (by omega)]
      intro hemp
      have hlen := congrArg List.length hemp
      rw [length_slice (hstarts_le_n (k + 1) (by omega))] at hlen
      have hlt := hstarts_lt k (k + 1) (by omega) (by omega) (Nat.lt_succ_self k)
      simp at hlen; omega
  have hfs_eq : ∀ k (hk : k ≤ h), factorStarts F k = starts[k]'(by omega) := by
    intro k hk
    induction k with
    | zero => rw [factorStarts_zero, hstarts_zero]
    | succ k ih =>
      rw [factorStarts_succ (by omega), ih (by omega), hF_get k (by omega),
        length_slice (hstarts_le_n (k + 1) (by omega))]
      have hle := hstarts_le k (k + 1) (by omega) (by omega) (Nat.le_succ k)
      omega
  have hp_iff : ∀ i ≤ n, (σ (.p i) = true ↔ ∃ k ≤ F.length, factorStarts F k = i) := by
    intro i hi
    rw [← (show i ∈ starts ↔ σ (.p i) = true by simp [hstarts_mem, hi])]
    constructor
    · intro hmem
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
      exact ⟨k, by omega, hfs_eq k (by omega)⟩
    · rintro ⟨k, hk, rfl⟩
      rw [hfs_eq k (by omega)]
      exact List.getElem_mem (by omega)
  have hf_of_k : ∀ k : Fin F.length, σ (.f (factorStarts F k.1) F[k.1].length) = true := by
    intro k
    have hsk_lt : factorStarts F k.1 < n :=
      lt_of_lt_of_le (factorStarts_strictMono hF_fac (Nat.lt_succ_self _) k.2)
        (factorStarts_le_length hF_fac _)
    have hsk_le : factorStarts F k.1 + F[k.1].length ≤ n := by
      rw [← factorStarts_succ k.2]; exact factorStarts_le_length hF_fac _
    have hFpos : 1 ≤ F[k.1].length :=
      List.length_pos_of_ne_nil (((isFactorization_iff T F).mp hF_fac).2.2 _ (List.getElem_mem k.2))
    rw [eval_clausesEq1_iff] at h1
    have hpair : (factorStarts F k.1, F[k.1].length) ∈ allFPairs n :=
      mem_allFPairs_iff.mpr ⟨hsk_lt, hFpos, hsk_le⟩
    have h1k := h1 _ hpair
    refine h1k.mpr fun l hl => ?_
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hl
    rcases hl with (rfl | ⟨d, hd, rfl⟩) | rfl
    · exact (hp_iff _ (le_of_lt hsk_lt)).mpr ⟨k.1, by omega, rfl⟩
    · cases hval : σ (.p (factorStarts F k.1 + 1 + d)) with
      | false => rfl
      | true =>
        obtain ⟨m, hm, hsm⟩ := (hp_iff _ (by omega)).mp hval
        by_cases hle : m ≤ k.1
        · have := factorStarts_le_of_le (F := F) hle; omega
        · have := factorStarts_le_of_le (F := F) (show k.1 + 1 ≤ m by omega)
          rw [factorStarts_succ k.2] at this; omega
    · exact (hp_iff _ hsk_le).mpr ⟨k.1 + 1, by omega, factorStarts_succ k.2⟩
  exact ⟨F, hF_fac, hp_iff, hf_of_k⟩

/-- Decode Eqs. (10)–(14) into a strict raw depth function on positions `0 ≤ pos < |T|`. -/
private theorem maxsat_decode_rawDepth [DecidableEq α] {T : List α} (hT : T ≠ [])
    {F : List (List α)} (hF_fac : IsFactorization T F) {σ : ICSVar → Bool}
    (ref : Fin F.length → FactorRef)
    (hdref_ref : ∀ k : Fin F.length, 1 < F[k.1].length →
      (factorStarts F (ref k).leftIdx,
        factorStarts F ((ref k).rightIdx k.1 + 1) - factorStarts F (ref k).leftIdx,
        factorStarts F k.1) ∈ allDref (repairedMaxSATConfig (α := α)) T ∧
      σ (.dref (factorStarts F (ref k).leftIdx)
        (factorStarts F ((ref k).rightIdx k.1 + 1) - factorStarts F (ref k).leftIdx)
        (factorStarts F k.1)) = true)
    (h10 : (clausesEq10 (repairedMaxSATConfig (α := α)).includeDepthBound T.length).eval σ = true)
    (h11 : (clausesEq11 T.length).eval σ = true)
    (h13 : (clausesEq13 T.length).eval σ = true)
    (h14 : (clausesEq14 (repairedMaxSATConfig (α := α)) T).eval σ = true) :
    ∃ raw : Fin F.length → ℕ,
      (∀ k : Fin F.length, raw k < T.length) ∧
      (∀ (k : Fin F.length) (_ : 1 < F[k.1].length) (t : Fin F.length),
        (ref k).leftIdx ≤ t.1 → t.1 ≤ (ref k).rightIdx k.1 → raw t < raw k) := by
  set n := T.length
  have hn : 0 < n := List.length_pos_of_ne_nil hT
  let rawPos (pos : ℕ) : ℕ :=
    ((List.range n).filter fun d => σ (.depth pos 1 d)).foldl max 0
  have hdep0 : ∀ pos < n, σ (.depth pos 1 0) = true ∧ σ (.depth pos 1 n) = false := by
    intro pos hpos
    rw [repairedMaxSATConfig_includeDepthBound, eval_clausesEq10_true_iff] at h10
    exact h10 pos hpos
  have hdep_mono : ∀ pos < n, ∀ d₁ d₂, d₁ ≤ d₂ → d₂ ≤ n →
      σ (.depth pos 1 d₂) = true → σ (.depth pos 1 d₁) = true := by
    intro pos hpos d₁ d₂ hle hd2 ht
    rw [eval_clausesEq11_iff] at h11
    induction hle with
    | refl => exact ht
    | @step m hm ih =>
      have hstep := h11 pos hpos m (by omega)
      have hmt : σ (.depth pos 1 m) = true := by
        rcases hstep with hf | ht'
        · rw [ht] at hf; cases hf
        · exact ht'
      exact ih (by omega) hmt
  have hrawPos_spec : ∀ pos < n, rawPos pos < n ∧
      ∀ d ≤ n, (σ (.depth pos 1 d) = true ↔ d ≤ rawPos pos) := by
    intro pos hpos
    set L := (List.range n).filter fun d => σ (.depth pos 1 d)
    have hL : ∀ d, d ∈ L ↔ d < n ∧ σ (.depth pos 1 d) = true := by intro d; simp [L]
    obtain ⟨_, hmem, hmax⟩ := foldl_max_spec L 0
    have hlt : rawPos pos < n := by
      rcases hmem with h0 | hm
      · change L.foldl max 0 = 0 at h0
        rw [show rawPos pos = L.foldl max 0 from rfl, h0]; exact hn
      · exact ((hL _).mp hm).1
    have hself : σ (.depth pos 1 (rawPos pos)) = true := by
      rcases hmem with h0 | hm
      · change L.foldl max 0 = 0 at h0
        rw [show rawPos pos = L.foldl max 0 from rfl, h0]
        exact (hdep0 pos hpos).1
      · exact ((hL _).mp hm).2
    refine ⟨hlt, fun d hd => ⟨fun hdt => ?_,
      fun hle => hdep_mono pos hpos d _ hle (le_of_lt hlt) hself⟩⟩
    have hd_lt : d < n := by
      by_contra hge
      have heq : d = n := by omega
      subst heq; rw [(hdep0 pos hpos).2] at hdt; cases hdt
    exact hmax d ((hL d).mpr ⟨hd_lt, hdt⟩)
  refine ⟨fun k => rawPos (factorStarts F k.1), ?_, ?_⟩
  · intro k
    have hsk_lt : factorStarts F k.1 < n :=
      lt_of_lt_of_le (factorStarts_strictMono hF_fac (Nat.lt_succ_self _) k.2)
        (factorStarts_le_length hF_fac _)
    exact (hrawPos_spec _ hsk_lt).1
  · intro k hk t ht1 ht2
    obtain ⟨hd_mem, hd_t⟩ := hdref_ref k hk
    set i' := factorStarts F (ref k).leftIdx
    set ℓ' := factorStarts F ((ref k).rightIdx k.1 + 1) - i'
    set ik := factorStarts F k.1
    have hdm := (mem_allDref_iff (repairedMaxSATConfig (α := α)) T).mp hd_mem
    have hst_lt : factorStarts F t.1 < n :=
      lt_of_lt_of_le (factorStarts_strictMono hF_fac (Nat.lt_succ_self _) t.2)
        (factorStarts_le_length hF_fac _)
    have hst_ge : i' ≤ factorStarts F t.1 := factorStarts_le_of_le ht1
    have hst_lt_end : factorStarts F t.1 < i' + ℓ' := by
      have hle : factorStarts F (t.1 + 1) ≤ factorStarts F ((ref k).rightIdx k.1 + 1) :=
        factorStarts_le_of_le (Nat.succ_le_succ ht2)
      have hlt_t : factorStarts F t.1 < factorStarts F (t.1 + 1) :=
        factorStarts_strictMono hF_fac (show t.1 < t.1 + 1 by omega) t.2
      have hle_i' : i' ≤ factorStarts F ((ref k).rightIdx k.1 + 1) :=
        le_trans hst_ge (le_of_lt (lt_of_lt_of_le hlt_t hle))
      omega
    set dt := rawPos (factorStarts F t.1)
    have hdt_lt : dt < n := (hrawPos_spec _ hst_lt).1
    have hdt_t : σ (.depth (factorStarts F t.1) 1 dt) = true :=
      ((hrawPos_spec _ hst_lt).2 dt (le_of_lt hdt_lt)).mpr le_rfl
    rw [eval_clausesEq13_iff] at h13
    have hp13 : (i', ℓ') ∈ allFPairs n := mem_allFPairs_iff.mpr ⟨hdm.1, hdm.2.1, hdm.2.2.1⟩
    have hdep_sub : σ (.depth i' ℓ' dt) = true :=
      (h13 (i', ℓ') hp13 dt (by omega)).mpr ⟨factorStarts F t.1 - i', by omega, by
        simpa only [show i' + (factorStarts F t.1 - i') = factorStarts F t.1 by omega] using hdt_t⟩
    rw [eval_clausesEq14_iff] at h14
    have hcl := h14 (i', ℓ', ik) hd_mem dt hdt_lt
    have hdep_k : σ (.depth ik 1 (dt + 1)) = true := by
      rcases hcl with hf1 | ht2' | hf3
      · rw [hd_t] at hf1; cases hf1
      · exact ht2'
      · rw [hdep_sub] at hf3; cases hf3
    have hik_lt : ik < n := hdm.2.2.2.1
    have hle_k := ((hrawPos_spec ik hik_lt).2 (dt + 1) (by omega)).mp hdep_k
    exact hle_k

/-- Soft-clause lower bound: `|F| + #(Type-C) ≤ (icsMaxSAT T).soft.countUnsat σ`. -/
private theorem maxsat_soft_count_ge [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {σ : ICSVar → Bool}
    (hp_iff : ∀ i ≤ T.length, σ (.p i) = true ↔ ∃ k ≤ F.length, factorStarts F k = i)
    (hC_wit : ∀ (k : Fin F.length), 1 < F[k.1].length → ∀ a b off, S.ref k = .typeC a b off →
      (factorStarts F a, factorStarts F (b + 1) - factorStarts F a,
        factorStarts F k.1, F[k.1].length) ∈ allRefC (repairedMaxSATConfig (α := α)) T ∧
      σ (.refC (factorStarts F a) (factorStarts F (b + 1) - factorStarts F a)
        (factorStarts F k.1) F[k.1].length) = true) :
    F.length + S.numTypeC ≤ (icsMaxSAT T).soft.countUnsat σ := by
  classical
  set n := T.length
  set cfg := repairedMaxSATConfig (α := α)
  rw [icsMaxSAT_soft, countUnsat_softClauses]
  have hp_count : F.length = (List.range n).countP (fun i => σ (.p i)) := by
    rw [List.countP_eq_length_filter]
    have hcard : ((List.range n).filter fun i => σ (.p i)).toFinset.card =
        ((List.range n).filter fun i => σ (.p i)).length :=
      List.toFinset_card_of_nodup (List.nodup_range.filter _)
    rw [← hcard]
    have heq : ((List.range n).filter fun i => σ (.p i)).toFinset =
        Finset.univ.image (fun k : Fin F.length => factorStarts F k.1) := by
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi, hpi⟩
        obtain ⟨k, hk, rfl⟩ := (hp_iff i (le_of_lt hi)).mp hpi
        have hklt : k < F.length := by
          by_contra hge
          have : k = F.length := by omega
          subst this; rw [factorStarts_eq_length S.isFac le_rfl] at hi; omega
        exact ⟨⟨k, hklt⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        have hk_lt : factorStarts F k.1 < n :=
          lt_of_lt_of_le (factorStarts_strictMono S.isFac (Nat.lt_succ_self _) k.2)
            (factorStarts_le_length S.isFac _)
        exact ⟨hk_lt, (hp_iff _ (le_of_lt hk_lt)).mpr ⟨k.1, by omega, rfl⟩⟩
    rw [heq, Finset.card_image_of_injective _ (fun k₁ k₂ hEq =>
      Fin.ext (factorStarts_inj S.isFac (le_of_lt k₁.2) (le_of_lt k₂.2) hEq))]
    simp
  have hC_count : S.numTypeC ≤
      (allRefC cfg T).countP (fun t => σ (.refC t.1 t.2.1 t.2.2.1 t.2.2.2)) := by
    rw [ValidReferenceStructure.numTypeC_eq_card, List.countP_eq_length_filter]
    have hcard : ((allRefC cfg T).filter fun t =>
        σ (.refC t.1 t.2.1 t.2.2.1 t.2.2.2)).toFinset.card =
        ((allRefC cfg T).filter fun t => σ (.refC t.1 t.2.1 t.2.2.1 t.2.2.2)).length :=
      List.toFinset_card_of_nodup ((nodup_allRefC cfg T).filter _)
    rw [← hcard]
    let g : Fin F.length → ℕ × ℕ × ℕ × ℕ := fun k =>
      match S.ref k with
      | .typeC a b _ =>
          (factorStarts F a, factorStarts F (b + 1) - factorStarts F a,
            factorStarts F k.1, F[k.1].length)
      | _ => (0, 0, 0, 0)
    let sc : Finset (Fin F.length) :=
      Finset.univ.filter fun k : Fin F.length =>
        decide (1 < F[k.1].length) && (S.ref k).isTypeC
    have hsub : sc.image g ⊆
        ((allRefC cfg T).filter fun t => σ (.refC t.1 t.2.1 t.2.2.1 t.2.2.2)).toFinset := by
      intro t ht
      simp only [Finset.mem_image, sc, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨k, ⟨hk, hC⟩, rfl⟩ := ht
      cases hr : S.ref k with
      | typeA _ _ => rw [hr] at hC; cases hC
      | typeB _ _ => rw [hr] at hC; cases hC
      | typeC a b off =>
        have hCsp := hC_wit k hk a b off hr
        simp only [List.mem_toFinset, List.mem_filter]
        have hg : g k = (factorStarts F a, factorStarts F (b + 1) - factorStarts F a,
            factorStarts F k.1, F[k.1].length) := by simp [g, hr]
        rw [hg]
        exact hCsp
    have hinj : Set.InjOn g ↑sc := by
      intro k₁ hk1 k₂ hk2 hEq
      simp only [Finset.mem_coe, sc, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true, decide_eq_true_eq] at hk1 hk2
      cases hr1 : S.ref k₁ <;> rw [hr1] at hk1
      · cases hk1.2
      · cases hk1.2
      · cases hr2 : S.ref k₂ <;> rw [hr2] at hk2
        · cases hk2.2
        · cases hk2.2
        · simp only [g, hr1, hr2, Prod.mk.injEq] at hEq
          exact Fin.ext (factorStarts_inj S.isFac (le_of_lt k₁.2) (le_of_lt k₂.2) hEq.2.2.1)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hle
    exact hle
  exact Nat.add_le_add hp_count.le hC_count

/-- **Soundness of `icsMaxSAT`**: every assignment satisfying `(icsMaxSAT T).hard` on a nonempty
string `T` decodes to a factorization `F` and `ValidReferenceStructure T F` whose cost
`|F| + #(Type-C)` is bounded above by the soft unsatisfied clause count of `σ`. -/
theorem validRefStructure_of_icsMaxSAT [DecidableEq α] {T : List α} (hT : T ≠ [])
    {σ : ICSVar → Bool} (hsat : (icsMaxSAT T).hard.eval σ = true) :
    ∃ F : List (List α), ∃ S : ValidReferenceStructure T F,
      F.length + S.numTypeC ≤ (icsMaxSAT T).soft.countUnsat σ := by
  classical
  set n := T.length
  set cfg := repairedMaxSATConfig (α := α)
  simp only [icsMaxSAT_hard, buildICSMaxSAT_hard, CNF.eval_append, Bool.and_eq_true] at hsat
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, _h12⟩, h13⟩, h14⟩ := hsat
  obtain ⟨F, hF_fac, hp_iff, hf_of_k⟩ := maxsat_decode_factorization hT h0 h1
  -- Decode Eqs. (5), (6), (7)
  have hdref_of_src : ∀ i' ℓ' i w, i' < n → 1 ≤ ℓ' → i' + ℓ' ≤ n → i < n →
      w ∈ drefSources cfg T i' ℓ' i → σ w = true → σ (.dref i' ℓ' i) = true := by
    intro i' ℓ' i w hi' hℓ' hadd hi hw hwt
    rw [eval_clausesEq5_iff] at h5
    have hmem : (i', ℓ', i) ∈ allDref cfg T :=
      (mem_allDref_iff cfg T).mpr ⟨hi', hℓ', hadd, hi, List.ne_nil_of_mem hw⟩
    exact (h5 _ hmem).mpr ⟨w, hw, hwt⟩
  have hq_of_src : ∀ i' ℓ' w, i' < n → 1 ≤ ℓ' → i' + ℓ' ≤ n →
      w ∈ qSources cfg T i' ℓ' → σ w = true →
      (i', ℓ') ∈ allQ cfg T ∧ σ (.q i' ℓ') = true := by
    intro i' ℓ' w hi' hℓ' hadd hw hwt
    have hmem : (i', ℓ') ∈ allQ cfg T :=
      (mem_allQ_iff cfg T).mpr ⟨hi', hℓ', hadd, List.ne_nil_of_mem hw⟩
    rw [eval_clausesEq6_iff] at h6
    exact ⟨hmem, (h6 _ hmem).mpr ⟨w, hw, hwt⟩⟩
  have hp_of_q : ∀ i' ℓ', (i', ℓ') ∈ allQ cfg T → σ (.q i' ℓ') = true →
      σ (.p i') = true ∧ σ (.p (i' + ℓ')) = true := by
    intro i' ℓ' hmem hqt
    rw [eval_clausesEq7_true_iff repairedMaxSATConfig_includeEndBoundary] at h7
    obtain ⟨hc1, hc2⟩ := h7 (i', ℓ') hmem
    constructor
    · rcases hc1 with hqf | hpt
      · rw [hqt] at hqf; cases hqf
      · exact hpt
    · rcases hc2 with hqf | hpt
      · rw [hqt] at hqf; cases hqf
      · exact hpt
  have hends_of_q : ∀ i' ℓ', (i', ℓ') ∈ allQ cfg T → σ (.q i' ℓ') = true →
      ∃ a b, a ≤ b ∧ b < F.length ∧ factorStarts F a = i' ∧ factorStarts F (b + 1) = i' + ℓ' := by
    intro i' ℓ' hmem hqt
    have hm := (mem_allQ_iff cfg T).mp hmem
    obtain ⟨hp1, hp2⟩ := hp_of_q i' ℓ' hmem hqt
    obtain ⟨a, ha, hsa⟩ := (hp_iff i' (le_of_lt hm.1)).mp hp1
    obtain ⟨b1, hb1, hsb1⟩ := (hp_iff (i' + ℓ') hm.2.2.1).mp hp2
    have hab : a < b1 := (factorStarts_lt_iff hF_fac (by omega)).mp (by omega)
    exact ⟨a, b1 - 1, by omega, by omega, hsa, by rw [Nat.sub_add_cancel (by omega)]; exact hsb1⟩
  have hexists_cand : ∀ (k : Fin F.length), 1 < F[k.1].length →
      ∃ w ∈ refCands cfg T (factorStarts F k.1) F[k.1].length, σ w = true := by
    intro k hk
    have hfk := hf_of_k k
    have hsk_lt : factorStarts F k.1 < n :=
      lt_of_lt_of_le (factorStarts_strictMono hF_fac (Nat.lt_succ_self _) k.2)
        (factorStarts_le_length hF_fac _)
    have hsk_le : factorStarts F k.1 + F[k.1].length ≤ n := by
      rw [← factorStarts_succ k.2]; exact factorStarts_le_length hF_fac _
    have hpair : (factorStarts F k.1, F[k.1].length) ∈ allFPairs n :=
      mem_allFPairs_iff.mpr ⟨hsk_lt, by omega, hsk_le⟩
    have hne : (refCands cfg T (factorStarts F k.1) F[k.1].length).isEmpty = false := by
      cases hemp : (refCands cfg T (factorStarts F k.1) F[k.1].length).isEmpty with
      | false => rfl
      | true =>
        rw [eval_clausesEq2_iff] at h2
        have hfalse := h2 (factorStarts F k.1, F[k.1].length) hpair hk hemp
        rw [hfk] at hfalse; cases hfalse
    rw [eval_clausesEq3_iff] at h3
    exact (h3 _ hpair hk hne).mp hfk
  have hdecode : ∀ (k : Fin F.length) (hk : 1 < F[k.1].length),
      ∃ r : FactorRef,
        (match r with
          | .typeA a b =>
              a ≤ b ∧ b < k.1 ∧
                F[k.1] = slice T (factorStarts F a) (factorStarts F (b + 1))
          | .typeB a rep =>
              0 < k.1 ∧ a ≤ k.1 - 1 ∧ 3 ≤ rep ∧
                F[k.1] = repeatStr (slice T (factorStarts F a) (factorStarts F k.1)) (rep - 1)
          | .typeC a b off =>
              a ≤ b ∧ b < F.length ∧ (k.1 < a ∨ b < k.1) ∧
                off + F[k.1].length ≤ factorStarts F (b + 1) - factorStarts F a ∧
                F[k.1] = slice (slice T (factorStarts F a) (factorStarts F (b + 1)))
                  off (off + F[k.1].length)) ∧
        ((factorStarts F r.leftIdx,
          factorStarts F (r.rightIdx k.1 + 1) - factorStarts F r.leftIdx,
          factorStarts F k.1) ∈ allDref cfg T ∧
         σ (.dref (factorStarts F r.leftIdx)
           (factorStarts F (r.rightIdx k.1 + 1) - factorStarts F r.leftIdx)
           (factorStarts F k.1)) = true) ∧
        ((factorStarts F r.leftIdx,
          factorStarts F (r.rightIdx k.1 + 1) - factorStarts F r.leftIdx) ∈ allQ cfg T ∧
         σ (.q (factorStarts F r.leftIdx)
           (factorStarts F (r.rightIdx k.1 + 1) - factorStarts F r.leftIdx)) = true) ∧
        (∀ a rep, r = .typeB a rep →
          (factorStarts F a, factorStarts F (k.1 + 1) - factorStarts F a) ∈ allQ cfg T ∧
          σ (.q (factorStarts F a) (factorStarts F (k.1 + 1) - factorStarts F a)) = true ∧
          isValidRefB T (factorStarts F a) (factorStarts F k.1) F[k.1].length = true ∧
          σ (.refB (factorStarts F a) (factorStarts F k.1) F[k.1].length) = true) ∧
        (∀ a b off, r = .typeC a b off →
          (factorStarts F a, factorStarts F (b + 1) - factorStarts F a,
            factorStarts F k.1, F[k.1].length) ∈ allRefC cfg T ∧
          σ (.refC (factorStarts F a) (factorStarts F (b + 1) - factorStarts F a)
            (factorStarts F k.1) F[k.1].length) = true) := by
    intro k hk
    set i := factorStarts F k.1
    set ℓ := F[k.1].length
    have hi_lt : i < n :=
      lt_of_lt_of_le (factorStarts_strictMono hF_fac (Nat.lt_succ_self _) k.2)
        (factorStarts_le_length hF_fac _)
    have hi_le : i + ℓ ≤ n := by rw [← factorStarts_succ k.2]; exact factorStarts_le_length hF_fac _
    have hslice_k : slice T i (i + ℓ) = F[k.1] := by
      rw [← factorStarts_succ k.2]; exact slice_factorStarts_single hF_fac k.2
    obtain ⟨w, hw_mem, hw_t⟩ := hexists_cand k hk
    rw [mem_refCands_iff] at hw_mem
    rcases hw_mem with ⟨i', hi'_lt, hvalA, rfl⟩ | ⟨i', hi'_lt, hvalB, rfl⟩ |
        ⟨i', ℓ', hmem_p, hvalC, rfl⟩
    · -- Type A
      have hvalA' : isValidRefA T i' i ℓ = true := hvalA
      have hA := isValidRefA_eq_true_iff.mp hvalA'
      have hds_mem : ICSVar.refA i' i ℓ ∈ drefSources cfg T i' ℓ i :=
        mem_drefSources_iff.mpr (Or.inl ⟨hvalA', rfl⟩)
      have hd_mem : (i', ℓ, i) ∈ allDref cfg T :=
        (mem_allDref_iff cfg T).mpr ⟨hi'_lt, by omega, by omega, hi_lt, List.ne_nil_of_mem hds_mem⟩
      have hd_t : σ (.dref i' ℓ i) = true :=
        hdref_of_src i' ℓ i _ hi'_lt (by omega) (by omega) hi_lt hds_mem hw_t
      have hqs_mem : ICSVar.dref i' ℓ i ∈ qSources cfg T i' ℓ :=
        mem_qSources_iff.mpr (Or.inl ⟨i, hi_lt, List.ne_nil_of_mem hds_mem, rfl⟩)
      obtain ⟨hq_mem, hq_t⟩ := hq_of_src i' ℓ _ hi'_lt (by omega) (by omega) hqs_mem hd_t
      obtain ⟨a, b, hab, hb, hsa, hsb⟩ := hends_of_q i' ℓ hq_mem hq_t
      have hbk : b < k.1 := by
        have : b + 1 ≤ k.1 := by
          by_contra hgt; push Not at hgt
          have := factorStarts_strictMono hF_fac (show k.1 < b + 1 by omega) (by omega)
          omega
        omega
      refine ⟨.typeA a b, ⟨hab, hbk, by rw [hsa, hsb, hA.2.2.2, hslice_k]⟩, ?_, ?_,
        (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      · simp only [FactorRef.leftIdx_typeA, FactorRef.rightIdx_typeA, hsa, hsb,
          Nat.add_sub_cancel_left]
        exact ⟨hd_mem, hd_t⟩
      · simp only [FactorRef.leftIdx_typeA, FactorRef.rightIdx_typeA, hsa, hsb,
          Nat.add_sub_cancel_left]
        exact ⟨hq_mem, hq_t⟩
    · -- Type B
      have hvalB' : isValidRefB T i' i ℓ = true := hvalB
      obtain ⟨hℓ2, hile, hi'i, hi_lt_add, hdiv, hov⟩ := isValidRefB_eq_true_iff.mp hvalB'
      set ℓ' := i - i'
      have hds_mem : ICSVar.refB i' i ℓ ∈ drefSources cfg T i' ℓ' i :=
        mem_drefSources_iff.mpr (Or.inr (Or.inl ⟨by omega, ℓ, by omega, hvalB', rfl⟩))
      have hd_mem : (i', ℓ', i) ∈ allDref cfg T :=
        (mem_allDref_iff cfg T).mpr ⟨hi'_lt, by omega, by omega, hi_lt, List.ne_nil_of_mem hds_mem⟩
      have hd_t : σ (.dref i' ℓ' i) = true :=
        hdref_of_src i' ℓ' i _ hi'_lt (by omega) (by omega) hi_lt hds_mem hw_t
      have hqs_mem : ICSVar.dref i' ℓ' i ∈ qSources cfg T i' ℓ' :=
        mem_qSources_iff.mpr (Or.inl ⟨i, hi_lt, List.ne_nil_of_mem hds_mem, rfl⟩)
      obtain ⟨hq_mem, hq_t⟩ := hq_of_src i' ℓ' _ hi'_lt (by omega) (by omega) hqs_mem hd_t
      obtain ⟨a, _, _, _, hsa, _⟩ := hends_of_q i' ℓ' hq_mem hq_t
      have hak : a < k.1 := (factorStarts_lt_iff hF_fac (le_of_lt k.2)).mp (by omega)
      have hq3_src : ICSVar.refB i' i ℓ ∈ qSources cfg T i' (ℓ' + ℓ) := by
        rw [mem_qSources_iff]
        refine Or.inr ⟨i, hi_lt, hi'i, by omega, ?_, ?_⟩
        · have heq : ℓ' + ℓ - (i - i') = ℓ := by omega
          rw [heq]; exact hvalB'
        · congr 1; omega
      obtain ⟨hq3_mem, hq3_t⟩ := hq_of_src i' (ℓ' + ℓ) _ hi'_lt (by omega) (by omega) hq3_src hw_t
      set rep := ℓ / (i - i') + 1
      have hrep_ge3 : 3 ≤ rep := by
        obtain ⟨q, hq⟩ := hdiv
        have hq_ge2 : 2 ≤ q := by
          by_contra hlt; push Not at hlt
          have : q = 0 ∨ q = 1 := by omega
          rcases this with rfl | rfl <;> simp at hq <;> omega
        have hdiv_eq : ℓ / (i - i') = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
        omega
      have hrep_eq :
          F[k.1] = repeatStr (slice T (factorStarts F a) (factorStarts F k.1)) (rep - 1) := by
        rw [← hslice_k, hsa]
        have hsub : rep - 1 = ℓ / (i - i') := by omega
        rw [hsub]
        exact (slice_eq_repeatStr_iff_overlap hi'i hdiv hile).mpr hov
      have hksub : k.1 - 1 + 1 = k.1 := by omega
      have hsub3 : factorStarts F (k.1 + 1) - factorStarts F a = ℓ' + ℓ := by
        rw [factorStarts_succ k.2]; omega
      refine ⟨.typeB a rep, ⟨by omega, by omega, hrep_ge3, hrep_eq⟩, ?_, ?_, ?_,
        (fun _ _ _ h => by cases h)⟩
      · simp only [FactorRef.leftIdx_typeB, FactorRef.rightIdx_typeB, hksub, hsa]
        exact ⟨hd_mem, hd_t⟩
      · simp only [FactorRef.leftIdx_typeB, FactorRef.rightIdx_typeB, hksub, hsa]
        exact ⟨hq_mem, hq_t⟩
      · intro a' rep' heq
        injection heq with ha' _
        subst ha'
        rw [hsub3, hsa]
        exact ⟨hq3_mem, hq3_t, hvalB', hw_t⟩
    · -- Type C
      have hvalC' : cfg.refCPred T i' ℓ' i ℓ = true := hvalC
      have hC := hvalC'
      rw [repairedMaxSATConfig_refCPred, isValidRefC_eq_true_iff, isSubstrBool_eq_true_iff] at hC
      obtain ⟨⟨hℓ2, hile, hℓ'2, hi'le, hdisj⟩, off, hoff_le, hoff_eq⟩ := hC
      have hp1 := mem_allFPairs_iff.mp hmem_p
      have hds_mem : ICSVar.refC i' ℓ' i ℓ ∈ drefSources cfg T i' ℓ' i :=
        mem_drefSources_iff.mpr (Or.inr (Or.inr ⟨ℓ, by omega, hvalC', rfl⟩))
      have hd_mem : (i', ℓ', i) ∈ allDref cfg T :=
        (mem_allDref_iff cfg T).mpr ⟨hp1.1, hp1.2.1, hp1.2.2, hi_lt, List.ne_nil_of_mem hds_mem⟩
      have hd_t : σ (.dref i' ℓ' i) = true :=
        hdref_of_src i' ℓ' i _ hp1.1 hp1.2.1 hp1.2.2 hi_lt hds_mem hw_t
      have hqs_mem : ICSVar.dref i' ℓ' i ∈ qSources cfg T i' ℓ' :=
        mem_qSources_iff.mpr (Or.inl ⟨i, hi_lt, List.ne_nil_of_mem hds_mem, rfl⟩)
      obtain ⟨hq_mem, hq_t⟩ := hq_of_src i' ℓ' _ hp1.1 hp1.2.1 hp1.2.2 hqs_mem hd_t
      obtain ⟨a, b, hab, hb, hsa, hsb⟩ := hends_of_q i' ℓ' hq_mem hq_t
      have hdisj_idx : k.1 < a ∨ b < k.1 := by
        rcases hdisj with hle1 | hle2
        · left
          rw [← factorStarts_succ k.2, ← hsa] at hle1
          by_contra hge; push Not at hge
          have := factorStarts_strictMono hF_fac (show a < k.1 + 1 by omega) k.2
          omega
        · right
          rw [← hsb] at hle2
          by_contra hge; push Not at hge
          have := factorStarts_strictMono hF_fac (show k.1 < b + 1 by omega) (by omega)
          omega
      have hlen_in : (slice T i (i + ℓ)).length = ℓ := by rw [length_slice hile]; omega
      have hlen_out : (slice T i' (i' + ℓ')).length = ℓ' := by rw [length_slice hi'le]; omega
      rw [hlen_in, hlen_out] at hoff_le
      rw [hlen_in, hslice_k] at hoff_eq
      refine ⟨.typeC a b off, ⟨hab, hb, hdisj_idx, by omega, by rw [hsa, hsb, hoff_eq]⟩, ?_, ?_,
        (fun _ _ h => by cases h), ?_⟩
      · simp only [FactorRef.leftIdx_typeC, FactorRef.rightIdx_typeC, hsa, hsb,
          Nat.add_sub_cancel_left]
        exact ⟨hd_mem, hd_t⟩
      · simp only [FactorRef.leftIdx_typeC, FactorRef.rightIdx_typeC, hsa, hsb,
          Nat.add_sub_cancel_left]
        exact ⟨hq_mem, hq_t⟩
      · intro a' b' off' heq
        injection heq with ha' hb' _
        subst ha' hb'
        rw [hsa, hsb, Nat.add_sub_cancel_left]
        exact ⟨(mem_allRefC_iff cfg T).mpr
          ⟨hp1.1, hp1.2.1, hp1.2.2, hi_lt, by omega, hile, hvalC'⟩, hw_t⟩
  let ref : Fin F.length → FactorRef := fun k =>
    if hk : 1 < F[k.1].length then (hdecode k hk).choose else .typeA 0 0
  have href_spec : ∀ k : Fin F.length, (hk : 1 < F[k.1].length) →
      ref k = (hdecode k hk).choose := fun k hk => by simp only [ref, hk, ↓reduceDIte]
  have hq_of_refChar : ∀ u v, refCharIntervals F ref u v →
      u < v ∧ v ≤ n ∧ (u, v - u) ∈ allQ cfg T ∧ σ (.q u (v - u)) = true := by
    intro u v hci
    obtain ⟨a, b, hleaf, rfl, rfl⟩ := (refCharIntervals_iff _ _ _ _).mp hci
    obtain ⟨k, hk, hm⟩ := (refLeafIntervals_iff _ _ _ _).mp hleaf
    have hsp := (hdecode k hk).choose_spec
    rw [href_spec k hk] at hm
    cases hr : (hdecode k hk).choose with
    | typeA i₀ j₀ =>
      rw [hr] at hm hsp; rcases hm with ⟨ha_eq, hb_eq⟩
      rw [ha_eq, hb_eq]
      simp only [FactorRef.leftIdx_typeA, FactorRef.rightIdx_typeA] at hsp
      have hlt : factorStarts F i₀ < factorStarts F (j₀ + 1) :=
        factorStarts_strictMono hF_fac (by omega) (by omega)
      exact ⟨hlt, factorStarts_le_length hF_fac _, hsp.2.2.1⟩
    | typeB i₀ rep =>
      rw [hr] at hm hsp
      simp only [FactorRef.leftIdx_typeB, FactorRef.rightIdx_typeB] at hsp
      have hksub : k.1 - 1 + 1 = k.1 := by omega
      rw [hksub] at hsp
      rcases hm with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
      · rw [ha_eq, hb_eq]
        have hlt : factorStarts F i₀ < factorStarts F k.1 :=
          factorStarts_strictMono hF_fac (by omega) (le_of_lt k.2)
        exact ⟨hlt, factorStarts_le_length hF_fac _, hsp.2.2.1⟩
      · rw [ha_eq, hb_eq]
        have hlt : factorStarts F i₀ < factorStarts F (k.1 + 1) :=
          factorStarts_strictMono hF_fac (by omega) k.2
        have hB := hsp.2.2.2.1 i₀ rep rfl
        exact ⟨hlt, factorStarts_le_length hF_fac _, hB.1, hB.2.1⟩
    | typeC i₀ j₀ off =>
      rw [hr] at hm hsp; rcases hm with ⟨ha_eq, hb_eq⟩
      rw [ha_eq, hb_eq]
      simp only [FactorRef.leftIdx_typeC, FactorRef.rightIdx_typeC] at hsp
      have hlt : factorStarts F i₀ < factorStarts F (j₀ + 1) :=
        factorStarts_strictMono hF_fac (by omega) (by omega)
      exact ⟨hlt, factorStarts_le_length hF_fac _, hsp.2.2.1⟩
  have hdref_ref : ∀ k : Fin F.length, 1 < F[k.1].length →
      (factorStarts F (ref k).leftIdx,
        factorStarts F ((ref k).rightIdx k.1 + 1) - factorStarts F (ref k).leftIdx,
        factorStarts F k.1) ∈ allDref cfg T ∧
      σ (.dref (factorStarts F (ref k).leftIdx)
        (factorStarts F ((ref k).rightIdx k.1 + 1) - factorStarts F (ref k).leftIdx)
        (factorStarts F k.1)) = true := fun k hk => by
    rw [href_spec k hk]; exact (hdecode k hk).choose_spec.2.1
  obtain ⟨raw, hraw_lt, hraw_strict⟩ :=
    maxsat_decode_rawDepth hT hF_fac ref hdref_ref h10 h11 h13 h14
  let depthFn : Fin F.length → ℕ := fun k => cleanDepthAux F rfl ref (n + 1) k
  have hne_F : ∀ k : Fin F.length, 0 < F[k.1].length := fun k =>
    List.length_pos_of_ne_nil (((isFactorization_iff T F).mp hF_fac).2.2 _ (List.getElem_mem k.2))
  let S : ValidReferenceStructure T F :=
    { isFac := hF_fac
      ref := ref
      ref_valid := fun k hk => by
        rw [href_spec k hk]
        exact (hdecode k hk).choose_spec.1
      laminar := fun u₁ v₁ u₂ v₂ h1' h2' => by
        obtain ⟨hlt1, _, hm1, hq1⟩ := hq_of_refChar u₁ v₁ h1'
        obtain ⟨hlt2, _, hm2, hq2⟩ := hq_of_refChar u₂ v₂ h2'
        rw [ParseTree.nonCrossing_iff]
        rw [eval_clausesEq9_iff] at h9
        by_contra hbad
        have hcross : (u₁ < u₂ ∧ u₂ < v₁ ∧ v₁ < v₂) ∨ (u₂ < u₁ ∧ u₁ < v₂ ∧ v₂ < v₁) := by omega
        rcases hcross with hc | hc
        · have hcl := h9 (u₁, v₁ - u₁) hm1 (u₂, v₂ - u₂) hm2 (by omega)
          rcases hcl with hf1 | hf2
          · rw [hq1] at hf1; cases hf1
          · rw [hq2] at hf2; cases hf2
        · have hcl := h9 (u₂, v₂ - u₂) hm2 (u₁, v₁ - u₁) hm1 (by omega)
          rcases hcl with hf1 | hf2
          · rw [hq2] at hf1; cases hf1
          · rw [hq1] at hf2; cases hf2
      typeB_not_mem := fun k hk hB hmem => by
        obtain ⟨_, _, hqm, hqt⟩ := hq_of_refChar _ _ hmem
        have hsp := (hdecode k hk).choose_spec
        rw [href_spec k hk] at hB
        cases hr : (hdecode k hk).choose with
        | typeA _ _ => rw [hr] at hB; cases hB
        | typeC _ _ _ => rw [hr] at hB; cases hB
        | typeB a rep =>
          have hBsp := hsp.2.2.2.1 a rep hr
          have ha_lt : factorStarts F a < n :=
            lt_of_lt_of_le (factorStarts_strictMono hF_fac (by
              have := hsp.1; rw [hr] at this; omega) (le_of_lt k.2))
              (factorStarts_le_length hF_fac _)
          have hsub : factorStarts F (k.1 + 1) - factorStarts F k.1 = F[k.1].length := by
            rw [factorStarts_succ k.2]; omega
          rw [hsub] at hqm hqt
          rw [eval_clausesEq8_iff] at h8
          have hcl := h8 (factorStarts F k.1, F[k.1].length) hqm (factorStarts F a)
            ha_lt hBsp.2.2.1
          rcases hcl with hf1 | hf2
          · rw [hqt] at hf1; cases hf1
          · rw [hBsp.2.2.2] at hf2; cases hf2
      depth := depthFn
      depth_one := fun k hk => by
        dsimp only [depthFn, cleanDepthAux]
        simp only [hk, ↓reduceIte]
      depth_gt := fun k hk t ht1 ht2 => by
        have hraw_t_lt : raw t < n := hraw_lt t
        have hind := cleanDepthAux_indep F rfl hne_F ref raw hraw_strict (raw t) t le_rfl n
          (n + 1) hraw_t_lt (by omega)
        dsimp only [depthFn]
        have hstep : cleanDepthAux F rfl ref (n + 1) k =
            1 + ((List.finRange F.length).filter fun m =>
              decide ((ref k).leftIdx ≤ m.1 ∧ m.1 ≤ (ref k).rightIdx k.1)).foldl
              (fun acc m => max acc (cleanDepthAux F rfl ref n m)) 0 := by
          have hne1 : F[k.1].length ≠ 1 := by omega
          simp only [cleanDepthAux, hne1, ↓reduceIte]
        rw [← hind, hstep]
        have hmem_t : t ∈ (List.finRange F.length).filter fun m =>
            decide ((ref k).leftIdx ≤ m.1 ∧ m.1 ≤ (ref k).rightIdx k.1) := by
          simp [ht1, ht2]
        have hle := (le_foldl_max _ (fun m => cleanDepthAux F rfl ref n m) 0).2 t hmem_t
        omega }
  have hC_wit : ∀ (k : Fin F.length), 1 < F[k.1].length → ∀ a b off, S.ref k = .typeC a b off →
      (factorStarts F a, factorStarts F (b + 1) - factorStarts F a,
        factorStarts F k.1, F[k.1].length) ∈ allRefC cfg T ∧
      σ (.refC (factorStarts F a) (factorStarts F (b + 1) - factorStarts F a)
        (factorStarts F k.1) F[k.1].length) = true := by
    intro k hk a b off hr
    have hr' : (hdecode k hk).choose = .typeC a b off := by
      change ref k = _ at hr; rwa [href_spec k hk] at hr
    exact (hdecode k hk).choose_spec.2.2.2.2 a b off hr'
  exact ⟨F, S, maxsat_soft_count_ge S hp_iff hC_wit⟩

/-- **Theorem 5** (`main.tex:616-652`, sharp repaired Section 4 formulation):
For every nonempty string `T`, the Partial MAX-SAT instance `icsMaxSAT T` is hard-satisfiable,
has total literal-occurrence size at most `100 * |T|^4` (`O(n^4)`), and satisfies
`(icsMaxSAT T).opt + σ(T) - 1 = ĉ(T)`. -/
theorem theo_maxsat [DecidableEq α] {T : List α} (hT : T ≠ []) :
    (icsMaxSAT T).hard.Satisfiable ∧
    (icsMaxSAT T).opt + T.toFinset.card - 1 = smallestICSSize T ∧
    (icsMaxSAT T).totalSize ≤ 100 * T.length ^ 4 := by
  obtain ⟨G₀, _, hD₀, hint₀⟩ := exists_internal_smallest hT
  obtain ⟨S₀, _⟩ := validRefStructure_of_ics hD₀ hint₀
  obtain ⟨σ₀, hsat₀, hsoft₀⟩ := icsMaxSAT_of_validRefStructure S₀
  refine ⟨⟨σ₀, hsat₀⟩, ?_, icsMaxSAT_totalSize_le hT⟩
  rw [smallestICSSize_eq_min_factorization_cost hT, PartialMaxSAT.opt_eq]
  have hcard_pos : 1 ≤ T.toFinset.card := by
    cases hTe : T with
    | nil => exact False.elim (hT hTe)
    | cons a _ => exact Finset.card_pos.mpr ⟨a, by simp⟩
  have hne_sat : { k : ℕ | ∃ σ : ICSVar → Bool,
      (icsMaxSAT T).hard.eval σ = true ∧ (icsMaxSAT T).soft.countUnsat σ = k }.Nonempty :=
    ⟨_, σ₀, hsat₀, rfl⟩
  have hne_ref : { m : ℕ | ∃ F, ∃ S : ValidReferenceStructure T F,
      m = F.length + S.numTypeC + T.toFinset.card - 1 }.Nonempty :=
    ⟨_, G₀.icsFactorization, S₀, rfl⟩
  apply le_antisymm
  · have hle : ∀ m ∈ { m : ℕ | ∃ F, ∃ S : ValidReferenceStructure T F,
        m = F.length + S.numTypeC + T.toFinset.card - 1 },
        sInf { k : ℕ | ∃ σ : ICSVar → Bool,
          (icsMaxSAT T).hard.eval σ = true ∧ (icsMaxSAT T).soft.countUnsat σ = k } +
          T.toFinset.card - 1 ≤ m := by
      rintro m ⟨F, S, rfl⟩
      obtain ⟨σ, hsat, hsoft⟩ := icsMaxSAT_of_validRefStructure S
      have hopt : sInf { k : ℕ | ∃ σ : ICSVar → Bool,
          (icsMaxSAT T).hard.eval σ = true ∧ (icsMaxSAT T).soft.countUnsat σ = k } ≤
          F.length + S.numTypeC := by
        rw [← hsoft]; exact Nat.sInf_le ⟨σ, hsat, rfl⟩
      omega
    exact le_csInf hne_ref hle
  · obtain ⟨k, ⟨σ, hsat, rfl⟩, hk⟩ : ∃ k ∈ { k : ℕ | ∃ σ : ICSVar → Bool,
        (icsMaxSAT T).hard.eval σ = true ∧ (icsMaxSAT T).soft.countUnsat σ = k },
        k = sInf { k : ℕ | ∃ σ : ICSVar → Bool,
          (icsMaxSAT T).hard.eval σ = true ∧ (icsMaxSAT T).soft.countUnsat σ = k } :=
      ⟨_, Nat.sInf_mem hne_sat, rfl⟩
    obtain ⟨F, S, hle⟩ := validRefStructure_of_icsMaxSAT hT hsat
    have hmem := Nat.sInf_le (s := { m : ℕ | ∃ F, ∃ S : ValidReferenceStructure T F,
        m = F.length + S.numTypeC + T.toFinset.card - 1 }) ⟨F, S, rfl⟩
    omega

end Soundness

end Papers.arxiv_2509_11602
