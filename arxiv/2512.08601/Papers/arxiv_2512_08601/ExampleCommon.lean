module

public import Papers.arxiv_2512_08601.EpsilonApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orit Davidovich, Shimrit Shtern, Segev
   Wasserkrug, Nimrod Megiddo, "Heuristics for Combinatorial Optimization via Value-based
   Reinforcement Learning: A Unified Framework and Analysis", arXiv:2512.08601 (v1),
   https://arxiv.org/abs/2512.08601v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Shared Utilities for Concrete Combinatorial Optimization Examples

Shared finite-word bounds, longest valid prefix helpers (`validPrefixLen`), Karp–Held
representation transfer (`sdp_represents_of_extension`), and penalty-threshold instantiation of
`thm_approximation` used across the KSP, TSP, and SPP instantiations in
Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`).
-/

@[expose] public section

open ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2512_08601

section SharedHelpers

private def wordsUpTo (A : Type*) [Fintype A] [DecidableEq A] : ℕ → Finset (List A)
  | 0 => {[]}
  | n + 1 => insert [] (Finset.univ.biUnion fun a : A ↦ (wordsUpTo A n).image (a :: ·))

private theorem mem_wordsUpTo {A : Type*} [Fintype A] [DecidableEq A] (n : ℕ) (x : List A) :
    x ∈ wordsUpTo A n ↔ x.length ≤ n := by
  induction n generalizing x with
  | zero => simp [wordsUpTo, List.length_eq_zero_iff]
  | succ n ih =>
    cases x with
    | nil => simp [wordsUpTo]
    | cons a xs =>
      simp only [wordsUpTo, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        Finset.mem_image, List.length_cons, Nat.succ_le_succ_iff, true_and, false_or, reduceCtorEq]
      exact ⟨fun ⟨_, y, hy, h⟩ ↦ (List.cons.inj h).2 ▸ (ih y).mp hy,
        fun hlen ↦ ⟨a, xs, (ih xs).mpr hlen, rfl⟩⟩

/-- Bounded word-length criterion for `DDP.IsFinite`. -/
theorem ddp_isFinite_of_bounded {C A : Type*} {P : DDP C A} (d : ℕ)
    (hle : ∀ x ∈ P.feasible, x.length ≤ d) : P.IsFinite := by
  classical
  let _fA := P.fintypeA
  rw [DDP.isFinite_def]
  exact (wordsUpTo A d).finite_toSet.subset fun x hx ↦
    (Finset.mem_coe.trans (mem_wordsUpTo d x)).mpr (hle x hx)

/-- Exact depth characterization when `P.feasible` has max length `d` and attains `d`. -/
theorem ddp_depth_eq {C A : Type*} {P : DDP C A} (hfin : P.IsFinite) (d : ℕ)
    (hle : ∀ x ∈ P.feasible, x.length ≤ d) (hex : ∃ x ∈ P.feasible, x.length = d) :
    P.depth hfin = d := by
  apply le_antisymm
  · obtain ⟨x, hx, hlen⟩ := P.exists_mem_length_eq_depth hfin; exact hlen ▸ hle x hx
  · obtain ⟨x, hx, hlen⟩ := hex; exact hlen ▸ P.length_le_depth hfin hx

/-- Finite-rank criterion when all strings of length `> d` collapse into the `x_inf` class. -/
theorem hasFiniteRank_of_bounded {A : Type*} [Finite A] (r : List A → List A → Prop)
    (d : ℕ) (x_inf : List A) (hcov : ∀ x : List A, x.length ≤ d ∨ r x x_inf) :
    HasFiniteRank r := by
  classical
  let _fA : Fintype A := Fintype.ofFinite A
  rw [hasFiniteRank_def]
  let f : wordsUpTo A d ⊕ Unit → Quot r := fun s ↦ match s with
    | Sum.inl w => Quot.mk r w.1 | Sum.inr () => Quot.mk r x_inf
  refine Finite.of_surjective f fun q ↦ Quot.inductionOn q fun x ↦ ?_
  rcases hcov x with hx | hx
  · exact ⟨Sum.inl ⟨x, (mem_wordsUpTo d x).mpr hx⟩, rfl⟩
  · exact ⟨Sum.inr (), (Quot.sound hx).symm⟩

/-- Membership equivalence in `(khSDP P r hKH).final` for representatives `Quot.mk r x`. -/
theorem mem_khFinal_iff {C A : Type*} (P : DDP C A) (r : List A → List A → Prop)
    (hKH : IsKHCompatible P r) (h_nil : ([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0)
    (x : List A) : Quot.mk r x ∈ (khSDP P r hKH).final ↔ x ∈ P.feasible := by
  rw [← khSDP_transStar_s0 P r hKH x, ← (khSDP_represents P r hKH h_nil).1 x]

private lemma coOptValue_ge_obj_sub_rewardStar {C A : Type*} [Nonempty A] (P : DDP C A)
    (r : List A → List A → Prop) (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (hext : HasBoundedObjectiveExtension P hfin)
    (h_nil : ([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0) (M : ℝ) (c : C) :
    ∀ (u x : List A), x ++ u ∈ P.feasible → (x ++ u).length = P.depth hfin →
      P.obj (x ++ u) c - (khSDP P r hKH).rewardStar 0 (khSDP P r hKH).s0 x c ≤
        coOptValue P r hfin hKH M (Quot.mk r x) c := by
  intro u; induction u with
  | nil =>
    intro x hx hlen; rw [List.append_nil] at hx hlen ⊢
    rw [← (khSDP_represents P r hKH h_nil).2 x hx c, sub_self]
    obtain ⟨a0⟩ := ‹Nonempty A›
    have hq : Quot.mk r x ≠ khStateInfty P r hfin := by
      rw [ne_eq, eq_khStateInfty_iff P r hfin hKH hs_inf]; exact P.not_mem_stateInfty_of_mem hx
    have hfe := prop_VStar_functional_equations P r hfin hKH hs_inf hext M c (Quot.mk r x)
    have hxi : x ++ [a0] ∈ P.stateInfty := P.mem_stateInfty_of_depth_lt hfin (by simp [hlen])
    have hst : (khSDP P r hKH).step (Quot.mk r x) a0 = khStateInfty P r hfin := by
      rw [khSDP_step_mk, eq_khStateInfty_iff P r hfin hKH hs_inf]; exact hxi
    have hmod : modifiedReward P r hfin hKH M (Quot.mk r x) a0 c = 0 := by
      rw [modifiedReward_eq_khIncrReward_of_final P r hfin hKH M
          ((mem_khFinal_iff P r hKH h_nil x).mpr hx) a0 c,
        khIncrReward_eq_zero_of_mem_stateInfty P r hKH a0 hxi c]
    have hco : coOptValue P r hfin hKH M ((khSDP P r hKH).step (Quot.mk r x) a0) c = 0 := by
      rw [hst]; exact coOptValue_stateInfty P r hfin hKH hs_inf hext M c
    have hle := Finset.le_sup' (fun a ↦ modifiedReward P r hfin hKH M (Quot.mk r x) a c +
        coOptValue P r hfin hKH M ((khSDP P r hKH).step (Quot.mk r x) a) c)
      (@Finset.mem_univ A P.fintypeA a0)
    rw [ite_eq_right hq] at hfe; rw [← hfe, hmod, hco, add_zero] at hle; exact hle
  | cons b u ih =>
    intro x hxu hlen
    have ih_xb := ih (x ++ [b]) (by simpa [List.append_assoc] using hxu)
      (by simpa [List.append_assoc] using hlen)
    have hq : Quot.mk r x ≠ khStateInfty P r hfin := by
      rw [ne_eq, eq_khStateInfty_iff P r hfin hKH hs_inf]; exact fun h ↦ h ⟨b :: u, hxu⟩
    have hst : (khSDP P r hKH).step (Quot.mk r x) b ≠ khStateInfty P r hfin := by
      rw [khSDP_step_mk, ne_eq, eq_khStateInfty_iff P r hfin hKH hs_inf]
      exact fun h ↦ h ⟨u, by simpa [List.append_assoc] using hxu⟩
    have hfe := prop_VStar_functional_equations P r hfin hKH hs_inf hext M c (Quot.mk r x)
    have hle := Finset.le_sup' (fun a ↦ modifiedReward P r hfin hKH M (Quot.mk r x) a c +
        coOptValue P r hfin hKH M ((khSDP P r hKH).step (Quot.mk r x) a) c)
      (@Finset.mem_univ A P.fintypeA b)
    rw [ite_eq_right hq] at hfe
    rw [← hfe, modifiedReward_eq_khIncrReward_of_step_ne P r hfin hKH M hst c, khSDP_step_mk] at hle
    have hrew : (khSDP P r hKH).rewardStar 0 (khSDP P r hKH).s0 (x ++ [b]) c =
        (khSDP P r hKH).rewardStar 0 (khSDP P r hKH).s0 x c +
          khIncrReward P r hKH (Quot.mk r x) b c := by
      rw [SDP.rewardStar_append_singleton, khSDP_transStar_s0]
      exact (khSDP_isAdditive P r hKH) _ _ _ _
    simp only [List.append_assoc, List.singleton_append] at ih_xb; linarith

/-- Existence of a sufficiently large penalty threshold `M0 > 0` satisfying both
`prop_VStar_co_problem` and `thm_approximation` for any Karp–Held CO MDP. -/
theorem exists_penalty_thm_approximation {C A : Type*} [Nonempty A] (P : DDP C A)
    (r : List A → List A → Prop) (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (hext : HasBoundedObjectiveExtension P hfin)
    (hpart : HasPartialToFeasible P r)
    (h_nil : ([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0) (c : C) :
    ∃ M0 > (0 : ℝ), ∀ M ≥ M0,
      coOptValue P r hfin hKH M (khSDP P r hKH).s0 c = P.optVal hfin c ∧
      ∀ {τ_seq : Fin (P.depth hfin + 2) → ℝ}, IsValidWeightSeq τ_seq →
        ∃ eps0 > (0 : ℝ), ∀ (V : Quot r → ℝ) (ε : ℝ) (π : Quot r → A),
          V (khStateInfty P r hfin) = 0 →
          @IsTauApprox (Quot r) (@Fintype.ofFinite _ hKH.1.2.1)
            (tauFn (khLayer P r hfin hKH hext) τ_seq) V
            (fun s ↦ coOptValue P r hfin hKH M s c) ε →
          ε ≤ eps0 →
          @IsGreedyPolicy (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA _
            (detTrans (khSDP P r hKH).step)
            (fun s a ↦ modifiedReward P r hfin hKH M s a c) 1 V π →
          let k := firstHitStep P r hfin hKH hs_inf hext π
          let y := policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π k
          y ∈ P.feasible ∧
            P.optVal hfin c ≤ 2 * ε * τ_seq 0 * (P.depth hfin + 1 : ℝ) + P.obj y c := by
  classical
  obtain ⟨M1, hM1_pos, hM1⟩ := exists_penalty_prop_VStar_co_problem P r hfin hKH c
  have hlower : ∀ (s : Quot r) (a' : A), ∃ L : ℝ, ∀ M : ℝ,
      (khSDP P r hKH).step s a' ≠ khStateInfty P r hfin →
      L ≤ modifiedReward P r hfin hKH M s a' c +
        coOptValue P r hfin hKH M ((khSDP P r hKH).step s a') c := fun s a' ↦ by
    by_cases hstep : (khSDP P r hKH).step s a' = khStateInfty P r hfin
    · exact ⟨0, fun _ hne ↦ False.elim (hne hstep)⟩
    · obtain ⟨x, rfl⟩ := Quot.exists_rep s
      have hxa : x ++ [a'] ∉ P.stateInfty := fun h ↦
        hstep (by rw [khSDP_step_mk, eq_khStateInfty_iff P r hfin hKH hs_inf]; exact h)
      simp only [DDP.mem_stateInfty_iff, not_not] at hxa
      obtain ⟨w, hw⟩ := hxa; obtain ⟨u, hxu, hlen, _⟩ := hext ((x ++ [a']) ++ w) hw
      refine ⟨khIncrReward P r hKH (Quot.mk r x) a' c + (P.obj ((x ++ [a']) ++ (w ++ u)) c -
          (khSDP P r hKH).rewardStar 0 (khSDP P r hKH).s0 (x ++ [a']) c), fun M _ ↦ ?_⟩
      rw [modifiedReward_eq_khIncrReward_of_step_ne P r hfin hKH M hstep c, khSDP_step_mk]
      exact add_le_add_right (coOptValue_ge_obj_sub_rewardStar P r hfin hKH hs_inf hext h_nil M c
        (w ++ u) (x ++ [a']) (by simpa [List.append_assoc] using hxu)
        (by simpa [List.append_assoc] using hlen)) _
  let Lfn : Quot r × A → ℝ := fun p ↦ Classical.choose (hlower p.1 p.2)
  let instProd : Fintype (Quot r × A) :=
    @instFintypeProd _ _ (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA
  let univSA : Finset (Quot r × A) := @Finset.univ (Quot r × A) instProd
  have hne_sa : univSA.Nonempty := by
    obtain ⟨a0⟩ := ‹Nonempty A›; exact ⟨(Quot.mk r [], a0), @Finset.mem_univ _ instProd _⟩
  let M2 : ℝ := 1 + univSA.sup' hne_sa (fun p ↦ -Lfn p)
  refine ⟨max M1 M2, lt_of_lt_of_le hM1_pos (le_max_left _ _), fun M hM ↦ ?_⟩
  have hM_co := hM1 M ((le_max_left _ _).trans hM)
  have hM_feas : ∀ s ≠ khStateInfty P r hfin, s ∉ (khSDP P r hKH).final → ∀ a' : A,
      (khSDP P r hKH).step s a' ≠ khStateInfty P r hfin →
      0 < M + modifiedReward P r hfin hKH M s a' c +
        coOptValue P r hfin hKH M ((khSDP P r hKH).step s a') c := fun s _ _ a' hst ↦ by
    have hspec := Classical.choose_spec (hlower s a') M hst
    have hsup := Finset.le_sup' (fun p ↦ -Lfn p) (@Finset.mem_univ _ instProd (s, a'))
    have hM2 : M2 ≤ M := (le_max_right M1 M2).trans hM
    change Lfn (s, a') ≤ _ at hspec; linarith
  exact ⟨prop_VStar_co_problem P r hfin hKH hs_inf hext h_nil M c hM_co,
    fun hτ ↦ thm_approximation P r hfin hKH hs_inf hext hpart h_nil M c hM_co hM_feas hτ⟩

/-- Longest valid prefix length `max {k ≤ x.length | Q (x.take k)}` (`0` if empty). -/
noncomputable def validPrefixLen {A : Type*} (Q : List A → Prop) (x : List A) : ℕ := by
  classical
  exact (Finset.filter (fun k ↦ k ≤ x.length ∧ Q (x.take k))
    (Finset.range (x.length + 1))).sup (fun k ↦ k)

/-- Specification of `validPrefixLen`: bounded by `x.length` and satisfying `Q` on the prefix. -/
theorem validPrefixLen_spec {A : Type*} {Q : List A → Prop} (h0 : Q []) (x : List A) :
    validPrefixLen Q x ≤ x.length ∧ Q (x.take (validPrefixLen Q x)) := by
  classical
  let S := Finset.filter (fun k ↦ k ≤ x.length ∧ Q (x.take k)) (Finset.range (x.length + 1))
  have hm0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
    Nat.zero_le _, by simpa using h0⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup S ⟨0, hm0⟩ (fun k ↦ k)
  change validPrefixLen Q x = k at hmax; rw [hmax]; exact (Finset.mem_filter.mp hk).2

/-- When `Q x` holds, `validPrefixLen Q x = x.length`. -/
theorem validPrefixLen_eq_of {A : Type*} {Q : List A → Prop} (h0 : Q [])
    {x : List A} (hx : Q x) : validPrefixLen Q x = x.length := by
  classical
  exact le_antisymm (validPrefixLen_spec h0 x).1 (Finset.le_sup (f := fun k ↦ k)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), le_rfl, by simpa using hx⟩))

/-- Appending `a` with `¬ Q (x ++ [a])` leaves the longest valid prefix unchanged. -/
theorem take_validPrefixLen_append_singleton_of_bad {A : Type*} {Q : List A → Prop}
    (h0 : Q []) {x : List A} (a : A) (hbad : ¬ Q (x ++ [a])) :
    (x ++ [a]).take (validPrefixLen Q (x ++ [a])) = x.take (validPrefixLen Q x) := by
  classical
  have hs_xa := validPrefixLen_spec h0 (x ++ [a])
  have hle_x : validPrefixLen Q (x ++ [a]) ≤ x.length := by
    by_contra hgt; push Not at hgt; have h1 := hs_xa.1; simp at h1
    have heq : validPrefixLen Q (x ++ [a]) = x.length + 1 := by omega
    rw [heq, List.take_of_length_le (by simp)] at hs_xa; exact hbad hs_xa.2
  have hs_x := validPrefixLen_spec h0 x
  have hveq : validPrefixLen Q (x ++ [a]) = validPrefixLen Q x := le_antisymm
    (Finset.le_sup (f := fun k ↦ k) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle_x,
      by rw [← List.take_append_of_le_length hle_x (l₂ := [a])]; exact hs_xa.2⟩))
    (Finset.le_sup (f := fun k ↦ k) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp; omega),
      by simp; omega, by rw [List.take_append_of_le_length hs_x.1]; exact hs_x.2⟩))
  rw [hveq, List.take_append_of_le_length hs_x.1]

/-- Any explicit additive SDP matching `khSDP` on `s0`, `final`, and `step` and whose
incremental reward equals differences of an extension `tg` agreeing with `P.obj` on `P.feasible`
represents `P`. -/
theorem sdp_represents_of_extension {C A : Type*} (P : DDP C A)
    (r : List A → List A → Prop) (hKH : IsKHCompatible P r)
    (h_nil : ([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0)
    (S : SDP C A (Quot r)) (hs0 : S.s0 = (khSDP P r hKH).s0)
    (hfin : S.final = (khSDP P r hKH).final) (hstep : S.step = (khSDP P r hKH).step)
    (tg : List A → C → ℝ) (ι : Quot r → A → C → ℝ) (hadd : S.IsAdditive ι)
    (hι : ∀ x a c, ι (Quot.mk r x) a c = tg (x ++ [a]) c - tg x c)
    (htg0 : ∀ c, tg [] c = 0) (htg_fea : ∀ x ∈ P.feasible, ∀ c, tg x c = P.obj x c) :
    S.Represents P := by
  have htr : ∀ x : List A, S.transStar S.s0 x = Quot.mk r x := fun x ↦ by
    have h : S.transStar S.s0 x = (khSDP P r hKH).transStar (khSDP P r hKH).s0 x := by
      induction x using List.reverseRecOn with
      | nil => rw [SDP.transStar_nil, SDP.transStar_nil, hs0]
      | append_singleton x a ih =>
        rw [SDP.transStar_append, SDP.transStar_append, SDP.transStar_singleton,
          SDP.transStar_singleton, ih, hstep]
    rw [h, khSDP_transStar_s0]
  have hrew : ∀ x c, S.rewardStar 0 S.s0 x c = tg x c := fun x c ↦ by
    induction x using List.reverseRecOn with
    | nil => rw [SDP.rewardStar_nil, htg0 c]
    | append_singleton x a ih =>
      rw [SDP.rewardStar_append_singleton, ih, htr x, hadd, hι x a c]; ring
  exact ⟨fun x ↦ by rw [htr x, hfin]; exact (mem_khFinal_iff P r hKH h_nil x).symm,
    fun x hx c ↦ by rw [hrew x c, htg_fea x hx c]⟩

end SharedHelpers

end Papers.arxiv_2512_08601
