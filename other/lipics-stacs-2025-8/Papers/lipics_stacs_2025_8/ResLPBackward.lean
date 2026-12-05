module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev, Dima Grigoriev, and Edward
   A. Hirsch, "Tropical Proof Systems: Between R(CP) and Resolution", lipics-stacs-2025-8, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.8. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2025_8.ResLPForwardSim
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 23 (Backward Direction): Simulating `MP-PCR + (⊙RES)` in `Res(LP)`

This module completes **Theorem 23** from Section 6.2 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):

* `tropMonomToAff`, `tropMonomSubAff`, `tropClause`: natural affine-inequality translation `{·}`
  from `{0, 1}` dual-variable tropical terms and min-plus inequalities to `Res(LP)` clauses.
* `MPPCComplexity` and `ResLPTraceBounded`: explicit complexity measures for `MP-PCR + (⊙RES)` and
  `Res(LP)` refutations.
* `theorem23_mpPCR_to_resLP`: polynomially simulates any `MP-PCR + (⊙RES)` refutation of
  `bool01Axioms V ∪ cnfToI φ` in `Res(LP)` with `O(t^3)` elimination of the final `strictSucc`
  inequality and polynomial bit-size bounds.
* `theorem23_mpPCR_res_equiv_resLP`: combined bidirectional polynomial equivalence between
  `MP-PCR + (⊙RES)` (over `{0, 1}`) and `Res(LP)`.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section ResLPCombinators

/-- Membership of an `LPClause` as the conclusion of some step in `steps`. -/
@[expose] noncomputable def HasLPClause {V : Type*} (steps : List (ResLPStep V))
    (Γ : LPClause V) : Prop :=
  ∃ j : ℕ, ∃ _ : j < steps.length, steps[j].concl = Γ

theorem hasLPClause_mono {V : Type*} {steps ext : List (ResLPStep V)} {Γ : LPClause V}
    (h : HasLPClause steps Γ) : HasLPClause (steps ++ ext) Γ := by
  obtain ⟨j, hj, hjc⟩ := h
  refine ⟨j, hj.trans_le (by simp), ?_⟩
  simpa [List.getElem_append_left hj] using hjc

theorem isResLPSeq_append_step {V : Type*} {φ : CNF V} {steps : List (ResLPStep V)}
    (hseq : IsResLPSeq φ steps) (s : ResLPStep V) (hs : s.sideCond φ)
    (hp : ∀ p ∈ s.prems, HasLPClause steps p) :
    IsResLPSeq φ (steps ++ [s]) := by
  cases steps with
  | nil =>
    intro i hi
    simp only [List.nil_append, List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    refine ⟨hs, fun p hp_mem => ?_⟩
    obtain ⟨j, hj, _⟩ := hp p hp_mem
    simp at hj
  | cons sh st =>
    intro i hi
    have hi' : i < (sh :: st).length + 1 := by simpa using hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi_lt | rfl
    · have hget : ((sh :: st) ++ [s])[i]'hi = (sh :: st)[i]'hi_lt :=
        List.getElem_append_left hi_lt
      simp only [hget]
      obtain ⟨hs', hp'⟩ := hseq i hi_lt
      refine ⟨hs', fun p hp_mem => ?_⟩
      obtain ⟨j, hj, hjc⟩ := hp' p hp_mem
      have hj_lt : j < ((sh :: st) ++ [s]).length :=
        Nat.lt_of_lt_of_le (hj.trans hi_lt) (by simp)
      have hgj : ((sh :: st) ++ [s])[j]'hj_lt = (sh :: st)[j]'(hj.trans hi_lt) :=
        List.getElem_append_left (hj.trans hi_lt)
      exact ⟨j, hj, by rw [hgj]; exact hjc⟩
    · have hget : ((sh :: st) ++ [s])[(sh :: st).length]'hi = s := by
        rw [List.getElem_append_right (le_refl _)]; simp
      simp only [hget]
      refine ⟨hs, fun p hp_mem => ?_⟩
      obtain ⟨j, hj, hjc⟩ := hp p hp_mem
      have hj_lt : j < ((sh :: st) ++ [s]).length :=
        Nat.lt_of_lt_of_le hj (by simp)
      have hgj : ((sh :: st) ++ [s])[j]'hj_lt = (sh :: st)[j]'hj :=
        List.getElem_append_left hj
      exact ⟨j, hj, by rw [hgj]; exact hjc⟩

theorem hasLPClause_append_last {V : Type*} (steps : List (ResLPStep V)) (s : ResLPStep V) :
    HasLPClause (steps ++ [s]) s.concl := by
  refine ⟨steps.length, by simp, ?_⟩
  rw [List.getElem_append_right (le_refl _)]
  simp

/-- Complexity bound on every conclusion affine form in a `Res(LP)` step list. -/
@[expose] noncomputable def ResLPTraceBounded {V : Type*} (bVars bCoeffBit bConstBit : ℕ)
    (steps : List (ResLPStep V)) : Prop :=
  ∀ s ∈ steps, ∀ f ∈ s.concl,
    f.coeff.support.card ≤ bVars ∧
    (∀ v : V, (f.coeff v).natAbs.size ≤ bCoeffBit) ∧
    ratBitSize f.const ≤ bConstBit

theorem resLPTraceBounded_nil {V : Type*} (bVars bCoeffBit bConstBit : ℕ) :
    ResLPTraceBounded bVars bCoeffBit bConstBit ([] : List (ResLPStep V)) := by
  intro _ h; simp at h

theorem resLPTraceBounded_mono {V : Type*} {v₁ v₂ c₁ c₂ k₁ k₂ : ℕ}
    (hv : v₁ ≤ v₂) (hc : c₁ ≤ c₂) (hk : k₁ ≤ k₂) {steps : List (ResLPStep V)}
    (h : ResLPTraceBounded v₁ c₁ k₁ steps) : ResLPTraceBounded v₂ c₂ k₂ steps := by
  intro s hs f hf
  obtain ⟨h1, h2, h3⟩ := h s hs f hf
  exact ⟨h1.trans hv, fun v => (h2 v).trans hc, h3.trans hk⟩

theorem resLPTraceBounded_append_step {V : Type*} {v c k : ℕ} {steps : List (ResLPStep V)}
    (h1 : ResLPTraceBounded v c k steps) {s : ResLPStep V}
    (h2 : ∀ f ∈ s.concl,
      f.coeff.support.card ≤ v ∧
      (∀ u : V, (f.coeff u).natAbs.size ≤ c) ∧
      ratBitSize f.const ≤ k) :
    ResLPTraceBounded v c k (steps ++ [s]) := by
  intro s' hs' f hf
  rcases List.mem_append.1 hs' with hs1 | hs2
  · exact h1 s' hs1 f hf
  · rw [List.mem_singleton] at hs2; subst hs2; exact h2 f hf

theorem AffForm.smul_one {V : Type*} (f : AffForm V) : f.smul 1 = f := by
  rcases f with ⟨cf, cn⟩
  simp [AffForm.smul_def]

/-- Shift the head literal `f` of `f :: Γ` by a nonnegative rational constant `c ≥ 0` in 3 steps. -/
theorem resLP_shift_nonneg {V : Type*} {φ : CNF V} {steps : List (ResLPStep V)}
    (hseq : IsResLPSeq φ steps) {f : AffForm V} {Γ : LPClause V}
    (hprem : HasLPClause steps (f :: Γ)) (c : ℚ) (hc : 0 ≤ c)
    {bV bC bK : ℕ} (hbd_steps : ResLPTraceBounded bV bC bK steps)
    (hbd_c : ratBitSize c ≤ bK)
    (hbd_Γ : ∀ g ∈ Γ,
      g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
      ratBitSize g.const ≤ bK)
    (hbd_fc : (f.add ⟨0, c⟩).coeff.support.card ≤ bV ∧
      (∀ u : V, ((f.add ⟨0, c⟩).coeff u).natAbs.size ≤ bC) ∧
      ratBitSize (f.add ⟨0, c⟩).const ≤ bK) :
    ∃ ext : List (ResLPStep V),
      IsResLPSeq φ (steps ++ ext) ∧
      HasLPClause (steps ++ ext) ((f.add ⟨0, c⟩) :: Γ) ∧
      ext.length = 3 ∧
      ResLPTraceBounded bV bC bK (steps ++ ext) := by
  let s₁ : ResLPStep V := .constNonneg c hc
  let s₂ : ResLPStep V := .weaken [⟨0, c⟩] (⟨0, c⟩ :: Γ) (fun x hx => by
    rw [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self)
  let s₃ : ResLPStep V := .posRes f ⟨0, c⟩ Γ 1 1 Nat.one_pos Nat.one_pos
  have hs1 : IsResLPSeq φ (steps ++ [s₁]) :=
    isResLPSeq_append_step hseq s₁ trivial (fun _ h => by simp [s₁, ResLPStep.prems_def] at h)
  have hm1 : HasLPClause (steps ++ [s₁]) [⟨0, c⟩] := hasLPClause_append_last steps s₁
  have hs2 : IsResLPSeq φ ((steps ++ [s₁]) ++ [s₂]) :=
    isResLPSeq_append_step hs1 s₂ trivial (fun p hp => by
      simp only [s₂, ResLPStep.prems_def, List.mem_singleton] at hp; subst hp; exact hm1)
  have hm2 : HasLPClause ((steps ++ [s₁]) ++ [s₂]) (⟨0, c⟩ :: Γ) :=
    hasLPClause_append_last _ s₂
  have hm_f : HasLPClause ((steps ++ [s₁]) ++ [s₂]) (f :: Γ) :=
    hasLPClause_mono (hasLPClause_mono hprem)
  have hs3 : IsResLPSeq φ (((steps ++ [s₁]) ++ [s₂]) ++ [s₃]) :=
    isResLPSeq_append_step hs2 s₃ trivial (fun p hp => by
      simp only [s₃, ResLPStep.prems_def, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hm_f
      · exact hm2)
  have hconcl3 : s₃.concl = (f.add ⟨0, c⟩) :: Γ := by
    simp only [s₃, ResLPStep.concl_def, AffForm.smul_one]
  have hb0 : ∀ g ∈ s₁.concl,
      g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
      ratBitSize g.const ≤ bK := by
    intro g hg; simp only [s₁, ResLPStep.concl_def] at hg
    rw [List.mem_singleton] at hg; subst hg
    exact ⟨by simp, fun u => by simp, hbd_c⟩
  have hb1 := resLPTraceBounded_append_step hbd_steps (s := s₁) hb0
  have hb2 := resLPTraceBounded_append_step hb1 (s := s₂) (fun g hg => by
    simp only [s₂, ResLPStep.concl_def] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨by simp, fun _ => by simp, hbd_c⟩
    · exact hbd_Γ g hg)
  have hb3 := resLPTraceBounded_append_step hb2 (s := s₃) (fun g hg => by
    rw [hconcl3] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hbd_fc
    · exact hbd_Γ g hg)
  refine ⟨[s₁, s₂, s₃], ?_, ?_, rfl, ?_⟩
  · simpa [List.append_assoc] using hs3
  · simpa [List.append_assoc, hconcl3] using hasLPClause_append_last ((steps ++ [s₁]) ++ [s₂]) s₃
  · simpa [List.append_assoc] using hb3

/-- Shift a list `todo` of affine forms into `done` using nonnegative additive constants, given
`HasLPClause steps (done ++ todo)`. -/
theorem resLP_shift_list {V : Type*} {φ : CNF V} {steps : List (ResLPStep V)}
    (hseq : IsResLPSeq φ steps) (done todo : LPClause V)
    (hprem : HasLPClause steps (done ++ todo))
    (hshift : ∀ a ∈ todo, ∃ b : AffForm V, ∃ c : ℚ, 0 ≤ c ∧ b = a.add ⟨0, c⟩)
    {bV bC bK : ℕ} (hbd_steps : ResLPTraceBounded bV bC bK steps)
    (hbd_done : ∀ g ∈ done,
      g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
      ratBitSize g.const ≤ bK)
    (hbd_todo : ∀ g ∈ todo,
      g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
      ratBitSize g.const ≤ bK)
    (hbd_c : ∀ a ∈ todo, ∀ b : AffForm V, ∀ c : ℚ,
      0 ≤ c → b = a.add ⟨0, c⟩ →
      ratBitSize c ≤ bK ∧ b.coeff.support.card ≤ bV ∧
      (∀ u : V, (b.coeff u).natAbs.size ≤ bC) ∧ ratBitSize b.const ≤ bK) :
    ∃ (out : LPClause V) (ext : List (ResLPStep V)),
      IsResLPSeq φ (steps ++ ext) ∧
      HasLPClause (steps ++ ext) (done ++ out) ∧
      (∀ b ∈ out, ∃ a ∈ todo, ∃ c : ℚ, 0 ≤ c ∧ b = a.add ⟨0, c⟩) ∧
      (∀ a ∈ todo, ∃ b ∈ out, ∃ c : ℚ, 0 ≤ c ∧ b = a.add ⟨0, c⟩) ∧
      ext.length ≤ 6 * todo.length ∧
      ResLPTraceBounded bV bC bK (steps ++ ext) := by
  have hinv : ∀ (todo : LPClause V) (cur : List (ResLPStep V)) (done : LPClause V),
      IsResLPSeq φ cur →
      HasLPClause cur (done ++ todo) →
      (∀ a ∈ todo, ∃ b : AffForm V, ∃ c : ℚ, 0 ≤ c ∧ b = a.add ⟨0, c⟩) →
      ResLPTraceBounded bV bC bK cur →
      (∀ g ∈ done, g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
        ratBitSize g.const ≤ bK) →
      (∀ g ∈ todo, g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
        ratBitSize g.const ≤ bK) →
      (∀ a ∈ todo, ∀ b : AffForm V, ∀ c : ℚ, 0 ≤ c → b = a.add ⟨0, c⟩ →
        ratBitSize c ≤ bK ∧ b.coeff.support.card ≤ bV ∧
        (∀ u : V, (b.coeff u).natAbs.size ≤ bC) ∧ ratBitSize b.const ≤ bK) →
      ∃ (out : LPClause V) (ext : List (ResLPStep V)),
        IsResLPSeq φ (cur ++ ext) ∧
        HasLPClause (cur ++ ext) (done ++ out) ∧
        (∀ b ∈ out, ∃ a ∈ todo, ∃ c : ℚ, 0 ≤ c ∧ b = a.add ⟨0, c⟩) ∧
        (∀ a ∈ todo, ∃ b ∈ out, ∃ c : ℚ, 0 ≤ c ∧ b = a.add ⟨0, c⟩) ∧
        ext.length ≤ 6 * todo.length ∧
        ResLPTraceBounded bV bC bK (cur ++ ext) := by
    intro todo
    induction todo with
    | nil =>
      intro cur done hc_seq hc_prem _ hc_bd _ _ _
      exact ⟨[], [], by simpa using hc_seq, by simpa using hc_prem, fun _ h => by simp at h,
        fun _ h => by simp at h, by simp, by simpa using hc_bd⟩
    | cons a rest ih =>
      intro cur done hc_seq hc_prem hc_shift hc_bd hc_done hc_todo hc_c
      obtain ⟨b, c, hc, hba⟩ := hc_shift a List.mem_cons_self
      obtain ⟨hbc, hbv, hbu, hbk⟩ := hc_c a List.mem_cons_self b c hc hba
      have hbv' : (a.add ⟨0, c⟩).coeff.support.card ≤ bV := by rw [← hba]; exact hbv
      have hbu' : ∀ u : V, ((a.add ⟨0, c⟩).coeff u).natAbs.size ≤ bC := by rw [← hba]; exact hbu
      have hbk' : ratBitSize (a.add ⟨0, c⟩).const ≤ bK := by rw [← hba]; exact hbk
      let w : ResLPStep V := .weaken (done ++ a :: rest) (a :: (done ++ rest)) (fun x hx => by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
      have hs_w : IsResLPSeq φ (cur ++ [w]) :=
        isResLPSeq_append_step hc_seq w trivial (fun p hp => by
          simp only [w, ResLPStep.prems_def, List.mem_singleton] at hp; subst hp; exact hc_prem)
      have hbd_dr : ∀ g ∈ done ++ rest,
          g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
          ratBitSize g.const ≤ bK := by
        intro g hg
        rcases List.mem_append.1 hg with hg1 | hg2
        · exact hc_done g hg1
        · exact hc_todo g (List.mem_cons_of_mem _ hg2)
      have hm_w : HasLPClause (cur ++ [w]) (a :: (done ++ rest)) := hasLPClause_append_last cur w
      have hbd_w : ResLPTraceBounded bV bC bK (cur ++ [w]) :=
        resLPTraceBounded_append_step hc_bd (s := w) (fun g hg => by
          simp only [w, ResLPStep.concl_def] at hg
          rcases List.mem_cons.1 hg with hga | hg
          · rw [hga]; exact hc_todo a List.mem_cons_self
          · exact hbd_dr g hg)
      obtain ⟨ext1, hs1, hm1, hl1, hb1⟩ :=
        resLP_shift_nonneg hs_w hm_w c hc hbd_w hbc hbd_dr ⟨hbv', hbu', hbk'⟩
      let done' := done ++ [a.add ⟨0, c⟩]
      let w2 : ResLPStep V :=
        .weaken ((a.add ⟨0, c⟩) :: (done ++ rest)) (done' ++ rest) (fun x hx => by
          simp only [done', List.mem_append, List.mem_cons] at hx ⊢; tauto)
      have hs_w2 : IsResLPSeq φ ((cur ++ [w] ++ ext1) ++ [w2]) :=
        isResLPSeq_append_step (by simpa [List.append_assoc] using hs1) w2 trivial (fun p hp => by
          simp only [w2, ResLPStep.prems_def, List.mem_singleton] at hp; subst hp
          simpa [List.append_assoc] using hm1)
      have hm_w2 : HasLPClause ((cur ++ [w] ++ ext1) ++ [w2]) (done' ++ rest) :=
        hasLPClause_append_last _ w2
      have hbd_done' : ∀ g ∈ done',
          g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
          ratBitSize g.const ≤ bK := by
        intro g hg
        rcases List.mem_append.1 hg with hg1 | hg2
        · exact hc_done g hg1
        · rw [List.mem_singleton] at hg2; subst hg2; exact ⟨hbv', hbu', hbk'⟩
      have hbd_w2 : ResLPTraceBounded bV bC bK ((cur ++ [w] ++ ext1) ++ [w2]) :=
        resLPTraceBounded_append_step (by simpa [List.append_assoc] using hb1) (s := w2)
          (fun g hg => by
            simp only [w2, ResLPStep.concl_def] at hg
            rcases List.mem_append.1 hg with hg1 | hg2
            · exact hbd_done' g hg1
            · exact hc_todo g (List.mem_cons_of_mem _ hg2))
      obtain ⟨out', ext2, hs2, hm2, hout1, hout2, hl2, hb2⟩ :=
        ih ((cur ++ [w] ++ ext1) ++ [w2]) done' hs_w2 hm_w2
          (fun x hx => hc_shift x (List.mem_cons_of_mem _ hx))
          hbd_w2 hbd_done' (fun g hg => hc_todo g (List.mem_cons_of_mem _ hg))
          (fun x hx => hc_c x (List.mem_cons_of_mem _ hx))
      let out := (a.add ⟨0, c⟩) :: out'
      let w3 : ResLPStep V := .weaken (done' ++ out') (done ++ out) (fun x hx => by
        simp only [done', out, List.mem_append, List.mem_cons] at hx ⊢; tauto)
      let cur2 := (cur ++ [w] ++ ext1) ++ [w2] ++ ext2
      have hs3 : IsResLPSeq φ (cur2 ++ [w3]) :=
        isResLPSeq_append_step (by simpa [cur2, List.append_assoc] using hs2) w3 trivial
          (fun p hp => by
            simp only [w3, ResLPStep.prems_def, List.mem_singleton] at hp; subst hp
            simpa [cur2, List.append_assoc] using hm2)
      have hbd_out : ∀ g ∈ out,
          g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
          ratBitSize g.const ≤ bK := by
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hg'
        · exact ⟨hbv', hbu', hbk'⟩
        · obtain ⟨x, hx, c', hc', rfl⟩ := hout1 g hg'
          exact (hc_c x (List.mem_cons_of_mem _ hx) (x.add ⟨0, c'⟩) c' hc' rfl).2
      have hb3 := resLPTraceBounded_append_step
        (by simpa [cur2, List.append_assoc] using hb2) (s := w3)
        (fun g hg => by
          simp only [w3, ResLPStep.concl_def] at hg
          rcases List.mem_append.1 hg with hg1 | hg2
          · exact hc_done g hg1
          · exact hbd_out g hg2)
      let ext := [w] ++ ext1 ++ [w2] ++ ext2 ++ [w3]
      have hext_eq : cur ++ ext = cur2 ++ [w3] := by simp [ext, cur2, List.append_assoc]
      refine ⟨out, ext, by rw [hext_eq]; exact hs3,
        by rw [hext_eq]; simpa [w3, ResLPStep.concl_def] using hasLPClause_append_last cur2 w3,
        ?_, ?_, ?_, by rw [hext_eq]; simpa [cur2, List.append_assoc] using hb3⟩
      · intro z hz
        rcases List.mem_cons.1 hz with hza | hz'
        · rw [hza]; exact ⟨a, List.mem_cons_self, c, hc, rfl⟩
        · obtain ⟨x, hx, c', hc', rfl⟩ := hout1 z hz'
          exact ⟨x, List.mem_cons_of_mem _ hx, c', hc', rfl⟩
      · intro x hx
        rcases List.mem_cons.1 hx with hxa | hx'
        · rw [hxa]; exact ⟨a.add ⟨0, c⟩, List.mem_cons_self, c, hc, rfl⟩
        · obtain ⟨b', hb', c', hc', heq⟩ := hout2 x hx'
          exact ⟨b', List.mem_cons_of_mem _ hb', c', hc', heq⟩
      · simp only [ext, List.length_append, List.length_cons, List.length_nil]
        omega
  exact hinv todo steps done hseq hprem hshift hbd_steps hbd_done hbd_todo hbd_c

/-- Resolve `(g :: Γ)` with every element of `H`, producing `H.map (g.add ·) ++ Γ` in at most
`3 * H.length + 2` steps. -/
theorem resLP_resolve_list {V : Type*} {φ : CNF V} {steps : List (ResLPStep V)}
    (hseq : IsResLPSeq φ steps) {g : AffForm V} {Γ H : LPClause V}
    (hg : HasLPClause steps (g :: Γ)) (hH : HasLPClause steps H)
    {bV bC bK : ℕ} (hbd_steps : ResLPTraceBounded bV bC bK steps)
    (hbd_g : g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
      ratBitSize g.const ≤ bK)
    (hbd_Γ : ∀ f ∈ Γ, f.coeff.support.card ≤ bV ∧ (∀ u : V, (f.coeff u).natAbs.size ≤ bC) ∧
      ratBitSize f.const ≤ bK)
    (hbd_H : ∀ h ∈ H, h.coeff.support.card ≤ bV ∧ (∀ u : V, (h.coeff u).natAbs.size ≤ bC) ∧
      ratBitSize h.const ≤ bK)
    (hbd_add : ∀ h ∈ H,
      (g.add h).coeff.support.card ≤ bV ∧ (∀ u : V, ((g.add h).coeff u).natAbs.size ≤ bC) ∧
      ratBitSize (g.add h).const ≤ bK) :
    ∃ ext : List (ResLPStep V),
      IsResLPSeq φ (steps ++ ext) ∧
      HasLPClause (steps ++ ext) (H.map (g.add ·) ++ Γ) ∧
      ext.length ≤ 3 * H.length + 2 ∧
      ResLPTraceBounded bV bC bK (steps ++ ext) := by
  have hinv : ∀ (done todo : LPClause V) (cur : List (ResLPStep V)),
      IsResLPSeq φ cur →
      HasLPClause cur (g :: Γ) →
      HasLPClause cur (done ++ todo ++ Γ) →
      ResLPTraceBounded bV bC bK cur →
      (∀ f ∈ done, f.coeff.support.card ≤ bV ∧ (∀ u : V, (f.coeff u).natAbs.size ≤ bC) ∧
        ratBitSize f.const ≤ bK) →
      (∀ h ∈ todo, h.coeff.support.card ≤ bV ∧ (∀ u : V, (h.coeff u).natAbs.size ≤ bC) ∧
        ratBitSize h.const ≤ bK) →
      (∀ h ∈ todo, (g.add h).coeff.support.card ≤ bV ∧
        (∀ u : V, ((g.add h).coeff u).natAbs.size ≤ bC) ∧ ratBitSize (g.add h).const ≤ bK) →
      ∃ (out : LPClause V) (ext : List (ResLPStep V)),
        IsResLPSeq φ (cur ++ ext) ∧
        HasLPClause (cur ++ ext) (out ++ Γ) ∧
        (∀ x, x ∈ out ↔ x ∈ done ∨ x ∈ todo.map (g.add ·)) ∧
        ext.length ≤ 3 * todo.length ∧
        ResLPTraceBounded bV bC bK (cur ++ ext) := by
    intro done todo
    induction todo generalizing done with
    | nil =>
      intro cur hc_seq _ hc_dt hc_bd _ _ _
      exact ⟨done, [], by simpa using hc_seq, by simpa using hc_dt,
        fun x => by simp, by simp, by simpa using hc_bd⟩
    | cons h rest ih =>
      intro cur hc_seq hc_g hc_dt hc_bd hc_done hc_todo hc_add
      let Δ := done ++ rest ++ Γ
      let w₁ : ResLPStep V := .weaken (done ++ (h :: rest) ++ Γ) (h :: Δ) (fun x hx => by
        simp only [Δ, List.mem_append, List.mem_cons] at hx ⊢; tauto)
      let w₂ : ResLPStep V := .weaken (g :: Γ) (g :: Δ) (fun x hx => by
        simp only [Δ, List.mem_append, List.mem_cons] at hx ⊢; tauto)
      let pr : ResLPStep V := .posRes g h Δ 1 1 Nat.one_pos Nat.one_pos
      have hs1 : IsResLPSeq φ (cur ++ [w₁]) :=
        isResLPSeq_append_step hc_seq w₁ trivial (fun p hp => by
          simp only [w₁, ResLPStep.prems_def, List.mem_singleton] at hp; subst hp; exact hc_dt)
      have hs2 : IsResLPSeq φ ((cur ++ [w₁]) ++ [w₂]) :=
        isResLPSeq_append_step hs1 w₂ trivial (fun p hp => by
          simp only [w₂, ResLPStep.prems_def, List.mem_singleton] at hp; subst hp
          exact hasLPClause_mono hc_g)
      have hs3 : IsResLPSeq φ (((cur ++ [w₁]) ++ [w₂]) ++ [pr]) :=
        isResLPSeq_append_step hs2 pr trivial (fun p hp => by
          simp only [pr, ResLPStep.prems_def, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hasLPClause_append_last _ w₂
          · exact hasLPClause_mono (hasLPClause_append_last _ w₁))
      have hpr_concl : pr.concl = (g.add h) :: Δ := by
        simp only [pr, ResLPStep.concl_def, AffForm.smul_one]
      have hbd_Δ : ∀ f ∈ Δ, f.coeff.support.card ≤ bV ∧
          (∀ u : V, (f.coeff u).natAbs.size ≤ bC) ∧ ratBitSize f.const ≤ bK := by
        intro f hf
        simp only [Δ, List.mem_append] at hf
        rcases hf with (hf1 | hf2) | hf3
        · exact hc_done f hf1
        · exact hc_todo f (List.mem_cons_of_mem _ hf2)
        · exact hbd_Γ f hf3
      have hb1 := resLPTraceBounded_append_step hc_bd (s := w₁) (fun f hf => by
        simp only [w₁, ResLPStep.concl_def] at hf
        rcases List.mem_cons.1 hf with hfh | hf
        · rw [hfh]; exact hc_todo h List.mem_cons_self
        · exact hbd_Δ f hf)
      have hb2 := resLPTraceBounded_append_step hb1 (s := w₂) (fun f hf => by
        simp only [w₂, ResLPStep.concl_def] at hf
        rcases List.mem_cons.1 hf with hfg | hf
        · rw [hfg]; exact hbd_g
        · exact hbd_Δ f hf)
      have hb3 := resLPTraceBounded_append_step hb2 (s := pr) (fun f hf => by
        rw [hpr_concl] at hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact hc_add h List.mem_cons_self
        · exact hbd_Δ f hf)
      have hdt_next : HasLPClause (((cur ++ [w₁]) ++ [w₂]) ++ [pr])
          ((g.add h :: done) ++ rest ++ Γ) := by
        simpa [hpr_concl, Δ, List.cons_append, List.append_assoc] using
          hasLPClause_append_last ((cur ++ [w₁]) ++ [w₂]) pr
      have hc_done' : ∀ f ∈ g.add h :: done,
          f.coeff.support.card ≤ bV ∧ (∀ u : V, (f.coeff u).natAbs.size ≤ bC) ∧
          ratBitSize f.const ≤ bK := by
        intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact hc_add h List.mem_cons_self
        · exact hc_done f hf
      obtain ⟨out, ext', hs', hm', hout, hl', hb'⟩ :=
        ih (g.add h :: done) (((cur ++ [w₁]) ++ [w₂]) ++ [pr]) hs3
          (hasLPClause_mono (hasLPClause_mono (hasLPClause_mono hc_g))) hdt_next hb3 hc_done'
          (fun x hx => hc_todo x (List.mem_cons_of_mem _ hx))
          (fun x hx => hc_add x (List.mem_cons_of_mem _ hx))
      let ext := [w₁, w₂, pr] ++ ext'
      have heq_cur : cur ++ ext = (((cur ++ [w₁]) ++ [w₂]) ++ [pr]) ++ ext' := by
        simp [ext, List.append_assoc]
      refine ⟨out, ext, by rw [heq_cur]; exact hs', by rw [heq_cur]; exact hm', fun x => ?_,
        ?_, by rw [heq_cur]; exact hb'⟩
      · rw [hout]
        simp only [List.mem_cons, List.map_cons]
        tauto
      · simp only [ext, List.length_append, List.length_cons, List.length_nil]
        omega
  let w0 : ResLPStep V := .weaken H ([] ++ H ++ Γ) (fun x hx => by simp [hx])
  have hs0 : IsResLPSeq φ (steps ++ [w0]) :=
    isResLPSeq_append_step hseq w0 trivial (fun p hp => by
      simp only [w0, ResLPStep.prems_def, List.mem_singleton] at hp; subst hp; exact hH)
  have hb0 := resLPTraceBounded_append_step hbd_steps (s := w0) (fun f hf => by
    simp only [w0, ResLPStep.concl_def] at hf
    rcases List.mem_append.1 hf with hf1 | hf2
    · exact hbd_H f hf1
    · exact hbd_Γ f hf2)
  obtain ⟨out, ext1, hs1, hm1, hout, hl1, hb1⟩ :=
    hinv [] H (steps ++ [w0]) hs0 (hasLPClause_mono hg) (hasLPClause_append_last steps w0) hb0
      (fun _ h => by simp at h) hbd_H hbd_add
  let wf : ResLPStep V := .weaken (out ++ Γ) (H.map (g.add ·) ++ Γ) (fun x hx => by
    simp only [List.mem_append] at hx ⊢
    rcases hx with hx1 | hx2
    · left; rw [hout] at hx1; rcases hx1 with h | h <;> simp_all
    · exact Or.inr hx2)
  have hsf : IsResLPSeq φ (((steps ++ [w0]) ++ ext1) ++ [wf]) :=
    isResLPSeq_append_step hs1 wf trivial (fun p hp => by
      simp only [wf, ResLPStep.prems_def, List.mem_singleton] at hp; subst hp; exact hm1)
  have hbf := resLPTraceBounded_append_step hb1 (s := wf) (fun f hf => by
    simp only [wf, ResLPStep.concl_def] at hf
    rcases List.mem_append.1 hf with hf1 | hf2
    · rw [List.mem_map] at hf1
      obtain ⟨h, hh, rfl⟩ := hf1
      exact hbd_add h hh
    · exact hbd_Γ f hf2)
  let ext := [w0] ++ ext1 ++ [wf]
  have heq : steps ++ ext = ((steps ++ [w0]) ++ ext1) ++ [wf] := by simp [ext, List.append_assoc]
  refine ⟨ext, by rw [heq]; exact hsf, ?_, ?_, by rw [heq]; exact hbf⟩
  · rw [heq]; exact hasLPClause_append_last _ wf
  · simp only [ext, List.length_append, List.length_singleton]; omega

end ResLPCombinators

section TropToAffTranslation

/-- Extract rational value of a `TropVal`, returning `0` on `+∞` (`0 : TropVal`). -/
@[expose] def tropValRat (x : TropVal) : ℚ := x.untrop.untopD 0

@[simp] theorem tropValRat_ofRat (q : ℚ) : tropValRat (ofRat q) = q := rfl

@[simp] theorem tropValRat_one : tropValRat (1 : TropVal) = 0 := rfl

theorem ofRat_tropValRat {x : TropVal} (hx : x ≠ 0) : ofRat (tropValRat x) = x := by
  obtain ⟨q, rfl⟩ := eq_ofRat_of_ne_zero hx
  rfl

/-- Natural affine form `{t}` for a `{0, 1}` dual-variable tropical monomial `c ⊙ m`. -/
@[expose] noncomputable def tropMonomToAff {V : Type*} (c : ℚ) (m : Literal V →₀ ℕ) :
    AffForm V :=
  ⟨m.sum fun l k => Finsupp.single l.1 (if l.2 then (k : ℤ) else -(k : ℤ)),
   c + m.sum fun l k => if l.2 then 0 else (k : ℚ)⟩

theorem tropMonomToAff_zero {V : Type*} (c : ℚ) : tropMonomToAff (V := V) c 0 = ⟨0, c⟩ := by
  simp [tropMonomToAff]

theorem tropMonomToAff_add {V : Type*} (c₁ c₂ : ℚ) (m₁ m₂ : Literal V →₀ ℕ) :
    tropMonomToAff (c₁ + c₂) (m₁ + m₂) =
      (tropMonomToAff c₁ m₁).add (tropMonomToAff c₂ m₂) := by
  classical
  simp only [tropMonomToAff, AffForm.add_def]
  congr 1
  · rw [Finsupp.sum_add_index']
    · intro _; simp
    · intro l a b
      split_ifs
      · simp [Finsupp.single_add]
      · rw [Int.natCast_add, neg_add, Finsupp.single_add]
  · rw [Finsupp.sum_add_index']
    · ring
    · intro _; simp
    · intro l a b; split_ifs <;> simp [Nat.cast_add]

theorem tropMonomToAff_coeff {V : Type*} (c : ℚ) (m : Literal V →₀ ℕ) (v : V) :
    (tropMonomToAff c m).coeff v = (m (v, true) : ℤ) - (m (v, false) : ℤ) := by
  classical
  rw [tropMonomToAff, Finsupp.sum_apply, Finsupp.sum]
  have hterm : ∀ l : Literal V,
      (Finsupp.single l.1 (if l.2 then (m l : ℤ) else -(m l : ℤ))) v =
        (if l = (v, true) then (m l : ℤ) else 0) -
          (if l = (v, false) then (m l : ℤ) else 0) := by
    rintro ⟨u, b⟩
    cases b <;> by_cases huv : u = v <;> simp [huv]
  rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_sub_distrib]
  have hsum : ∀ (tgt : Literal V),
      (∑ l ∈ m.support, if l = tgt then (m l : ℤ) else 0) = (m tgt : ℤ) := by
    intro tgt
    rw [Finset.sum_ite_eq']
    split_ifs with ht
    · rfl
    · simp [Finsupp.notMem_support_iff.1 ht]
  rw [hsum (v, true), hsum (v, false)]

theorem tropMonomToAff_coeff_eq {V : Type*} (c₁ c₂ : ℚ) (m : Literal V →₀ ℕ) :
    (tropMonomToAff c₁ m).coeff = (tropMonomToAff c₂ m).coeff := rfl

theorem tropMonomToAff_support_subset {V : Type*} (c : ℚ) (m : Literal V →₀ ℕ) :
    (tropMonomToAff c m).coeff.support ⊆
      @Finset.image _ _ (Classical.decEq V) Prod.fst m.support := by
  classical
  intro v hv
  rw [Finsupp.mem_support_iff, tropMonomToAff_coeff] at hv
  rw [Finset.mem_image]
  by_contra hnv
  push Not at hnv
  have ht : m (v, true) = 0 := Finsupp.notMem_support_iff.1 fun h => hnv (v, true) h rfl
  have hf : m (v, false) = 0 := Finsupp.notMem_support_iff.1 fun h => hnv (v, false) h rfl
  rw [ht, hf] at hv
  simp at hv

/-- Affine difference `{c₂ ⊙ m₂} - {c₁ ⊙ m₁} ≥ 0`, encoding `c₁ ⊙ m₁ ≤ c₂ ⊙ m₂`. -/
@[expose] noncomputable def tropMonomSubAff {V : Type*} (c₂ : ℚ) (m₂ : Literal V →₀ ℕ)
    (c₁ : ℚ) (m₁ : Literal V →₀ ℕ) : AffForm V :=
  ⟨(tropMonomToAff c₂ m₂).coeff - (tropMonomToAff c₁ m₁).coeff,
   (tropMonomToAff c₂ m₂).const - (tropMonomToAff c₁ m₁).const⟩

theorem tropMonomSubAff_self {V : Type*} (q p : ℚ) (m : Literal V →₀ ℕ) :
    tropMonomSubAff q m p m = ⟨0, q - p⟩ := by
  simp only [tropMonomSubAff, sub_self, tropMonomToAff]
  congr 1; ring

theorem tropMonomSubAff_mul_shift {V : Type*} (c₀ c₂ c₁ : ℚ) (m₀ m₂ m₁ : Literal V →₀ ℕ) :
    tropMonomSubAff (c₀ + c₂) (m₀ + m₂) (c₀ + c₁) (m₀ + m₁) = tropMonomSubAff c₂ m₂ c₁ m₁ := by
  simp only [tropMonomSubAff, tropMonomToAff_add, AffForm.add_def]
  congr 1
  · abel
  · ring

theorem tropMonomSubAff_add {V : Type*} (c₃ c₂ c₁ : ℚ) (m₃ m₂ m₁ : Literal V →₀ ℕ) :
    (tropMonomSubAff c₃ m₃ c₂ m₂).add (tropMonomSubAff c₂ m₂ c₁ m₁) =
      tropMonomSubAff c₃ m₃ c₁ m₁ := by
  simp only [tropMonomSubAff, AffForm.add_def]
  congr 1
  · abel
  · ring

theorem tropMonomSubAff_add_zero_zero {V : Type*} (c₁ c₂ : ℚ) (m₁ m₂ : Literal V →₀ ℕ) :
    (tropMonomSubAff 0 0 c₁ m₁).add (tropMonomSubAff 0 0 c₂ m₂) =
      tropMonomSubAff 0 0 (c₁ + c₂) (m₁ + m₂) := by
  simp only [tropMonomSubAff, tropMonomToAff_add, AffForm.add_def, tropMonomToAff_zero]
  congr 1
  · abel
  · ring

theorem tropMonomSubAff_shift_const {V : Type*} (c₂ c₁ δ : ℚ) (m₂ m₁ : Literal V →₀ ℕ) :
    (tropMonomSubAff c₂ m₂ c₁ m₁).add ⟨0, δ⟩ = tropMonomSubAff c₂ m₂ (c₁ - δ) m₁ := by
  simp only [tropMonomSubAff, AffForm.add_def, add_zero, tropMonomToAff]
  congr 1; ring

theorem tropMonomSubAff_elim_step {V : Type*} (q_w p_u q_u p_m : ℚ)
    (w u m : Literal V →₀ ℕ) :
    (tropMonomSubAff q_w w p_u u).add (tropMonomSubAff q_u u p_m m) =
      (tropMonomSubAff q_w w p_m m).add ⟨0, q_u - p_u⟩ := by
  simp only [tropMonomSubAff, AffForm.add_def, add_zero]
  have heq : (tropMonomToAff q_u u).coeff = (tropMonomToAff p_u u).coeff := rfl
  congr 1
  · rw [heq]; abel
  · simp only [tropMonomToAff]; ring

/-- Clause `⋁_{u ∈ p.support} ({q_w w} - {p_u u} ≥ 0)` translating `p ≤ q` at term `w`. -/
@[expose] noncomputable def tropClause {V : Type*} (p q : TropPoly (Literal V))
    (w : Literal V →₀ ℕ) : LPClause V :=
  by classical
     exact p.support.toList.map fun u =>
       tropMonomSubAff (tropValRat (q.coeff w)) w (tropValRat (p.coeff u)) u

theorem clauseToAff_eq_tropMonomSubAff {V : Type*} (c : Clause V) :
    clauseToAff c = tropMonomSubAff 0 (c.map fun l => Finsupp.single l 1).sum 1 0 := by
  classical
  induction c with
  | nil =>
    simp [clauseToAff_def, tropMonomSubAff, tropMonomToAff_zero]
  | cons l rest ih =>
    simp only [clauseToAff_def] at ih ⊢
    rw [List.foldr_cons, ih]
    simp only [List.map_cons, List.sum_cons, AffForm.add_def, litAff_def, tropMonomSubAff,
      tropMonomToAff_zero, sub_zero]
    rcases l with ⟨v, b⟩
    congr 1
    · ext u
      simp only [tropMonomToAff_coeff, Finsupp.add_apply]
      cases b <;> by_cases huv : v = u <;> simp [huv] <;> omega
    · have hconst : ∀ (m : Literal V →₀ ℕ),
          (tropMonomToAff (V := V) 0 (Finsupp.single (v, b) 1 + m)).const =
            (if b then 0 else 1) + (tropMonomToAff 0 m).const := by
        intro m
        have hadd := congrArg AffForm.const (tropMonomToAff_add 0 0 (Finsupp.single (v, b) 1) m)
        simp only [zero_add, AffForm.add_def] at hadd
        rw [hadd]
        have hs : (tropMonomToAff (V := V) 0 (Finsupp.single (v, b) 1)).const =
            if b then 0 else 1 := by
          simp [tropMonomToAff, Finsupp.sum_single_index]
        rw [hs]
      rw [hconst]
      cases b <;> simp

theorem litAff_add_monomSub_eq {V : Type*} (c : Clause V) :
    (c.map fun l => X l : List (TropPoly (Literal V))).prod =
      monomial (c.map fun l => Finsupp.single l 1).sum (1 : TropVal) := by
  induction c with
  | nil => simp [MvPolynomial.C_1]
  | cons l rest ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.sum_cons]
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

theorem mem_tropClause_iff {V : Type*} (p q : TropPoly (Literal V)) (w : Literal V →₀ ℕ)
    (f : AffForm V) :
    f ∈ tropClause p q w ↔
      ∃ u ∈ p.support, f = tropMonomSubAff (tropValRat (q.coeff w)) w (tropValRat (p.coeff u)) u :=
  by
  classical
  simp only [tropClause, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩

theorem tropMonomSubAff_bounds {V : Type*} {c₁ c₂ : ℚ} {m₁ m₂ : Literal V →₀ ℕ}
    {bC bD bV : ℕ}
    (hc1 : ratBitSize c₁ ≤ bC) (hc2 : ratBitSize c₂ ≤ bC)
    (hm1 : ∀ l, (m₁ l).size ≤ bD) (hm2 : ∀ l, (m₂ l).size ≤ bD)
    (hv1 : (@Finset.image _ _ (Classical.decEq V) Prod.fst m₁.support).card ≤ bV)
    (hv2 : (@Finset.image _ _ (Classical.decEq V) Prod.fst m₂.support).card ≤ bV) :
    (tropMonomSubAff c₂ m₂ c₁ m₁).coeff.support.card ≤ 2 * bV ∧
    (∀ v : V, ((tropMonomSubAff c₂ m₂ c₁ m₁).coeff v).natAbs.size ≤ bD + 2) ∧
    ratBitSize (tropMonomSubAff c₂ m₂ c₁ m₁).const ≤ 8 * (bC + bD + bV.size + 4) := by
  classical
  have hsub : (tropMonomSubAff c₂ m₂ c₁ m₁).coeff.support ⊆
      (m₂.support.image Prod.fst) ∪ (m₁.support.image Prod.fst) := by
    intro v hv
    rw [Finsupp.mem_support_iff] at hv
    simp only [tropMonomSubAff, Finsupp.coe_sub, Pi.sub_apply] at hv
    by_contra hnv
    rw [Finset.mem_union, not_or] at hnv
    have h2 : (tropMonomToAff c₂ m₂).coeff v = 0 :=
      Finsupp.notMem_support_iff.1 fun h => hnv.1 (tropMonomToAff_support_subset _ _ h)
    have h1 : (tropMonomToAff c₁ m₁).coeff v = 0 :=
      Finsupp.notMem_support_iff.1 fun h => hnv.2 (tropMonomToAff_support_subset _ _ h)
    rw [h2, h1, sub_zero] at hv
    exact hv rfl
  refine ⟨(Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega)),
    fun v => ?_, ?_⟩
  · simp only [tropMonomSubAff, Finsupp.coe_sub, Pi.sub_apply, tropMonomToAff_coeff]
    have hlt : ∀ l : Literal V, m₁ l < 2 ^ bD ∧ m₂ l < 2 ^ bD := fun l =>
      ⟨(Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (hm1 l)),
       (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (hm2 l))⟩
    have ha1 := (hlt (v, true)).1
    have ha2 := (hlt (v, true)).2
    have hb1 := (hlt (v, false)).1
    have hb2 := (hlt (v, false)).2
    have hnat : ((m₂ (v, true) : ℤ) - (m₂ (v, false) : ℤ) -
        ((m₁ (v, true) : ℤ) - (m₁ (v, false) : ℤ))).natAbs < 2 ^ (bD + 2) := by
      have hp : 2 ^ (bD + 2) = 4 * 2 ^ bD := by rw [pow_add]; ring
      omega
    exact Nat.size_le.2 hnat
  · have hconst_bd : ∀ (c : ℚ) (m : Literal V →₀ ℕ),
        ratBitSize c ≤ bC → (∀ l, (m l).size ≤ bD) →
        (m.support.image Prod.fst).card ≤ bV →
        ratBitSize (tropMonomToAff c m).const ≤ 2 * (bC + bD + bV.size + 3) + 1 := by
      intro c m hc hm hv
      let K : ℕ := m.sum fun l k => if l.2 then 0 else k
      have hKq : (tropMonomToAff c m).const = c + (K : ℚ) := by
        simp [tropMonomToAff, K, Finsupp.sum]
      have hm_card : m.support.card ≤ 2 * bV := by
        have hsub_m : m.support ⊆ (m.support.image Prod.fst) ×ˢ (Finset.univ : Finset Bool) := by
          intro ⟨u, b⟩ hu
          exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨(u, b), hu, rfl⟩, Finset.mem_univ _⟩
        refine (Finset.card_le_card hsub_m).trans ?_
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
        exact Nat.mul_le_mul_left 2 hv
      have hK_lt : K < 2 ^ (bV.size + bD + 2) := by
        have hsum_le : K ≤ m.support.card * 2 ^ bD := by
          dsimp only [K, Finsupp.sum]
          calc ∑ l ∈ m.support, (if l.2 then 0 else m l)
              ≤ ∑ _ ∈ m.support, 2 ^ bD := Finset.sum_le_sum fun l _ => by
                split_ifs
                · exact Nat.zero_le _
                · exact ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (hm l))).le
            _ = m.support.card * 2 ^ bD := by simp
        have hbv_lt : bV < 2 ^ bV.size := Nat.lt_size_self bV
        have hpow : 2 * bV + 1 ≤ 2 ^ (bV.size + 1) := by
          rw [pow_succ, Nat.mul_two]; omega
        have h1 : m.support.card * 2 ^ bD < 2 ^ (bV.size + 1) * 2 ^ bD := by
          have : m.support.card < 2 ^ (bV.size + 1) := by omega
          exact Nat.mul_lt_mul_of_pos_right this (pow_pos (by decide) _)
        rw [← pow_add] at h1
        have h2 : 2 ^ (bV.size + 1 + bD) < 2 ^ (bV.size + bD + 2) :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        exact (hsum_le.trans_lt h1).trans h2
      have hK_sz : ratBitSize (K : ℚ) ≤ bV.size + bD + 3 :=
        (ratBitSize_int_le (K : ℤ) (by simp)).trans
          (Nat.add_le_add_right (Nat.size_le.2 hK_lt) 1)
      rw [hKq]
      exact (ratBitSize_add_le c (K : ℚ)).trans (by omega)
    have hb2 := hconst_bd c₂ m₂ hc2 hm2 hv2
    have hb1 := hconst_bd c₁ m₁ hc1 hm1 hv1
    exact (ratBitSize_sub_le _ _).trans (by omega)

end TropToAffTranslation

section MPPCComplexityAndSim

/-- Complexity bounds for a DAG `MP-PCR + (⊙RES)` trace `ls`. -/
structure MPPCComplexity {V : Type*} (ls : List (TropIneq (Literal V))) where
  /-- Upper bound on terms per tropical polynomial. -/
  maxTerms : ℕ
  /-- Upper bound on distinct Boolean variables per tropical polynomial. -/
  maxVars : ℕ
  /-- Upper bound on rational coefficient bit-size. -/
  maxCoeffBit : ℕ
  /-- Upper bound on monomial exponent bit-size. -/
  maxDegBit : ℕ
  coeffBit_pos : 1 ≤ maxCoeffBit
  degBit_pos : 1 ≤ maxDegBit
  terms_bound : ∀ I ∈ ls, I.1.support.card ≤ maxTerms ∧ I.2.support.card ≤ maxTerms
  vars_bound : ∀ I ∈ ls,
    (@Finset.biUnion _ _ (Classical.decEq V) I.1.support
      (fun m => @Finset.image _ _ (Classical.decEq V) Prod.fst m.support)).card ≤ maxVars ∧
    (@Finset.biUnion _ _ (Classical.decEq V) I.2.support
      (fun m => @Finset.image _ _ (Classical.decEq V) Prod.fst m.support)).card ≤ maxVars
  trace_bound : mppcTraceBounded maxCoeffBit maxDegBit ls

theorem monom_vars_le_poly_vars {V : Type*} {p : TropPoly (Literal V)} {bV : ℕ}
    (hp : (@Finset.biUnion _ _ (Classical.decEq V) p.support
      (fun m => @Finset.image _ _ (Classical.decEq V) Prod.fst m.support)).card ≤ bV)
    {m : Literal V →₀ ℕ} (hm : m ∈ p.support) :
    (@Finset.image _ _ (Classical.decEq V) Prod.fst m.support).card ≤ bV := by
  classical
  exact (Finset.card_le_card (Finset.subset_biUnion_of_mem _ hm)).trans hp

theorem poly_coeff_rat_bound {V : Type*} {p : TropPoly (Literal V)} {bC bD : ℕ}
    (hpC : ∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ ratBitSize q ≤ bC)
    (hpD : ∀ m ∈ p.support, ∀ l : Literal V, (m l).size ≤ bD)
    {m : Literal V →₀ ℕ} (hm : m ∈ p.support) :
    p.coeff m = ofRat (tropValRat (p.coeff m)) ∧
    ratBitSize (tropValRat (p.coeff m)) ≤ bC ∧
    ∀ l : Literal V, (m l).size ≤ bD := by
  obtain ⟨q, hq, hqb⟩ := hpC m hm
  rw [hq, tropValRat_ofRat]
  exact ⟨rfl, hqb, hpD m hm⟩

theorem tropClause_elem_bounds {V : Type*} {p q : TropPoly (Literal V)}
    {bC bD bV : ℕ}
    (hpC : ∀ m ∈ p.support, ∃ r : ℚ, p.coeff m = ofRat r ∧ ratBitSize r ≤ bC)
    (hqC : ∀ m ∈ q.support, ∃ r : ℚ, q.coeff m = ofRat r ∧ ratBitSize r ≤ bC)
    (hpD : ∀ m ∈ p.support, ∀ l : Literal V, (m l).size ≤ bD)
    (hqD : ∀ m ∈ q.support, ∀ l : Literal V, (m l).size ≤ bD)
    (hpV : (@Finset.biUnion _ _ (Classical.decEq V) p.support
      (fun m => @Finset.image _ _ (Classical.decEq V) Prod.fst m.support)).card ≤ bV)
    (hqV : (@Finset.biUnion _ _ (Classical.decEq V) q.support
      (fun m => @Finset.image _ _ (Classical.decEq V) Prod.fst m.support)).card ≤ bV)
    {w : Literal V →₀ ℕ} (hw : w ∈ q.support) :
    ∀ f ∈ tropClause p q w,
      f.coeff.support.card ≤ 2 * bV ∧
      (∀ v : V, (f.coeff v).natAbs.size ≤ bD + 2) ∧
      ratBitSize f.const ≤ 8 * (bC + bD + bV.size + 4) := by
  intro f hf
  rw [mem_tropClause_iff] at hf
  obtain ⟨u, hu, rfl⟩ := hf
  have hwu := poly_coeff_rat_bound hqC hqD hw
  have huu := poly_coeff_rat_bound hpC hpD hu
  exact tropMonomSubAff_bounds huu.2.1 hwu.2.1 huu.2.2 hwu.2.2
    (monom_vars_le_poly_vars hpV hu) (monom_vars_le_poly_vars hqV hw)

theorem bool01_ax_derivation {V : Type*} {φ : CNF V} {steps : List (ResLPStep V)}
    (hseq : IsResLPSeq φ steps) {bV bC bK : ℕ}
    (hb_steps : ResLPTraceBounded bV bC bK steps)
    (hbV : 1 ≤ bV) (hbC : 1 ≤ bC) (hbK : 2 ≤ bK)
    {I : TropIneq (Literal V)} (hI : I ∈ bool01Axioms V) :
    ∃ ext : List (ResLPStep V),
      IsResLPSeq φ (steps ++ ext) ∧
      (∀ w ∈ I.2.support, HasLPClause (steps ++ ext) (tropClause I.1 I.2 w)) ∧
      ext.length ≤ 2 ∧
      ResLPTraceBounded bV bC bK (steps ++ ext) := by
  classical
  have h0_sz : ratBitSize (0 : ℚ) = 1 := by decide
  have h1_sz : ratBitSize (1 : ℚ) = 2 := by decide
  have hn1_sz : ratBitSize (-1 : ℚ) = 2 := by decide
  obtain ⟨v, hI_v⟩ := hI
  rcases hI_v with rfl | rfl | rfl | rfl
  · -- Case 1: (X (v, true) * X (v, false), C (ofRat 1))
    let m0 : Literal V →₀ ℕ := Finsupp.single (v, true) 1 + Finsupp.single (v, false) 1
    have hL : (X (v, true) * X (v, false) : TropPoly (Literal V)) = monomial m0 1 := by
      simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, m0]
    have hR : (C (ofRat 1) : TropPoly (Literal V)) = monomial 0 (ofRat 1) := MvPolynomial.C_apply
    have hsL : (X (v, true) * X (v, false) : TropPoly (Literal V)).support = {m0} := by
      rw [hL, MvPolynomial.support_monomial]; simp
    have hsR : (C (ofRat 1) : TropPoly (Literal V)).support = {0} := by
      rw [hR, MvPolynomial.support_monomial]; simp [ofRat_ne_zero 1]
    let st : ResLPStep V := .constNonneg 0 le_rfl
    have hst_concl : tropClause (X (v, true) * X (v, false)) (C (ofRat 1)) 0 = [⟨0, 0⟩] := by
      rw [tropClause, hsL, Finset.toList_singleton, List.map_singleton, List.singleton_inj]
      have hcw : (C (ofRat 1) : TropPoly (Literal V)).coeff 0 = ofRat 1 := by simp
      have hcu : (X (v, true) * X (v, false) : TropPoly (Literal V)).coeff m0 = ofRat 0 := by
        rw [hL, MvPolynomial.coeff_monomial]; simp
      rw [hcw, hcu, tropValRat_ofRat, tropValRat_ofRat]
      simp only [tropMonomSubAff]
      congr 1
      · ext u
        simp [tropMonomToAff_zero, tropMonomToAff_coeff, m0]
        by_cases h : v = u <;> simp [h]
      · simp only [tropMonomToAff, Finsupp.sum_zero_index, add_zero]
        have hm0_sum : (m0.sum fun l (k : ℕ) => if l.2 then (0 : ℚ) else k) = 1 := by
          have hs_m0 : m0.support = {(v, true), (v, false)} := by
            ext ⟨a, b⟩
            simp only [m0, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
              Finset.mem_insert, Finset.mem_singleton]
            cases b <;> by_cases h : v = a <;> simp [h, eq_comm]
          rw [Finsupp.sum, hs_m0, Finset.sum_insert (by simp), Finset.sum_singleton]
          simp [m0]
        rw [hm0_sum]; ring
    refine ⟨[st],
      isResLPSeq_append_step hseq st trivial (fun _ h => by simp [st, ResLPStep.prems_def] at h),
      fun w hw => ?_, by simp, resLPTraceBounded_append_step hb_steps (s := st) (fun f hf => by
        simp only [st, ResLPStep.concl_def] at hf
        rw [List.mem_singleton] at hf; subst hf
        exact ⟨by simp, fun _ => by simp, by change ratBitSize 0 ≤ bK; rw [h0_sz]; omega⟩)⟩
    rw [hsR, Finset.mem_singleton] at hw; subst hw
    rw [hst_concl]
    exact hasLPClause_append_last steps st
  · -- Case 2: (C (ofRat 1), X (v, true) * X (v, false))
    let m0 : Literal V →₀ ℕ := Finsupp.single (v, true) 1 + Finsupp.single (v, false) 1
    have hR : (X (v, true) * X (v, false) : TropPoly (Literal V)) = monomial m0 1 := by
      simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, m0]
    have hL : (C (ofRat 1) : TropPoly (Literal V)) = monomial 0 (ofRat 1) := MvPolynomial.C_apply
    have hsR : (X (v, true) * X (v, false) : TropPoly (Literal V)).support = {m0} := by
      rw [hR, MvPolynomial.support_monomial]; simp
    have hsL : (C (ofRat 1) : TropPoly (Literal V)).support = {0} := by
      rw [hL, MvPolynomial.support_monomial]; simp [ofRat_ne_zero 1]
    let st : ResLPStep V := .constNonneg 0 le_rfl
    have hst_concl : tropClause (C (ofRat 1)) (X (v, true) * X (v, false)) m0 = [⟨0, 0⟩] := by
      rw [tropClause, hsL, Finset.toList_singleton, List.map_singleton, List.singleton_inj]
      have hcu : (C (ofRat 1) : TropPoly (Literal V)).coeff 0 = ofRat 1 := by simp
      have hcw : (X (v, true) * X (v, false) : TropPoly (Literal V)).coeff m0 = ofRat 0 := by
        rw [hR, MvPolynomial.coeff_monomial]; simp
      rw [hcw, hcu, tropValRat_ofRat, tropValRat_ofRat]
      simp only [tropMonomSubAff]
      congr 1
      · ext u
        simp [tropMonomToAff_zero, tropMonomToAff_coeff, m0]
        by_cases h : v = u <;> simp [h]
      · simp only [tropMonomToAff, Finsupp.sum_zero_index, add_zero]
        have hm0_sum : (m0.sum fun l (k : ℕ) => if l.2 then (0 : ℚ) else k) = 1 := by
          have hs_m0 : m0.support = {(v, true), (v, false)} := by
            ext ⟨a, b⟩
            simp only [m0, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
              Finset.mem_insert, Finset.mem_singleton]
            cases b <;> by_cases h : v = a <;> simp [h, eq_comm]
          rw [Finsupp.sum, hs_m0, Finset.sum_insert (by simp), Finset.sum_singleton]
          simp [m0]
        rw [hm0_sum]; ring
    refine ⟨[st],
      isResLPSeq_append_step hseq st trivial (fun _ h => by simp [st, ResLPStep.prems_def] at h),
      fun w hw => ?_, by simp, resLPTraceBounded_append_step hb_steps (s := st) (fun f hf => by
        simp only [st, ResLPStep.concl_def] at hf
        rw [List.mem_singleton] at hf; subst hf
        exact ⟨by simp, fun _ => by simp, by change ratBitSize 0 ≤ bK; rw [h0_sz]; omega⟩)⟩
    rw [hsR, Finset.mem_singleton] at hw; subst hw
    rw [hst_concl]
    exact hasLPClause_append_last steps st
  · -- Case 3: (X (v, true) + X (v, false), 1)
    let mt : Literal V →₀ ℕ := Finsupp.single (v, true) 1
    let mf : Literal V →₀ ℕ := Finsupp.single (v, false) 1
    have hne_mt_mf : mt ≠ mf := fun h => by
      have := congrArg (fun x => x (v, true)) h; simp [mt, mf] at this
    have hL_coeff : ∀ m, (X (v, true) + X (v, false) : TropPoly (Literal V)).coeff m =
        if m = mt then ofRat 0 else if m = mf then ofRat 0 else 0 := by
      intro m
      rw [trop_coeff_add]
      change min ((X (v, true) : TropPoly (Literal V)).coeff m)
        ((X (v, false) : TropPoly (Literal V)).coeff m) = _
      simp only [MvPolynomial.X, MvPolynomial.coeff_monomial, ← ofRat_zero]
      have hne_s : Finsupp.single (v, true) (1 : ℕ) ≠ Finsupp.single (v, false) 1 := hne_mt_mf
      rcases eq_or_ne m mt with rfl | hmt
      · have h1 : Finsupp.single (v, true) (1 : ℕ) = mt := rfl
        have h2 : Finsupp.single (v, false) (1 : ℕ) ≠ mt := hne_s.symm
        simp [h1, h2]
      · rcases eq_or_ne m mf with rfl | hmf
        · have h1 : Finsupp.single (v, true) (1 : ℕ) ≠ mf := hne_s
          have h2 : Finsupp.single (v, false) (1 : ℕ) = mf := rfl
          simp [h1, h2, hmt]
        · have h1 : Finsupp.single (v, true) 1 ≠ m := Ne.symm hmt
          have h2 : Finsupp.single (v, false) 1 ≠ m := Ne.symm hmf
          simp [mt, mf, h1, h2, hmt, hmf]
    have hsL : (X (v, true) + X (v, false) : TropPoly (Literal V)).support ⊆ {mt, mf} := by
      intro m hm
      rw [MvPolynomial.mem_support_iff, hL_coeff] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : m = mt
      · exact Or.inl h1
      · by_cases h2 : m = mf
        · exact Or.inr h2
        · simp [h1, h2] at hm
    have hsR : (1 : TropPoly (Literal V)).support = {0} := MvPolynomial.support_one
    let f_t : AffForm V := ⟨Finsupp.single v (-1), 0⟩
    let f_f : AffForm V := ⟨Finsupp.single v 1, -1⟩
    let st1 : ResLPStep V := .split v
    let tgt := tropClause (X (v, true) + X (v, false)) 1 0
    have hmt_eq : (X (v, true) + X (v, false) : TropPoly (Literal V)).coeff mt = ofRat 0 := by
      rw [hL_coeff]; simp
    have hmf_eq : (X (v, true) + X (v, false) : TropPoly (Literal V)).coeff mf = ofRat 0 := by
      rw [hL_coeff]; simp [hne_mt_mf.symm]
    have hmt_aff : tropMonomSubAff 0 0 0 mt = f_t := by
      simp only [tropMonomSubAff]
      congr 1
      · ext u
        simp [tropMonomToAff_zero, tropMonomToAff_coeff, mt]
        by_cases h : v = u <;> simp [h]
      · simp [tropMonomToAff, mt, Finsupp.sum_single_index]
    have hmf_aff : tropMonomSubAff 0 0 0 mf = f_f := by
      simp only [tropMonomSubAff]
      congr 1
      · ext u
        simp [tropMonomToAff_zero, tropMonomToAff_coeff, mf]
        by_cases h : v = u <;> simp [h]
      · simp [tropMonomToAff, mf, Finsupp.sum_single_index]
    let st2 : ResLPStep V := .weaken st1.concl tgt (fun f hf => by
      have hmt_sup : mt ∈ (X (v, true) + X (v, false) : TropPoly (Literal V)).support := by
        rw [MvPolynomial.mem_support_iff, hmt_eq]; exact ofRat_ne_zero 0
      have hmf_sup : mf ∈ (X (v, true) + X (v, false) : TropPoly (Literal V)).support := by
        rw [MvPolynomial.mem_support_iff, hmf_eq]; exact ofRat_ne_zero 0
      have hc1 : (1 : TropPoly (Literal V)).coeff 0 = ofRat 0 := by simp [ofRat_zero]
      simp only [st1, ResLPStep.concl_def] at hf
      rw [List.mem_cons] at hf
      rcases hf with rfl | hf'
      · refine (mem_tropClause_iff (X (v, true) + X (v, false)) 1 0 f_f).2
          ⟨mf, hmf_sup, ?_⟩
        rw [hc1, hmf_eq, tropValRat_ofRat]
        exact hmf_aff.symm
      · rw [List.mem_singleton] at hf'; subst hf'
        refine (mem_tropClause_iff (X (v, true) + X (v, false)) 1 0 f_t).2
          ⟨mt, hmt_sup, ?_⟩
        rw [hc1, hmt_eq, tropValRat_ofRat]
        exact hmt_aff.symm)
    have h1_seq : IsResLPSeq φ (steps ++ [st1]) :=
      isResLPSeq_append_step hseq st1 trivial (fun _ h => by simp [st1, ResLPStep.prems_def] at h)
    have h2_seq : IsResLPSeq φ ((steps ++ [st1]) ++ [st2]) :=
      isResLPSeq_append_step h1_seq st2 trivial (fun p hp => by
        simp only [st2, ResLPStep.prems_def, List.mem_singleton] at hp; subst hp
        exact hasLPClause_append_last steps st1)
    have hbd_f : ∀ g ∈ st1.concl, g.coeff.support.card ≤ bV ∧
        (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧ ratBitSize g.const ≤ bK := by
      intro g hg
      simp only [st1, ResLPStep.concl_def] at hg
      rcases List.mem_cons.1 hg with rfl | hg'
      · refine ⟨(Finset.card_le_card Finsupp.support_single_subset).trans (by simpa using hbV),
          fun u => by classical simp only [Finsupp.single_apply]; split_ifs <;> simp [hbC],
          by change ratBitSize (-1 : ℚ) ≤ bK; rw [hn1_sz]; exact hbK⟩
      · rw [List.mem_singleton] at hg'; subst hg'
        refine ⟨(Finset.card_le_card Finsupp.support_single_subset).trans (by simpa using hbV),
          fun u => by classical simp only [Finsupp.single_apply]; split_ifs <;> simp [hbC],
          by change ratBitSize 0 ≤ bK; rw [h0_sz]; omega⟩
    have hb1 := resLPTraceBounded_append_step hb_steps (s := st1) hbd_f
    have hb2 := resLPTraceBounded_append_step hb1 (s := st2) (fun g hg => by
      simp only [st2, ResLPStep.concl_def, tgt] at hg
      rw [mem_tropClause_iff] at hg
      obtain ⟨u, hu, rfl⟩ := hg
      have hu2 := hsL hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
      have hc1 : (1 : TropPoly (Literal V)).coeff 0 = ofRat 0 := by simp [ofRat_zero]
      rcases hu2 with rfl | rfl
      · rw [hc1, hmt_eq, tropValRat_ofRat, hmt_aff]
        exact hbd_f f_t (by simp [st1, ResLPStep.concl_def, f_t, Finsupp.single_neg])
      · rw [hc1, hmf_eq, tropValRat_ofRat, hmf_aff]
        exact hbd_f f_f (by simp [st1, ResLPStep.concl_def, f_f]))
    refine ⟨[st1, st2], by simpa [List.append_assoc] using h2_seq, fun w hw => ?_, by simp,
      by simpa [List.append_assoc] using hb2⟩
    rw [hsR, Finset.mem_singleton] at hw; subst hw
    simpa [List.append_assoc, st2, ResLPStep.concl_def, tgt] using
      hasLPClause_append_last (steps ++ [st1]) st2
  · -- Case 4: (1, X (v, true) + X (v, false))
    let mt : Literal V →₀ ℕ := Finsupp.single (v, true) 1
    let mf : Literal V →₀ ℕ := Finsupp.single (v, false) 1
    have hne_mt_mf : mt ≠ mf := fun h => by
      have := congrArg (fun x => x (v, true)) h; simp [mt, mf] at this
    have hR_coeff : ∀ m, (X (v, true) + X (v, false) : TropPoly (Literal V)).coeff m =
        if m = mt then ofRat 0 else if m = mf then ofRat 0 else 0 := by
      intro m
      rw [trop_coeff_add]
      change min ((X (v, true) : TropPoly (Literal V)).coeff m)
        ((X (v, false) : TropPoly (Literal V)).coeff m) = _
      simp only [MvPolynomial.X, MvPolynomial.coeff_monomial, ← ofRat_zero]
      have hne_s : Finsupp.single (v, true) (1 : ℕ) ≠ Finsupp.single (v, false) 1 := hne_mt_mf
      rcases eq_or_ne m mt with rfl | hmt
      · have h1 : Finsupp.single (v, true) (1 : ℕ) = mt := rfl
        have h2 : Finsupp.single (v, false) (1 : ℕ) ≠ mt := hne_s.symm
        simp [h1, h2]
      · rcases eq_or_ne m mf with rfl | hmf
        · have h1 : Finsupp.single (v, true) (1 : ℕ) ≠ mf := hne_s
          have h2 : Finsupp.single (v, false) (1 : ℕ) = mf := rfl
          simp [h1, h2, hmt]
        · have h1 : Finsupp.single (v, true) 1 ≠ m := Ne.symm hmt
          have h2 : Finsupp.single (v, false) 1 ≠ m := Ne.symm hmf
          simp [mt, mf, h1, h2, hmt, hmf]
    have hsR : (X (v, true) + X (v, false) : TropPoly (Literal V)).support ⊆ {mt, mf} := by
      intro m hm
      rw [MvPolynomial.mem_support_iff, hR_coeff] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : m = mt
      · exact Or.inl h1
      · by_cases h2 : m = mf
        · exact Or.inr h2
        · simp [h1, h2] at hm
    have hsL : (1 : TropPoly (Literal V)).support = {0} := MvPolynomial.support_one
    let st1 : ResLPStep V := .boolZeroLe v
    let st2 : ResLPStep V := .boolLeOne v
    have hc_t : tropClause 1 (X (v, true) + X (v, false)) mt = st1.concl := by
      rw [tropClause, hsL, Finset.toList_singleton, List.map_singleton]
      simp only [st1, ResLPStep.concl_def, List.singleton_inj]
      have hcw : (X (v, true) + X (v, false) : TropPoly (Literal V)).coeff mt = ofRat 0 := by
        rw [hR_coeff]; simp
      have hcu : (1 : TropPoly (Literal V)).coeff 0 = ofRat 0 := by simp [ofRat_zero]
      rw [hcw, hcu, tropValRat_ofRat]
      simp only [tropMonomSubAff]
      congr 1
      · ext u
        simp [tropMonomToAff_zero, tropMonomToAff_coeff, mt]
        by_cases h : v = u <;> simp [h]
      · simp [tropMonomToAff, mt, Finsupp.sum_single_index]
    have hc_f : tropClause 1 (X (v, true) + X (v, false)) mf = st2.concl := by
      rw [tropClause, hsL, Finset.toList_singleton, List.map_singleton]
      simp only [st2, ResLPStep.concl_def, List.singleton_inj]
      have hcw : (X (v, true) + X (v, false) : TropPoly (Literal V)).coeff mf = ofRat 0 := by
        rw [hR_coeff]; simp [hne_mt_mf.symm]
      have hcu : (1 : TropPoly (Literal V)).coeff 0 = ofRat 0 := by simp [ofRat_zero]
      rw [hcw, hcu, tropValRat_ofRat]
      simp only [tropMonomSubAff]
      congr 1
      · ext u
        simp [tropMonomToAff_zero, tropMonomToAff_coeff, mf]
        by_cases h : v = u <;> simp [h]
      · simp [tropMonomToAff, mf, Finsupp.sum_single_index]
    have h1_seq : IsResLPSeq φ (steps ++ [st1]) :=
      isResLPSeq_append_step hseq st1 trivial (fun _ h => by simp [st1, ResLPStep.prems_def] at h)
    have h2_seq : IsResLPSeq φ ((steps ++ [st1]) ++ [st2]) :=
      isResLPSeq_append_step h1_seq st2 trivial (fun _ h => by simp [st2, ResLPStep.prems_def] at h)
    have hb1 := resLPTraceBounded_append_step hb_steps (s := st1) (fun g hg => by
      simp only [st1, ResLPStep.concl_def] at hg
      rw [List.mem_singleton] at hg; subst hg
      refine ⟨(Finset.card_le_card Finsupp.support_single_subset).trans (by simpa using hbV),
        fun u => by classical simp only [Finsupp.single_apply]; split_ifs <;> simp [hbC],
        by change ratBitSize 0 ≤ bK; rw [h0_sz]; omega⟩)
    have hb2 := resLPTraceBounded_append_step hb1 (s := st2) (fun g hg => by
      simp only [st2, ResLPStep.concl_def] at hg
      rw [List.mem_singleton] at hg; subst hg
      refine ⟨(Finset.card_le_card Finsupp.support_single_subset).trans (by simpa using hbV),
        fun u => by classical simp only [Finsupp.single_apply]; split_ifs <;> simp [hbC],
        by change ratBitSize 1 ≤ bK; rw [h1_sz]; omega⟩)
    refine ⟨[st1, st2], by simpa [List.append_assoc] using h2_seq, fun w hw => ?_, by simp,
      by simpa [List.append_assoc] using hb2⟩
    rcases Finset.mem_insert.1 (hsR hw) with rfl | hw'
    · rw [hc_t]
      have hm1 : HasLPClause ((steps ++ [st1]) ++ [st2]) st1.concl :=
        hasLPClause_mono (hasLPClause_append_last steps st1)
      simpa [List.append_assoc] using hm1
    · rw [Finset.mem_singleton] at hw'; subst hw'
      rw [hc_f]
      simpa [List.append_assoc] using hasLPClause_append_last (steps ++ [st1]) st2


theorem tropMonomSubAff_def {V : Type*} (c₂ : ℚ) (m₂ : Literal V →₀ ℕ)
    (c₁ : ℚ) (m₁ : Literal V →₀ ℕ) :
    tropMonomSubAff c₂ m₂ c₁ m₁ =
      ⟨(tropMonomToAff c₂ m₂).coeff - (tropMonomToAff c₁ m₁).coeff,
       (tropMonomToAff c₂ m₂).const - (tropMonomToAff c₁ m₁).const⟩ := rfl

theorem tropClause_def {V : Type*} (p q : TropPoly (Literal V)) (w : Literal V →₀ ℕ) :
    tropClause p q w = p.support.toList.map fun u =>
      tropMonomSubAff (tropValRat (q.coeff w)) w (tropValRat (p.coeff u)) u := rfl

end MPPCComplexityAndSim

end Papers.lipics_stacs_2025_8
