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

public import Papers.lipics_stacs_2025_8.ResLPBackward
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 23 (Backward Simulation & Bidirectional Equivalence)

Completes **Theorem 23** from Section 6.2 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):

* `isMPPCProof_to_resLP`: simulates every rule of `IsMPPCProof true (bool01Axioms V ∪ cnfToI φ)`
  in `Res(LP)` via `tropClause`, with polynomial step count and polynomial bit-size bounds.
* `resLP_elim_strictSucc`: eliminates a final `strictSucc p q` inequality (`0 ∈ q.support`) down
  to the empty clause `[]` in `O(t^3)` `Res(LP)` steps.
* `theorem23_mpPCR_to_resLP` & `theorem23_mpPCR_res_equiv_resLP`: full backward simulation and
  combined bidirectional polynomial equivalence between `MP-PCR + (⊙RES)` (`{0, 1}`) and `Res(LP)`.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section BackwardSimHelpers

/-- Shift each element `a ∈ todo` by a specific nonnegative constant `shiftFn a ≥ 0`, producing
`done ++ todo.map (fun a => a.add ⟨0, shiftFn a⟩)` in at most `6 * todo.length` steps. -/
theorem resLP_shift_list_map {V : Type*} {φ : CNF V} {steps : List (ResLPStep V)}
    (hseq : IsResLPSeq φ steps) (done todo : LPClause V) (shiftFn : AffForm V → ℚ)
    (hprem : HasLPClause steps (done ++ todo))
    (hnonneg : ∀ a ∈ todo, 0 ≤ shiftFn a)
    {bV bC bK : ℕ} (hbd_steps : ResLPTraceBounded bV bC bK steps)
    (hbd_done : ∀ g ∈ done,
      g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
      ratBitSize g.const ≤ bK)
    (hbd_todo : ∀ g ∈ todo,
      g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
      ratBitSize g.const ≤ bK)
    (hbd_shift : ∀ a ∈ todo,
      ratBitSize (shiftFn a) ≤ bK ∧
      (a.add ⟨0, shiftFn a⟩).coeff.support.card ≤ bV ∧
      (∀ u : V, ((a.add ⟨0, shiftFn a⟩).coeff u).natAbs.size ≤ bC) ∧
      ratBitSize (a.add ⟨0, shiftFn a⟩).const ≤ bK) :
    ∃ ext : List (ResLPStep V),
      IsResLPSeq φ (steps ++ ext) ∧
      HasLPClause (steps ++ ext) (done ++ todo.map fun a => a.add ⟨0, shiftFn a⟩) ∧
      ext.length ≤ 6 * todo.length ∧
      ResLPTraceBounded bV bC bK (steps ++ ext) := by
  have hinv : ∀ (todo : LPClause V) (cur : List (ResLPStep V)) (done : LPClause V),
      IsResLPSeq φ cur →
      HasLPClause cur (done ++ todo) →
      (∀ a ∈ todo, 0 ≤ shiftFn a) →
      ResLPTraceBounded bV bC bK cur →
      (∀ g ∈ done, g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
        ratBitSize g.const ≤ bK) →
      (∀ g ∈ todo, g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
        ratBitSize g.const ≤ bK) →
      (∀ a ∈ todo, ratBitSize (shiftFn a) ≤ bK ∧
        (a.add ⟨0, shiftFn a⟩).coeff.support.card ≤ bV ∧
        (∀ u : V, ((a.add ⟨0, shiftFn a⟩).coeff u).natAbs.size ≤ bC) ∧
        ratBitSize (a.add ⟨0, shiftFn a⟩).const ≤ bK) →
      ∃ ext : List (ResLPStep V),
        IsResLPSeq φ (cur ++ ext) ∧
        HasLPClause (cur ++ ext) (done ++ todo.map fun a => a.add ⟨0, shiftFn a⟩) ∧
        ext.length ≤ 6 * todo.length ∧
        ResLPTraceBounded bV bC bK (cur ++ ext) := by
    intro todo
    induction todo with
    | nil =>
      intro cur done hc_seq hc_prem _ hc_bd _ _ _
      exact ⟨[], by simpa using hc_seq, by simpa using hc_prem, by simp, by simpa using hc_bd⟩
    | cons a rest ih =>
      intro cur done hc_seq hc_prem hc_nn hc_bd hc_done hc_todo hc_sh
      obtain ⟨hbc, hbv, hbu, hbk⟩ := hc_sh a List.mem_cons_self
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
        resLP_shift_nonneg hs_w hm_w (shiftFn a) (hc_nn a List.mem_cons_self) hbd_w hbc
          hbd_dr ⟨hbv, hbu, hbk⟩
      let done' := done ++ [a.add ⟨0, shiftFn a⟩]
      let w2 : ResLPStep V :=
        .weaken ((a.add ⟨0, shiftFn a⟩) :: (done ++ rest)) (done' ++ rest) (fun x hx => by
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
        · rw [List.mem_singleton] at hg2; subst hg2; exact ⟨hbv, hbu, hbk⟩
      have hbd_w2 : ResLPTraceBounded bV bC bK ((cur ++ [w] ++ ext1) ++ [w2]) :=
        resLPTraceBounded_append_step (by simpa [List.append_assoc] using hb1) (s := w2)
          (fun g hg => by
            simp only [w2, ResLPStep.concl_def] at hg
            rcases List.mem_append.1 hg with hg1 | hg2
            · exact hbd_done' g hg1
            · exact hc_todo g (List.mem_cons_of_mem _ hg2))
      obtain ⟨ext2, hs2, hm2, hl2, hb2⟩ :=
        ih ((cur ++ [w] ++ ext1) ++ [w2]) done' hs_w2 hm_w2
          (fun x hx => hc_nn x (List.mem_cons_of_mem _ hx))
          hbd_w2 hbd_done' (fun g hg => hc_todo g (List.mem_cons_of_mem _ hg))
          (fun x hx => hc_sh x (List.mem_cons_of_mem _ hx))
      let ext := [w] ++ ext1 ++ [w2] ++ ext2
      have hext_eq : cur ++ ext = ((cur ++ [w] ++ ext1) ++ [w2]) ++ ext2 := by
        simp [ext, List.append_assoc]
      have hlist_eq : done' ++ rest.map (fun x => x.add ⟨0, shiftFn x⟩) =
          done ++ (a :: rest).map (fun x => x.add ⟨0, shiftFn x⟩) := by
        simp [done', List.append_assoc]
      refine ⟨ext, by rw [hext_eq]; exact hs2, ?_, ?_, by rw [hext_eq]; exact hb2⟩
      · rw [hext_eq, ← hlist_eq]; exact hm2
      · simp only [ext, List.length_append, List.length_cons, List.length_nil]
        omega
  exact hinv todo steps done hseq hprem hnonneg hbd_steps hbd_done hbd_todo hbd_shift

/-- Loop over a list `todo` of keys while preserving an invariant predicate over derived
clauses and appending steps within budget. -/
private theorem trop_add_support_left {V : Type*} {p q : TropPoly (Literal V)}
    {m : Literal V →₀ ℕ} (hm : m ∈ p.support) : m ∈ (p + q).support := by
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  intro h0
  rw [trop_coeff_add] at h0
  change min (p.coeff m) (q.coeff m) = 0 at h0
  rcases min_eq_iff.1 h0 with ⟨hp0, _⟩ | ⟨hq0, hqp⟩
  · exact hm hp0
  · exact hm (le_antisymm (MinTropical.le_zero _) (hq0 ▸ hqp))

private theorem trop_add_support_right {V : Type*} {p q : TropPoly (Literal V)}
    {m : Literal V →₀ ℕ} (hm : m ∈ q.support) : m ∈ (p + q).support := by
  rw [add_comm]
  exact trop_add_support_left hm

private theorem trop_coeff_add_le_left {V : Type*} (p q : TropPoly (Literal V))
    (m : Literal V →₀ ℕ) : (p + q).coeff m ≤ p.coeff m := by
  rw [trop_coeff_add]; exact min_le_left _ _

private theorem trop_coeff_add_le_right {V : Type*} (p q : TropPoly (Literal V))
    (m : Literal V →₀ ℕ) : (p + q).coeff m ≤ q.coeff m := by
  rw [trop_coeff_add]; exact min_le_right _ _

private theorem trop_mul_support_decompose {V : Type*} (t : TropTerm (Literal V))
    {q₀ : ℚ} (hq₀ : t.coeff = (q₀ : WithTop ℚ))
    (p : TropPoly (Literal V)) {w : Literal V →₀ ℕ} (hw : w ∈ (t.toPoly * p).support) :
    ∃ w' ∈ p.support, w = t.monom + w' ∧
      (t.toPoly * p).coeff w = ofRat q₀ * p.coeff w' := by
  have ht_trop : MinTropical.trop t.coeff = ofRat q₀ := by rw [hq₀, ofRat_def]
  have hcoeff := t.coeff_toPoly_mul' p w
  by_cases hle : t.monom ≤ w
  · simp only [hle, ↓reduceIte, ht_trop] at hcoeff
    refine ⟨w - t.monom, ?_, (add_tsub_cancel_of_le hle).symm, hcoeff⟩
    rw [MvPolynomial.mem_support_iff]
    intro hz
    rw [hz, mul_zero] at hcoeff
    exact (MvPolynomial.mem_support_iff.1 hw) hcoeff
  · simp only [hle, ↓reduceIte] at hcoeff
    exact absurd hcoeff (MvPolynomial.mem_support_iff.1 hw)

private theorem trop_mul_support_mem {V : Type*} (t : TropTerm (Literal V))
    {q₀ : ℚ} (hq₀ : t.coeff = (q₀ : WithTop ℚ))
    (p : TropPoly (Literal V)) {u : Literal V →₀ ℕ} (hu : u ∈ p.support) :
    t.monom + u ∈ (t.toPoly * p).support ∧
      (t.toPoly * p).coeff (t.monom + u) = ofRat q₀ * p.coeff u := by
  have ht_trop : MinTropical.trop t.coeff = ofRat q₀ := by rw [hq₀, ofRat_def]
  have hcoeff : (t.toPoly * p).coeff (t.monom + u) = ofRat q₀ * p.coeff u := by
    rw [t.coeff_toPoly_mul, ht_trop]
  refine ⟨?_, hcoeff⟩
  rw [MvPolynomial.mem_support_iff, hcoeff]
  have hpu : p.coeff u ≠ 0 := MvPolynomial.mem_support_iff.1 hu
  obtain ⟨r, hr⟩ := eq_ofRat_of_ne_zero hpu
  rw [hr, ← ofRat_add]
  exact ofRat_ne_zero _

private theorem tropValRat_ofRat_mul {q : ℚ} {c : TropVal} (hc : c ≠ 0) :
    tropValRat (ofRat q * c) = q + tropValRat c := by
  obtain ⟨r, rfl⟩ := eq_ofRat_of_ne_zero hc
  rw [← ofRat_add, tropValRat_ofRat, tropValRat_ofRat]

private theorem derive_all_w_loop {V : Type*} {φ : CNF V}
    {I : TropIneq (Literal V)} {bV bC bK stepPerW : ℕ}
    {cur0 : List (ResLPStep V)}
    (hstep : ∀ (cur : List (ResLPStep V)) (w : Literal V →₀ ℕ),
      w ∈ I.2.support → IsResLPSeq φ cur → ResLPTraceBounded bV bC bK cur →
      (∀ Γ : LPClause V, HasLPClause cur0 Γ → HasLPClause cur Γ) →
      ∃ ext : List (ResLPStep V),
        IsResLPSeq φ (cur ++ ext) ∧
        HasLPClause (cur ++ ext) (tropClause I.1 I.2 w) ∧
        ext.length ≤ stepPerW ∧
        ResLPTraceBounded bV bC bK (cur ++ ext))
    (hs0 : IsResLPSeq φ cur0)
    (hb0 : ResLPTraceBounded bV bC bK cur0)
    (ws : List (Literal V →₀ ℕ)) (hws : ∀ w ∈ ws, w ∈ I.2.support) :
    ∃ ext : List (ResLPStep V),
      IsResLPSeq φ (cur0 ++ ext) ∧
      (∀ w ∈ ws, HasLPClause (cur0 ++ ext) (tropClause I.1 I.2 w)) ∧
      ext.length ≤ ws.length * stepPerW ∧
      ResLPTraceBounded bV bC bK (cur0 ++ ext) := by
  have hinv : ∀ (todo : List (Literal V →₀ ℕ)) (cur : List (ResLPStep V)),
      IsResLPSeq φ cur → ResLPTraceBounded bV bC bK cur →
      (∀ Γ : LPClause V, HasLPClause cur0 Γ → HasLPClause cur Γ) →
      (∀ w ∈ todo, w ∈ I.2.support) →
      ∃ ext : List (ResLPStep V),
        IsResLPSeq φ (cur ++ ext) ∧
        (∀ w ∈ todo, HasLPClause (cur ++ ext) (tropClause I.1 I.2 w)) ∧
        ext.length ≤ todo.length * stepPerW ∧
        ResLPTraceBounded bV bC bK (cur ++ ext) := by
    intro todo
    induction todo with
    | nil =>
      intro cur hs hb _ _
      exact ⟨[], by simpa using hs, fun _ h => by simp at h, by simp, by simpa using hb⟩
    | cons w rest ih =>
      intro cur hs hb hext htd
      obtain ⟨ext1, hs1, hm1, hl1, hb1⟩ :=
        hstep cur w (htd w List.mem_cons_self) hs hb hext
      have hext1 : ∀ Γ : LPClause V, HasLPClause cur0 Γ → HasLPClause (cur ++ ext1) Γ :=
        fun Γ hΓ => hasLPClause_mono (hext Γ hΓ)
      obtain ⟨ext2, hs2, hm2, hl2, hb2⟩ :=
        ih (cur ++ ext1) hs1 hb1 hext1 (fun u hu => htd u (List.mem_cons_of_mem _ hu))
      refine ⟨ext1 ++ ext2, by simpa [List.append_assoc] using hs2, fun u hu => ?_, ?_,
        by simpa [List.append_assoc] using hb2⟩
      · rcases List.mem_cons.1 hu with rfl | hu'
        · simpa [List.append_assoc] using hasLPClause_mono hm1
        · simpa [List.append_assoc] using hm2 u hu'
      · simp only [List.length_append, List.length_cons, Nat.succ_mul]
        omega
  exact hinv ws cur0 hs0 hb0 (fun _ h => h) hws

end BackwardSimHelpers

section MPPCProofSimulation

/-- Core simulation invariant for `IsMPPCProof true (bool01Axioms V ∪ cnfToI φ) ls`:
derives `tropClause I.1 I.2 w` for every `I ∈ ls` and `w ∈ I.2.support` in `Res(LP)` with
polynomial step count and bit-size bounds. -/
private theorem isMPPCProof_to_resLP_core {V : Type*} {φ : CNF V}
    {ls : List (TropIneq (Literal V))}
    (hprf : IsMPPCProof true (bool01Axioms V ∪ cnfToI φ) ls)
    {bT bV_in bC_in bD_in : ℕ} (hbC_pos : 1 ≤ bC_in) (hbD_pos : 1 ≤ bD_in)
    (ht : ∀ I ∈ ls, I.1.support.card ≤ bT ∧ I.2.support.card ≤ bT)
    (hv : ∀ I ∈ ls,
      (@Finset.biUnion _ _ (Classical.decEq V) I.1.support
        (fun m => @Finset.image _ _ (Classical.decEq V) Prod.fst m.support)).card ≤ bV_in ∧
      (@Finset.biUnion _ _ (Classical.decEq V) I.2.support
        (fun m => @Finset.image _ _ (Classical.decEq V) Prod.fst m.support)).card ≤ bV_in)
    (hbd : mppcTraceBounded bC_in bD_in ls) :
    ∃ steps : List (ResLPStep V),
      IsResLPSeq φ steps ∧
      (∀ I ∈ ls, ∀ w ∈ I.2.support, HasLPClause steps (tropClause I.1 I.2 w)) ∧
      steps.length ≤ ls.length * (12 * (bT + 1) ^ 3 + 10 * (bT + 1) + 10) ∧
      ResLPTraceBounded (2 * bV_in + 1) (bD_in + 4)
        (40 * (bC_in + bD_in + bV_in.size + 6)) steps := by
  classical
  let bV : ℕ := 2 * bV_in + 1
  let bC : ℕ := bD_in + 4
  let bK : ℕ := 40 * (bC_in + bD_in + bV_in.size + 6)
  let perIneq : ℕ := 12 * (bT + 1) ^ 3 + 10 * (bT + 1) + 10
  have hbV1 : 1 ≤ bV := by omega
  have hbC1 : 1 ≤ bC := by omega
  have hbK2 : 2 ≤ bK := by omega
  have h0_sz : ratBitSize (0 : ℚ) = 1 := by decide
  have h1_sz : ratBitSize (1 : ℚ) = 2 := by decide
  have helem : ∀ I ∈ ls, ∀ w ∈ I.2.support, ∀ f ∈ tropClause I.1 I.2 w,
      f.coeff.support.card ≤ bV ∧ (∀ u : V, (f.coeff u).natAbs.size ≤ bC) ∧
      ratBitSize f.const ≤ bK := by
    intro I hI w hw f hf
    have hbdI := hbd I hI
    have hvI := hv I hI
    have hb := tropClause_elem_bounds hbdI.1 hbdI.2.1 hbdI.2.2.1 hbdI.2.2.2 hvI.1 hvI.2 hw f hf
    exact ⟨hb.1.trans (by omega), fun u => (hb.2.1 u).trans (by omega), hb.2.2.trans (by omega)⟩
  induction hprf with
  | nil =>
    exact ⟨[], trivial, fun _ h => by simp at h, by simp, resLPTraceBounded_nil bV bC bK⟩
  | @ax ls' h I hI ih =>
    obtain ⟨steps, hseq, hhas, hlen, htr⟩ := ih
      (fun J hJ => ht J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hv J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hbd J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => helem J (List.mem_cons_of_mem _ hJ))
    rcases hI with hbool | hcnf
    · obtain ⟨ext, hseq', hhas', hlen', htr'⟩ :=
        bool01_ax_derivation hseq htr hbV1 hbC1 hbK2 hbool
      refine ⟨steps ++ ext, hseq', fun J hJ w hw => ?_, ?_, htr'⟩
      · rcases List.mem_cons.1 hJ with rfl | hJ'
        · exact hhas' w hw
        · exact hasLPClause_mono (hhas J hJ' w hw)
      · simp only [List.length_append, List.length_cons]
        rw [Nat.succ_mul]
        have : ext.length ≤ perIneq := by dsimp only [perIneq]; omega
        omega
    · obtain ⟨c, hc, rfl⟩ := hcnf
      let st : ResLPStep V := .init c
      let mc : Literal V →₀ ℕ := (c.map fun l => Finsupp.single l 1).sum
      have hcI2 : (clauseToI c).2 = monomial mc (1 : TropVal) := by
        simp only [clauseToI_def]
        exact litAff_add_monomSub_eq c
      have hsI2 : (clauseToI c).2.support = {mc} := by
        rw [hcI2, MvPolynomial.support_monomial]; simp
      have hcI1 : (clauseToI c).1 = monomial 0 (ofRat 1) := by
        simp only [clauseToI_def]; exact MvPolynomial.C_apply
      have hsI1 : (clauseToI c).1.support = {0} := by
        rw [hcI1, MvPolynomial.support_monomial]; simp [ofRat_ne_zero 1]
      have hconcl : tropClause (clauseToI c).1 (clauseToI c).2 mc = st.concl := by
        rw [tropClause_def, hsI1, Finset.toList_singleton, List.map_singleton]
        simp only [st, ResLPStep.concl_def]
        rw [List.singleton_inj]
        have hcw : (clauseToI c).2.coeff mc = ofRat 0 := by
          rw [hcI2, MvPolynomial.coeff_monomial]; simp
        have hcu : (clauseToI c).1.coeff 0 = ofRat 1 := by
          simp only [clauseToI_def]; simp
        rw [hcw, hcu, tropValRat_ofRat, tropValRat_ofRat]
        exact (clauseToAff_eq_tropMonomSubAff c).symm
      have hs' := isResLPSeq_append_step hseq st hc (fun _ h => by simp [st,
        ResLPStep.prems_def] at h)
      have hm_mc : mc ∈ (clauseToI c).2.support := by rw [hsI2]; exact Finset.mem_singleton_self _
      have hb' := resLPTraceBounded_append_step htr (s := st) (fun f hf => by
        rw [← hconcl] at hf
        exact helem (clauseToI c) List.mem_cons_self mc hm_mc f hf)
      refine ⟨steps ++ [st], hs', fun J hJ w hw => ?_, ?_, hb'⟩
      · rcases List.mem_cons.1 hJ with rfl | hJ'
        · rw [hsI2, Finset.mem_singleton] at hw; subst hw
          rw [hconcl]; exact hasLPClause_append_last steps st
        · exact hasLPClause_mono (hhas J hJ' w hw)
      · simp only [List.length_append, List.length_cons, List.length_nil]
        rw [Nat.succ_mul]
        have h1_le : 1 ≤ perIneq := by dsimp only [perIneq]; omega
        omega
  | @zero_le_zero ls' h ih =>
    obtain ⟨steps, hseq, hhas, hlen, htr⟩ := ih
      (fun J hJ => ht J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hv J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hbd J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => helem J (List.mem_cons_of_mem _ hJ))
    let st : ResLPStep V := .constNonneg 0 le_rfl
    have hs1 : (1 : TropPoly (Literal V)).support = {0} := MvPolynomial.support_one
    have hconcl : tropClause (1 : TropPoly (Literal V)) 1 0 = st.concl := by
      rw [tropClause_def, hs1, Finset.toList_singleton, List.map_singleton]
      simp only [st, ResLPStep.concl_def]
      rw [List.singleton_inj]
      have hc1 : (1 : TropPoly (Literal V)).coeff 0 = ofRat 0 := by simp [ofRat_zero]
      rw [hc1, tropValRat_ofRat]
      exact (tropMonomSubAff_self 0 0 0).trans (by simp)
    have hs' := isResLPSeq_append_step hseq st trivial
      (fun _ h => by simp [st, ResLPStep.prems_def] at h)
    have hb' := resLPTraceBounded_append_step htr (s := st) (fun f hf => by
      simp only [st, ResLPStep.concl_def] at hf
      rw [List.mem_singleton] at hf; subst hf
      exact ⟨by simp, fun _ => by simp, by change ratBitSize 0 ≤ bK; rw [h0_sz]; omega⟩)
    refine ⟨steps ++ [st], hs', fun J hJ w hw => ?_, ?_, hb'⟩
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · rw [hs1, Finset.mem_singleton] at hw; subst hw
        rw [hconcl]; exact hasLPClause_append_last steps st
      · exact hasLPClause_mono (hhas J hJ' w hw)
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [Nat.succ_mul]
      have h1_le : 1 ≤ perIneq := by dsimp only [perIneq]; omega
      omega
  | @weak ls' h p ih =>
    obtain ⟨steps, hseq, hhas, hlen, htr⟩ := ih
      (fun J hJ => ht J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hv J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hbd J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => helem J (List.mem_cons_of_mem _ hJ))
    refine ⟨steps, hseq, fun J hJ w hw => ?_, ?_, htr⟩
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · simp at hw
      · exact hhas J hJ' w hw
    · simp only [List.length_cons]; rw [Nat.succ_mul]; omega
  | @add ls' I₁ I₂ h h₁ h₂ ih =>
    obtain ⟨steps, hseq, hhas, hlen, htr⟩ := ih
      (fun J hJ => ht J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hv J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hbd J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => helem J (List.mem_cons_of_mem _ hJ))
    let J0 : TropIneq (Literal V) := (I₁.1 + I₂.1, I₁.2 + I₂.2)
    have hJ0 : J0 ∈ J0 :: ls' := List.mem_cons_self
    have hI₁ : I₁ ∈ J0 :: ls' := List.mem_cons_of_mem _ h₁
    have hI₂ : I₂ ∈ J0 :: ls' := List.mem_cons_of_mem _ h₂
    have hstep_w : ∀ (cur : List (ResLPStep V)) (w : Literal V →₀ ℕ),
        w ∈ J0.2.support → IsResLPSeq φ cur → ResLPTraceBounded bV bC bK cur →
        (∀ Γ : LPClause V, HasLPClause steps Γ → HasLPClause cur Γ) →
        ∃ ext : List (ResLPStep V),
          IsResLPSeq φ (cur ++ ext) ∧
          HasLPClause (cur ++ ext) (tropClause J0.1 J0.2 w) ∧
          ext.length ≤ 6 * bT + 1 ∧
          ResLPTraceBounded bV bC bK (cur ++ ext) := by
      intro cur w hw hcur_seq hcur_bd hext
      have hbranch : ∀ (K : TropIneq (Literal V)) (hK : K ∈ J0 :: ls')
          (hwK : w ∈ K.2.support),
          (K.2.coeff w = J0.2.coeff w) →
          (∀ u ∈ K.1.support, u ∈ J0.1.support ∧ J0.1.coeff u ≤ K.1.coeff u) →
          HasLPClause cur (tropClause K.1 K.2 w) →
          ∃ ext : List (ResLPStep V),
            IsResLPSeq φ (cur ++ ext) ∧
            HasLPClause (cur ++ ext) (tropClause J0.1 J0.2 w) ∧
            ext.length ≤ 6 * bT + 1 ∧
            ResLPTraceBounded bV bC bK (cur ++ ext) := by
        intro K hK hwK hcw_eq hsubK hhasK
        let gOld : (Literal V →₀ ℕ) → AffForm V := fun u =>
          tropMonomSubAff (tropValRat (K.2.coeff w)) w (tropValRat (K.1.coeff u)) u
        let shiftFn : AffForm V → ℚ := fun a =>
          if hEx : ∃ u ∈ K.1.support, a = gOld u then
            let u := hEx.choose
            tropValRat (K.1.coeff u) - tropValRat (J0.1.coeff u)
          else 0
        have hnn : ∀ a ∈ tropClause K.1 K.2 w, 0 ≤ shiftFn a := by
          intro a ha
          have hEx : ∃ u ∈ K.1.support, a = gOld u := (mem_tropClause_iff K.1 K.2 w a).1 ha
          dsimp only [shiftFn]
          rw [dite_eq_left_of_eq_true (eq_true hEx)]
          let u := hEx.choose
          have hu : u ∈ K.1.support := hEx.choose_spec.1
          have hJ_mem := (hsubK u hu).1
          have hJ_le := (hsubK u hu).2
          have hcuK := poly_coeff_rat_bound (hbd K hK).1 (hbd K hK).2.2.1 hu
          have hcuJ := poly_coeff_rat_bound (hbd J0 hJ0).1 (hbd J0 hJ0).2.2.1 hJ_mem
          have hle_rat : tropValRat (J0.1.coeff u) ≤ tropValRat (K.1.coeff u) := by
            rw [← ofRat_le_ofRat, ← hcuJ.1, ← hcuK.1]
            exact hJ_le
          change 0 ≤ tropValRat (K.1.coeff u) - tropValRat (J0.1.coeff u)
          linarith
        have hmem_tgt : ∀ a ∈ tropClause K.1 K.2 w,
            a.add ⟨0, shiftFn a⟩ ∈ tropClause J0.1 J0.2 w := by
          intro a ha
          have hEx : ∃ u ∈ K.1.support, a = gOld u := (mem_tropClause_iff K.1 K.2 w a).1 ha
          dsimp only [shiftFn]
          rw [dite_eq_left_of_eq_true (eq_true hEx)]
          let u := hEx.choose
          have hu : u ∈ K.1.support := hEx.choose_spec.1
          have hau : a = gOld u := hEx.choose_spec.2
          change a.add ⟨0, tropValRat (K.1.coeff u) - tropValRat (J0.1.coeff u)⟩ ∈
            tropClause J0.1 J0.2 w
          rw [hau]
          have hsh := tropMonomSubAff_shift_const (tropValRat (K.2.coeff w))
            (tropValRat (K.1.coeff u)) (tropValRat (K.1.coeff u) - tropValRat (J0.1.coeff u)) w u
          have heq_const : tropValRat (K.1.coeff u) -
              (tropValRat (K.1.coeff u) - tropValRat (J0.1.coeff u)) =
              tropValRat (J0.1.coeff u) := by ring
          dsimp only [gOld]
          rw [hsh, heq_const, hcw_eq]
          exact (mem_tropClause_iff J0.1 J0.2 w _).2 ⟨u, (hsubK u hu).1, rfl⟩
        have hbd_sh : ∀ a ∈ tropClause K.1 K.2 w,
            ratBitSize (shiftFn a) ≤ bK ∧
            (a.add ⟨0, shiftFn a⟩).coeff.support.card ≤ bV ∧
            (∀ v : V, ((a.add ⟨0, shiftFn a⟩).coeff v).natAbs.size ≤ bC) ∧
            ratBitSize (a.add ⟨0, shiftFn a⟩).const ≤ bK := by
          intro a ha
          have hEx : ∃ u ∈ K.1.support, a = gOld u := (mem_tropClause_iff K.1 K.2 w a).1 ha
          have htgt := hmem_tgt a ha
          have hb_tgt := helem J0 hJ0 w hw _ htgt
          refine ⟨?_, hb_tgt.1, hb_tgt.2.1, hb_tgt.2.2⟩
          dsimp only [shiftFn]
          rw [dite_eq_left_of_eq_true (eq_true hEx)]
          let u := hEx.choose
          have hu : u ∈ K.1.support := hEx.choose_spec.1
          have hcuK := poly_coeff_rat_bound (hbd K hK).1 (hbd K hK).2.2.1 hu
          have hcuJ := poly_coeff_rat_bound (hbd J0 hJ0).1 (hbd J0 hJ0).2.2.1 (hsubK u hu).1
          change ratBitSize (tropValRat (K.1.coeff u) - tropValRat (J0.1.coeff u)) ≤ bK
          exact (ratBitSize_sub_le _ _).trans (by dsimp only [bK]; omega)
        obtain ⟨ext1, hs1, hm1, hl1, hb1⟩ := resLP_shift_list_map hcur_seq []
          (tropClause K.1 K.2 w) shiftFn (by simpa using hhasK) hnn hcur_bd
          (fun _ h => by simp at h) (fun f hf => helem K hK w hwK f hf) hbd_sh
        let out := (tropClause K.1 K.2 w).map fun a => a.add ⟨0, shiftFn a⟩
        let wf : ResLPStep V := .weaken out (tropClause J0.1 J0.2 w) (fun f hf => by
          rw [List.mem_map] at hf
          obtain ⟨a, ha, rfl⟩ := hf
          exact hmem_tgt a ha)
        have hs2 := isResLPSeq_append_step hs1 wf trivial (fun p hp => by
          simp only [wf, ResLPStep.prems_def, List.mem_singleton] at hp; subst hp
          simpa [out] using hm1)
        have hb2 := resLPTraceBounded_append_step hb1 (s := wf) (fun f hf => by
          simp only [wf, ResLPStep.concl_def] at hf
          exact helem J0 hJ0 w hw f hf)
        have hlen_tc : (tropClause K.1 K.2 w).length ≤ bT := by
          simp only [tropClause_def]
          rw [List.length_map, Finset.length_toList]
          exact (ht K hK).1
        refine ⟨ext1 ++ [wf], by simpa [List.append_assoc] using hs2, ?_, ?_,
          by simpa [List.append_assoc] using hb2⟩
        · simpa [List.append_assoc, wf, ResLPStep.concl_def] using
            hasLPClause_append_last (cur ++ ext1) wf
        · simp only [List.length_append, List.length_singleton]
          omega
      rcases le_total (I₁.2.coeff w) (I₂.2.coeff w) with hle | hle
      · have hcw : I₁.2.coeff w = J0.2.coeff w := by
          dsimp only [J0]; rw [trop_coeff_add]; exact (min_eq_left hle).symm
        have hw1 : w ∈ I₁.2.support := by
          rw [MvPolynomial.mem_support_iff] at hw ⊢; rw [← hcw] at hw; exact hw
        exact hbranch I₁ hI₁ hw1 hcw
          (fun u hu => ⟨trop_add_support_left hu, trop_coeff_add_le_left _ _ _⟩)
          (hext _ (hhas I₁ h₁ w hw1))
      · have hcw : I₂.2.coeff w = J0.2.coeff w := by
          dsimp only [J0]; rw [trop_coeff_add]; exact (min_eq_right hle).symm
        have hw2 : w ∈ I₂.2.support := by
          rw [MvPolynomial.mem_support_iff] at hw ⊢; rw [← hcw] at hw; exact hw
        exact hbranch I₂ hI₂ hw2 hcw
          (fun u hu => ⟨trop_add_support_right hu, trop_coeff_add_le_right _ _ _⟩)
          (hext _ (hhas I₂ h₂ w hw2))
    obtain ⟨ext, hs', hhas_ws, hlen', hb'⟩ :=
      derive_all_w_loop hstep_w hseq htr J0.2.support.toList fun w hw => Finset.mem_toList.1 hw
    refine ⟨steps ++ ext, hs', fun J hJ w hw => ?_, ?_, hb'⟩
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · exact hhas_ws w (Finset.mem_toList.2 hw)
      · exact hasLPClause_mono (hhas J hJ' w hw)
    · have hwl : J0.2.support.toList.length ≤ bT := by
        rw [Finset.length_toList]; exact (ht J0 hJ0).2
      have hex_le : ext.length ≤ bT * (6 * bT + 1) :=
        hlen'.trans (Nat.mul_le_mul_right _ hwl)
      have hmul_le : bT * (6 * bT + 1) ≤ perIneq := by
        dsimp only [perIneq]
        nlinarith [sq_nonneg (bT : ℤ)]
      simp only [List.length_append, List.length_cons]
      rw [Nat.succ_mul]; omega
  | @mulTerm ls' I₀ h t hI₀ ih =>
    obtain ⟨steps, hseq, hhas, hlen, htr⟩ := ih
      (fun J hJ => ht J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hv J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hbd J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => helem J (List.mem_cons_of_mem _ hJ))
    let J0 : TropIneq (Literal V) := (t.toPoly * I₀.1, t.toPoly * I₀.2)
    have hJ0 : J0 ∈ J0 :: ls' := List.mem_cons_self
    have hI0 : I₀ ∈ J0 :: ls' := List.mem_cons_of_mem _ hI₀
    rcases eq_or_ne t.coeff ⊤ with htop | hntop
    · refine ⟨steps, hseq, fun J hJ w hw => ?_, ?_, htr⟩
      · rcases List.mem_cons.1 hJ with rfl | hJ'
        · have hz : (t.toPoly * I₀.2) = 0 := by
            have : t.toPoly = 0 := by rw [TropTerm.toPoly_def, htop]; simp
            rw [this, zero_mul]
          rw [hz] at hw; simp at hw
        · exact hhas J hJ' w hw
      · simp only [List.length_cons]; rw [Nat.succ_mul]; omega
    · obtain ⟨q₀, hq₀⟩ := WithTop.ne_top_iff_exists.1 hntop
      have hstep_w : ∀ (cur : List (ResLPStep V)) (w : Literal V →₀ ℕ),
          w ∈ J0.2.support → IsResLPSeq φ cur → ResLPTraceBounded bV bC bK cur →
          (∀ Γ : LPClause V, HasLPClause steps Γ → HasLPClause cur Γ) →
          ∃ ext : List (ResLPStep V),
            IsResLPSeq φ (cur ++ ext) ∧
            HasLPClause (cur ++ ext) (tropClause J0.1 J0.2 w) ∧
            ext.length ≤ 1 ∧
            ResLPTraceBounded bV bC bK (cur ++ ext) := by
        intro cur w hw hcur_seq hcur_bd hext
        obtain ⟨w', hw', hw_eq, hcw_eq⟩ := trop_mul_support_decompose t hq₀.symm I₀.2 hw
        have hsub : ∀ f ∈ tropClause I₀.1 I₀.2 w', f ∈ tropClause J0.1 J0.2 w := by
          intro f hf
          rw [mem_tropClause_iff] at hf
          obtain ⟨u', hu', rfl⟩ := hf
          obtain ⟨hu_mem, hcu_eq⟩ := trop_mul_support_mem t hq₀.symm I₀.1 hu'
          have hpw' : I₀.2.coeff w' ≠ 0 := MvPolynomial.mem_support_iff.1 hw'
          have hpu' : I₀.1.coeff u' ≠ 0 := MvPolynomial.mem_support_iff.1 hu'
          have hrw : tropValRat (J0.2.coeff w) = q₀ + tropValRat (I₀.2.coeff w') := by
            dsimp only [J0]; rw [hcw_eq, tropValRat_ofRat_mul hpw']
          have hru : tropValRat (J0.1.coeff (t.monom + u')) = q₀ + tropValRat (I₀.1.coeff u') := by
            dsimp only [J0]; rw [hcu_eq, tropValRat_ofRat_mul hpu']
          rw [← tropMonomSubAff_mul_shift q₀ (tropValRat (I₀.2.coeff w'))
            (tropValRat (I₀.1.coeff u')) t.monom w' u', ← hrw, ← hru, ← hw_eq]
          exact (mem_tropClause_iff J0.1 J0.2 w _).2 ⟨t.monom + u', hu_mem, rfl⟩
        let wf : ResLPStep V := .weaken (tropClause I₀.1 I₀.2 w') (tropClause J0.1 J0.2 w) hsub
        have hs' := isResLPSeq_append_step hcur_seq wf trivial (fun p hp => by
          simp only [wf, ResLPStep.prems_def, List.mem_singleton] at hp; subst hp
          exact hext _ (hhas I₀ hI₀ w' hw'))
        have hb' := resLPTraceBounded_append_step hcur_bd (s := wf) (fun f hf => by
          simp only [wf, ResLPStep.concl_def] at hf
          exact helem J0 hJ0 w hw f hf)
        exact ⟨[wf], hs', hasLPClause_append_last cur wf, by simp, hb'⟩
      obtain ⟨ext, hs', hhas_ws, hlen', hb'⟩ :=
        derive_all_w_loop hstep_w hseq htr J0.2.support.toList fun w hw => Finset.mem_toList.1 hw
      refine ⟨steps ++ ext, hs', fun J hJ w hw => ?_, ?_, hb'⟩
      · rcases List.mem_cons.1 hJ with rfl | hJ'
        · exact hhas_ws w (Finset.mem_toList.2 hw)
        · exact hasLPClause_mono (hhas J hJ' w hw)
      · have hwl : J0.2.support.toList.length ≤ bT := by
          rw [Finset.length_toList]; exact (ht J0 hJ0).2
        have hex_le : ext.length ≤ bT * 1 := hlen'.trans (Nat.mul_le_mul_right 1 hwl)
        have hmul_le : bT * 1 ≤ perIneq := by dsimp only [perIneq]; omega
        simp only [List.length_append, List.length_cons]
        rw [Nat.succ_mul]; omega
  | @trans ls' p q r h h₁ h₂ ih =>
    obtain ⟨steps, hseq, hhas, hlen, htr⟩ := ih
      (fun J hJ => ht J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hv J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hbd J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => helem J (List.mem_cons_of_mem _ hJ))
    let J0 : TropIneq (Literal V) := (p, r)
    have hJ0 : J0 ∈ J0 :: ls' := List.mem_cons_self
    have hI1 : (p, q) ∈ J0 :: ls' := List.mem_cons_of_mem _ h₁
    have hI2 : (q, r) ∈ J0 :: ls' := List.mem_cons_of_mem _ h₂
    have hstep_w : ∀ (cur : List (ResLPStep V)) (w : Literal V →₀ ℕ),
        w ∈ J0.2.support → IsResLPSeq φ cur → ResLPTraceBounded bV bC bK cur →
        (∀ Γ : LPClause V, HasLPClause steps Γ → HasLPClause cur Γ) →
        ∃ ext : List (ResLPStep V),
          IsResLPSeq φ (cur ++ ext) ∧
          HasLPClause (cur ++ ext) (tropClause J0.1 J0.2 w) ∧
          ext.length ≤ bT * (3 * bT + 3) + 1 ∧
          ResLPTraceBounded bV bC bK (cur ++ ext) := by
      intro cur w hw hcur_seq hcur_bd hext
      let P_r := tropClause p r w
      let g_u : (Literal V →₀ ℕ) → AffForm V := fun u =>
        tropMonomSubAff (tropValRat (r.coeff w)) w (tropValRat (q.coeff u)) u
      let w0 : ResLPStep V := .weaken (tropClause q r w)
        (q.support.toList.map g_u ++ P_r) (fun f hf => by
          rw [mem_tropClause_iff] at hf
          obtain ⟨u, hu, rfl⟩ := hf
          exact List.mem_append_left _ (List.mem_map.2 ⟨u, Finset.mem_toList.2 hu, rfl⟩))
      have hs0 := isResLPSeq_append_step hcur_seq w0 trivial (fun pr hpr => by
        simp only [w0, ResLPStep.prems_def, List.mem_singleton] at hpr; subst hpr
        exact hext _ (hhas (q, r) h₂ w hw))
      have hb0 := resLPTraceBounded_append_step hcur_bd (s := w0) (fun f hf => by
        simp only [w0, ResLPStep.concl_def] at hf
        rcases List.mem_append.1 hf with hf1 | hf2
        · rw [List.mem_map] at hf1
          obtain ⟨u, hu, rfl⟩ := hf1
          exact helem (q, r) hI2 w hw _ ((mem_tropClause_iff q r w _).2 ⟨u, Finset.mem_toList.1 hu,
            rfl⟩)
        · exact helem J0 hJ0 w hw f hf2)
      have hloop : ∀ (todo : List (Literal V →₀ ℕ)) (c0 : List (ResLPStep V)),
          IsResLPSeq φ c0 → ResLPTraceBounded bV bC bK c0 →
          HasLPClause c0 (todo.map g_u ++ P_r) →
          (∀ u ∈ todo, u ∈ q.support) →
          (∀ Γ : LPClause V, HasLPClause steps Γ → HasLPClause c0 Γ) →
          ∃ ext : List (ResLPStep V),
            IsResLPSeq φ (c0 ++ ext) ∧
            HasLPClause (c0 ++ ext) P_r ∧
            ext.length ≤ todo.length * (3 * bT + 3) ∧
            ResLPTraceBounded bV bC bK (c0 ++ ext) := by
        intro todo
        induction todo with
        | nil =>
          intro c0 hs0' hb0' hm0' _ _
          exact ⟨[], by simpa using hs0', by simpa using hm0', by simp, by simpa using hb0'⟩
        | cons u rest ih_u =>
          intro c0 hs_c0 hb_c0 hm_c0 hu_sub hext_c0
          have hu_q : u ∈ q.support := hu_sub u List.mem_cons_self
          have hbd_g : (g_u u).coeff.support.card ≤ bV ∧
              (∀ v : V, ((g_u u).coeff v).natAbs.size ≤ bC) ∧
              ratBitSize (g_u u).const ≤ bK :=
            helem (q, r) hI2 w hw _ ((mem_tropClause_iff q r w _).2 ⟨u, hu_q, rfl⟩)
          have hbd_rest : ∀ f ∈ rest.map g_u ++ P_r, f.coeff.support.card ≤ bV ∧
              (∀ v : V, (f.coeff v).natAbs.size ≤ bC) ∧ ratBitSize f.const ≤ bK := by
            intro f hf
            rcases List.mem_append.1 hf with hf1 | hf2
            · rw [List.mem_map] at hf1
              obtain ⟨m, hm, rfl⟩ := hf1
              exact helem (q, r) hI2 w hw _
                ((mem_tropClause_iff q r w _).2 ⟨m, hu_sub m (List.mem_cons_of_mem _ hm), rfl⟩)
            · exact helem J0 hJ0 w hw f hf2
          have hbd_H : ∀ f ∈ tropClause p q u, f.coeff.support.card ≤ bV ∧
              (∀ v : V, (f.coeff v).natAbs.size ≤ bC) ∧ ratBitSize f.const ≤ bK :=
            fun f hf => helem (p, q) hI1 u hu_q f hf
          have hadd_mem : ∀ f ∈ tropClause p q u, (g_u u).add f ∈ P_r := by
            intro f hf
            rw [mem_tropClause_iff] at hf
            obtain ⟨k, hk, rfl⟩ := hf
            dsimp only [g_u]
            rw [tropMonomSubAff_add]
            exact (mem_tropClause_iff p r w _).2 ⟨k, hk, rfl⟩
          have hbd_add : ∀ f ∈ tropClause p q u, ((g_u u).add f).coeff.support.card ≤ bV ∧
              (∀ v : V, (((g_u u).add f).coeff v).natAbs.size ≤ bC) ∧
              ratBitSize ((g_u u).add f).const ≤ bK :=
            fun f hf => helem J0 hJ0 w hw _ (hadd_mem f hf)
          obtain ⟨ext_r, hs_r, hm_r, hl_r, hb_r⟩ := resLP_resolve_list hs_c0
            (g := g_u u) (Γ := rest.map g_u ++ P_r) (H := tropClause p q u)
            (by simpa [List.map_cons, List.cons_append] using hm_c0)
            (hext_c0 _ (hhas (p, q) h₁ u hu_q)) hb_c0 hbd_g hbd_rest hbd_H hbd_add
          let resL := (tropClause p q u).map ((g_u u).add ·) ++ (rest.map g_u ++ P_r)
          let wf_u : ResLPStep V := .weaken resL (rest.map g_u ++ P_r) (fun f hf => by
            rcases List.mem_append.1 hf with hf1 | hf2
            · rw [List.mem_map] at hf1
              obtain ⟨h_f, hh_f, rfl⟩ := hf1
              exact List.mem_append_right _ (hadd_mem h_f hh_f)
            · exact hf2)
          have hs_w := isResLPSeq_append_step hs_r wf_u trivial (fun pr hpr => by
            simp only [wf_u, ResLPStep.prems_def, List.mem_singleton] at hpr; subst hpr
            exact hm_r)
          have hb_w := resLPTraceBounded_append_step hb_r (s := wf_u) (fun f hf => by
            simp only [wf_u, ResLPStep.concl_def] at hf
            exact hbd_rest f hf)
          have hext_w : ∀ Γ : LPClause V, HasLPClause steps Γ →
            HasLPClause ((c0 ++ ext_r) ++ [wf_u]) Γ :=
            fun Γ hΓ => hasLPClause_mono (hasLPClause_mono (hext_c0 Γ hΓ))
          obtain ⟨ext_2, hs_2, hm_2, hl_2, hb_2⟩ := ih_u ((c0 ++ ext_r) ++ [wf_u]) hs_w hb_w
            (hasLPClause_append_last _ wf_u)
              (fun m hm => hu_sub m (List.mem_cons_of_mem _ hm)) hext_w
          have hlen_pq : (tropClause p q u).length ≤ bT := by
            simp only [tropClause_def]; rw [List.length_map, Finset.length_toList]
            exact (ht (p, q) hI1).1
          refine ⟨ext_r ++ [wf_u] ++ ext_2, by simpa [List.append_assoc] using hs_2,
            by simpa [List.append_assoc] using hm_2, ?_,
            by simpa [List.append_assoc] using hb_2⟩
          simp only [List.length_append, List.length_cons, List.length_nil]
          rw [Nat.succ_mul]
          omega
      obtain ⟨ext_loop, hs_l, hm_l, hl_l, hb_l⟩ := hloop q.support.toList (cur ++ [w0]) hs0 hb0
        (hasLPClause_append_last cur w0) (fun u hu => Finset.mem_toList.1 hu)
        (fun Γ hΓ => hasLPClause_mono (hext Γ hΓ))
      have hlen_q : q.support.toList.length ≤ bT := by
        rw [Finset.length_toList]; exact (ht (q, r) hI2).1
      refine ⟨[w0] ++ ext_loop, by simpa [List.append_assoc] using hs_l,
        by simpa [List.append_assoc] using hm_l, ?_,
        by simpa [List.append_assoc] using hb_l⟩
      simp only [List.length_append, List.length_singleton]
      have : q.support.toList.length * (3 * bT + 3) ≤ bT * (3 * bT + 3) :=
        Nat.mul_le_mul_right _ hlen_q
      omega
    obtain ⟨ext, hs', hhas_ws, hlen', hb'⟩ :=
      derive_all_w_loop hstep_w hseq htr J0.2.support.toList fun w hw => Finset.mem_toList.1 hw
    refine ⟨steps ++ ext, hs', fun J hJ w hw => ?_, ?_, hb'⟩
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · exact hhas_ws w (Finset.mem_toList.2 hw)
      · exact hasLPClause_mono (hhas J hJ' w hw)
    · have hrl : J0.2.support.toList.length ≤ bT := by
        rw [Finset.length_toList]; exact (ht J0 hJ0).2
      have hex_le : ext.length ≤ bT * (bT * (3 * bT + 3) + 1) :=
        hlen'.trans (Nat.mul_le_mul_right _ hrl)
      have hmul_le : bT * (bT * (3 * bT + 3) + 1) ≤ perIneq := by
        dsimp only [perIneq]
        nlinarith [sq_nonneg (bT : ℤ)]
      simp only [List.length_append, List.length_cons]
      rw [Nat.succ_mul]; omega
  | @res ls' _ h t₁ t₂ p h₁ h₂ ih =>
    obtain ⟨steps, hseq, hhas, hlen, htr⟩ := ih
      (fun J hJ => ht J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hv J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hbd J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => helem J (List.mem_cons_of_mem _ hJ))
    let q₁ : TropPoly (Literal V) := t₁.toPoly + p
    let q₂ : TropPoly (Literal V) := t₂.toPoly + p
    let q : TropPoly (Literal V) := (t₁.mul t₂).toPoly + p
    let J0 : TropIneq (Literal V) := (q, 1)
    have hJ0 : J0 ∈ J0 :: ls' := List.mem_cons_self
    have hI1 : (q₁, 1) ∈ J0 :: ls' := List.mem_cons_of_mem _ h₁
    have hI2 : (q₂, 1) ∈ J0 :: ls' := List.mem_cons_of_mem _ h₂
    have hs_one : (1 : TropPoly (Literal V)).support = {0} := MvPolynomial.support_one
    have h0_one : (0 : Literal V →₀ ℕ) ∈ (1 : TropPoly (Literal V)).support := by
      rw [hs_one]; exact Finset.mem_singleton_self 0
    have hshift_from_p : q₁ = p →
        ∀ u ∈ p.support, u ∈ q.support ∧ q.coeff u ≤ p.coeff u := by
      intro _ u hu
      exact ⟨trop_add_support_right hu, trop_coeff_add_le_right _ _ _⟩
    by_cases ht1_top : t₁.coeff = ⊤
    · have hq1_eq : q₁ = p := by
        dsimp only [q₁]; rw [TropTerm.toPoly_def, ht1_top]; simp
      have hq_eq : q = p := by
        dsimp only [q]; rw [TropTerm.toPoly_mul, TropTerm.toPoly_def, ht1_top]; simp
      refine ⟨steps, hseq, fun J hJ w hw => ?_, ?_, htr⟩
      · rcases List.mem_cons.1 hJ with rfl | hJ'
        · rw [hs_one, Finset.mem_singleton] at hw; subst hw
          have h1 := hhas (q₁, 1) h₁ 0 h0_one
          change HasLPClause steps (tropClause q 1 0)
          rw [hq_eq, ← hq1_eq]; exact h1
        · exact hhas J hJ' w hw
      · simp only [List.length_cons]; rw [Nat.succ_mul]; omega
    · by_cases ht2_top : t₂.coeff = ⊤
      · have hq2_eq : q₂ = p := by
          dsimp only [q₂]; rw [TropTerm.toPoly_def, ht2_top]; simp
        have hq_eq : q = p := by
          dsimp only [q]; rw [TropTerm.toPoly_mul, TropTerm.toPoly_def, TropTerm.toPoly_def,
            ht2_top]; simp
        refine ⟨steps, hseq, fun J hJ w hw => ?_, ?_, htr⟩
        · rcases List.mem_cons.1 hJ with rfl | hJ'
          · rw [hs_one, Finset.mem_singleton] at hw; subst hw
            have h2 := hhas (q₂, 1) h₂ 0 h0_one
            change HasLPClause steps (tropClause q 1 0)
            rw [hq_eq, ← hq2_eq]; exact h2
          · exact hhas J hJ' w hw
        · simp only [List.length_cons]; rw [Nat.succ_mul]; omega
      · by_cases hq1_eq : q₁ = p
        · -- `q₁ = p`, so `tropClause q₁ 1 0 = tropClause p 1 0`; shift every element to `q`.
          let gP : (Literal V →₀ ℕ) → AffForm V := fun u =>
            tropMonomSubAff 0 0 (tropValRat (p.coeff u)) u
          let shiftFn : AffForm V → ℚ := fun a =>
            if hEx : ∃ u ∈ p.support, a = gP u then
              let u := hEx.choose
              tropValRat (p.coeff u) - tropValRat (q.coeff u)
            else 0
          have hps : ∀ u ∈ p.support, u ∈ q.support ∧ q.coeff u ≤ p.coeff u :=
            fun u hu => ⟨trop_add_support_right hu, trop_coeff_add_le_right _ _ _⟩
          have hp_bd : ∀ u ∈ p.support, ∃ r : ℚ, p.coeff u = ofRat r ∧ ratBitSize r ≤ bC_in := by
            intro u hu; rw [← hq1_eq] at hu ⊢; exact (hbd (q₁, 1) hI1).1 u hu
          have hp_deg : ∀ u ∈ p.support, ∀ l : Literal V, (u l).size ≤ bD_in := by
            intro u hu; rw [← hq1_eq] at hu; exact (hbd (q₁, 1) hI1).2.2.1 u hu
          have hnn : ∀ a ∈ tropClause p 1 0, 0 ≤ shiftFn a := by
            intro a ha
            have hEx : ∃ u ∈ p.support, a = gP u := by
              simpa [gP, tropValRat_one] using (mem_tropClause_iff p 1 0 a).1 ha
            dsimp only [shiftFn]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
            let u := hEx.choose
            have hu := hEx.choose_spec.1
            have hup := poly_coeff_rat_bound hp_bd hp_deg hu
            have huq := poly_coeff_rat_bound (hbd J0 hJ0).1 (hbd J0 hJ0).2.2.1 (hps u hu).1
            have hle : tropValRat (q.coeff u) ≤ tropValRat (p.coeff u) := by
              rw [← ofRat_le_ofRat, ← huq.1, ← hup.1]; exact (hps u hu).2
            change 0 ≤ tropValRat (p.coeff u) - tropValRat (q.coeff u)
            linarith
          have hmem_tgt : ∀ a ∈ tropClause p 1 0, a.add ⟨0, shiftFn a⟩ ∈ tropClause q 1 0 := by
            intro a ha
            have hEx : ∃ u ∈ p.support, a = gP u := by
              simpa [gP, tropValRat_one] using (mem_tropClause_iff p 1 0 a).1 ha
            dsimp only [shiftFn]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
            let u := hEx.choose
            have hu := hEx.choose_spec.1
            have hau : a = gP u := hEx.choose_spec.2
            change a.add ⟨0, tropValRat (p.coeff u) - tropValRat (q.coeff u)⟩ ∈ tropClause q 1 0
            rw [hau]; dsimp only [gP]
            have hsh := tropMonomSubAff_shift_const 0 (tropValRat (p.coeff u))
              (tropValRat (p.coeff u) - tropValRat (q.coeff u)) 0 u
            have hc1 : (1 : TropPoly (Literal V)).coeff 0 = 1 := by simp
            have heq : tropValRat (p.coeff u) - (tropValRat (p.coeff u) - tropValRat (q.coeff u)) =
                tropValRat (q.coeff u) := by ring
            rw [hsh, heq]
            exact (mem_tropClause_iff q 1 0 _).2 ⟨u, (hps u hu).1, by simp [hc1]⟩
          have hbd_sh : ∀ a ∈ tropClause p 1 0,
              ratBitSize (shiftFn a) ≤ bK ∧
              (a.add ⟨0, shiftFn a⟩).coeff.support.card ≤ bV ∧
              (∀ v : V, ((a.add ⟨0, shiftFn a⟩).coeff v).natAbs.size ≤ bC) ∧
              ratBitSize (a.add ⟨0, shiftFn a⟩).const ≤ bK := by
            intro a ha
            have hEx : ∃ u ∈ p.support, a = gP u := by
              simpa [gP, tropValRat_one] using (mem_tropClause_iff p 1 0 a).1 ha
            have hb_tgt := helem J0 hJ0 0 h0_one _ (hmem_tgt a ha)
            refine ⟨?_, hb_tgt.1, hb_tgt.2.1, hb_tgt.2.2⟩
            dsimp only [shiftFn]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
            let u := hEx.choose
            have hu := hEx.choose_spec.1
            have hup := poly_coeff_rat_bound hp_bd hp_deg hu
            have huq := poly_coeff_rat_bound (hbd J0 hJ0).1 (hbd J0 hJ0).2.2.1 (hps u hu).1
            have hup_m : ratBitSize (tropValRat (p.coeff u)) ≤ bC_in := hup.2.1
            have huq_m : ratBitSize (tropValRat (q.coeff u)) ≤ bC_in := huq.2.1
            change ratBitSize (tropValRat (p.coeff u) - tropValRat (q.coeff u)) ≤ bK
            exact (ratBitSize_sub_le _ _).trans (by dsimp only [bK]; omega)
          have hprem_p : HasLPClause steps (tropClause p 1 0) := by
            rw [← hq1_eq]; exact hhas (q₁, 1) h₁ 0 h0_one
          have hbd_todo : ∀ f ∈ tropClause p 1 0, f.coeff.support.card ≤ bV ∧
              (∀ v : V, (f.coeff v).natAbs.size ≤ bC) ∧ ratBitSize f.const ≤ bK := by
            intro f hf; rw [← hq1_eq] at hf; exact helem (q₁, 1) hI1 0 h0_one f hf
          obtain ⟨ext1, hs1, hm1, hl1, hb1⟩ := resLP_shift_list_map hseq [] (tropClause p 1 0)
            shiftFn (by simpa using hprem_p) hnn htr (fun _ h => by simp at h) hbd_todo hbd_sh
          let wf : ResLPStep V := .weaken ((tropClause p 1 0).map fun a => a.add ⟨0, shiftFn a⟩)
            (tropClause q 1 0) (fun f hf => by
              rw [List.mem_map] at hf; obtain ⟨a, ha, rfl⟩ := hf; exact hmem_tgt a ha)
          have hs2 := isResLPSeq_append_step hs1 wf trivial (fun pr hpr => by
            simp only [wf, ResLPStep.prems_def, List.mem_singleton] at hpr; subst hpr
            simpa using hm1)
          have hb2 := resLPTraceBounded_append_step hb1 (s := wf) (fun f hf => by
            simp only [wf, ResLPStep.concl_def] at hf; exact helem J0 hJ0 0 h0_one f hf)
          have hlen_p : (tropClause p 1 0).length ≤ bT := by
            rw [← hq1_eq]; simp only [tropClause_def]; rw [List.length_map, Finset.length_toList]
            exact (ht (q₁, 1) hI1).1
          refine ⟨steps ++ (ext1 ++ [wf]), by simpa [List.append_assoc] using hs2,
            fun J hJ w hw => ?_, ?_, by simpa [List.append_assoc] using hb2⟩
          · rcases List.mem_cons.1 hJ with rfl | hJ'
            · rw [hs_one, Finset.mem_singleton] at hw; subst hw
              rw [← List.append_assoc]
              exact hasLPClause_append_last (steps ++ ext1) wf
            · exact hasLPClause_mono (hhas J hJ' w hw)
          · simp only [List.length_append, List.length_cons, List.length_nil]
            rw [Nat.succ_mul]
            have hlen_ex : ext1.length ≤ 6 * bT :=
              hl1.trans (Nat.mul_le_mul_left 6 hlen_p)
            have : ext1.length + 1 ≤ perIneq := by dsimp only [perIneq]; omega
            omega
        · by_cases hq2_eq : q₂ = p
          · -- Symmetric `q₂ = p` case.
            let gP : (Literal V →₀ ℕ) → AffForm V := fun u =>
              tropMonomSubAff 0 0 (tropValRat (p.coeff u)) u
            let shiftFn : AffForm V → ℚ := fun a =>
              if hEx : ∃ u ∈ p.support, a = gP u then
                let u := hEx.choose
                tropValRat (p.coeff u) - tropValRat (q.coeff u)
              else 0
            have hps : ∀ u ∈ p.support, u ∈ q.support ∧ q.coeff u ≤ p.coeff u :=
              fun u hu => ⟨trop_add_support_right hu, trop_coeff_add_le_right _ _ _⟩
            have hp_bd : ∀ u ∈ p.support, ∃ r : ℚ, p.coeff u = ofRat r ∧ ratBitSize r ≤ bC_in := by
              intro u hu; rw [← hq2_eq] at hu ⊢; exact (hbd (q₂, 1) hI2).1 u hu
            have hp_deg : ∀ u ∈ p.support, ∀ l : Literal V, (u l).size ≤ bD_in := by
              intro u hu; rw [← hq2_eq] at hu; exact (hbd (q₂, 1) hI2).2.2.1 u hu
            have hnn : ∀ a ∈ tropClause p 1 0, 0 ≤ shiftFn a := by
              intro a ha
              have hEx : ∃ u ∈ p.support, a = gP u := by
                simpa [gP, tropValRat_one] using (mem_tropClause_iff p 1 0 a).1 ha
              dsimp only [shiftFn]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
              let u := hEx.choose
              have hu := hEx.choose_spec.1
              have hup := poly_coeff_rat_bound hp_bd hp_deg hu
              have huq := poly_coeff_rat_bound (hbd J0 hJ0).1 (hbd J0 hJ0).2.2.1 (hps u hu).1
              have hle : tropValRat (q.coeff u) ≤ tropValRat (p.coeff u) := by
                rw [← ofRat_le_ofRat, ← huq.1, ← hup.1]; exact (hps u hu).2
              change 0 ≤ tropValRat (p.coeff u) - tropValRat (q.coeff u)
              linarith
            have hmem_tgt : ∀ a ∈ tropClause p 1 0, a.add ⟨0, shiftFn a⟩ ∈ tropClause q 1 0 := by
              intro a ha
              have hEx : ∃ u ∈ p.support, a = gP u := by
                simpa [gP, tropValRat_one] using (mem_tropClause_iff p 1 0 a).1 ha
              dsimp only [shiftFn]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
              let u := hEx.choose
              have hu := hEx.choose_spec.1
              have hau : a = gP u := hEx.choose_spec.2
              change a.add ⟨0, tropValRat (p.coeff u) - tropValRat (q.coeff u)⟩ ∈ tropClause q 1 0
              rw [hau]; dsimp only [gP]
              have hsh := tropMonomSubAff_shift_const 0 (tropValRat (p.coeff u))
                (tropValRat (p.coeff u) - tropValRat (q.coeff u)) 0 u
              have hc1 : (1 : TropPoly (Literal V)).coeff 0 = 1 := by simp
              have heq : tropValRat (p.coeff u) - (tropValRat (p.coeff u) -
                tropValRat (q.coeff u)) =
                  tropValRat (q.coeff u) := by ring
              rw [hsh, heq]
              exact (mem_tropClause_iff q 1 0 _).2 ⟨u, (hps u hu).1, by simp [hc1]⟩
            have hbd_sh : ∀ a ∈ tropClause p 1 0,
                ratBitSize (shiftFn a) ≤ bK ∧
                (a.add ⟨0, shiftFn a⟩).coeff.support.card ≤ bV ∧
                (∀ v : V, ((a.add ⟨0, shiftFn a⟩).coeff v).natAbs.size ≤ bC) ∧
                ratBitSize (a.add ⟨0, shiftFn a⟩).const ≤ bK := by
              intro a ha
              have hEx : ∃ u ∈ p.support, a = gP u := by
                simpa [gP, tropValRat_one] using (mem_tropClause_iff p 1 0 a).1 ha
              have hb_tgt := helem J0 hJ0 0 h0_one _ (hmem_tgt a ha)
              refine ⟨?_, hb_tgt.1, hb_tgt.2.1, hb_tgt.2.2⟩
              dsimp only [shiftFn]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
              let u := hEx.choose
              have hu := hEx.choose_spec.1
              have hup := poly_coeff_rat_bound hp_bd hp_deg hu
              have huq := poly_coeff_rat_bound (hbd J0 hJ0).1 (hbd J0 hJ0).2.2.1 (hps u hu).1
              have hup_m : ratBitSize (tropValRat (p.coeff u)) ≤ bC_in := hup.2.1
              have huq_m : ratBitSize (tropValRat (q.coeff u)) ≤ bC_in := huq.2.1
              change ratBitSize (tropValRat (p.coeff u) - tropValRat (q.coeff u)) ≤ bK
              exact (ratBitSize_sub_le _ _).trans (by dsimp only [bK]; omega)
            have hprem_p : HasLPClause steps (tropClause p 1 0) := by
              rw [← hq2_eq]; exact hhas (q₂, 1) h₂ 0 h0_one
            have hbd_todo : ∀ f ∈ tropClause p 1 0, f.coeff.support.card ≤ bV ∧
                (∀ v : V, (f.coeff v).natAbs.size ≤ bC) ∧ ratBitSize f.const ≤ bK := by
              intro f hf; rw [← hq2_eq] at hf; exact helem (q₂, 1) hI2 0 h0_one f hf
            obtain ⟨ext1, hs1, hm1, hl1, hb1⟩ := resLP_shift_list_map hseq [] (tropClause p 1 0)
              shiftFn (by simpa using hprem_p) hnn htr (fun _ h => by simp at h) hbd_todo hbd_sh
            let wf : ResLPStep V := .weaken ((tropClause p 1 0).map fun a => a.add ⟨0, shiftFn a⟩)
              (tropClause q 1 0) (fun f hf => by
                rw [List.mem_map] at hf; obtain ⟨a, ha, rfl⟩ := hf; exact hmem_tgt a ha)
            have hs2 := isResLPSeq_append_step hs1 wf trivial (fun pr hpr => by
              simp only [wf, ResLPStep.prems_def, List.mem_singleton] at hpr; subst hpr
              simpa using hm1)
            have hb2 := resLPTraceBounded_append_step hb1 (s := wf) (fun f hf => by
              simp only [wf, ResLPStep.concl_def] at hf; exact helem J0 hJ0 0 h0_one f hf)
            have hlen_p : (tropClause p 1 0).length ≤ bT := by
              rw [← hq2_eq]; simp only [tropClause_def]; rw [List.length_map, Finset.length_toList]
              exact (ht (q₂, 1) hI2).1
            refine ⟨steps ++ (ext1 ++ [wf]), by simpa [List.append_assoc] using hs2,
              fun J hJ w hw => ?_, ?_, by simpa [List.append_assoc] using hb2⟩
            · rcases List.mem_cons.1 hJ with rfl | hJ'
              · rw [hs_one, Finset.mem_singleton] at hw; subst hw
                rw [← List.append_assoc]
                exact hasLPClause_append_last (steps ++ ext1) wf
              · exact hasLPClause_mono (hhas J hJ' w hw)
            · simp only [List.length_append, List.length_cons, List.length_nil]
              rw [Nat.succ_mul]
              have hlen_ex : ext1.length ≤ 6 * bT :=
                hl1.trans (Nat.mul_le_mul_left 6 hlen_p)
              have hex_le : ext1.length + 1 ≤ perIneq := by dsimp only [perIneq]; omega
              omega
          · -- Main case: `q₁ ≠ p` and `q₂ ≠ p` (`t₁.coeff ≠ ⊤`, `t₂.coeff ≠ ⊤`).
            obtain ⟨r₁, hr₁⟩ := WithTop.ne_top_iff_exists.1 ht1_top
            obtain ⟨r₂, hr₂⟩ := WithTop.ne_top_iff_exists.1 ht2_top
            have ht1_prop : ∀ (t : TropTerm (Literal V)) (pt : TropPoly (Literal V))
                (r : ℚ) (hr : t.coeff = (r : WithTop ℚ)) (hne : t.toPoly + pt ≠ pt),
                t.monom ∈ (t.toPoly + pt).support ∧
                (t.toPoly + pt).coeff t.monom = ofRat r ∧
                (∀ u ∈ (t.toPoly + pt).support, u ≠ t.monom →
                  u ∈ pt.support ∧ (t.toPoly + pt).coeff u = pt.coeff u) := by
              intro t pt r hr hne
              have htc : t.toPoly.coeff t.monom = ofRat r := by
                rw [TropTerm.toPoly_def, hr, MvPolynomial.coeff_monomial]; simp [ofRat_def]
              have htc_tr : t.toPoly.coeff t.monom = MinTropical.trop t.coeff := by
                rw [htc, hr]; rfl
              have htc_other : ∀ u, u ≠ t.monom → t.toPoly.coeff u = 0 := by
                intro u hu; rw [TropTerm.toPoly_def, MvPolynomial.coeff_monomial]; simp [hu.symm]
              have hlt : MinTropical.trop t.coeff < pt.coeff t.monom := by
                by_contra hge
                rw [not_lt] at hge
                apply hne; ext u
                rw [trop_coeff_add]
                by_cases hu : u = t.monom
                · subst hu; change min (t.toPoly.coeff t.monom) _ = _
                  rw [htc_tr]; exact min_eq_right hge
                · change min (t.toPoly.coeff u) (pt.coeff u) = pt.coeff u
                  rw [htc_other u hu]; exact min_eq_right (MinTropical.le_zero _)
              have hsum_c : (t.toPoly + pt).coeff t.monom = ofRat r := by
                rw [trop_coeff_add]
                change min (t.toPoly.coeff t.monom) (pt.coeff t.monom) = ofRat r
                rw [min_eq_left]
                · exact htc
                · rw [htc_tr]; exact hlt.le
              refine ⟨by rw [MvPolynomial.mem_support_iff, hsum_c]; exact ofRat_ne_zero r, hsum_c,
                fun u hu hune => ?_⟩
              have hc_eq : (t.toPoly + pt).coeff u = pt.coeff u := by
                rw [trop_coeff_add]; change min (t.toPoly.coeff u) (pt.coeff u) = _
                rw [htc_other u hune]; exact min_eq_right (MinTropical.le_zero _)
              refine ⟨?_, hc_eq⟩
              rw [MvPolynomial.mem_support_iff, ← hc_eq]; exact MvPolynomial.mem_support_iff.1 hu
            obtain ⟨hm1_mem, hq1_m1, hq1_other⟩ := ht1_prop t₁ p r₁ hr₁.symm hq1_eq
            obtain ⟨hm2_mem, hq2_m2, hq2_other⟩ := ht1_prop t₂ p r₂ hr₂.symm hq2_eq
            -- Keep `u ∈ p.support` whose `p.coeff u` appears in `q₁`, `q₂`, or `q`
            let pKeep := p.support.toList.filter fun u =>
              decide (p.coeff u = q₁.coeff u ∨ p.coeff u = q₂.coeff u ∨ p.coeff u = q.coeff u)
            let gP : (Literal V →₀ ℕ) → AffForm V := fun u =>
              tropMonomSubAff 0 0 (tropValRat (p.coeff u)) u
            let P' : LPClause V := pKeep.map gP
            let f₁ : AffForm V := tropMonomSubAff 0 0 r₁ t₁.monom
            let f₂ : AffForm V := tropMonomSubAff 0 0 r₂ t₂.monom
            have hpKeep_sub_q1 : ∀ u ∈ pKeep, u ∈ q₁.support := fun u hu => by
              rw [List.mem_filter, Finset.mem_toList] at hu
              exact trop_add_support_right hu.1
            have hpKeep_len : pKeep.length ≤ bT := by
              refine (List.length_filter_le _ _).trans ?_
              rw [Finset.length_toList]
              have hsub : p.support ⊆ q₁.support := fun u hu => trop_add_support_right hu
              exact (Finset.card_le_card hsub).trans (ht (q₁, 1) hI1).1
            have hpKeep_coeff_bd : ∀ u ∈ pKeep,
                ∃ r : ℚ, p.coeff u = ofRat r ∧ ratBitSize r ≤ bC_in ∧
                  ∀ l : Literal V, (u l).size ≤ bD_in := by
              intro u hu
              have hu_p : u ∈ p.support := (Finset.mem_toList.1 (List.mem_filter.1 hu).1)
              have hdisj := of_decide_eq_true (List.mem_filter.1 hu).2
              have hdeg : ∀ l : Literal V, (u l).size ≤ bD_in :=
                (hbd (q₁, 1) hI1).2.2.1 u (trop_add_support_right hu_p)
              rcases hdisj with heq1 | heq2 | heq3
              · rw [heq1]
                obtain ⟨r, hr, hrb⟩ := (hbd (q₁, 1) hI1).1 u (trop_add_support_right hu_p)
                exact ⟨r, hr, hrb, hdeg⟩
              · rw [heq2]
                obtain ⟨r, hr, hrb⟩ := (hbd (q₂, 1) hI2).1 u (trop_add_support_right hu_p)
                exact ⟨r, hr, hrb, hdeg⟩
              · rw [heq3]
                obtain ⟨r, hr, hrb⟩ := (hbd J0 hJ0).1 u (trop_add_support_right hu_p)
                exact ⟨r, hr, hrb, hdeg⟩
            have hw_sub1 : ∀ a ∈ tropClause q₁ 1 0, a ∈ f₁ :: P' := by
              intro a ha
              rw [mem_tropClause_iff] at ha
              obtain ⟨u, hu, rfl⟩ := ha
              have hc1 : (1 : TropPoly (Literal V)).coeff 0 = 1 := by simp
              simp only [hc1, tropValRat_one]
              by_cases hu_m : u = t₁.monom
              · subst hu_m; rw [hq1_m1, tropValRat_ofRat]; exact List.mem_cons_self
              · obtain ⟨hu_p, hcu⟩ := hq1_other u hu hu_m
                rw [hcu]
                refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨u, ?_, rfl⟩)
                rw [List.mem_filter, Finset.mem_toList]
                exact ⟨hu_p, decide_eq_true (Or.inl hcu.symm)⟩
            have hw_sub2 : ∀ a ∈ tropClause q₂ 1 0, a ∈ f₂ :: P' := by
              intro a ha
              rw [mem_tropClause_iff] at ha
              obtain ⟨u, hu, rfl⟩ := ha
              have hc1 : (1 : TropPoly (Literal V)).coeff 0 = 1 := by simp
              simp only [hc1, tropValRat_one]
              by_cases hu_m : u = t₂.monom
              · subst hu_m; rw [hq2_m2, tropValRat_ofRat]; exact List.mem_cons_self
              · obtain ⟨hu_p, hcu⟩ := hq2_other u hu hu_m
                rw [hcu]
                refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨u, ?_, rfl⟩)
                rw [List.mem_filter, Finset.mem_toList]
                exact ⟨hu_p, decide_eq_true (Or.inr (Or.inl hcu.symm))⟩
            have hf1_bd : f₁.coeff.support.card ≤ bV ∧
                (∀ v : V, (f₁.coeff v).natAbs.size ≤ bC) ∧ ratBitSize f₁.const ≤ bK := by
              have h1 := helem (q₁, 1) hI1 0 h0_one f₁
                ((mem_tropClause_iff q₁ 1 0 f₁).2 ⟨t₁.monom, hm1_mem, by
                  rw [hq1_m1, tropValRat_ofRat]; simp [f₁]⟩)
              exact h1
            have hf2_bd : f₂.coeff.support.card ≤ bV ∧
                (∀ v : V, (f₂.coeff v).natAbs.size ≤ bC) ∧ ratBitSize f₂.const ≤ bK := by
              have h2 := helem (q₂, 1) hI2 0 h0_one f₂
                ((mem_tropClause_iff q₂ 1 0 f₂).2 ⟨t₂.monom, hm2_mem, by
                  rw [hq2_m2, tropValRat_ofRat]; simp [f₂]⟩)
              exact h2
            have hP'_bd : ∀ a ∈ P', a.coeff.support.card ≤ bV ∧
                (∀ v : V, (a.coeff v).natAbs.size ≤ bC) ∧ ratBitSize a.const ≤ bK := by
              intro a ha
              rw [List.mem_map] at ha
              obtain ⟨u, hu, rfl⟩ := ha
              obtain ⟨r, hr, hrb, hdeg⟩ := hpKeep_coeff_bd u hu
              have hu_q1 : u ∈ q₁.support := hpKeep_sub_q1 u hu
              have h0_sz_r : ratBitSize (0 : ℚ) ≤ bC_in := by rw [h0_sz]; exact hbC_pos
              have hv_u := monom_vars_le_poly_vars (hv (q₁, 1) hI1).1 hu_q1
              have hmb := tropMonomSubAff_bounds (m₂ := 0) hrb h0_sz_r hdeg
                (fun _ => by simp) hv_u (by simp)
              dsimp only [gP]; rw [hr, tropValRat_ofRat]
              exact ⟨hmb.1.trans (by omega), fun v => (hmb.2.1 v).trans (by omega),
                hmb.2.2.trans (by omega)⟩
            have hf12_eq : f₁.add f₂ = tropMonomSubAff 0 0 (r₁ + r₂) (t₁.monom + t₂.monom) :=
              tropMonomSubAff_add_zero_zero r₁ r₂ t₁.monom t₂.monom
            have hf12_bd : (f₁.add f₂).coeff.support.card ≤ bV ∧
                (∀ v : V, ((f₁.add f₂).coeff v).natAbs.size ≤ bC) ∧
                ratBitSize (f₁.add f₂).const ≤ bK := by
              rw [hf12_eq]
              have h1 := (hbd (q₁, 1) hI1).1 t₁.monom hm1_mem
              have h2 := (hbd (q₂, 1) hI2).1 t₂.monom hm2_mem
              obtain ⟨q₁r, hq1r, hq1b⟩ := h1
              obtain ⟨q₂r, hq2r, hq2b⟩ := h2
              have hr1_eq : r₁ = q₁r := by
                have := hq1_m1.symm.trans hq1r
                exact WithTop.coe_inj.1 (by simpa [ofRat_def] using this)
              have hr2_eq : r₂ = q₂r := by
                have := hq2_m2.symm.trans hq2r
                exact WithTop.coe_inj.1 (by simpa [ofRat_def] using this)
              have hsum_rc : ratBitSize (r₁ + r₂) ≤ 4 * bC_in + 1 := by
                rw [hr1_eq, hr2_eq]; exact (ratBitSize_add_le q₁r q₂r).trans (by omega)
              have hdeg1 := (hbd (q₁, 1) hI1).2.2.1 t₁.monom hm1_mem
              have hdeg2 := (hbd (q₂, 1) hI2).2.2.1 t₂.monom hm2_mem
              have hsum_deg : ∀ l : Literal V, ((t₁.monom + t₂.monom) l).size ≤ bD_in + 1 := by
                intro l
                rw [Finsupp.add_apply, Nat.size_le]
                have hl1 : t₁.monom l < 2 ^ bD_in :=
                  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (hdeg1 l))
                have hl2 : t₂.monom l < 2 ^ bD_in :=
                  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (hdeg2 l))
                rw [pow_succ, Nat.mul_two]
                omega
              have hv1 := monom_vars_le_poly_vars (hv (q₁, 1) hI1).1 hm1_mem
              have hv2 := monom_vars_le_poly_vars (hv (q₂, 1) hI2).1 hm2_mem
              have hv_sum : ((t₁.monom + t₂.monom).support.image Prod.fst).card ≤ 2 * bV_in := by
                have hsub_u : ((t₁.monom + t₂.monom).support.image Prod.fst) ⊆
                    (t₁.monom.support.image Prod.fst) ∪ (t₂.monom.support.image Prod.fst) := by
                  intro v hv'
                  rw [Finset.mem_image] at hv'
                  obtain ⟨⟨u, b⟩, hub, rfl⟩ := hv'
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hub
                  rcases Nat.ne_zero_iff_zero_lt.1 hub with hpos
                  have h12 : t₁.monom (u, b) ≠ 0 ∨ t₂.monom (u, b) ≠ 0 := by omega
                  rw [Finset.mem_union]
                  rcases h12 with ha | hb
                  · exact Or.inl (Finset.mem_image.2 ⟨(u, b), Finsupp.mem_support_iff.2 ha, rfl⟩)
                  · exact Or.inr (Finset.mem_image.2 ⟨(u, b), Finsupp.mem_support_iff.2 hb, rfl⟩)
                exact (Finset.card_le_card hsub_u).trans
                  ((Finset.card_union_le _ _).trans (by omega))
              have hmb := tropMonomSubAff_bounds (m₂ := 0) hsum_rc (by rw [h0_sz]; omega)
                hsum_deg (fun _ => by simp) hv_sum (by simp)
              have h_vsz : (2 * bV_in).size ≤ bV_in.size + 1 := by
                rw [Nat.size_le, pow_succ, Nat.mul_two]
                have := Nat.lt_size_self bV_in
                omega
              have hcoeff_sum_bd :
                  ((tropMonomSubAff 0 0 (r₁ + r₂) (t₁.monom + t₂.monom)).coeff.support.card) ≤
                    bV := by
                have hsub_v :
                    (tropMonomSubAff 0 0 (r₁ + r₂) (t₁.monom + t₂.monom)).coeff.support ⊆
                    (t₁.monom.support.image Prod.fst) ∪ (t₂.monom.support.image Prod.fst) := by
                  intro v hv'
                  rw [Finsupp.mem_support_iff] at hv'
                  have hne0 :
                      (tropMonomToAff (V := V) (r₁ + r₂) (t₁.monom + t₂.monom)).coeff v ≠ 0 := by
                    simpa [tropMonomSubAff_def, tropMonomToAff_zero] using hv'
                  have := tropMonomToAff_support_subset (r₁ + r₂) (t₁.monom + t₂.monom)
                    (Finsupp.mem_support_iff.2 hne0)
                  rw [Finset.mem_image] at this
                  obtain ⟨⟨u, b⟩, hub, rfl⟩ := this
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hub
                  have h12 : t₁.monom (u, b) ≠ 0 ∨ t₂.monom (u, b) ≠ 0 := by omega
                  rw [Finset.mem_union]
                  rcases h12 with ha | hb
                  · exact Or.inl (Finset.mem_image.2 ⟨(u, b), Finsupp.mem_support_iff.2 ha, rfl⟩)
                  · exact Or.inr (Finset.mem_image.2 ⟨(u, b), Finsupp.mem_support_iff.2 hb, rfl⟩)
                exact (Finset.card_le_card hsub_v).trans
                  ((Finset.card_union_le _ _).trans (by omega))
              exact ⟨hcoeff_sum_bd, fun v => (hmb.2.1 v).trans (by omega),
                hmb.2.2.trans (by dsimp only [bK]; omega)⟩
            let w1 : ResLPStep V := .weaken (tropClause q₁ 1 0) (f₁ :: P') hw_sub1
            let w2 : ResLPStep V := .weaken (tropClause q₂ 1 0) (f₂ :: P') hw_sub2
            let pr : ResLPStep V := .posRes f₁ f₂ P' 1 1 Nat.one_pos Nat.one_pos
            have hs_w1 := isResLPSeq_append_step hseq w1 trivial (fun pr' hpr' => by
              simp only [w1, ResLPStep.prems_def, List.mem_singleton] at hpr'; subst hpr'
              exact hhas (q₁, 1) h₁ 0 h0_one)
            have hs_w2 := isResLPSeq_append_step hs_w1 w2 trivial (fun pr' hpr' => by
              simp only [w2, ResLPStep.prems_def, List.mem_singleton] at hpr'; subst hpr'
              exact hasLPClause_mono (hhas (q₂, 1) h₂ 0 h0_one))
            have hs_pr := isResLPSeq_append_step hs_w2 pr trivial (fun pr' hpr' => by
              simp only [pr, ResLPStep.prems_def, List.mem_cons, List.not_mem_nil, or_false] at hpr'
              rcases hpr' with rfl | rfl
              · exact hasLPClause_mono (hasLPClause_append_last steps w1)
              · exact hasLPClause_append_last (steps ++ [w1]) w2)
            have hb_w1 := resLPTraceBounded_append_step htr (s := w1) (fun f hf => by
              simp only [w1, ResLPStep.concl_def] at hf
              rcases List.mem_cons.1 hf with rfl | hf'
              · exact hf1_bd
              · exact hP'_bd f hf')
            have hb_w2 := resLPTraceBounded_append_step hb_w1 (s := w2) (fun f hf => by
              simp only [w2, ResLPStep.concl_def] at hf
              rcases List.mem_cons.1 hf with rfl | hf'
              · exact hf2_bd
              · exact hP'_bd f hf')
            have hpr_c : pr.concl = (f₁.add f₂) :: P' := by
              simp only [pr, ResLPStep.concl_def, AffForm.smul_one]
            have hb_pr := resLPTraceBounded_append_step hb_w2 (s := pr) (fun f hf => by
              rw [hpr_c] at hf
              rcases List.mem_cons.1 hf with rfl | hf'
              · exact hf12_bd
              · exact hP'_bd f hf')
            -- Shift every `a ∈ P'` by `p.coeff u - q.coeff u ≥ 0`
            let shiftFn : AffForm V → ℚ := fun a =>
              if hEx : ∃ u ∈ pKeep, a = gP u then
                let u := hEx.choose
                tropValRat (p.coeff u) - tropValRat (q.coeff u)
              else 0
            have hnn_P' : ∀ a ∈ P', 0 ≤ shiftFn a := by
              intro a ha
              rw [List.mem_map] at ha
              have hEx : ∃ u ∈ pKeep, a = gP u := let ⟨u, hu, heq⟩ := ha; ⟨u, hu, heq.symm⟩
              dsimp only [shiftFn]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
              let u := hEx.choose
              have hu_k := hEx.choose_spec.1
              have hu_p : u ∈ p.support := Finset.mem_toList.1 (List.mem_filter.1 hu_k).1
              have hu_q : u ∈ q.support := trop_add_support_right hu_p
              obtain ⟨r, hr, _, _⟩ := hpKeep_coeff_bd u hu_k
              have huq := poly_coeff_rat_bound (hbd J0 hJ0).1 (hbd J0 hJ0).2.2.1 hu_q
              have hle : tropValRat (q.coeff u) ≤ tropValRat (p.coeff u) := by
                rw [← ofRat_le_ofRat, ← huq.1, hr, tropValRat_ofRat, ← hr]
                exact trop_coeff_add_le_right _ _ _
              change 0 ≤ tropValRat (p.coeff u) - tropValRat (q.coeff u)
              linarith
            have hmem_P' : ∀ a ∈ P', a.add ⟨0, shiftFn a⟩ ∈ tropClause q 1 0 := by
              intro a ha
              rw [List.mem_map] at ha
              have hEx : ∃ u ∈ pKeep, a = gP u := let ⟨u, hu, heq⟩ := ha; ⟨u, hu, heq.symm⟩
              dsimp only [shiftFn]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
              let u := hEx.choose
              have hu_k := hEx.choose_spec.1
              have hu_p : u ∈ p.support := Finset.mem_toList.1 (List.mem_filter.1 hu_k).1
              have hu_q : u ∈ q.support := trop_add_support_right hu_p
              have hau : a = gP u := hEx.choose_spec.2
              change a.add ⟨0, tropValRat (p.coeff u) - tropValRat (q.coeff u)⟩ ∈ tropClause q 1 0
              rw [hau]; dsimp only [gP]
              have hsh := tropMonomSubAff_shift_const 0 (tropValRat (p.coeff u))
                (tropValRat (p.coeff u) - tropValRat (q.coeff u)) 0 u
              have hc1 : (1 : TropPoly (Literal V)).coeff 0 = 1 := by simp
              have heq : tropValRat (p.coeff u) - (tropValRat (p.coeff u) -
                tropValRat (q.coeff u)) =
                  tropValRat (q.coeff u) := by ring
              rw [hsh, heq]
              exact (mem_tropClause_iff q 1 0 _).2 ⟨u, hu_q, by simp [hc1]⟩
            have hbd_P'_sh : ∀ a ∈ P',
                ratBitSize (shiftFn a) ≤ bK ∧
                (a.add ⟨0, shiftFn a⟩).coeff.support.card ≤ bV ∧
                (∀ v : V, ((a.add ⟨0, shiftFn a⟩).coeff v).natAbs.size ≤ bC) ∧
                ratBitSize (a.add ⟨0, shiftFn a⟩).const ≤ bK := by
              intro a ha
              rw [List.mem_map] at ha
              have hEx : ∃ u ∈ pKeep, a = gP u := let ⟨u, hu, heq⟩ := ha; ⟨u, hu, heq.symm⟩
              have hb_t := helem J0 hJ0 0 h0_one _ (hmem_P' a (List.mem_map.2 ha))
              refine ⟨?_, hb_t.1, hb_t.2.1, hb_t.2.2⟩
              dsimp only [shiftFn]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
              let u := hEx.choose
              have hu_k := hEx.choose_spec.1
              have hu_p : u ∈ p.support := Finset.mem_toList.1 (List.mem_filter.1 hu_k).1
              have hu_q : u ∈ q.support := trop_add_support_right hu_p
              obtain ⟨r, hr, hrb, _⟩ := hpKeep_coeff_bd u hu_k
              have huq := poly_coeff_rat_bound (hbd J0 hJ0).1 (hbd J0 hJ0).2.2.1 hu_q
              have huq_m : ratBitSize (tropValRat (q.coeff u)) ≤ bC_in := huq.2.1
              change ratBitSize (tropValRat (p.coeff u) - tropValRat (q.coeff u)) ≤ bK
              rw [hr, tropValRat_ofRat]
              exact (ratBitSize_sub_le _ _).trans (by dsimp only [bK]; omega)
            obtain ⟨ext_s, hs_s, hm_s, hl_s, hb_s⟩ := resLP_shift_list_map hs_pr
              [f₁.add f₂] P' shiftFn
              (by simpa [List.cons_append, hpr_c, List.append_assoc] using
                hasLPClause_append_last ((steps ++ [w1]) ++ [w2]) pr)
              hnn_P' hb_pr (fun f hf => by rw [List.mem_singleton] at hf; subst hf; exact hf12_bd)
              hP'_bd hbd_P'_sh
            let m12 := t₁.monom + t₂.monom
            have hf12_tgt : ∃ ext_f : List (ResLPStep V),
                IsResLPSeq φ (((steps ++ [w1, w2, pr]) ++ ext_s) ++ ext_f) ∧
                HasLPClause (((steps ++ [w1, w2, pr]) ++ ext_s) ++ ext_f) (tropClause q 1 0) ∧
                ext_f.length ≤ 4 ∧
                ResLPTraceBounded bV bC bK (((steps ++ [w1, w2, pr]) ++ ext_s) ++ ext_f) := by
              have htc12 : (t₁.mul t₂).toPoly.coeff m12 = ofRat (r₁ + r₂) := by
                rw [TropTerm.toPoly_def, TropTerm.mul_def, ← hr₁, ← hr₂,
                  MvPolynomial.coeff_monomial]
                simp only [m12, ↓reduceIte, ← WithTop.coe_add]
                rfl
              have hq12_le : q.coeff m12 ≤ ofRat (r₁ + r₂) := by
                dsimp only [q]; rw [← htc12]; exact trop_coeff_add_le_left _ _ _
              have hm12_mem : m12 ∈ q.support := by
                rw [MvPolynomial.mem_support_iff]; intro h0
                rw [h0] at hq12_le
                exact ofRat_ne_zero (r₁ + r₂) (le_antisymm (MinTropical.le_zero _) hq12_le)
              have hm12_q_bd := poly_coeff_rat_bound (hbd J0 hJ0).1 (hbd J0 hJ0).2.2.1 hm12_mem
              let cur1 := (steps ++ [w1, w2, pr]) ++ ext_s
              have hs_c1 : IsResLPSeq φ cur1 := by simpa [cur1, List.append_assoc] using hs_s
              have hm_c1 : HasLPClause cur1 ([f₁.add f₂] ++ P'.map fun a => a.add ⟨0,
                shiftFn a⟩) := by
                simpa [cur1, List.append_assoc] using hm_s
              have hb_c1 : ResLPTraceBounded bV bC bK cur1 := by
                simpa [cur1, List.append_assoc] using hb_s
              have hc1_1 : (1 : TropPoly (Literal V)).coeff 0 = 1 := by simp
              by_cases h_eq : q.coeff m12 = ofRat (r₁ + r₂)
              · let wf : ResLPStep V :=
                .weaken ([f₁.add f₂] ++ P'.map fun a => a.add ⟨0, shiftFn a⟩)
                  (tropClause q 1 0) (fun f hf => by
                    rw [List.singleton_append] at hf
                    rcases List.mem_cons.1 hf with rfl | hf'
                    · rw [hf12_eq]
                      refine (mem_tropClause_iff q 1 0 _).2 ⟨m12, hm12_mem, ?_⟩
                      rw [hc1_1, tropValRat_one, h_eq, tropValRat_ofRat]
                    · rw [List.mem_map] at hf'; obtain ⟨a, ha, rfl⟩ := hf'; exact hmem_P' a ha)
                exact ⟨[wf], isResLPSeq_append_step hs_c1 wf trivial (fun p' hp' => by
                    simp only [wf, ResLPStep.prems_def,
                      List.mem_singleton] at hp'; subst hp'; exact hm_c1),
                  hasLPClause_append_last cur1 wf, by simp,
                  resLPTraceBounded_append_step hb_c1 (s := wf) (fun f hf => by
                    simp only [wf, ResLPStep.concl_def] at hf; exact helem J0 hJ0 0 h0_one f hf)⟩
              · have h_nn : 0 ≤ (r₁ + r₂) - tropValRat (q.coeff m12) := by
                  have hlt : tropValRat (q.coeff m12) ≤ r₁ + r₂ := by
                    rw [← ofRat_le_ofRat, ← hm12_q_bd.1]; exact hq12_le
                  linarith
                let δ := (r₁ + r₂) - tropValRat (q.coeff m12)
                have hsh_eq : (f₁.add f₂).add ⟨0, δ⟩ =
                    tropMonomSubAff 0 0 (tropValRat (q.coeff m12)) m12 := by
                  rw [hf12_eq, tropMonomSubAff_shift_const]
                  have he : r₁ + r₂ - δ = tropValRat (q.coeff m12) := by dsimp [δ]; ring
                  rw [he]
                have h_tgt_mem : (f₁.add f₂).add ⟨0, δ⟩ ∈ tropClause q 1 0 := by
                  rw [hsh_eq]
                  exact (mem_tropClause_iff q 1 0 _).2 ⟨m12, hm12_mem, by simp [hc1_1, m12]⟩
                have hbd_δ : ratBitSize δ ≤ bK := by
                  have h1 := (hbd (q₁, 1) hI1).1 t₁.monom hm1_mem
                  have h2 := (hbd (q₂, 1) hI2).1 t₂.monom hm2_mem
                  obtain ⟨q₁r, hq1r, hq1b⟩ := h1
                  obtain ⟨q₂r, hq2r, hq2b⟩ := h2
                  have hr1_eq : r₁ = q₁r :=
                    WithTop.coe_inj.1 (by simpa [ofRat_def] using hq1_m1.symm.trans hq1r)
                  have hr2_eq : r₂ = q₂r :=
                    WithTop.coe_inj.1 (by simpa [ofRat_def] using hq2_m2.symm.trans hq2r)
                  have hrc : ratBitSize (r₁ + r₂) ≤ 4 * bC_in + 1 := by
                    rw [hr1_eq, hr2_eq]; exact (ratBitSize_add_le q₁r q₂r).trans (by omega)
                  have hm12_sz : ratBitSize (tropValRat (q.coeff m12)) ≤ bC_in := hm12_q_bd.2.1
                  exact (ratBitSize_sub_le _ _).trans (by dsimp only [bK]; omega)
                have hbd_Γ : ∀ g ∈ P'.map fun a => a.add ⟨0, shiftFn a⟩,
                    g.coeff.support.card ≤ bV ∧ (∀ u : V, (g.coeff u).natAbs.size ≤ bC) ∧
                    ratBitSize g.const ≤ bK := by
                  intro g hg; rw [List.mem_map] at hg; obtain ⟨a, ha, rfl⟩ := hg
                  exact helem J0 hJ0 0 h0_one _ (hmem_P' a ha)
                obtain ⟨ext_sh, hs_sh, hm_sh, hl_sh, hb_sh⟩ := resLP_shift_nonneg hs_c1
                  (by simpa [List.singleton_append] using hm_c1) δ h_nn hb_c1 hbd_δ hbd_Γ
                  (helem J0 hJ0 0 h0_one _ h_tgt_mem)
                let wf : ResLPStep V := .weaken
                  (((f₁.add f₂).add ⟨0, δ⟩) :: P'.map fun a => a.add ⟨0, shiftFn a⟩)
                  (tropClause q 1 0) (fun f hf => by
                    rcases List.mem_cons.1 hf with rfl | hf'
                    · exact h_tgt_mem
                    · rw [List.mem_map] at hf'; obtain ⟨a, ha, rfl⟩ := hf'; exact hmem_P' a ha)
                have hs_f := isResLPSeq_append_step hs_sh wf trivial (fun p' hp' => by
                  simp only [wf, ResLPStep.prems_def,
                    List.mem_singleton] at hp'; subst hp'; exact hm_sh)
                have hb_f := resLPTraceBounded_append_step hb_sh (s := wf) (fun f hf => by
                  simp only [wf, ResLPStep.concl_def] at hf; exact helem J0 hJ0 0 h0_one f hf)
                refine ⟨ext_sh ++ [wf], by simpa [cur1, List.append_assoc] using hs_f, ?_, ?_,
                  by simpa [cur1, List.append_assoc] using hb_f⟩
                · simpa [cur1, List.append_assoc, wf, ResLPStep.concl_def] using
                    hasLPClause_append_last (cur1 ++ ext_sh) wf
                · simp only [List.length_append, List.length_singleton, hl_sh]; omega
            obtain ⟨ext_f, hs_f, hm_f, hl_f, hb_f⟩ := hf12_tgt
            refine ⟨(steps ++ [w1, w2, pr]) ++ ext_s ++ ext_f,
              by simpa [List.append_assoc] using hs_f, fun J hJ w hw => ?_, ?_,
              by simpa [List.append_assoc] using hb_f⟩
            · rcases List.mem_cons.1 hJ with rfl | hJ'
              · rw [hs_one, Finset.mem_singleton] at hw; subst hw
                exact hm_f
              · simpa [List.append_assoc] using
                  hasLPClause_mono (ext := [w1, w2, pr] ++ ext_s ++ ext_f) (hhas J hJ' w hw)
            · simp only [List.length_append, List.length_cons, List.length_nil]
              rw [Nat.succ_mul]
              have hex_s_le : ext_s.length ≤ 6 * bT :=
                hl_s.trans (Nat.mul_le_mul_left 6 (by rw [List.length_map]; exact hpKeep_len))
              have : 3 + ext_s.length + ext_f.length ≤ perIneq := by
                dsimp only [perIneq]; omega
              omega

theorem isMPPCProof_to_resLP {V : Type*} {φ : CNF V}
    {ls : List (TropIneq (Literal V))}
    (hprf : IsMPPCProof true (bool01Axioms V ∪ cnfToI φ) ls)
    (hC : MPPCComplexity ls) :
    ∃ steps : List (ResLPStep V),
      IsResLPSeq φ steps ∧
      (∀ I ∈ ls, ∀ w ∈ I.2.support, HasLPClause steps (tropClause I.1 I.2 w)) ∧
      steps.length ≤ ls.length * (12 * (hC.maxTerms + 1) ^ 3 + 10 * (hC.maxTerms + 1) + 10) ∧
      ResLPTraceBounded (2 * hC.maxVars + 1) (hC.maxDegBit + 4)
        (40 * (hC.maxCoeffBit + hC.maxDegBit + hC.maxVars.size + 6)) steps :=
  isMPPCProof_to_resLP_core hprf hC.coeffBit_pos hC.degBit_pos hC.terms_bound hC.vars_bound
    hC.trace_bound

end MPPCProofSimulation

end Papers.lipics_stacs_2025_8

