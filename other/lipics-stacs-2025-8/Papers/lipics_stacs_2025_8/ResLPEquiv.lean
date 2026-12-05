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
public import Papers.lipics_stacs_2025_8.ResLPBackwardSim
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 23: Polynomial Equivalence Between `MP-PCR + (⊙RES)` (`{0, 1}`) and `Res(LP)`

Completes **Theorem 23** from Section 6.2 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):

* `resLP_elim_strictSucc`: eliminates a final `strictSucc p q` inequality (`0 ∈ q.support`) down
  to the empty clause `[]` in `O(t^3)` `Res(LP)` steps.
* `theorem23_mpPCR_to_resLP`: every `MP-PCR + (⊙RES)` refutation of `bool01Axioms V ∪ cnfToI φ`
  with complexity `hC : MPPCComplexity ls` is simulated by a `Res(LP)` refutation of `φ` of size
  `O(ls.length * t^3)` and polynomial affine bit-size.
* `theorem23_mpPCR_res_equiv_resLP`: bidirectional polynomial equivalence between `Res(LP)` and
  `MP-PCR + (⊙RES)` over `{0, 1}` dual variables.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section StrictSuccElim

private theorem resLP_elim_init_aux {V : Type*} [DecidableEq V] {φ : CNF V}
    {p q : TropPoly (Literal V)}
    {bV bC bK : ℕ}
    (g : (Literal V →₀ ℕ) → (Literal V →₀ ℕ) → AffForm V)
    (hg_def : ∀ w u,
      g w u = tropMonomSubAff (tropValRat (q.coeff w)) w (tropValRat (p.coeff u)) u)
    (hg_bd : ∀ w ∈ q.support, ∀ u ∈ p.support,
      (g w u).coeff.support.card ≤ bV ∧ (∀ v : V, ((g w u).coeff v).natAbs.size ≤ bC) ∧
      ratBitSize (g w u).const ≤ bK)
    (hneg : ∀ u ∈ p.support,
      tropValRat (q.coeff u) < tropValRat (p.coeff u) ∧
      ratBitSize (tropValRat (q.coeff u) - tropValRat (p.coeff u)) ≤ bK)
    (ws : List (Literal V →₀ ℕ)) (hws : ∀ w ∈ ws, w ∈ q.support)
    {cur : List (ResLPStep V)} (hseq : IsResLPSeq φ cur)
    (hhas : ∀ w ∈ q.support, HasLPClause cur (tropClause p q w))
    (hbd : ResLPTraceBounded bV bC bK cur) :
    let elimClause := fun rem w => (rem.filter fun x => decide (x ≠ w)).map (g w ·)
    ∃ ext : List (ResLPStep V),
      IsResLPSeq φ (cur ++ ext) ∧
      (∀ w ∈ ws, HasLPClause (cur ++ ext) (elimClause p.support.toList w)) ∧
      ext.length ≤ 2 * ws.length ∧
      ResLPTraceBounded bV bC bK (cur ++ ext) := by
  classical
  induction ws generalizing cur with
  | nil =>
    exact ⟨[], by simpa using hseq, fun _ h => by simp at h, by simp, by simpa using hbd⟩
  | cons w rest ih =>
    have hw_q : w ∈ q.support := hws w List.mem_cons_self
    have hrest_q : ∀ w' ∈ rest, w' ∈ q.support := fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')
    let elimClause : List (Literal V →₀ ℕ) → (Literal V →₀ ℕ) → LPClause V := fun rem x =>
      (rem.filter fun y => decide (y ≠ x)).map (g x ·)
    have htr_bd : ∀ a ∈ elimClause p.support.toList w,
        a.coeff.support.card ≤ bV ∧ (∀ v : V, (a.coeff v).natAbs.size ≤ bC) ∧
        ratBitSize a.const ≤ bK := by
      intro a ha
      rw [List.mem_map] at ha
      obtain ⟨u, hu, rfl⟩ := ha
      exact hg_bd w hw_q u (Finset.mem_toList.1 (List.mem_filter.1 hu).1)
    by_cases hw_p : w ∈ p.support
    · have hlt := (hneg w hw_p).1
      have hsz := (hneg w hw_p).2
      have hww_eq : g w w = ⟨0, tropValRat (q.coeff w) - tropValRat (p.coeff w)⟩ := by
        rw [hg_def]; exact tropMonomSubAff_self _ _ w
      have hw_sub : ∀ f ∈ tropClause p q w,
          f ∈ (⟨0, tropValRat (q.coeff w) - tropValRat (p.coeff w)⟩ : AffForm V) ::
            elimClause p.support.toList w := by
        intro f hf
        rw [mem_tropClause_iff] at hf
        obtain ⟨u, hu, rfl⟩ := hf
        rw [← hg_def]
        by_cases huw : u = w
        · subst huw; rw [hww_eq]; exact List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨u, ?_, rfl⟩)
          rw [List.mem_filter, Finset.mem_toList]
          exact ⟨hu, decide_eq_true huw⟩
      let c := tropValRat (q.coeff w) - tropValRat (p.coeff w)
      have hc_neg : c < 0 := sub_neg.2 hlt
      let w1 : ResLPStep V := .weaken (tropClause p q w)
        (⟨0, c⟩ :: elimClause p.support.toList w) hw_sub
      let d1 : ResLPStep V := .dropNegConst c hc_neg (elimClause p.support.toList w)
      have hs1 := isResLPSeq_append_step hseq w1 trivial (fun pr hpr => by
        simp only [w1, ResLPStep.prems_def,
          List.mem_singleton] at hpr; subst hpr; exact hhas w hw_q)
      have hs2 := isResLPSeq_append_step hs1 d1 trivial (fun pr hpr => by
        simp only [d1, ResLPStep.prems_def, List.mem_singleton] at hpr; subst hpr
        exact hasLPClause_append_last cur w1)
      have hc_bd : (⟨0, c⟩ : AffForm V).coeff.support.card ≤ bV ∧
          (∀ v : V, ((⟨0, c⟩ : AffForm V).coeff v).natAbs.size ≤ bC) ∧
          ratBitSize (⟨0, c⟩ : AffForm V).const ≤ bK :=
        ⟨by simp, fun _ => by simp, hsz⟩
      have hb1 := resLPTraceBounded_append_step hbd (s := w1) (fun f hf => by
        simp only [w1, ResLPStep.concl_def] at hf
        rcases List.mem_cons.1 hf with rfl | hf'
        · exact hc_bd
        · exact htr_bd f hf')
      have hb2 := resLPTraceBounded_append_step hb1 (s := d1) (fun f hf => by
        simp only [d1, ResLPStep.concl_def] at hf; exact htr_bd f hf)
      obtain ⟨ext_r, hs_r, hhas_r, hlen_r, hb_r⟩ := ih hrest_q hs2
        (fun x hx => hasLPClause_mono (hasLPClause_mono (hhas x hx))) hb2
      refine ⟨[w1, d1] ++ ext_r, by simpa [List.append_assoc] using hs_r, fun x hx => ?_, ?_,
        by simpa [List.append_assoc] using hb_r⟩
      · rcases List.mem_cons.1 hx with rfl | hx'
        · have hm_d1 : HasLPClause ((cur ++ [w1]) ++ [d1]) (elimClause p.support.toList x) := by
            simpa [d1, ResLPStep.concl_def] using hasLPClause_append_last (cur ++ [w1]) d1
          have hm' := hasLPClause_mono (ext := ext_r) hm_d1
          dsimp only [elimClause] at hm' ⊢
          rw [List.append_assoc, List.append_assoc] at hm'
          exact hm'
        · simpa [List.append_assoc] using hhas_r x hx'
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen_r ⊢; omega
    · have hf_eq : elimClause p.support.toList w = tropClause p q w := by
        have hfilt : (p.support.toList.filter fun y => decide (y ≠ w)) = p.support.toList :=
          List.filter_eq_self.2 (fun u hu => decide_eq_true (fun heq => by
            subst heq; exact hw_p (Finset.mem_toList.1 hu)))
        simp only [elimClause, tropClause_def]
        rw [hfilt]
        refine List.map_congr_left fun u _ => hg_def w u
      obtain ⟨ext_r, hs_r, hhas_r, hlen_r, hb_r⟩ := ih hrest_q hseq hhas hbd
      refine ⟨ext_r, hs_r, fun x hx => ?_, ?_, hb_r⟩
      · rcases List.mem_cons.1 hx with rfl | hx'
        · change HasLPClause (cur ++ ext_r) (elimClause p.support.toList x)
          rw [hf_eq]; exact hasLPClause_mono (hhas x hw_q)
        · exact hhas_r x hx'
      · simp only [List.length_cons]; omega

private theorem resLP_elim_pivot_aux {V : Type*} [DecidableEq V] {φ : CNF V}
    {p q : TropPoly (Literal V)}
    {bV bC bK : ℕ}
    (g : (Literal V →₀ ℕ) → (Literal V →₀ ℕ) → AffForm V)
    (hg_def : ∀ w u,
      g w u = tropMonomSubAff (tropValRat (q.coeff w)) w (tropValRat (p.coeff u)) u)
    (hg_bd : ∀ w ∈ q.support, ∀ u ∈ p.support,
      (g w u).coeff.support.card ≤ bV ∧ (∀ v : V, ((g w u).coeff v).natAbs.size ≤ bC) ∧
      ratBitSize (g w u).const ≤ bK)
    (hneg : ∀ u ∈ p.support,
      tropValRat (q.coeff u) < tropValRat (p.coeff u) ∧
      ratBitSize (tropValRat (q.coeff u) - tropValRat (p.coeff u)) ≤ bK ∧
      ratBitSize (tropValRat (p.coeff u) - tropValRat (q.coeff u)) ≤ bK)
    (hres_bd : ∀ w ∈ q.support, ∀ pivot ∈ p.support, ∀ m ∈ p.support,
      ((g w pivot).add (g pivot m)).coeff.support.card ≤ bV ∧
      (∀ v : V, (((g w pivot).add (g pivot m)).coeff v).natAbs.size ≤ bC) ∧
      ratBitSize ((g w pivot).add (g pivot m)).const ≤ bK)
    (pivot : Literal V →₀ ℕ) (rest ws : List (Literal V →₀ ℕ))
    (hpivot : pivot ∈ p.support) (hpivot_q : pivot ∈ q.support)
    (hrest_p : ∀ m ∈ rest, m ∈ p.support)
    (hws_q : ∀ w ∈ ws, w ∈ q.support)
    {cur : List (ResLPStep V)} (hseq : IsResLPSeq φ cur)
    (hpivot_has : HasLPClause cur (rest.map (g pivot ·)))
    (hprev_has : ∀ w ∈ ws,
      HasLPClause cur (((pivot :: rest).filter fun x => decide (x ≠ w)).map (g w ·)))
    (hbd : ResLPTraceBounded bV bC bK cur) :
    let elimClause := fun rem w => (rem.filter fun x => decide (x ≠ w)).map (g w ·)
    ∃ ext : List (ResLPStep V),
      IsResLPSeq φ (cur ++ ext) ∧
      (∀ w ∈ ws, HasLPClause (cur ++ ext) (elimClause rest w)) ∧
      ext.length ≤ ws.length * (9 * rest.length + 6) ∧
      ResLPTraceBounded bV bC bK (cur ++ ext) := by
  classical
  induction ws generalizing cur with
  | nil =>
    exact ⟨[], by simpa using hseq, fun _ h => by simp at h, by simp, by simpa using hbd⟩
  | cons w wtail ih =>
    have hw_q : w ∈ q.support := hws_q w List.mem_cons_self
    have hwt_q : ∀ x ∈ wtail, x ∈ q.support := fun x hx => hws_q x (List.mem_cons_of_mem _ hx)
    let elimClause : List (Literal V →₀ ℕ) → (Literal V →₀ ℕ) → LPClause V := fun rem x =>
      (rem.filter fun y => decide (y ≠ x)).map (g x ·)
    by_cases hwp : w = pivot
    · subst hwp
      have heq_f : (((w :: rest).filter fun y => decide (y ≠ w)).map (g w ·)) =
          elimClause rest w := by
        dsimp only [elimClause]
        rw [List.filter_cons, decide_eq_false (not_not.2 rfl)]
        simp
      obtain ⟨ext_r, hs_r, hhas_r, hlen_r, hb_r⟩ := ih hwt_q hseq hpivot_has
        (fun x hx => hprev_has x (List.mem_cons_of_mem _ hx)) hbd
      refine ⟨ext_r, hs_r, fun x hx => ?_, ?_, hb_r⟩
      · rcases List.mem_cons.1 hx with rfl | hx'
        · change HasLPClause (cur ++ ext_r) (elimClause rest x)
          rw [← heq_f]; exact hasLPClause_mono (hprev_has x List.mem_cons_self)
        · exact hhas_r x hx'
      · simp only [List.length_cons, Nat.succ_mul] at hlen_r ⊢; omega
    · have hbd_er : ∀ f ∈ elimClause rest w,
          f.coeff.support.card ≤ bV ∧ (∀ v : V, (f.coeff v).natAbs.size ≤ bC) ∧
          ratBitSize f.const ≤ bK := by
        intro f hf
        rw [List.mem_map] at hf
        obtain ⟨u, hu, rfl⟩ := hf
        exact hg_bd w hw_q u (hrest_p u (List.mem_filter.1 hu).1)
      have hbd_gw : (g w pivot).coeff.support.card ≤ bV ∧
          (∀ v : V, ((g w pivot).coeff v).natAbs.size ≤ bC) ∧
          ratBitSize (g w pivot).const ≤ bK := hg_bd w hw_q pivot hpivot
      have hw_sub1 : ∀ f ∈ ((pivot :: rest).filter fun y => decide (y ≠ w)).map (g w ·),
          f ∈ (g w pivot :: elimClause rest w) := by
        intro f hf
        rw [List.mem_map] at hf
        obtain ⟨u, hu, rfl⟩ := hf
        rw [List.mem_filter] at hu
        rcases List.mem_cons.1 hu.1 with rfl | hu_r
        · exact List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨u, List.mem_filter.2 ⟨hu_r, hu.2⟩, rfl⟩)
      let w1 : ResLPStep V := .weaken (((pivot :: rest).filter fun y => decide (y ≠ w)).map (g w ·))
        (g w pivot :: elimClause rest w) hw_sub1
      have hs1 := isResLPSeq_append_step hseq w1 trivial (fun pr hpr => by
        simp only [w1, ResLPStep.prems_def, List.mem_singleton] at hpr; subst hpr
        exact hprev_has w List.mem_cons_self)
      have hb1 := resLPTraceBounded_append_step hbd (s := w1) (fun f hf => by
        simp only [w1, ResLPStep.concl_def] at hf
        rcases List.mem_cons.1 hf with rfl | hf'
        · exact hbd_gw
        · exact hbd_er f hf')
      have hbd_H : ∀ h ∈ rest.map (g pivot ·),
          h.coeff.support.card ≤ bV ∧ (∀ v : V, (h.coeff v).natAbs.size ≤ bC) ∧
          ratBitSize h.const ≤ bK := by
        intro h hh; rw [List.mem_map] at hh; obtain ⟨m, hm, rfl⟩ := hh
        exact hg_bd pivot hpivot_q m (hrest_p m hm)
      have hbd_add : ∀ h ∈ rest.map (g pivot ·),
          ((g w pivot).add h).coeff.support.card ≤ bV ∧
          (∀ v : V, (((g w pivot).add h).coeff v).natAbs.size ≤ bC) ∧
          ratBitSize ((g w pivot).add h).const ≤ bK := by
        intro h hh; rw [List.mem_map] at hh; obtain ⟨m, hm, rfl⟩ := hh
        exact hres_bd w hw_q pivot hpivot m (hrest_p m hm)
      obtain ⟨ext_res, hs_res, hm_res, hl_res, hb_res⟩ := resLP_resolve_list hs1
        (hasLPClause_append_last cur w1) (hasLPClause_mono hpivot_has) hb1 hbd_gw hbd_er
        hbd_H hbd_add
      let todo := (rest.map (g pivot ·)).map (fun h => (g w pivot).add h)
      let w2 : ResLPStep V := .weaken (todo ++ elimClause rest w) (elimClause rest w ++ todo)
        (fun x hx => by simp only [List.mem_append] at hx ⊢; tauto)
      have hs2 := isResLPSeq_append_step hs_res w2 trivial (fun pr hpr => by
        simp only [w2, ResLPStep.prems_def, List.mem_singleton] at hpr; subst hpr; exact hm_res)
      have hbd_todo : ∀ a ∈ todo, a.coeff.support.card ≤ bV ∧
          (∀ v : V, (a.coeff v).natAbs.size ≤ bC) ∧ ratBitSize a.const ≤ bK := by
        intro a ha
        rw [List.mem_map] at ha; obtain ⟨h, hh, rfl⟩ := ha; exact hbd_add h hh
      have hb2 := resLPTraceBounded_append_step hb_res (s := w2) (fun f hf => by
        simp only [w2, ResLPStep.concl_def] at hf
        rcases List.mem_append.1 hf with hf1 | hf2
        · exact hbd_er f hf1
        · exact hbd_todo f hf2)
      let δ := tropValRat (p.coeff pivot) - tropValRat (q.coeff pivot)
      have hδ_nn : 0 ≤ δ := sub_nonneg.2 (hneg pivot hpivot).1.le
      have hδ_sz : ratBitSize δ ≤ bK := (hneg pivot hpivot).2.2
      have hshift_eq : ∀ m : Literal V →₀ ℕ,
          ((g w pivot).add (g pivot m)).add ⟨0, δ⟩ = g w m := by
        intro m
        rw [hg_def, hg_def, hg_def, tropMonomSubAff_elim_step]
        simp only [AffForm.add_def, add_zero]
        congr 1; simp only [tropMonomSubAff_def]; dsimp [δ]; ring
      have hbd_sh : ∀ a ∈ todo,
          ratBitSize δ ≤ bK ∧
          (a.add ⟨0, δ⟩).coeff.support.card ≤ bV ∧
          (∀ v : V, ((a.add ⟨0, δ⟩).coeff v).natAbs.size ≤ bC) ∧
          ratBitSize (a.add ⟨0, δ⟩).const ≤ bK := by
        intro a ha
        rw [List.mem_map] at ha; obtain ⟨h, hh, rfl⟩ := ha
        rw [List.mem_map] at hh; obtain ⟨m, hm, rfl⟩ := hh
        rw [hshift_eq m]
        exact ⟨hδ_sz, hg_bd w hw_q m (hrest_p m hm)⟩
      obtain ⟨ext_sh, hs_sh, hm_sh, hl_sh, hb_sh⟩ := resLP_shift_list_map hs2
        (elimClause rest w) todo (fun _ => δ)
        (hasLPClause_append_last ((cur ++ [w1]) ++ ext_res) w2)
        (fun _ _ => hδ_nn) hb2 hbd_er hbd_todo hbd_sh
      have hpost_elem : ∀ f ∈ todo.map (fun a => a.add ⟨0, δ⟩), ∃ m ∈ rest, f = g w m := by
        intro f hf
        rw [List.mem_map] at hf; obtain ⟨a, ha, rfl⟩ := hf
        rw [List.mem_map] at ha; obtain ⟨h, hh, rfl⟩ := ha
        rw [List.mem_map] at hh; obtain ⟨m, hm, rfl⟩ := hh
        exact ⟨m, hm, hshift_eq m⟩
      have hfin_one : ∃ ext_f : List (ResLPStep V),
          IsResLPSeq φ ((((cur ++ [w1]) ++ ext_res) ++ [w2]) ++ ext_sh ++ ext_f) ∧
          HasLPClause ((((cur ++ [w1]) ++ ext_res) ++ [w2]) ++ ext_sh ++ ext_f)
            (elimClause rest w) ∧
          ext_f.length ≤ 2 ∧
          ResLPTraceBounded bV bC bK
            ((((cur ++ [w1]) ++ ext_res) ++ [w2]) ++ ext_sh ++ ext_f) := by
        let cur3 := (((cur ++ [w1]) ++ ext_res) ++ [w2]) ++ ext_sh
        have hs_c3 : IsResLPSeq φ cur3 := by simpa [cur3] using hs_sh
        have hm_c3 : HasLPClause cur3 (elimClause rest w ++ todo.map fun a => a.add ⟨0, δ⟩) := by
          simpa [cur3] using hm_sh
        have hb_c3 : ResLPTraceBounded bV bC bK cur3 := by simpa [cur3] using hb_sh
        by_cases hwr : w ∈ rest
        · have hw_p : w ∈ p.support := hrest_p w hwr
          let cw := tropValRat (q.coeff w) - tropValRat (p.coeff w)
          have hcw_neg : cw < 0 := sub_neg.2 (hneg w hw_p).1
          have hww_eq : g w w = ⟨0, cw⟩ := by rw [hg_def]; exact tropMonomSubAff_self _ _ w
          have hw_sub_f : ∀ f ∈ elimClause rest w ++ todo.map (fun a => a.add ⟨0, δ⟩),
              f ∈ (⟨0, cw⟩ : AffForm V) :: elimClause rest w := by
            intro f hf
            rcases List.mem_append.1 hf with hf1 | hf2
            · exact List.mem_cons_of_mem _ hf1
            · obtain ⟨m, hm, rfl⟩ := hpost_elem f hf2
              by_cases hmw : m = w
              · subst hmw; rw [hww_eq]; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, List.mem_filter.2
                  ⟨hm, decide_eq_true hmw⟩, rfl⟩)
          let w3 : ResLPStep V := .weaken (elimClause rest w ++ todo.map fun a => a.add ⟨0, δ⟩)
            (⟨0, cw⟩ :: elimClause rest w) hw_sub_f
          let d3 : ResLPStep V := .dropNegConst cw hcw_neg (elimClause rest w)
          have hs_w3 := isResLPSeq_append_step hs_c3 w3 trivial (fun pr hpr => by
            simp only [w3, ResLPStep.prems_def, List.mem_singleton] at hpr; subst hpr; exact hm_c3)
          have hs_d3 := isResLPSeq_append_step hs_w3 d3 trivial (fun pr hpr => by
            simp only [d3, ResLPStep.prems_def, List.mem_singleton] at hpr; subst hpr
            exact hasLPClause_append_last cur3 w3)
          have hcw_bd : (⟨0, cw⟩ : AffForm V).coeff.support.card ≤ bV ∧
              (∀ v : V, ((⟨0, cw⟩ : AffForm V).coeff v).natAbs.size ≤ bC) ∧
              ratBitSize (⟨0, cw⟩ : AffForm V).const ≤ bK :=
            ⟨by simp, fun _ => by simp, (hneg w hw_p).2.1⟩
          have hb_w3 := resLPTraceBounded_append_step hb_c3 (s := w3) (fun f hf => by
            simp only [w3, ResLPStep.concl_def] at hf
            rcases List.mem_cons.1 hf with rfl | hf'
            · exact hcw_bd
            · exact hbd_er f hf')
          have hb_d3 := resLPTraceBounded_append_step hb_w3 (s := d3) (fun f hf => by
            simp only [d3, ResLPStep.concl_def] at hf; exact hbd_er f hf)
          exact ⟨[w3, d3], by simpa [cur3, List.append_assoc] using hs_d3,
            by simpa [cur3, d3, ResLPStep.concl_def, List.append_assoc] using
              hasLPClause_append_last (cur3 ++ [w3]) d3,
            by simp, by simpa [cur3, List.append_assoc] using hb_d3⟩
        · have hw_sub_f : ∀ f ∈ elimClause rest w ++ todo.map (fun a => a.add ⟨0, δ⟩),
              f ∈ elimClause rest w := by
            intro f hf
            rcases List.mem_append.1 hf with hf1 | hf2
            · exact hf1
            · obtain ⟨m, hm, rfl⟩ := hpost_elem f hf2
              have hmw : m ≠ w := fun heq => by subst heq; exact hwr hm
              exact List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm, decide_eq_true hmw⟩, rfl⟩
          let w3 : ResLPStep V := .weaken (elimClause rest w ++ todo.map fun a => a.add ⟨0, δ⟩)
            (elimClause rest w) hw_sub_f
          have hs_w3 := isResLPSeq_append_step hs_c3 w3 trivial (fun pr hpr => by
            simp only [w3, ResLPStep.prems_def, List.mem_singleton] at hpr; subst hpr; exact hm_c3)
          have hb_w3 := resLPTraceBounded_append_step hb_c3 (s := w3) (fun f hf => by
            simp only [w3, ResLPStep.concl_def] at hf; exact hbd_er f hf)
          exact ⟨[w3], by simpa [cur3, List.append_assoc] using hs_w3,
            by simpa [cur3, w3, ResLPStep.concl_def, List.append_assoc] using
              hasLPClause_append_last cur3 w3,
            by simp, by simpa [cur3, List.append_assoc] using hb_w3⟩
      obtain ⟨ext_f, hs_f, hm_f, hl_f, hb_f⟩ := hfin_one
      let stepExt := ([w1] ++ ext_res ++ [w2] ++ ext_sh) ++ ext_f
      have hcur_step : cur ++ stepExt =
          ((((cur ++ [w1]) ++ ext_res) ++ [w2]) ++ ext_sh) ++ ext_f := by
        simp [stepExt, List.append_assoc]
      have hpivot_step : HasLPClause (cur ++ stepExt) (rest.map (g pivot ·)) :=
        hasLPClause_mono hpivot_has
      have hprev_step : ∀ x ∈ wtail,
          HasLPClause (cur ++ stepExt)
            (((pivot :: rest).filter fun y => decide (y ≠ x)).map (g x ·)) :=
        fun x hx => hasLPClause_mono (hprev_has x (List.mem_cons_of_mem _ hx))
      obtain ⟨ext_r, hs_r, hhas_r, hlen_r, hb_r⟩ := ih hwt_q
        (by rw [hcur_step]; exact hs_f) hpivot_step hprev_step (by rw [hcur_step]; exact hb_f)
      refine ⟨stepExt ++ ext_r,
        by rw [← List.append_assoc]; exact hs_r, fun x hx => ?_, ?_,
        by rw [← List.append_assoc]; exact hb_r⟩
      · rcases List.mem_cons.1 hx with rfl | hx'
        · have hm' := hasLPClause_mono (ext := ext_r) hm_f
          rw [← List.append_assoc, hcur_step]; exact hm'
        · rw [← List.append_assoc]; exact hhas_r x hx'
      · have hlen_todo : todo.length = rest.length := by simp [todo]
        have hlen_res : ext_res.length ≤ 3 * rest.length + 2 := by
          simpa [List.length_map] using hl_res
        have hlen_sh : ext_sh.length ≤ 6 * rest.length := by
          simpa [hlen_todo] using hl_sh
        have hstep_le : stepExt.length ≤ 9 * rest.length + 6 := by
          simp only [stepExt, List.length_append, List.length_singleton]
          omega
        simp only [List.length_append, List.length_cons]
        rw [Nat.succ_mul]
        omega

/-- Eliminates a terminal inequality `p ≤ q` with `strictSucc p q` and `0 ∈ q.support` in
`Res(LP)` via `O(t^3)` Fourier–Motzkin variable elimination. -/
theorem resLP_elim_strictSucc {V : Type*} {φ : CNF V} {steps : List (ResLPStep V)}
    (hseq : IsResLPSeq φ steps) {p q : TropPoly (Literal V)}
    (hstrict : strictSucc p q) (hq0 : (0 : Literal V →₀ ℕ) ∈ q.support)
    {bT bV_in bC_in bD_in : ℕ} (hbC_pos : 1 ≤ bC_in) (hbD_pos : 1 ≤ bD_in)
    (hpT : p.support.card ≤ bT)
    (hpC : ∀ m ∈ p.support, ∃ r : ℚ, p.coeff m = ofRat r ∧ ratBitSize r ≤ bC_in)
    (hqC : ∀ m ∈ q.support, ∃ r : ℚ, q.coeff m = ofRat r ∧ ratBitSize r ≤ bC_in)
    (hpD : ∀ m ∈ p.support, ∀ l : Literal V, (m l).size ≤ bD_in)
    (hqD : ∀ m ∈ q.support, ∀ l : Literal V, (m l).size ≤ bD_in)
    (hpV : (@Finset.biUnion _ _ (Classical.decEq V) p.support
      (fun m => @Finset.image _ _ (Classical.decEq V) Prod.fst m.support)).card ≤ bV_in)
    (hqV : (@Finset.biUnion _ _ (Classical.decEq V) q.support
      (fun m => @Finset.image _ _ (Classical.decEq V) Prod.fst m.support)).card ≤ bV_in)
    (hhas : ∀ w ∈ q.support, HasLPClause steps (tropClause p q w))
    (hb_steps : ResLPTraceBounded (2 * bV_in + 1) (bD_in + 4)
      (40 * (bC_in + bD_in + bV_in.size + 6)) steps) :
    ∃ ext : List (ResLPStep V),
      IsResLPSeq φ (steps ++ ext) ∧
      HasLPClause (steps ++ ext) [] ∧
      ext.length ≤ 10 * (bT + 1) ^ 3 ∧
      ResLPTraceBounded (2 * bV_in + 1) (bD_in + 4)
        (40 * (bC_in + bD_in + bV_in.size + 6)) (steps ++ ext) := by
  classical
  let bV : ℕ := 2 * bV_in + 1
  let bC : ℕ := bD_in + 4
  let bK : ℕ := 40 * (bC_in + bD_in + bV_in.size + 6)
  let g : (Literal V →₀ ℕ) → (Literal V →₀ ℕ) → AffForm V := fun w u =>
    tropMonomSubAff (tropValRat (q.coeff w)) w (tropValRat (p.coeff u)) u
  let elimClause : List (Literal V →₀ ℕ) → (Literal V →₀ ℕ) → LPClause V := fun rem w =>
    (rem.filter fun x => decide (x ≠ w)).map (g w ·)
  have hmem_q : ∀ u ∈ p.support, u ∈ q.support ∧ q.coeff u < p.coeff u := by
    intro u hu
    have hlt := hstrict u hu
    refine ⟨?_, hlt⟩
    rw [MvPolynomial.mem_support_iff]
    exact ne_of_lt (lt_of_lt_of_le hlt (MinTropical.le_zero _))
  have hg_bd : ∀ w ∈ q.support, ∀ u ∈ p.support,
      (g w u).coeff.support.card ≤ bV ∧ (∀ v : V, ((g w u).coeff v).natAbs.size ≤ bC) ∧
      ratBitSize (g w u).const ≤ bK := by
    intro w hw u hu
    have hwu := poly_coeff_rat_bound hqC hqD hw
    have huu := poly_coeff_rat_bound hpC hpD hu
    have hmb := tropMonomSubAff_bounds huu.2.1 hwu.2.1 huu.2.2 hwu.2.2
      (monom_vars_le_poly_vars hpV hu) (monom_vars_le_poly_vars hqV hw)
    exact ⟨hmb.1.trans (by omega), fun v => (hmb.2.1 v).trans (by omega),
      hmb.2.2.trans (by omega)⟩
  have hneg_diff : ∀ u ∈ p.support,
      tropValRat (q.coeff u) < tropValRat (p.coeff u) ∧
      ratBitSize (tropValRat (q.coeff u) - tropValRat (p.coeff u)) ≤ bK ∧
      ratBitSize (tropValRat (p.coeff u) - tropValRat (q.coeff u)) ≤ bK := by
    intro u hu
    obtain ⟨hu_q, hlt⟩ := hmem_q u hu
    have huq := poly_coeff_rat_bound hqC hqD hu_q
    have hup := poly_coeff_rat_bound hpC hpD hu
    have hlt_rat : tropValRat (q.coeff u) < tropValRat (p.coeff u) := by
      rw [← ofRat_lt_ofRat, ← huq.1, ← hup.1]; exact hlt
    have hs1 : ratBitSize (tropValRat (q.coeff u) - tropValRat (p.coeff u)) ≤ bK :=
      (ratBitSize_sub_le _ _).trans (by omega)
    have hs2 : ratBitSize (tropValRat (p.coeff u) - tropValRat (q.coeff u)) ≤ bK :=
      (ratBitSize_sub_le _ _).trans (by omega)
    exact ⟨hlt_rat, hs1, hs2⟩
  have hres_bd : ∀ w ∈ q.support, ∀ pivot ∈ p.support, ∀ m ∈ p.support,
      ((g w pivot).add (g pivot m)).coeff.support.card ≤ bV ∧
      (∀ v : V, (((g w pivot).add (g pivot m)).coeff v).natAbs.size ≤ bC) ∧
      ratBitSize ((g w pivot).add (g pivot m)).const ≤ bK := by
    intro w hw pivot hpiv m hm
    have heq : (g w pivot).add (g pivot m) =
        (g w m).add ⟨0, tropValRat (q.coeff pivot) - tropValRat (p.coeff pivot)⟩ :=
      tropMonomSubAff_elim_step _ _ _ _ w pivot m
    rw [heq]
    have hwm := hg_bd w hw m hm
    have hpiv_sz := (hneg_diff pivot hpiv).2.1
    have hpiv_q := (hmem_q pivot hpiv).1
    have hwu := poly_coeff_rat_bound hqC hqD hw
    have hmu := poly_coeff_rat_bound hpC hpD hm
    have hmb := tropMonomSubAff_bounds hmu.2.1 hwu.2.1 hmu.2.2 hwu.2.2
      (monom_vars_le_poly_vars hpV hm) (monom_vars_le_poly_vars hqV hw)
    have hwm_c : ratBitSize (g w m).const ≤ 8 * (bC_in + bD_in + bV_in.size + 4) := hmb.2.2
    have hpu := poly_coeff_rat_bound hpC hpD hpiv
    have hqu := poly_coeff_rat_bound hqC hqD hpiv_q
    have hdiff_small :
        ratBitSize (tropValRat (q.coeff pivot) - tropValRat (p.coeff pivot)) ≤ 4 * bC_in + 1 :=
      (ratBitSize_sub_le _ _).trans (by omega)
    refine ⟨by simpa [AffForm.add_def] using hwm.1,
      fun v => by simpa [AffForm.add_def] using hwm.2.1 v, ?_⟩
    simp only [AffForm.add_def]
    exact (ratBitSize_add_le _ _).trans (by dsimp only [bK]; omega)
  let ws0 := (0 : Literal V →₀ ℕ) :: p.support.toList
  have hws0_q : ∀ w ∈ ws0, w ∈ q.support := fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw'
    · exact hq0
    · exact (hmem_q w (Finset.mem_toList.1 hw')).1
  obtain ⟨ext0, hs0, hhas0, hlen0, hb0⟩ := resLP_elim_init_aux g (fun _ _ => rfl) hg_bd
    (fun u hu => ⟨(hneg_diff u hu).1, (hneg_diff u hu).2.1⟩) ws0 hws0_q hseq hhas hb_steps
  have hloop : ∀ (rem : List (Literal V →₀ ℕ)), rem.Nodup → (∀ u ∈ rem, u ∈ p.support) →
      ∀ cur : List (ResLPStep V),
        IsResLPSeq φ cur →
        (∀ w, w = 0 ∨ w ∈ rem → HasLPClause cur (elimClause rem w)) →
        ResLPTraceBounded bV bC bK cur →
        ∃ ext : List (ResLPStep V),
          IsResLPSeq φ (cur ++ ext) ∧
          HasLPClause (cur ++ ext) [] ∧
          ext.length ≤ rem.length * (rem.length + 1) * (9 * rem.length + 6) ∧
          ResLPTraceBounded bV bC bK (cur ++ ext) := by
    intro rem
    induction rem with
    | nil =>
      intro _ _ cur hsc hhc hbc
      have h0 : HasLPClause cur (elimClause [] 0) := hhc 0 (Or.inl rfl)
      have he : elimClause [] 0 = [] := rfl
      rw [he] at h0
      exact ⟨[], by simpa using hsc, by simpa using h0, by simp, by simpa using hbc⟩
    | cons pivot rest ih =>
      intro hnd hrem_p cur hsc hhc hbc
      have hpiv_p : pivot ∈ p.support := hrem_p pivot List.mem_cons_self
      have hpiv_q : pivot ∈ q.support := (hmem_q pivot hpiv_p).1
      have hpiv_not : pivot ∉ rest := (List.nodup_cons.1 hnd).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.1 hnd).2
      have hrest_p : ∀ m ∈ rest, m ∈ p.support := fun m hm => hrem_p m (List.mem_cons_of_mem _ hm)
      have hpiv_clause : elimClause (pivot :: rest) pivot = rest.map (g pivot ·) := by
        dsimp only [elimClause]
        rw [List.filter_cons, decide_eq_false (not_not.2 rfl)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hfilt : (rest.filter fun x => decide (x ≠ pivot)) = rest :=
          List.filter_eq_self.2 (fun m hm => decide_eq_true (fun heq => by
            subst heq; exact hpiv_not hm))
        rw [hfilt]
      have hpiv_has : HasLPClause cur (rest.map (g pivot ·)) := by
        rw [← hpiv_clause]
        exact hhc pivot (Or.inr List.mem_cons_self)
      let ws := (0 : Literal V →₀ ℕ) :: rest
      have hws_q : ∀ w ∈ ws, w ∈ q.support := fun w hw => by
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact hq0
        · exact (hmem_q w (hrest_p w hw')).1
      have hprev : ∀ w ∈ ws,
          HasLPClause cur (((pivot :: rest).filter fun x => decide (x ≠ w)).map (g w ·)) := by
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact hhc 0 (Or.inl rfl)
        · exact hhc w (Or.inr (List.mem_cons_of_mem _ hw'))
      obtain ⟨ext1, hs1, hhas1, hlen1, hb1⟩ := resLP_elim_pivot_aux g (fun _ _ => rfl) hg_bd
        hneg_diff hres_bd pivot rest ws hpiv_p hpiv_q hrest_p hws_q hsc hpiv_has hprev hbc
      have hnext_has : ∀ w, w = 0 ∨ w ∈ rest → HasLPClause (cur ++ ext1) (elimClause rest w) := by
        intro w hw
        rcases hw with rfl | hw'
        · exact hhas1 0 List.mem_cons_self
        · exact hhas1 w (List.mem_cons_of_mem _ hw')
      obtain ⟨ext2, hs2, hhas2, hlen2, hb2⟩ := ih hrest_nd hrest_p (cur ++ ext1) hs1 hnext_has hb1
      refine ⟨ext1 ++ ext2, by simpa [List.append_assoc] using hs2,
        by simpa [List.append_assoc] using hhas2, ?_,
        by simpa [List.append_assoc] using hb2⟩
      have hlen_ws : ws.length = rest.length + 1 := rfl
      rw [hlen_ws] at hlen1
      simp only [List.length_append, List.length_cons]
      have hcalc : (rest.length + 1) * (9 * rest.length + 6) +
          rest.length * (rest.length + 1) * (9 * rest.length + 6) ≤
          (rest.length + 1) * (rest.length + 1 + 1) * (9 * (rest.length + 1) + 6) := by
        nlinarith
      exact (Nat.add_le_add hlen1 hlen2).trans hcalc
  have hhas0_inv : ∀ w, w = 0 ∨ w ∈ p.support.toList →
      HasLPClause (steps ++ ext0) (elimClause p.support.toList w) := by
    intro w hw
    rcases hw with rfl | hw'
    · exact hhas0 0 List.mem_cons_self
    · exact hhas0 w (List.mem_cons_of_mem _ hw')
  obtain ⟨ext1, hs1, hhas1, hlen1, hb1⟩ := hloop p.support.toList (Finset.nodup_toList _)
    (fun u hu => Finset.mem_toList.1 hu) (steps ++ ext0) hs0 hhas0_inv hb0
  refine ⟨ext0 ++ ext1, by simpa [List.append_assoc] using hs1,
    by simpa [List.append_assoc] using hhas1, ?_, by simpa [List.append_assoc] using hb1⟩
  have hlen_p : p.support.toList.length ≤ bT := by rw [Finset.length_toList]; exact hpT
  have hws0_len : ws0.length ≤ bT + 1 := by
    simp only [ws0, List.length_cons]; omega
  have h0_le : ext0.length ≤ 2 * (bT + 1) := hlen0.trans (Nat.mul_le_mul_left 2 hws0_len)
  have h1_le : ext1.length ≤ bT * (bT + 1) * (9 * bT + 6) := by
    refine hlen1.trans ?_
    exact Nat.mul_le_mul (Nat.mul_le_mul hlen_p (Nat.add_le_add_right hlen_p 1))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hlen_p) 6)
  have htot : 2 * (bT + 1) + bT * (bT + 1) * (9 * bT + 6) ≤ 10 * (bT + 1) ^ 3 := by
    nlinarith
  simp only [List.length_append]
  omega

end StrictSuccElim

section Theorem23Main

/-- **Theorem 23 (Backward Direction)**: every `MP-PCR + (⊙RES)` refutation of
`bool01Axioms V ∪ cnfToI φ` with complexity `hC : MPPCComplexity ls` can be simulated by a
`Res(LP)` refutation of `φ` of polynomial length `O(ls.length * t^3 + t^3)` and polynomial
coefficient/variable bit-size. -/
theorem theorem23_mpPCR_to_resLP {V : Type*} {φ : CNF V}
    {ls : List (TropIneq (Literal V))} (hC : MPPCComplexity ls)
    (href : IsMPPCRefutation true (bool01Axioms V ∪ cnfToI φ) ls) :
    ∃ steps : List (ResLPStep V),
      IsResLPRefutation φ steps ∧
      steps.length ≤
        ls.length * (12 * (hC.maxTerms + 1) ^ 3 + 10 * (hC.maxTerms + 1) + 10) +
          10 * (hC.maxTerms + 1) ^ 3 ∧
      ResLPTraceBounded (2 * hC.maxVars + 1) (hC.maxDegBit + 4)
        (40 * (hC.maxCoeffBit + hC.maxDegBit + hC.maxVars.size + 6)) steps := by
  obtain ⟨steps0, hseq0, hhas0, hlen0, hbd0⟩ := isMPPCProof_to_resLP href.1 hC
  obtain ⟨I, hI_mem, hstrict, h0_sup⟩ := href.2
  obtain ⟨hpT, _⟩ := hC.terms_bound I hI_mem
  obtain ⟨hpV, hqV⟩ := hC.vars_bound I hI_mem
  obtain ⟨hpC, hqC, hpD, hqD⟩ := hC.trace_bound I hI_mem
  obtain ⟨ext, hs1, hhas1, hlen1, hbd1⟩ := resLP_elim_strictSucc hseq0 hstrict h0_sup
    hC.coeffBit_pos hC.degBit_pos hpT hpC hqC hpD hqD hpV hqV (hhas0 I hI_mem) hbd0
  obtain ⟨k, hk, hkc⟩ := hhas1
  refine ⟨steps0 ++ ext, ⟨hs1, ⟨k, hk, hkc⟩⟩, ?_, hbd1⟩
  simp only [List.length_append]
  omega

/-- **Theorem 23 (Full Equivalence)**: over `{0, 1}` dual variables, `MP-PCR + (⊙RES)` and
`Res(LP)` are polynomially equivalent for refuting CNF formulas `φ`. -/
theorem theorem23_mpPCR_res_equiv_resLP {V : Type*} (φ : CNF V) :
    (∀ (steps : List (ResLPStep V)) (hC : ResLPComplexity φ steps),
      IsResLPRefutation φ steps →
      ∃ ls : List (TropIneq (Literal V)),
        IsMPPCRefutation true (bool01Axioms V ∪ cnfToI φ) ls ∧
        ls.length ≤ steps.length * (2 * (max hC.maxVars 1) *
          (8 * (hC.maxBit + (max hC.maxVars 1).size + 4) + 12) +
          3 * hC.maxClauseLen + 4 * (hC.maxBit + (max hC.maxVars 1).size + 4) + 15) + 1 ∧
        mppcTraceBounded (30 * (hC.maxBit + (max hC.maxVars 1).size + 4) + 30)
          (6 * (hC.maxBit + (max hC.maxVars 1).size + 4) + 20) ls) ∧
    (∀ (ls : List (TropIneq (Literal V))) (hC : MPPCComplexity ls),
      IsMPPCRefutation true (bool01Axioms V ∪ cnfToI φ) ls →
      ∃ steps : List (ResLPStep V),
        IsResLPRefutation φ steps ∧
        steps.length ≤
          ls.length * (12 * (hC.maxTerms + 1) ^ 3 + 10 * (hC.maxTerms + 1) + 10) +
            10 * (hC.maxTerms + 1) ^ 3 ∧
        ResLPTraceBounded (2 * hC.maxVars + 1) (hC.maxDegBit + 4)
          (40 * (hC.maxCoeffBit + hC.maxDegBit + hC.maxVars.size + 6)) steps) :=
  ⟨fun _ hC href => theorem23_resLP_to_mpPCR hC href,
   fun _ hC href => theorem23_mpPCR_to_resLP hC href⟩

end Theorem23Main

end Papers.lipics_stacs_2025_8
