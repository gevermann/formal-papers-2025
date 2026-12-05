module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.SequentGSim
public import Papers.arxiv_2505_20069.SequentGPrep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 4 (`mainlncs.tex:2087–2105`): `IndExtFrege + ∀red` P-Simulates Sequent Calculus `G`

This module completes the core of Section 4.4 by proving **Theorem 4** (`mainlncs.tex:2087`) for
both false and true prenex QBFs:
- `indExtFrege_psim_G_false_qf` / `indExtFrege_psim_G_false`: any **G** refutation of `Π A ⊢`
  (quantifier-free `A` or CNF `φ`) is p-simulated by an `IndExtFrege + ∀red` refutation in
  `O((gProofSize π)^3)` steps and `O(gProofSize π)` max formula size.
- `indExtFrege_psim_G_true_qf` / `indExtFrege_psim_G_true`: any **G** proof of `⊢ Π A` is reduced
  in **G** (via `gProof_prenex_dual` + `GProof.cut`) to a **G** refutation of `Π̄ ¬A ⊢` and
  hence p-simulated by an `IndExtFrege + ∀red` refutation of `Π̄ ¬A`.

## Main definitions

- `Papers.arxiv_2505_20069.litToQBF`, `Papers.arxiv_2505_20069.clauseToQBF`,
  `Papers.arxiv_2505_20069.cnfToQBF`, `Papers.arxiv_2505_20069.prenexToQBF`,
  `Papers.arxiv_2505_20069.qbfToProp`, `Papers.arxiv_2505_20069.dualPrenex`.

## Main results

- `Papers.arxiv_2505_20069.indExtFrege_psim_G_false_qf`,
  `Papers.arxiv_2505_20069.indExtFrege_psim_G_false`: **Theorem 4 (false QBFs,
  `mainlncs.tex:2087`)**.
- `Papers.arxiv_2505_20069.indExtFrege_psim_G_true_qf`,
  `Papers.arxiv_2505_20069.indExtFrege_psim_G_true`: **Theorem 4 (true QBFs,
  `mainlncs.tex:2102`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-- Left-to-right unfolding of a prenex QBF `P A` from its shifted encoding `qbfRename ρ (P A)`
using Lemmas 14 and 15 (`lem_Aunfold`, `lem_Eunfold`) and `encodeQBF`. -/
private theorem unfold_prenex :
    ∃ k B : ℕ, ∀ {P : PrenexPrefix ℕ} {A : QBF ℕ} {φ L₁ : List (Proposition ℕ)}
      {pfx1 : DQBFPrefix ℕ} {ρ : ℕ → ℕ} {s₀ : ℕ},
      let pfx0 := P.toDQBFPrefix
      qbfBoundVars A = ∅ →
      A.freeVars ⊆ (P.binders.map Prod.snd).toFinset →
      Function.Injective ρ →
      (∀ v, ρ v ∉ pfx0.allVars) →
      (∀ p ∈ P.binders, ρ p.2 ∈ pfx1.univVars) →
      VarsInPrefix pfx0 φ →
      VarsInPrefix pfx1 L₁ →
      pfx0.Extends pfx1 →
      QBFExtEnc pfx1 L₁ (qbfRename ρ (prenexToQBF P.binders A)) s₀ →
      Proposition.imp Proposition.verum (Proposition.neg (.atom s₀)) ∈ L₁ →
      let M := P.binders.length + A.size
      ∃ pfx2 L₂ e doneU,
        IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ (k * M ^ 2) (B * M) ∧
        QBFExtEnc pfx2 L₂ A e ∧
        StrategyOrdered pfx2 doneU ∧
        doneU.length ≤ P.binders.length ∧
        Proposition.imp (strategyConj doneU) (Proposition.neg (.atom e)) ∈ L₂ := by
  obtain ⟨kAU, BAU, hAU⟩ := lem_Aunfold
  obtain ⟨kEU, BEU, hEU⟩ := lem_Eunfold
  obtain ⟨nAC, BAC, hAC⟩ := frege_taut4 _ sch_aunfold_chain
  obtain ⟨nEC, BEC, hEC⟩ := frege_taut3 _ sch_eunfold_chain
  let k := kAU + kEU + nAC + nEC + 16
  let B := 64 * (BAU + BEU + BAC + BEC + 48)
  refine ⟨k, B, fun {P A φ L₁ pfx1 ρ s₀} => ?_⟩
  intro pfx0 hqf hAsub hρInj hρFresh hρU hφ hL₁ hext0 hs₀ hneg₀ M
  have hA1 : 1 ≤ A.size := qbfSize_pos_g A
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  -- Main invariant over splits `P.binders = done ++ rem`.
  have hloop : ∀ (rem done : List (Bool × ℕ)) (pfx : DQBFPrefix ℕ) (L : List (Proposition ℕ))
      (s_cur : ℕ) (doneU : List (ℕ × ℕ)),
      P.binders = done ++ rem →
      pfx0.Extends pfx →
      VarsInPrefix pfx L →
      (∀ p ∈ P.binders, ρ p.2 ∈ pfx.univVars) →
      let f_done : ℕ → ℕ := fun v => if v ∈ done.map Prod.snd then v else ρ v
      QBFExtEnc pfx L (qbfRename f_done (prenexToQBF rem A)) s_cur →
      StrategyOrdered pfx doneU →
      doneU.length ≤ done.length →
      (∀ q ∈ doneU, (false, q.1) ∈ done ∧ ∀ w ∈ pfx.deps q.2, (false, w) ∈ done) →
      Proposition.imp (strategyConj doneU) (Proposition.neg (.atom s_cur)) ∈ L →
      ∃ pfx2 L₂ e doneU₂,
        IndExtGrows pfx0 φ pfx L pfx2 L₂ (rem.length * (k * M)) (B * M) ∧
        QBFExtEnc pfx2 L₂ A e ∧
        StrategyOrdered pfx2 doneU₂ ∧
        doneU₂.length ≤ P.binders.length ∧
        Proposition.imp (strategyConj doneU₂) (Proposition.neg (.atom e)) ∈ L₂ := by
    intro rem
    induction rem with
    | nil =>
      intro done pfx L s_cur doneU hsplit hext hLv _ f_done hcur ho hlen _ hline
      have hPeq : P.binders = done := by simpa using hsplit
      have hQeq : qbfRename f_done (prenexToQBF [] A) = A := by
        simp only [prenexToQBF_nil]
        refine qbfRename_id_eq (fun v hv => ?_) (fun v hv => by simp [hqf] at hv)
        have hv' : v ∈ done.map Prod.snd := by
          rw [← hPeq]; exact List.mem_toFinset.1 (hAsub hv)
        simp only [f_done, hv', ↓reduceIte]
      rw [hQeq] at hcur
      exact ⟨pfx, L, s_cur, doneU, IndExtGrows.refl.mono (by simp) (by omega), hcur, ho,
        by rw [hPeq]; exact hlen, hline⟩
    | cons b rest ih =>
      intro done pfx L s_cur doneU hsplit hext hLv hρUp f_done hcur ho hlen hdoneU hline
      rcases b with ⟨q, x⟩
      have hnd_all : ((done ++ (q, x) :: rest).map Prod.snd).Nodup := hsplit ▸ P.nodup
      have hnd_app := List.nodup_append.1 (by simpa [List.map_append] using hnd_all)
      have hx_not_done : x ∉ done.map Prod.snd := fun h =>
        hnd_app.2.2 x h x List.mem_cons_self rfl
      have hx_not_rest : x ∉ rest.map Prod.snd := (List.nodup_cons.1 hnd_app.2.1).1
      have hfx : f_done x = ρ x := by simp only [f_done, hx_not_done, ↓reduceIte]
      let done' := done ++ [(q, x)]
      have hsplit' : P.binders = done' ++ rest := by
        rw [hsplit]; simp [done', List.append_assoc]
      let f_next : ℕ → ℕ := fun v => if v ∈ done'.map Prod.snd then v else ρ v
      let Q_next : QBF ℕ := qbfRename f_next (prenexToQBF rest A)
      let body_y : QBF ℕ := qbfRename f_done (prenexToQBF rest A)
      -- Helper: every free variable of `prenexToQBF rest A` is in `done'.map Prod.snd`.
      have hrest_fv : (prenexToQBF rest A).freeVars ⊆ (done'.map Prod.snd).toFinset := by
        intro v hv
        rw [qbfFreeVars_prenexToQBF, Finset.mem_sdiff] at hv
        have hvP := List.mem_toFinset.1 (hAsub hv.1)
        rw [hsplit', List.map_append, List.mem_append] at hvP
        exact List.mem_toFinset.2 (hvP.resolve_right (fun h => hv.2 (List.mem_toFinset.2 h)))
      have hQnext_fv_sub : Q_next.freeVars ⊆ (done'.map Prod.snd).toFinset := by
        intro w hw
        -- Compute free vars of `qbfRename f_next ...` directly.
        have hfv_ren : ∀ (g : ℕ → ℕ) (R : QBF ℕ) (u : ℕ), u ∈ (qbfRename g R).freeVars →
            ∃ v ∈ R.freeVars, g v = u := by
          intro g R
          induction R with
          | var v => intro u hu; simp only [qbfRename_var, QBF.freeVars_var,
            Finset.mem_singleton] at hu
                     exact ⟨v, by simp, hu.symm⟩
          | top | bot => intro u hu; simp at hu
          | not R ihR => intro u hu; exact ihR u (by simpa using hu)
          | and R₁ R₂ ih1 ih2 =>
            intro u hu; simp only [qbfRename_and, QBF.freeVars_and, Finset.mem_union] at hu
            rcases hu with h1 | h2
            · obtain ⟨v, hv, rfl⟩ := ih1 u h1; exact ⟨v, by simp [hv], rfl⟩
            · obtain ⟨v, hv, rfl⟩ := ih2 u h2; exact ⟨v, by simp [hv], rfl⟩
          | or R₁ R₂ ih1 ih2 =>
            intro u hu; simp only [qbfRename_or, QBF.freeVars_or, Finset.mem_union] at hu
            rcases hu with h1 | h2
            · obtain ⟨v, hv, rfl⟩ := ih1 u h1; exact ⟨v, by simp [hv], rfl⟩
            · obtain ⟨v, hv, rfl⟩ := ih2 u h2; exact ⟨v, by simp [hv], rfl⟩
          | ex z R ihR =>
            intro u hu; simp only [qbfRename_ex, QBF.freeVars_ex, Finset.mem_erase] at hu
            obtain ⟨v, hv, hgv⟩ := ihR u hu.2
            refine ⟨v, ?_, hgv⟩
            rw [QBF.freeVars_ex]
            exact Finset.mem_erase.2 ⟨fun h => hu.1 (h ▸ hgv.symm), hv⟩
          | all z R ihR =>
            intro u hu; simp only [qbfRename_all, QBF.freeVars_all, Finset.mem_erase] at hu
            obtain ⟨v, hv, hgv⟩ := ihR u hu.2
            refine ⟨v, ?_, hgv⟩
            rw [QBF.freeVars_all]
            exact Finset.mem_erase.2 ⟨fun h => hu.1 (h ▸ hgv.symm), hv⟩
        obtain ⟨v, hv, rfl⟩ := hfv_ren f_next (prenexToQBF rest A) w hw
        have hv' := List.mem_toFinset.1 (hrest_fv hv)
        simp only [f_next, hv', ↓reduceIte, List.mem_toFinset]
      have hdone'_in_pfx0 : ∀ v ∈ done'.map Prod.snd, v ∈ pfx0.allVars := fun v hv => by
        have hvP : v ∈ P.binders.map Prod.snd := by
          rw [hsplit', List.map_append]; exact List.mem_append_left _ hv
        obtain ⟨⟨qb, wb⟩, hmem, rfl⟩ := List.mem_map.1 hvP
        cases qb
        · exact Finset.mem_union_left _ ((P.mem_univVars_iff wb).2 hmem)
        · exact Finset.mem_union_right _ ((P.mem_existVars_iff wb).2 hmem)
      have hQnext_fv_pfx0 : Q_next.freeVars ⊆ pfx0.allVars := fun w hw =>
        hdone'_in_pfx0 w (List.mem_toFinset.1 (hQnext_fv_sub hw))
      have hnd_all' : ((done' ++ rest).map Prod.snd).Nodup := hsplit' ▸ P.nodup
      have hnd_app' := List.nodup_append.1 (by simpa [List.map_append] using hnd_all')
      have hQnext_bv : qbfBoundVars Q_next = (rest.map Prod.snd).toFinset.image ρ := by
        rw [qbfBoundVars_rename, qbfBoundVars_prenexToQBF, hqf, Finset.union_empty]
        refine Finset.image_congr fun v hv => ?_
        have hnot : v ∉ done'.map Prod.snd := fun h =>
          hnd_app'.2.2 v h v (List.mem_toFinset.1 hv) rfl
        simp only [f_next, hnot, ↓reduceIte]
      have hQnext_bv_U : qbfBoundVars Q_next ⊆ pfx.univVars := by
        rw [hQnext_bv]
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
        exact hρUp p (by rw [hsplit']; exact List.mem_append_right _ hp)
      have hsubst_eq : qbfSubst x (.var (ρ x)) Q_next = body_y := by
        have hstep := qbfSubst_rename_step (x := x) (f₁ := f_done) (f₂ := f_next)
          (Q := prenexToQBF rest A)
          (fun v hv hvx => by
            have hv' := List.mem_toFinset.1 (hrest_fv hv)
            have hv_done : v ∈ done.map Prod.snd := by
              simp only [done', List.map_append, List.map_singleton, List.mem_append,
                List.mem_singleton] at hv'
              exact hv'.resolve_right hvx
            simp only [f_next, f_done, hv', hv_done, ↓reduceIte]
            exact ⟨trivial, hvx⟩)
          (by simp [f_next, done'])
          (fun v hv => by
            rw [qbfBoundVars_prenexToQBF, hqf, Finset.union_empty, List.mem_toFinset] at hv
            have hnot1 : v ∉ done.map Prod.snd := fun h =>
              hnd_app.2.2 v h v (List.mem_cons_of_mem _ hv) rfl
            have hnot2 : v ∉ done'.map Prod.snd := fun h =>
              hnd_app'.2.2 v h v hv rfl
            have hne : ρ v ≠ x := fun h =>
              hρFresh v (h ▸ hdone'_in_pfx0 x (by simp [done']))
            simp only [f_next, f_done, hnot1, hnot2, ↓reduceIte]
            exact ⟨trivial, hne⟩)
        simpa [hfx, Q_next, body_y] using hstep
      have hQnext_sz : Q_next.size ≤ M := by
        simp only [Q_next, qbfSize_rename, qbfSize_prenexToQBF, M, hsplit, List.length_append,
          List.length_cons]
        omega
      -- Encode `Q_next` in `(pfx, L)` to obtain `s_next`.
      obtain ⟨pfx', L', s_next, hgEnc, hU_eq, hSnext⟩ :=
        encodeQBF Q_next hφ hLv hext
          (hQnext_fv_pfx0.trans (Finset.union_subset_union hext.1 hext.2.1)) hQnext_bv_U
      have hext' : pfx0.Extends pfx' := hext.trans hgEnc.1
      have hLv' : VarsInPrefix pfx' L' := hgEnc.varsInPrefix hLv
      have hρUp' : ∀ p ∈ P.binders, ρ p.2 ∈ pfx'.univVars := fun p hp => hgEnc.1.1 (hρUp p hp)
      have hcur' : QBFExtEnc pfx' L' (qbfRename f_done (prenexToQBF ((q, x) :: rest) A)) s_cur :=
        hcur.mono hgEnc.1 hgEnc.subset
      -- Helper: `ρ x ∉ pfx'.depSet s_next`, `ρ x ∉ Q_next.freeVars`, `ρ x ∉ qbfBoundVars Q_next`.
      have hrx_not_fv : ρ x ∉ Q_next.freeVars := fun h => hρFresh x (hQnext_fv_pfx0 h)
      have hrx_not_bv : ρ x ∉ qbfBoundVars Q_next := by
        rw [hQnext_bv]; intro h
        obtain ⟨v, hv, hEq⟩ := Finset.mem_image.1 h
        exact hx_not_rest (hρInj hEq ▸ List.mem_toFinset.1 hv)
      have hrx_not_dsx : ρ x ∉ pfx'.depSet s_next := fun h => by
        obtain ⟨w, hw, hrw⟩ := Finset.mem_biUnion.1 (hSnext.depSet_subset h)
        have hw0 : w ∈ pfx0.allVars := hQnext_fv_pfx0 hw
        have hdw : pfx'.depSet w = pfx0.depSet w := by
          rcases Finset.mem_union.1 hw0 with hU | hE
          · rw [pfx0.depSet_univ hU, pfx'.depSet_univ (hext'.1 hU)]
          · rw [pfx0.depSet_exist hE, pfx'.depSet_exist (hext'.2.1 hE), hext'.2.2 w hE]
        rw [hdw] at hrw
        have hsub0 : pfx0.depSet w ⊆ pfx0.univVars := by
          rcases Finset.mem_union.1 hw0 with hU | hE
          · rw [pfx0.depSet_univ hU]; exact Finset.singleton_subset_iff.2 hU
          · rw [pfx0.depSet_exist hE]; exact pfx0.deps_subset w
        exact hρFresh x (Finset.mem_union_left _ (hsub0 hrw))
      have hrxU : ρ x ∈ pfx'.univVars :=
        hρUp' (q, x) (by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self)
      -- Helper: `pfx'.deps sy_y ⊆ {w | (false, w) ∈ done}`.
      have hsy_deps_done : ∀ {s_y sy_y : ℕ},
          QBFExtEnc pfx' L' body_y s_y →
          pfx'.deps sy_y = pfx'.depSet s_y \ {ρ x} →
          ∀ w ∈ pfx'.deps sy_y, (false, w) ∈ done := by
        intro s_y sy_y hSy hdsy w hw
        rw [hdsy, Finset.mem_sdiff, Finset.mem_singleton] at hw
        obtain ⟨hw_sy, hw_ne⟩ := hw
        have hfv_by : body_y.freeVars ⊆ insert (ρ x) (done.map Prod.snd).toFinset := by
          rw [← hsubst_eq]
          refine (qbfFreeVars_subst_subset x (.var (ρ x)) Q_next).trans ?_
          intro z hz
          simp only [Finset.mem_union, Finset.mem_erase, QBF.freeVars_var,
            Finset.mem_singleton] at hz
          rcases hz with ⟨hzx, hzQ⟩ | rfl
          · have hz' := List.mem_toFinset.1 (hQnext_fv_sub hzQ)
            simp only [done', List.map_append, List.map_singleton, List.mem_append,
              List.mem_singleton] at hz'
            exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (hz'.resolve_right hzx))
          · exact Finset.mem_insert_self _ _
        obtain ⟨v, hv, hvw⟩ := Finset.mem_biUnion.1 (hSy.depSet_subset hw_sy)
        rcases Finset.mem_insert.1 (hfv_by hv) with rfl | hv_done
        · rw [pfx'.depSet_univ hrxU, Finset.mem_singleton] at hvw
          exact absurd hvw hw_ne
        · obtain ⟨⟨qv, wv⟩, hmem_done, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv_done)
          have hmemP : (qv, wv) ∈ P.binders := by
            rw [hsplit]; exact List.mem_append_left _ hmem_done
          cases qv
          · have hvU : wv ∈ pfx0.univVars := (P.mem_univVars_iff wv).2 hmemP
            rw [pfx'.depSet_univ (hext'.1 hvU), Finset.mem_singleton] at hvw
            exact hvw ▸ hmem_done
          · have hvE : wv ∈ pfx0.existVars := (P.mem_existVars_iff wv).2 hmemP
            rw [pfx'.depSet_exist (hext'.2.1 hvE), hext'.2.2 wv hvE,
              prenex_mem_deps_iff P hmemP] at hvw
            obtain ⟨bs₁, bs₂, hPsp, hw_bs₁⟩ := hvw
            -- Since `(true, wv) ∈ done` and `P.nodup`, `bs₁` is a prefix of `done`, so `(false, w)
            -- ∈ done`.
            have hmem_P_w : (false, w) ∈ done ++ (q, x) :: rest := by
              rw [← hsplit, hPsp]; exact List.mem_append_left _ hw_bs₁
            rcases List.mem_append.1 hmem_P_w with h | h
            · exact h
            · exfalso
              -- If `(false, w) ∈ (q, x) :: rest`, then `w` appears after `wv` contradicting `bs₁ ++
              -- (true, wv) :: bs₂`.
              obtain ⟨d₁, d₂, hdone_eq⟩ := List.append_of_mem hmem_done
              have hPsp2 : P.binders = d₁ ++ (true, wv) :: (d₂ ++ (q, x) :: rest) := by
                rw [hsplit, hdone_eq]; simp [List.append_assoc]
              have huniq : bs₁ = d₁ := by
                have hEq : bs₁ ++ (true, wv) :: bs₂ = d₁ ++ (true, wv) :: (d₂ ++ (q, x) :: rest) :=
                  hPsp.symm.trans hPsp2
                have hnd1_all : ((bs₁ ++ (true, wv) :: bs₂).map Prod.snd).Nodup := hPsp ▸ P.nodup
                have hnd1 := List.nodup_append.1 (by simpa [List.map_append] using hnd1_all)
                have hnd2_all : ((d₁ ++ (true, wv) :: (d₂ ++ (q, x) :: rest)).map Prod.snd).Nodup :=
                  hPsp2 ▸ P.nodup
                have hnd2 := List.nodup_append.1 (by simpa [List.map_append] using hnd2_all)
                -- Since `wv` appears once in `P.binders`, the prefixes before `(true, wv)`
                -- coincide.
                have hpref : ∀ {xs₁ xs₂ ys₁ ys₂ : List (Bool × ℕ)} {a : Bool × ℕ},
                    xs₁ ++ a :: ys₁ = xs₂ ++ a :: ys₂ → a ∉ xs₁ → a ∉ xs₂ → xs₁ = xs₂ := by
                  intro xs₁
                  induction xs₁ with
                  | nil =>
                    intro xs₂ ys₁ ys₂ a hEq' _ ha2
                    cases xs₂ with
                    | nil => rfl
                    | cons b bs =>
                      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq'
                      exact absurd (hEq'.1 ▸ List.mem_cons_self) ha2
                  | cons c cs ihc =>
                    intro xs₂ ys₁ ys₂ a hEq' ha1 ha2
                    cases xs₂ with
                    | nil =>
                      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hEq'
                      exact absurd (hEq'.1.symm ▸ List.mem_cons_self) ha1
                    | cons b bs =>
                      simp only [List.cons_append, List.cons.injEq] at hEq'
                      rw [hEq'.1, ihc hEq'.2 (fun hc => ha1 (List.mem_cons_of_mem _ hc))
                        (fun hc => ha2 (List.mem_cons_of_mem _ hc))]
                exact hpref hEq
                  (fun hc => hnd1.2.2 wv (List.mem_map_of_mem (f := Prod.snd) hc) wv
                    List.mem_cons_self rfl)
                  (fun hc => hnd2.2.2 wv (List.mem_map_of_mem (f := Prod.snd) hc) wv
                    (by simp) rfl)
              rw [huniq] at hw_bs₁
              have hw_in_done : w ∈ done.map Prod.snd :=
                List.mem_map.2 ⟨(false, w), by rw [hdone_eq]; exact List.mem_append_left _ hw_bs₁,
                  rfl⟩
              exact hnd_app.2.2 w hw_in_done w
                (by simpa [List.map_cons] using List.mem_map_of_mem (f := Prod.snd) h) rfl
      -- Helper: `StrategyOrdered` is preserved under `pfx.Extends pfx'`.
      have ho' : StrategyOrdered pfx' doneU := by
        clear hcur hcur' hline hsy_deps_done hSnext hdoneU hlen
        induction doneU with
        | nil => trivial
        | cons r rs ihr =>
          rcases r with ⟨ru, rsu⟩
          obtain ⟨h1, h2, h3, h4, h5⟩ := ho
          refine ⟨hgEnc.1.1 h1, hgEnc.1.2.1 h2, by rwa [hgEnc.1.2.2 rsu h2],
            fun q hq => ⟨(h4 q hq).1, ?_⟩, ihr h5⟩
          have hqE : q.2 ∈ pfx.existVars := by
            clear h1 h2 h3 h4 ihr
            induction rs with
            | nil => simp at hq
            | cons t ts iht =>
              rcases t with ⟨tu, tsu⟩
              obtain ⟨_, htsuE, _, _, hts⟩ := h5
              rcases List.mem_cons.1 hq with rfl | hq
              · exact htsuE
              · exact iht hts hq
          rw [hgEnc.1.2.2 q.2 hqE]; exact (h4 q hq).2
      have hdoneU' : ∀ q ∈ doneU, (false, q.1) ∈ done ∧ ∀ w ∈ pfx'.deps q.2, (false, w) ∈ done := by
        intro q hq
        have hqE : q.2 ∈ pfx.existVars := by
          clear hcur hcur' hline hsy_deps_done hSnext hdoneU ho' hlen
          induction doneU with
          | nil => simp at hq
          | cons t ts iht =>
            rcases t with ⟨tu, tsu⟩
            obtain ⟨_, htsuE, _, _, hts⟩ := ho
            rcases List.mem_cons.1 hq with rfl | hq
            · exact htsuE
            · exact iht hts hq
        exact ⟨(hdoneU q hq).1, by rw [hgEnc.1.2.2 q.2 hqE]; exact (hdoneU q hq).2⟩
      cases q
      · -- Universal binder `(false, x)`: apply Lemma 14 (`lem_Aunfold`)!
        simp only [prenexToQBF_cons_false, qbfRename_all, hfx] at hcur'
        cases hcur' with
        | @all _ _ s_y sy_y sy_ny _ _ hSy hsyyE hsynyE hscE dsyy dsyny _ fp fn fall =>
          have hxU : x ∈ pfx'.univVars :=
            hext'.1 ((P.mem_univVars_iff x).2 (hsplit.symm ▸ List.mem_append_right _
              List.mem_cons_self))
          have hx_ne_rx : x ≠ ρ x := fun h => hρFresh x (h ▸ Finset.mem_union_left _
            ((P.mem_univVars_iff x).2 (hsplit.symm ▸ List.mem_append_right _
              List.mem_cons_self)))
          have hx_not_bv : x ∉ qbfBoundVars Q_next := by
            rw [hQnext_bv]; intro h
            obtain ⟨v, _, hEq⟩ := Finset.mem_image.1 h
            exact hρFresh v (hEq ▸ Finset.mem_union_left _
              ((P.mem_univVars_iff x).2 (hsplit.symm ▸ List.mem_append_right _
                List.mem_cons_self)))
          obtain ⟨L_u, hgU, hunf⟩ := hAU (pfx0 := pfx0) (φ := φ) hxU hrxU hx_ne_rx hrx_not_fv
            hx_not_bv hrx_not_bv hrx_not_dsx (hsubst_eq.symm ▸ hSy) hSnext hsyyE hsynyE hscE
            (by rw [dsyy]; simp) (by rw [dsyny]; simp) fp fn fall
          -- Combine `strategyConj doneU → ¬s_cur` with `(¬s_cur ∧ (x ↔ ¬sy_y)) → ¬s_next`
          let Γc := [Proposition.imp (strategyConj doneU) (Proposition.neg (.atom s_cur)),
            Proposition.imp
              (.and (Proposition.neg (.atom s_cur))
                (propIff (.atom x) (Proposition.neg (.atom sy_y))))
              (Proposition.neg (.atom s_next))]
          have hC0 := hAC Γc (strategyConj doneU) (Proposition.neg (.atom s_cur))
            (propIff (.atom x) (Proposition.neg (.atom sy_y))) (Proposition.neg (.atom s_next))
          change FregeBounded Γc (.imp
            (.imp (strategyConj doneU) (Proposition.neg (.atom s_cur)))
            (.imp (.imp (.and (Proposition.neg (.atom s_cur))
                (propIff (.atom x) (Proposition.neg (.atom sy_y))))
              (Proposition.neg (.atom s_next)))
              (.imp (strategyConj ((x, sy_y) :: doneU)) (Proposition.neg (.atom s_next))))) _ _
            at hC0
          have hCF := (hC0.mp (FregeBounded.hyp List.mem_cons_self)).mp
            (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
          have hscAll : s_cur ∈ pfx'.allVars := Finset.mem_union_right _ hscE
          have hsnAll : s_next ∈ pfx'.allVars := hSnext.var_in_allVars
          have hsyAll : sy_y ∈ pfx'.allVars := Finset.mem_union_right _ hsyyE
          have hdoneU_vars : propVars (strategyConj doneU) ⊆ pfx'.allVars := fun w hw => by
            rcases Finset.mem_union.1 (propVars_strategyConj_subset doneU hw) with h1 | h2
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
              exact Finset.mem_union_left _ (hext'.1 ((P.mem_univVars_iff q.1).2
                (by rw [hsplit]; exact List.mem_append_left _ (hdoneU' q hq).1)))
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h2)
              have hqE : q.2 ∈ pfx'.existVars := by
                have haux : ∀ rs, StrategyOrdered pfx' rs → ∀ r ∈ rs, r.2 ∈ pfx'.existVars := by
                  intro rs
                  induction rs with
                  | nil => intro _ _ hr; simp at hr
                  | cons t ts iht =>
                    intro ht r hr
                    rcases t with ⟨tu, tsu⟩
                    obtain ⟨_, htsuE, _, _, hts⟩ := ht
                    rcases List.mem_cons.1 hr with rfl | hr
                    · exact htsuE
                    · exact iht hts r hr
                exact haux doneU ho' q hq
              exact Finset.mem_union_right _ hqE
          obtain ⟨L_c, hgC, hline'⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
            (pfx1 := pfx') (L₁ := L_u)
            (fun δ hδ => by
              rcases List.mem_cons.1 hδ with rfl | hδ
              · exact hgU.subset (hgEnc.subset hline)
              · rw [List.mem_singleton.1 hδ]; exact hunf)
            (fun δ hδ => by
              rcases List.mem_cons.1 hδ with rfl | hδ
              · intro w hw
                simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
                  Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
                rcases hw with h | rfl
                · exact hdoneU_vars h
                · exact hscAll
              · rw [List.mem_singleton.1 hδ]
                intro w hw
                simp only [propVars_imp, propVars_and, propIff_eq_and_imp, propVars_atom,
                  propVars_bot,
                  Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
                rcases hw with (rfl | ((rfl | rfl) | (rfl | rfl))) | rfl
                · exact hscAll
                · exact Finset.mem_union_left _ hxU
                · exact hsyAll
                · exact hsyAll
                · exact Finset.mem_union_left _ hxU
                · exact hsnAll)
            (fun w hw => by
              simp only [strategyConj_cons, propVars_imp, propVars_and, propIff_eq_and_imp,
                propVars_atom,
                propVars_bot, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
                or_false] at hw
              rcases hw with (((rfl | rfl) | (rfl | rfl)) | h) | rfl
              · exact Finset.mem_union_left _ hxU
              · exact hsyAll
              · exact hsyAll
              · exact Finset.mem_union_left _ hxU
              · exact hdoneU_vars h
              · exact hsnAll) hCF
          have hsy_done : ∀ w ∈ pfx'.deps sy_y, (false, w) ∈ done := hsy_deps_done hSy dsyy
          have ho_next : StrategyOrdered pfx' ((x, sy_y) :: doneU) :=
            ⟨hxU, hsyyE, fun h => hx_not_done (List.mem_map.2 ⟨(false, x), hsy_done x h, rfl⟩),
              fun q hq => ⟨fun h => hx_not_done (h ▸ List.mem_map.2 ⟨(false, q.1), (hdoneU' q hq).1,
                rfl⟩),
                fun h => hx_not_done (List.mem_map.2 ⟨(false, x), (hdoneU' q hq).2 x h, rfl⟩)⟩, ho'⟩
          have hdoneU_next : ∀ q ∈ (x, sy_y) :: doneU, (false, q.1) ∈ done' ∧
              ∀ w ∈ pfx'.deps q.2, (false, w) ∈ done' := fun q hq => by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact ⟨by simp [done'], fun w hw => List.mem_append_left _ (hsy_done w hw)⟩
            · exact ⟨List.mem_append_left _ (hdoneU' q hq).1,
                fun w hw => List.mem_append_left _ ((hdoneU' q hq).2 w hw)⟩
          obtain ⟨pfx2, L₂, e, doneU₂, hgRest, heA, ho₂, hlen₂, hfin⟩ :=
            ih done' pfx' L_c s_next ((x, sy_y) :: doneU) hsplit' hext'
              ((hgU.trans hgC).varsInPrefix hLv') hρUp'
              (hSnext.mono (DQBFPrefix.Extends.refl _) (List.Subset.trans hgU.subset hgC.subset))
              ho_next (by simp [done']; omega) hdoneU_next hline'
          refine ⟨pfx2, L₂, e, doneU₂, (((hgEnc.trans hgU).trans hgC).trans hgRest).mono ?_ ?_,
            heA, ho₂, hlen₂, hfin⟩
          · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
            have h1 : 3 * Q_next.size ≤ 3 * M := Nat.mul_le_mul_left 3 hQnext_sz
            have h2 : kAU * Q_next.size ≤ kAU * M := Nat.mul_le_mul_left kAU hQnext_sz
            have h3 : nAC + 4 ≤ (nAC + 4) * M := Nat.le_mul_of_pos_right _ hM1
            have h4 : (3 + kAU + (nAC + 4)) * M ≤ k * M :=
              Nat.mul_le_mul_right M (by dsimp only [k]; omega)
            rw [Nat.add_mul, Nat.add_mul] at h4; omega
          · have hszSC : propSize (strategyConj doneU) ≤ 15 * M := by
              have := propSize_strategyConj_le doneU
              have hdle : done.length + 1 ≤ M := by
                dsimp only [M]; rw [hsplit, List.length_append, List.length_cons]; omega
              omega
            have hBAC_le : max (max (propSize (strategyConj doneU)) 3) (max 11 3) * BAC ≤
              B * M := by
              calc _ ≤ (15 * M) * BAC := Nat.mul_le_mul_right BAC (by omega)
                _ = (15 * BAC) * M := by ring
                _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
            have h64M : 64 * M ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
            have h40M : 40 ≤ B * M :=
              (by dsimp only [B]; omega : 40 ≤ B).trans (Nat.le_mul_of_pos_right B hM1)
            have hBAU_M : BAU ≤ B * M :=
              (by dsimp only [B]; omega : BAU ≤ B).trans (Nat.le_mul_of_pos_right B hM1)
            simp only [strategyConj_cons, propSize_imp, propSize_and, propSize_propIff,
              propSize_atom,
              propSize_bot]
            refine max_le (max_le (max_le h40M hBAU_M)
              (max_le (max_le (max_le (max_le hBAC_le (by omega)) (by omega)) (by omega))
                (by omega))) le_rfl
      · -- Existential binder `(true, x)`: apply Lemma 15 (`lem_Eunfold`)!
        simp only [prenexToQBF_cons_true, qbfRename_ex, hfx] at hcur'
        cases hcur' with
        | @ex _ _ s_y sy_y sy_ny _ _ hSy hsyyE hsynyE hscE dsyy dsyny _ fp fn fex =>
          have hxE0 : x ∈ pfx0.existVars :=
            (P.mem_existVars_iff x).2 (hsplit.symm ▸ List.mem_append_right _
              List.mem_cons_self)
          have hxE : x ∈ pfx'.existVars := hext'.2.1 hxE0
          have hrx_not_dx : ρ x ∉ pfx'.deps x := fun h => by
            rw [hext'.2.2 x hxE0] at h
            exact hρFresh x (Finset.mem_union_left _ (pfx0.deps_subset x h))
          have hdisj_dx : Disjoint (qbfBoundVars Q_next) (pfx'.deps x) := by
            rw [hQnext_bv, hext'.2.2 x hxE0]
            refine Finset.disjoint_left.2 fun w hw hwd => ?_
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hw
            exact hρFresh v (Finset.mem_union_left _ (pfx0.deps_subset x hwd))
          obtain ⟨L_u, hgU, hunf⟩ := hEU (pfx0 := pfx0) (φ := φ) hxE hrxU hrx_not_dx hrx_not_fv
            hrx_not_bv hdisj_dx hrx_not_dsx (hsubst_eq.symm ▸ hSy) hSnext hsyyE hsynyE hscE
            (by rw [dsyy]; simp) (by rw [dsyny]; simp) fp fn fex
          let Γc := [Proposition.imp (strategyConj doneU) (Proposition.neg (.atom s_cur)),
            Proposition.imp (Proposition.neg (.atom s_cur)) (Proposition.neg (.atom s_next))]
          have hC0 := hEC Γc (strategyConj doneU) (Proposition.neg (.atom s_cur))
            (Proposition.neg (.atom s_next))
          change FregeBounded Γc (.imp
            (.imp (strategyConj doneU) (Proposition.neg (.atom s_cur)))
            (.imp (.imp (Proposition.neg (.atom s_cur)) (Proposition.neg (.atom s_next)))
              (.imp (strategyConj doneU) (Proposition.neg (.atom s_next))))) _ _ at hC0
          have hCF := (hC0.mp (FregeBounded.hyp List.mem_cons_self)).mp
            (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
          have hscAll : s_cur ∈ pfx'.allVars := Finset.mem_union_right _ hscE
          have hsnAll : s_next ∈ pfx'.allVars := hSnext.var_in_allVars
          have hdoneU_vars : propVars (strategyConj doneU) ⊆ pfx'.allVars := fun w hw => by
            rcases Finset.mem_union.1 (propVars_strategyConj_subset doneU hw) with h1 | h2
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
              exact Finset.mem_union_left _ (hext'.1 ((P.mem_univVars_iff q.1).2
                (by rw [hsplit]; exact List.mem_append_left _ (hdoneU' q hq).1)))
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h2)
              have hqE : q.2 ∈ pfx'.existVars := by
                have haux : ∀ rs, StrategyOrdered pfx' rs → ∀ r ∈ rs, r.2 ∈ pfx'.existVars := by
                  intro rs
                  induction rs with
                  | nil => intro _ _ hr; simp at hr
                  | cons t ts iht =>
                    intro ht r hr
                    rcases t with ⟨tu, tsu⟩
                    obtain ⟨_, htsuE, _, _, hts⟩ := ht
                    rcases List.mem_cons.1 hr with rfl | hr
                    · exact htsuE
                    · exact iht hts r hr
                exact haux doneU ho' q hq
              exact Finset.mem_union_right _ hqE
          obtain ⟨L_c, hgC, hline'⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
            (pfx1 := pfx') (L₁ := L_u)
            (fun δ hδ => by
              rcases List.mem_cons.1 hδ with rfl | hδ
              · exact hgU.subset (hgEnc.subset hline)
              · rw [List.mem_singleton.1 hδ]; exact hunf)
            (fun δ hδ => by
              rcases List.mem_cons.1 hδ with rfl | hδ
              · intro w hw
                simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
                  Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
                rcases hw with h | rfl
                · exact hdoneU_vars h
                · exact hscAll
              · rw [List.mem_singleton.1 hδ]
                intro w hw
                simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
                  Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
                rcases hw with rfl | rfl
                · exact hscAll
                · exact hsnAll)
            (fun w hw => by
              simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
                Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
              rcases hw with h | rfl
              · exact hdoneU_vars h
              · exact hsnAll) hCF
          have hdoneU_next : ∀ q ∈ doneU, (false, q.1) ∈ done' ∧
              ∀ w ∈ pfx'.deps q.2, (false, w) ∈ done' := fun q hq =>
            ⟨List.mem_append_left _ (hdoneU' q hq).1,
              fun w hw => List.mem_append_left _ ((hdoneU' q hq).2 w hw)⟩
          obtain ⟨pfx2, L₂, e, doneU₂, hgRest, heA, ho₂, hlen₂, hfin⟩ :=
            ih done' pfx' L_c s_next doneU hsplit' hext'
              ((hgU.trans hgC).varsInPrefix hLv') hρUp'
              (hSnext.mono (DQBFPrefix.Extends.refl _) (List.Subset.trans hgU.subset hgC.subset))
              ho' (by simp [done']; omega) hdoneU_next hline'
          refine ⟨pfx2, L₂, e, doneU₂, (((hgEnc.trans hgU).trans hgC).trans hgRest).mono ?_ ?_,
            heA, ho₂, hlen₂, hfin⟩
          · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
            have h1 : 3 * Q_next.size ≤ 3 * M := Nat.mul_le_mul_left 3 hQnext_sz
            have h2 : kEU * Q_next.size ≤ kEU * M := Nat.mul_le_mul_left kEU hQnext_sz
            have h3 : nEC + 4 ≤ (nEC + 4) * M := Nat.le_mul_of_pos_right _ hM1
            have h4 : (3 + kEU + (nEC + 4)) * M ≤ k * M :=
              Nat.mul_le_mul_right M (by dsimp only [k]; omega)
            rw [Nat.add_mul, Nat.add_mul] at h4; omega
          · have hszSC : propSize (strategyConj doneU) ≤ 15 * M := by
              have := propSize_strategyConj_le doneU
              have hdle : done.length + 1 ≤ M := by
                dsimp only [M]; rw [hsplit, List.length_append, List.length_cons]; omega
              omega
            have hBEC_le : max (propSize (strategyConj doneU)) (max 3 3) * BEC ≤ B * M := by
              calc _ ≤ (15 * M) * BEC := Nat.mul_le_mul_right BEC (by omega)
                _ = (15 * BEC) * M := by ring
                _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
            have h64M : 64 * M ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
            have h40M : 40 ≤ B * M :=
              (by dsimp only [B]; omega : 40 ≤ B).trans (Nat.le_mul_of_pos_right B hM1)
            have hBEU_M : BEU ≤ B * M :=
              (by dsimp only [B]; omega : BEU ≤ B).trans (Nat.le_mul_of_pos_right B hM1)
            simp only [propSize_imp, propSize_atom, propSize_bot]
            refine max_le (max_le (max_le h40M hBEU_M)
              (max_le (max_le (max_le (max_le hBEC_le (by omega)) (by omega)) (by omega))
                (by omega))) le_rfl
  obtain ⟨pfx2, L₂, e, doneU, hg, heA, ho, hlen, hfin⟩ :=
    hloop P.binders [] pfx1 L₁ s₀ [] rfl hext0 hL₁ hρU
      (by simpa using hs₀) trivial (by simp) (by simp) hneg₀
  refine ⟨pfx2, L₂, e, doneU, hg.mono ?_ le_rfl, heA, ho, hlen, hfin⟩
  have hlenM : P.binders.length ≤ M := by dsimp only [M]; omega
  calc P.binders.length * (k * M) ≤ M * (k * M) := Nat.mul_le_mul_right _ hlenM
    _ = k * M ^ 2 := by ring

/-- Core false-QBF simulation of **G** assuming `qbfToProp A` has already been derived in `L₀`. -/
private theorem indExtFrege_psim_G_false_of_mem :
    ∃ k B : ℕ, ∀ {P : PrenexPrefix ℕ} {A : QBF ℕ} {π : List (GSequent ℕ)}
      {φ₀ L₀ : List (Proposition ℕ)},
      qbfBoundVars A = ∅ →
      A.freeVars ⊆ (P.binders.map Prod.snd).toFinset →
      GProof π →
      ([prenexToQBF P.binders A], []) ∈ π →
      VarsInPrefix P.toDQBFPrefix φ₀ →
      VarsInPrefix P.toDQBFPrefix L₀ →
      qbfToProp A ∈ L₀ →
      ∃ pfx' L',
        IndExtGrows P.toDQBFPrefix φ₀ P.toDQBFPrefix L₀ pfx' L'
          (k * (gProofSize π) ^ 3) (B * gProofSize π) ∧
        .falsum ∈ L' := by
  obtain ⟨kG, BG, hG⟩ := cor_gsim
  obtain ⟨kU, BU, hU⟩ := unfold_prenex
  obtain ⟨kQ, BQ, hQ⟩ := qbfExtEnc_qf_iff
  obtain ⟨kE, BE, hE⟩ := elim_strategyConj
  obtain ⟨nUN, BUN, hUN⟩ := frege_taut1 _ sch_unit_neg_of_or_bot
  obtain ⟨nCM, BCM, hCM⟩ := frege_taut3 _ sch_close_with_matrix
  let k := kG + kU + kQ + kE + nUN + nCM + 24
  let B := 64 * (BG + BU + BQ + BE + BUN + BCM + 32)
  refine ⟨k, B, fun {P A π φ₀ L₀} hqf hAsub hproof hmem hφ₀_v hL₀_v hAmem => ?_⟩
  set pfx0 := P.toDQBFPrefix
  set N := gProofSize π
  have hN1 : 1 ≤ N := by simp [N, gProofSize_eq_sum]
  have hN2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN1
  have hN3 : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hP_all : ∀ v ∈ (P.binders.map Prod.snd).toFinset, v ∈ pfx0.allVars := fun v hv => by
    obtain ⟨⟨qb, wb⟩, hmb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
    cases qb
    · exact Finset.mem_union_left _ ((P.mem_univVars_iff wb).2 hmb)
    · exact Finset.mem_union_right _ ((P.mem_existVars_iff wb).2 hmb)
  have hAv0 : propVars (qbfToProp A) ⊆ pfx0.allVars := by
    rw [propVars_qbfToProp_eq hqf]
    exact fun v hv => hP_all v (hAsub hv)
  -- Shift every variable of `π` above `pfx0.allVars` via Lemma 13 (`lem_newvar`).
  set N_off := pfx0.allVars.sup id + 1
  let ρ : ℕ → ℕ := fun v => v + N_off
  have hρInj : Function.Injective ρ := fun a b h => by dsimp only [ρ] at h; omega
  have hρFresh : ∀ v, ρ v ∉ pfx0.allVars := fun v hv => by
    have hle : ρ v ≤ pfx0.allVars.sup id := Finset.le_sup (f := id) hv
    dsimp only [ρ, N_off] at hle; omega
  let π' : List (GSequent ℕ) := π.map fun s => (s.1.map (qbfRename ρ), s.2.map (qbfRename ρ))
  have hproof' : GProof π' := lem_newvar hproof hρInj
  have hsz_π' : gProofSize π' = N := by
    have haux : ∀ xs : List (GSequent ℕ),
        (xs.map (fun s => gSequentSize (s.1.map (qbfRename ρ), s.2.map (qbfRename ρ)))).sum =
        (xs.map gSequentSize).sum := by
      intro xs; induction xs with
      | nil => rfl
      | cons s rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        have h1 : (s.1.map (qbfRename ρ)).map QBF.size = s.1.map QBF.size := by
          rw [List.map_map]; exact List.map_congr_left fun F _ => qbfSize_rename ρ F
        have h2 : (s.2.map (qbfRename ρ)).map QBF.size = s.2.map QBF.size := by
          rw [List.map_map]; exact List.map_congr_left fun F _ => qbfSize_rename ρ F
        simp only [gSequentSize_eq_sum, h1, h2]
    simp only [gProofSize_eq_sum, π', List.map_map, Function.comp_def, haux, N]
  let us : List ℕ := (gProofVarsList π).map ρ
  obtain ⟨pfxU, hgU, husU, _, _, _⟩ := addWeakenUnivList (pfx0 := pfx0) (φ := φ₀) (L₁ := L₀) us
    hφ₀_v hL₀_v (DQBFPrefix.Extends.refl _)
    (fun u hu => by obtain ⟨v, _, rfl⟩ := List.mem_map.1 hu; exact hρFresh v)
  have hπ'_vars : ∀ s ∈ π',
      (∀ F ∈ s.1, F.freeVars ⊆ pfxU.univVars ∧ qbfBoundVars F ⊆ pfxU.univVars) ∧
      (∀ F ∈ s.2, F.freeVars ⊆ pfxU.univVars ∧ qbfBoundVars F ⊆ pfxU.univVars) := by
    intro s hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
    constructor
    · intro F hF
      obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.1 hF
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rw [qbfFreeVars_rename hρInj] at hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
        exact husU (ρ v) (List.mem_map.2 ⟨v, List.mem_flatMap.2 ⟨s₀, hs₀,
          List.mem_append_left _ (List.mem_flatMap.2 ⟨F₀, hF₀, mem_qbfVarsList_of_free hv⟩)⟩, rfl⟩)
      · rw [qbfBoundVars_rename] at hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
        exact husU (ρ v) (List.mem_map.2 ⟨v, List.mem_flatMap.2 ⟨s₀, hs₀,
          List.mem_append_left _ (List.mem_flatMap.2 ⟨F₀, hF₀, mem_qbfVarsList_of_bound hv⟩)⟩, rfl⟩)
    · intro F hF
      obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.1 hF
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rw [qbfFreeVars_rename hρInj] at hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
        exact husU (ρ v) (List.mem_map.2 ⟨v, List.mem_flatMap.2 ⟨s₀, hs₀,
          List.mem_append_right _ (List.mem_flatMap.2 ⟨F₀, hF₀, mem_qbfVarsList_of_free hv⟩)⟩, rfl⟩)
      · rw [qbfBoundVars_rename] at hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
        exact husU (ρ v) (List.mem_map.2 ⟨v, List.mem_flatMap.2 ⟨s₀, hs₀,
          List.mem_append_right _ (List.mem_flatMap.2 ⟨F₀, hF₀, mem_qbfVarsList_of_bound hv⟩)⟩,
            rfl⟩)
  -- Run Corollary 6 (`cor_gsim`) on `π'`.
  obtain ⟨pfxG, LG, enc, S, hgG, htG, hmemG⟩ := hG (pfx0 := pfx0) (φ := φ₀) hφ₀_v
    (hgU.varsInPrefix hL₀_v) hgU.1 hproof' hπ'_vars
  rw [hsz_π'] at hgG
  have htop_mem : ([qbfRename ρ (prenexToQBF P.binders A)], []) ∈ π' :=
    List.mem_map.2 ⟨([prenexToQBF P.binders A], []), hmem, by simp⟩
  obtain ⟨hS_top, _, hcl_top⟩ := hmemG _ htop_mem
  set s₀ := enc (qbfRename ρ (prenexToQBF P.binders A))
  have hs₀_enc : QBFExtEnc pfxG LG (qbfRename ρ (prenexToQBF P.binders A)) s₀ :=
    htG.enc_ok _ (hS_top _ List.mem_cons_self)
  have hs₀_all : s₀ ∈ pfxG.allVars := hs₀_enc.var_in_allVars
  let cl_s₀ := Proposition.or (Proposition.neg (.atom s₀)) .falsum
  have hcl_s₀_eq : clauseToProp [(s₀, false)] = cl_s₀ := by
    simp only [cl_s₀, clauseToProp_cons, clauseToProp_nil, litToProp_false]
  have hUN0 := hUN [cl_s₀] (.atom s₀)
  change FregeBounded [cl_s₀] (.imp cl_s₀
    (.imp Proposition.verum (Proposition.neg (.atom s₀)))) _ _ at hUN0
  have hcl_hyp : FregeBounded [cl_s₀] cl_s₀ 1 10 :=
    (FregeBounded.hyp List.mem_cons_self).mono (fun _ h => h) le_rfl
      (by simp only [cl_s₀, propSize_or, propSize_imp, propSize_atom, propSize_bot,
        propSize_falsum]; omega)
  have hUNF := hUN0.mp hcl_hyp
  obtain ⟨LG1, hgUN, hneg₀⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
    (pfx1 := pfxG) (L₁ := LG)
    (fun δ hδ => by
      rw [List.mem_singleton.1 hδ, ← hcl_s₀_eq]
      simpa [sequentClause_eq_append] using hcl_top)
    (fun δ hδ => by
      rw [List.mem_singleton.1 hδ]
      intro w hw
      simp only [cl_s₀, propVars_or, propVars_imp, propVars_atom, propVars_bot, propVars_falsum,
        Finset.union_empty, Finset.mem_singleton] at hw
      exact hw ▸ hs₀_all)
    (fun w hw => by
      simp only [propVars_imp, propVars_atom, propVars_bot, Finset.union_empty, Finset.empty_union,
        Finset.mem_singleton] at hw
      exact hw ▸ hs₀_all) hUNF
  have hρP_U : ∀ p ∈ P.binders, ρ p.2 ∈ pfxG.univVars := fun p hp =>
    hgG.1.1 (husU (ρ p.2) (List.mem_map.2 ⟨p.2, List.mem_flatMap.2
      ⟨([prenexToQBF P.binders A], []), hmem,
        List.mem_append_left _ (List.mem_flatMap.2
          ⟨prenexToQBF P.binders A, List.mem_cons_self,
            mem_qbfVarsList_of_bound (by
              rw [qbfBoundVars_prenexToQBF]; exact Finset.mem_union_left _
                (List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, rfl⟩)))⟩)⟩, rfl⟩))
  obtain ⟨pfxF, LF, e, doneU, hgUnf, heA, ho, hdoneLen, hstrImp⟩ :=
    hU hqf hAsub hρInj hρFresh hρP_U hφ₀_v
      ((hgU.trans (hgG.trans hgUN)).varsInPrefix hL₀_v)
      (hgU.1.trans hgG.1) (hs₀_enc.mono (DQBFPrefix.Extends.refl _) hgUN.subset) hneg₀
  have hextF : pfx0.Extends pfxF := (hgU.1.trans hgG.1).trans hgUnf.1
  have hAF_sub : A.freeVars ⊆ pfxF.allVars := fun v hv =>
    (Finset.union_subset_union hextF.1 hextF.2.1) (hP_all v (hAsub hv))
  obtain ⟨LF1, hgQF, heIff⟩ := hQ (pfx0 := pfx0) (φ := φ₀) hqf heA hAF_sub
  let Γcm := [Proposition.imp (strategyConj doneU) (Proposition.neg (.atom e)),
    propIff (.atom e) (qbfToProp A), qbfToProp A]
  have hCM0 := hCM Γcm (strategyConj doneU) (.atom e) (qbfToProp A)
  change FregeBounded Γcm (.imp (.imp (strategyConj doneU) (Proposition.neg (.atom e)))
    (.imp (propIff (.atom e) (qbfToProp A))
      (.imp (qbfToProp A) (.imp (strategyConj doneU) .falsum)))) _ _ at hCM0
  have hCMF := ((hCM0.mp (FregeBounded.hyp List.mem_cons_self)).mp
    (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
    (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hLF_v : VarsInPrefix pfxF LF :=
    ((hgU.trans (hgG.trans (hgUN.trans hgUnf)))).varsInPrefix hL₀_v
  have hsc_v : propVars (strategyConj doneU) ⊆ pfxF.allVars := fun w hw =>
    hLF_v _ hstrImp (by simp [propVars_imp, hw])
  have he_v : e ∈ pfxF.allVars := heA.var_in_allVars
  have hA_in_LF1 : qbfToProp A ∈ LF1 :=
    ((((hgU.trans hgG).trans hgUN).trans hgUnf).trans hgQF).subset hAmem
  obtain ⟨LF2, hgCM, hstrBot⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
    (pfx1 := pfxF) (L₁ := LF1)
    (fun δ hδ => by
      simp only [Γcm, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl
      · exact hgQF.subset hstrImp
      · exact heIff
      · exact hA_in_LF1)
    (fun δ hδ => by
      simp only [Γcm, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl
      · exact hLF_v _ hstrImp
      · intro w hw
        simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
          propVars_qbfToProp_eq hqf,
          Finset.mem_union, Finset.mem_singleton] at hw
        rcases hw with (rfl | h) | (h | rfl)
        · exact he_v
        · exact hAF_sub h
        · exact hAF_sub h
        · exact he_v
      · exact hAv0.trans (Finset.union_subset_union hextF.1 hextF.2.1))
    (fun w hw => by simp only [propVars_imp, propVars_falsum,
      Finset.union_empty] at hw; exact hsc_v hw)
    hCMF
  obtain ⟨L_fin, hgEl, hbot⟩ := hE (pfx0 := pfx0) (φ := φ₀) doneU ho hstrBot
  have hA1 : 1 ≤ A.size := qbfSize_pos_g A
  have hM_le_N : P.binders.length + A.size ≤ N := by
    have h1 := gSequentSize_le_gProofSize hmem
    simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      qbfSize_prenexToQBF] at h1
    omega
  have htot := (((((hgU.trans hgG).trans hgUN).trans hgUnf).trans hgQF).trans hgCM).trans hgEl
  refine ⟨pfxF, L_fin, htot.mono ?_ ?_, hbot⟩
  · have hus_le : us.length ≤ N := by
      simp only [us, List.length_map]; exact gProofVarsList_length_le π
    have hM2_le : (P.binders.length + A.size) ^ 2 ≤ N ^ 3 :=
      (Nat.pow_le_pow_left hM_le_N 2).trans hN3
    have hA_le : A.size ≤ N ^ 3 := (by omega : A.size ≤ N).trans (hN2.trans hN3)
    have hdl_le : doneU.length + 1 ≤ N ^ 3 :=
      (by omega : doneU.length + 1 ≤ N).trans (hN2.trans hN3)
    have h1 : kU * (P.binders.length + A.size) ^ 2 ≤ kU * N ^ 3 := Nat.mul_le_mul_left _ hM2_le
    have h2 : kQ * A.size ≤ kQ * N ^ 3 := Nat.mul_le_mul_left _ hA_le
    have h3 : kE * (doneU.length + 1) ≤ kE * N ^ 3 := Nat.mul_le_mul_left _ hdl_le
    have h4 : nUN + nCM + 8 + us.length ≤ (nUN + nCM + 24) * N ^ 3 := by
      calc nUN + nCM + 8 + us.length ≤ (nUN + nCM + 9) * N := by
            have := Nat.le_mul_of_pos_right (nUN + nCM + 8) hN1
            rw [show nUN + nCM + 9 = (nUN + nCM + 8) + 1 by omega, Nat.add_mul, Nat.one_mul]
            omega
        _ ≤ (nUN + nCM + 24) * N ^ 3 := Nat.mul_le_mul (by omega) (hN2.trans hN3)
    calc us.length + kG * N ^ 3 + (nUN + 1 + 1) + kU * (P.binders.length + A.size) ^ 2 +
          kQ * A.size + (nCM + 1 + 1 + 1 + 1 + 1 + 1) + kE * (doneU.length + 1)
        ≤ kG * N ^ 3 + kU * N ^ 3 + kQ * N ^ 3 + kE * N ^ 3 + (nUN + nCM + 24) * N ^ 3 := by omega
      _ = k * N ^ 3 := by dsimp only [k]; ring
  · have hszSC : propSize (strategyConj doneU) ≤ 15 * N := by
      have := propSize_strategyConj_le doneU; omega
    have hszA : propSize (qbfToProp A) ≤ 3 * N := (propSize_qbfToProp_le A).trans (by omega)
    have hBCM_le : max (propSize (strategyConj doneU)) (max 1 (propSize (qbfToProp A))) * BCM ≤
        B * N := by
      calc _ ≤ (15 * N) * BCM := Nat.mul_le_mul_right BCM (by omega)
        _ = (15 * BCM) * N := by ring
        _ ≤ B * N := Nat.mul_le_mul_right N (by dsimp only [B]; omega)
    have hBUN_le : 1 * BUN ≤ B * N :=
      (by dsimp only [B]; omega : 1 * BUN ≤ B).trans (Nat.le_mul_of_pos_right B hN1)
    have h64N : 64 * N ≤ B * N := Nat.mul_le_mul_right N (by dsimp only [B]; omega)
    have hBU_le : BU * (P.binders.length + A.size) ≤ B * N :=
      Nat.mul_le_mul (by dsimp only [B]; omega) hM_le_N
    have hBQ_le : BQ * A.size ≤ B * N :=
      Nat.mul_le_mul (by dsimp only [B]; omega) (by omega)
    have hBE_le : BE * (doneU.length + 1) ≤ B * N :=
      Nat.mul_le_mul (by dsimp only [B]; omega) (by omega)
    have hBG_le : BG * N ≤ B * N := Nat.mul_le_mul_right N (by dsimp only [B]; omega)
    simp only [propSize_atom, propSize_imp, propSize_bot, propSize_falsum, propSize_propIff]
    refine max_le (max_le (max_le (max_le (max_le (max_le (Nat.zero_le _) hBG_le)
      (max_le (max_le hBUN_le (by omega)) (by omega))) hBU_le) hBQ_le)
      (max_le (max_le (max_le (max_le (max_le (max_le hBCM_le (by omega)) (by omega))
        (by omega)) (by omega)) (by omega)) (by omega))) hBE_le

/-- **Theorem 4 (false QBFs, general quantifier-free matrix, `mainlncs.tex:2087`)**: if a closed
prenex QBF `Π A` (with `qbfBoundVars A = ∅`) has a **G** refutation `π` ending at `Π A ⊢`, then
`IndExtFrege + ∀red` refutes `(P.toDQBFPrefix, [qbfToProp A])` in `O((gProofSize π)^3)` steps
and `O(gProofSize π)` max formula size. -/
theorem indExtFrege_psim_G_false_qf :
    ∃ k B : ℕ, ∀ {P : PrenexPrefix ℕ} {A : QBF ℕ} {π : List (GSequent ℕ)},
      qbfBoundVars A = ∅ →
      A.freeVars ⊆ (P.binders.map Prod.snd).toFinset →
      GProof π →
      ([prenexToQBF P.binders A], []) ∈ π →
      ∃ pfx' L' s',
        s' ≤ k * (gProofSize π) ^ 3 ∧
        IndExtFregeProof P.toDQBFPrefix [qbfToProp A] pfx' L' s' ∧
        .falsum ∈ L' ∧
        ∀ F ∈ L', propSize F ≤ B * gProofSize π := by
  obtain ⟨k0, B0, h0⟩ := indExtFrege_psim_G_false_of_mem
  refine ⟨k0 + 2, B0 + 4, fun {P A π} hqf hAsub hproof hmem => ?_⟩
  set pfx0 := P.toDQBFPrefix
  set N := gProofSize π
  have hN1 : 1 ≤ N := by simp [N, gProofSize_eq_sum]
  have hP_all : ∀ v ∈ (P.binders.map Prod.snd).toFinset, v ∈ pfx0.allVars := fun v hv => by
    obtain ⟨⟨qb, wb⟩, hmb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
    cases qb
    · exact Finset.mem_union_left _ ((P.mem_univVars_iff wb).2 hmb)
    · exact Finset.mem_union_right _ ((P.mem_existVars_iff wb).2 hmb)
  have hAv0 : propVars (qbfToProp A) ⊆ pfx0.allVars := by
    rw [propVars_qbfToProp_eq hqf]
    exact fun v hv => hP_all v (hAsub hv)
  have hφ₀_v : VarsInPrefix pfx0 [qbfToProp A] := fun F hF => by
    rw [List.mem_singleton.1 hF]; exact hAv0
  have hgAx := IndExtGrows.addAxiom (pfx0 := pfx0) (φ := [qbfToProp A]) (pfx1 := pfx0) (L₁ := [])
    List.mem_cons_self hAv0
  obtain ⟨pfx', L', hg, hbot⟩ := h0 hqf hAsub hproof hmem hφ₀_v hφ₀_v List.mem_cons_self
  have hA_le : A.size ≤ N := by
    have h1 := gSequentSize_le_gProofSize hmem
    simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      qbfSize_prenexToQBF] at h1
    omega
  have hszA : propSize (qbfToProp A) ≤ 3 * N := (propSize_qbfToProp_le A).trans (by omega)
  have hN3 : 1 ≤ N ^ 3 := one_le_pow₀ hN1
  have hmono : IndExtGrows pfx0 [qbfToProp A] pfx0 [] pfx' L'
      ((k0 + 2) * N ^ 3) ((B0 + 4) * N) :=
    (hgAx.trans hg).mono (by rw [Nat.add_mul]; dsimp only [N] at *; omega)
      (max_le (by rw [Nat.add_mul]; omega) (Nat.mul_le_mul_right N (by omega)))
  obtain ⟨s', hs', hpr, hsz⟩ := hmono.toProof
  exact ⟨pfx', L', s', hs', hpr, hbot, hsz⟩

/-- Derive `propConj (φ.map clauseToProp)` from the clause axioms `φ.map clauseToProp` in
`IndExtFrege + ∀red`. -/
private theorem derive_cnf_conj :
    ∃ k B : ℕ, ∀ {pfx0 : DQBFPrefix ℕ} (φ : CNF ℕ),
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars) →
      ∃ L, IndExtGrows pfx0 (φ.map clauseToProp) pfx0 [] pfx0 L
          (k * (φ.length + 1)) (B * (cnfSize φ + 1)) ∧
        propConj (φ.map clauseToProp) ∈ L := by
  obtain ⟨nT, BT, hT⟩ := frege_taut1 _ sch_verum_t
  obtain ⟨nA, BA, hA⟩ := frege_taut2 _ sch_and_intro_t
  let k := nT + nA + 6
  let B := 16 * (BT + BA + 8)
  refine ⟨k, B, fun {pfx0} φ hφV => ?_⟩
  have haux : ∀ (xs : CNF ℕ), (∀ C ∈ xs, C ∈ φ) →
      ∃ L, IndExtGrows pfx0 (φ.map clauseToProp) pfx0 [] pfx0 L
          (k * (xs.length + 1)) (B * (cnfSize xs + 1)) ∧
        propConj (xs.map clauseToProp) ∈ L := by
    intro xs
    induction xs with
    | nil =>
      intro _
      have hF := hT (W := ℕ) [] .falsum
      change FregeBounded [] Proposition.verum _ _ at hF
      obtain ⟨L, hg, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ.map clauseToProp)
        (pfx1 := pfx0) (L₁ := []) (by simp) (by simp) (by simp [Proposition.verum]) hF
      refine ⟨L, hg.mono (by simp [k]; omega) ?_, by simpa [propConj_nil] using hm⟩
      simp only [cnfSize_eq_sum, List.map_nil, List.sum_nil, propSize_falsum, one_mul]
      dsimp only [B]; omega
    | cons C rest ih =>
      intro hxs
      obtain ⟨Lr, hgr, hmr⟩ := ih fun D hD => hxs D (List.mem_cons_of_mem _ hD)
      have hCφ : C ∈ φ := hxs C List.mem_cons_self
      have hCv : propVars (clauseToProp C) ⊆ pfx0.allVars := fun w hw => by
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hw))
        exact hφV C hCφ l hl
      have hrv : propVars (propConj (rest.map clauseToProp)) ⊆ pfx0.allVars :=
        hgr.varsInPrefix (by simp) _ hmr
      have hgAx := IndExtGrows.addAxiom (pfx0 := pfx0) (φ := φ.map clauseToProp) (pfx1 := pfx0)
        (L₁ := Lr) (List.mem_map.2 ⟨C, hCφ, rfl⟩) hCv
      let Γ := [clauseToProp C, propConj (rest.map clauseToProp)]
      have hA0 := hA Γ (clauseToProp C) (propConj (rest.map clauseToProp))
      change FregeBounded Γ (.imp (clauseToProp C)
        (.imp (propConj (rest.map clauseToProp))
          (.and (clauseToProp C) (propConj (rest.map clauseToProp))))) _ _ at hA0
      have hAF := (hA0.mp (FregeBounded.hyp List.mem_cons_self)).mp
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨L₂, hg2, hm2⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ.map clauseToProp)
        (pfx1 := pfx0) (L₁ := clauseToProp C :: Lr)
        (fun δ hδ => by
          rcases List.mem_cons.1 hδ with rfl | hδ
          · exact List.mem_cons_self
          · rw [List.mem_singleton.1 hδ]; exact List.mem_cons_of_mem _ hmr)
        (fun δ hδ => by
          rcases List.mem_cons.1 hδ with rfl | hδ
          · exact hCv
          · rw [List.mem_singleton.1 hδ]; exact hrv)
        (by intro w hw; simp only [propVars_and, Finset.mem_union] at hw
            exact hw.elim (hCv ·) (hrv ·)) hAF
      refine ⟨L₂, ((hgr.trans hgAx).trans hg2).mono ?_ ?_, by simpa [propConj_cons] using hm2⟩
      · simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; dsimp only [k]; omega
      · have hszC := propSize_clauseToProp_le C
        have hcs : cnfSize (C :: rest) = C.length + 1 + cnfSize rest := rfl
        have hszR_all : ∀ zs : CNF ℕ,
            propSize (propConj (zs.map clauseToProp)) ≤ 5 * cnfSize zs + 3 := by
          intro zs
          induction zs with
          | nil => simp [propConj_nil, Proposition.verum]
          | cons D rs ihr =>
            have hcs' : cnfSize (D :: rs) = D.length + 1 + cnfSize rs := rfl
            have := propSize_clauseToProp_le D
            simp only [List.map_cons, propConj_cons, propSize_and, hcs']
            omega
        have hszR := hszR_all rest
        have hBA_le : max (propSize (clauseToProp C))
            (propSize (propConj (rest.map clauseToProp))) * BA ≤
            B * (cnfSize (C :: rest) + 1) := by
          rw [hcs]
          calc _ ≤ (5 * (C.length + 1 + cnfSize rest + 1)) * BA :=
                Nat.mul_le_mul_right BA (by omega)
            _ = (5 * BA) * (C.length + 1 + cnfSize rest + 1) := by ring
            _ ≤ B * (C.length + 1 + cnfSize rest + 1) :=
                Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
        have h16 : 16 * (C.length + 1 + cnfSize rest + 1) ≤
            B * (C.length + 1 + cnfSize rest + 1) :=
          Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
        rw [hcs] at hBA_le ⊢
        simp only [propSize_imp, propSize_and]
        refine max_le (max_le (Nat.mul_le_mul_left B (by omega)) (by omega))
          (max_le (max_le (max_le (max_le hBA_le (by omega)) (by omega)) (by omega)) (by omega))
  exact haux φ (fun _ h => h)

/-- **Theorem 4 (false QBFs, CNF matrix, `mainlncs.tex:2087`)**: if a closed prenex CNF QBF
`(P, φ)` has a **G** refutation `π` ending at `Π φ ⊢`, then `IndExtFrege + ∀red` refutes
`(P.toDQBFPrefix, φ.map clauseToProp)` in `O((gProofSize π)^3)` steps and `O(gProofSize π)`
max formula size. -/
theorem indExtFrege_psim_G_false :
    ∃ k B : ℕ, ∀ {P : PrenexPrefix ℕ} {φ : CNF ℕ} {π : List (GSequent ℕ)},
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ P.toDQBFPrefix.allVars) →
      GProof π →
      ([prenexToQBF P.binders (cnfToQBF φ)], []) ∈ π →
      ∃ pfx' L' s',
        s' ≤ k * (gProofSize π) ^ 3 ∧
        IndExtFregeProof P.toDQBFPrefix (φ.map clauseToProp) pfx' L' s' ∧
        .falsum ∈ L' ∧
        ∀ F ∈ L', propSize F ≤ B * gProofSize π := by
  obtain ⟨k0, B0, h0⟩ := indExtFrege_psim_G_false_of_mem
  obtain ⟨kC, BC, hC⟩ := derive_cnf_conj
  refine ⟨k0 + 2 * kC + 2, B0 + 2 * BC + 2, fun {P φ π} hφV hproof hmem => ?_⟩
  set pfx0 := P.toDQBFPrefix
  set N := gProofSize π
  have hN1 : 1 ≤ N := by simp [N, gProofSize_eq_sum]
  have hN2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN1
  have hN3 : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hAsub : (cnfToQBF φ).freeVars ⊆ (P.binders.map Prod.snd).toFinset := by
    refine qbfFreeVars_cnfToQBF_subset φ fun C hC' l hl => ?_
    rcases Finset.mem_union.1 (hφV C hC' l hl) with hU | hE
    · exact List.mem_toFinset.2 (List.mem_map.2 ⟨(false, l.1), (P.mem_univVars_iff l.1).1 hU, rfl⟩)
    · exact List.mem_toFinset.2 (List.mem_map.2 ⟨(true, l.1), (P.mem_existVars_iff l.1).1 hE, rfl⟩)
  have hφ₀_v : VarsInPrefix pfx0 (φ.map clauseToProp) := fun F hF w hw => by
    obtain ⟨C, hC', rfl⟩ := List.mem_map.1 hF
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hw))
    exact hφV C hC' l hl
  obtain ⟨L₀, hgC, hconj⟩ := hC φ hφV
  rw [← qbfToProp_cnfToQBF] at hconj
  obtain ⟨pfx', L', hg, hbot⟩ := h0 (qbfBoundVars_cnfToQBF φ) hAsub hproof hmem hφ₀_v
    (hgC.varsInPrefix (by simp)) hconj
  have hcnf_le_qbf : cnfSize φ ≤ (cnfToQBF φ).size := by
    clear hφV hproof hmem hAsub hφ₀_v L₀ hgC hconj pfx' L' hg hbot
    induction φ with
    | nil => simp [cnfSize_eq_sum, QBF.size]
    | cons C rest ih =>
      have hClen : C.length + 1 ≤ (clauseToQBF C).size := by
        induction C with
        | nil => simp [QBF.size]
        | cons l rs ihr =>
          rcases l with ⟨v, b⟩; cases b <;> simp [litToQBF_eq_ite, QBF.size] <;> omega
      simp only [cnfSize_eq_sum, List.map_cons, List.sum_cons, cnfToQBF_cons, QBF.size] at ih ⊢
      omega
  have hcnf_le_N : cnfSize φ + 1 ≤ N := by
    have h1 := gSequentSize_le_gProofSize hmem
    simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      qbfSize_prenexToQBF] at h1
    omega
  have hlen_le_N : φ.length + 1 ≤ N :=
    (Nat.add_le_add_right (length_le_cnfSize φ) 1).trans hcnf_le_N
  have hmono : IndExtGrows pfx0 (φ.map clauseToProp) pfx0 [] pfx' L'
      ((k0 + 2 * kC + 2) * N ^ 3) ((B0 + 2 * BC + 2) * N) := by
    refine (hgC.trans hg).mono ?_ ?_
    · have h1 : kC * (φ.length + 1) ≤ kC * N ^ 3 :=
        Nat.mul_le_mul_left kC (hlen_le_N.trans (hN2.trans hN3))
      calc kC * (φ.length + 1) + k0 * N ^ 3 ≤ kC * N ^ 3 + k0 * N ^ 3 := by omega
        _ ≤ (k0 + 2 * kC + 2) * N ^ 3 := by
          have : kC + k0 ≤ k0 + 2 * kC + 2 := by omega
          calc kC * N ^ 3 + k0 * N ^ 3 = (kC + k0) * N ^ 3 := by ring
            _ ≤ (k0 + 2 * kC + 2) * N ^ 3 := Nat.mul_le_mul_right _ this
    · exact max_le
        (Nat.mul_le_mul (by omega) hcnf_le_N) (Nat.mul_le_mul_right N (by omega))
  obtain ⟨s', hs', hpr, hsz⟩ := hmono.toProof
  exact ⟨pfx', L', s', hs', hpr, hbot, hsz⟩

/-! ### 4. Theorem 4 (True QBFs, `mainlncs.tex:2102–2105`) -/

/-- Concatenate two valid **G** derivations (`π₂ ++ π₁` keeps all sequents of both). -/
theorem GProof.append [DecidableEq V] {π₁ π₂ : List (GSequent V)}
    (h₁ : GProof π₁) (h₂ : GProof π₂) : GProof (π₂ ++ π₁) := by
  induction h₂ with
  | nil => exact h₁
  | id A _ ih => exact ih.id A
  | botL _ ih => exact ih.botL
  | topR _ ih => exact ih.topR
  | subL _ hm hsub ih => exact ih.subL (List.mem_append_left _ hm) hsub
  | subR _ hm hsub ih => exact ih.subR (List.mem_append_left _ hm) hsub
  | negL _ hm ih => exact ih.negL (List.mem_append_left _ hm)
  | negR _ hm ih => exact ih.negR (List.mem_append_left _ hm)
  | andL1 _ hm ih => exact ih.andL1 (List.mem_append_left _ hm)
  | andL2 _ hm ih => exact ih.andL2 (List.mem_append_left _ hm)
  | andR _ h1 h2 ih => exact ih.andR (List.mem_append_left _ h1) (List.mem_append_left _ h2)
  | orR1 _ hm ih => exact ih.orR1 (List.mem_append_left _ hm)
  | orR2 _ hm ih => exact ih.orR2 (List.mem_append_left _ hm)
  | orL _ h1 h2 ih => exact ih.orL (List.mem_append_left _ h1) (List.mem_append_left _ h2)
  | cut _ h1 h2 ih => exact ih.cut (List.mem_append_left _ h1) (List.mem_append_left _ h2)
  | allL _ hm hd hx ih => exact ih.allL (List.mem_append_left _ hm) hd hx
  | allR _ hm hp hx hG hP hpA ih => exact ih.allR (List.mem_append_left _ hm) hp hx hG hP hpA
  | exL _ hm hp hx hG hP hpE ih => exact ih.exL (List.mem_append_left _ hm) hp hx hG hP hpE
  | exR _ hm hd hx ih => exact ih.exR (List.mem_append_left _ hm) hd hx

/-- Construct a **G** derivation of `Π A, Π̄ ¬A ⊢` of size `O((bs.length + A.size)^2)`, applying
`allL` (with `.var x`) before `exL` (with eigenvariable `p := x`) at each quantifier so the
eigenvariable side condition holds. -/
theorem gProof_prenex_dual [DecidableEq V] (bs : List (Bool × V)) (A : QBF V)
    (hnd : (bs.map Prod.snd).Nodup) (hqf : qbfBoundVars A = ∅) :
    ∃ π : List (GSequent V),
      GProof π ∧
      ([prenexToQBF bs A, prenexToQBF (dualBinders bs) (.not A)], []) ∈ π ∧
      gProofSize π ≤ 16 * (bs.length + A.size + 1) ^ 2 := by
  induction bs with
  | nil =>
    let π : List (GSequent V) :=
      [([A, .not A], []), ([.not A, A], []), ([A], [A])]
    have hp : GProof π :=
      ((GProof.nil.id A).negL List.mem_cons_self).subL List.mem_cons_self (by
        intro F hF; simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; exact hF.symm)
    refine ⟨π, hp, List.mem_cons_self, ?_⟩
    simp only [π, gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil,
      List.sum_cons,
      List.sum_nil, QBF.size, List.length_nil]
    nlinarith
  | cons p rest ih =>
    rcases p with ⟨q, x⟩
    obtain ⟨hx_not, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨π₀, hp₀, hm₀, hsz₀⟩ := ih hnd'
    set P := prenexToQBF rest A
    set Q := prenexToQBF (dualBinders rest) (.not A)
    have hx_not_P : x ∉ qbfBoundVars P := by
      simp only [P, qbfBoundVars_prenexToQBF, hqf, Finset.union_empty, List.mem_toFinset]
      exact hx_not
    have hx_not_Q : x ∉ qbfBoundVars Q := by
      have hmap : (dualBinders rest).map Prod.snd = rest.map Prod.snd := by
        simp [dualBinders_eq_map, Function.comp_def]
      simp only [Q, qbfBoundVars_prenexToQBF, qbfBoundVars_not, hqf, Finset.union_empty, hmap,
        List.mem_toFinset]
      exact hx_not
    have hdisjP : Disjoint (QBF.var x).freeVars (qbfBoundVars P) := by simp [hx_not_P]
    have hdisjQ : Disjoint (QBF.var x).freeVars (qbfBoundVars Q) := by simp [hx_not_Q]
    have hPsub : qbfSubst x (.var x) P = P := qbfSubst_var_self x P
    have hQsub : qbfSubst x (.var x) Q = Q := qbfSubst_var_self x Q
    have hPsz : P.size = rest.length + A.size := qbfSize_prenexToQBF rest A
    have hQsz : Q.size = rest.length + A.size + 1 := by
      simp only [Q, qbfSize_prenexToQBF, dualBinders_eq_map, List.length_map, QBF.size]; omega
    cases q
    · -- `q = false`: `∀ x P` and `∃ x Q`. Introduce `allL` on `P`, then `exL` on `Q`!
      have h1 : GProof (([.all x P, Q], []) :: π₀) :=
        hp₀.allL (by rwa [hPsub]) hdisjP hx_not_P
      have h2 : GProof (([Q, .all x P], []) :: ([.all x P, Q], []) :: π₀) :=
        h1.subL List.mem_cons_self (by
          intro F hF; simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; exact hF.symm)
      have h3 : GProof (([.ex x Q, .all x P], []) :: ([Q, .all x P], []) ::
          ([.all x P, Q], []) :: π₀) :=
        h2.exL (by rw [hQsub]; exact List.mem_cons_self) hx_not_Q hx_not_Q
          (fun F hF => by rw [List.mem_singleton.1 hF]; simp [QBF.freeVars_all])
          (by simp) (by simp [QBF.freeVars_ex])
      have h4 : GProof (([.all x P, .ex x Q], []) :: ([.ex x Q, .all x P], []) ::
          ([Q, .all x P], []) :: ([.all x P, Q], []) :: π₀) :=
        h3.subL List.mem_cons_self (by
          intro F hF; simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; exact hF.symm)
      refine ⟨_, h4, List.mem_cons_self, ?_⟩
      simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, QBF.size, List.length_cons, hPsz, hQsz] at hsz₀ ⊢
      nlinarith
    · -- `q = true`: `∃ x P` and `∀ x Q`. Swap, apply `allL` on `Q`, swap, apply `exL` on `P`!
      have h1 : GProof (([Q, P], []) :: π₀) :=
        hp₀.subL hm₀ (by
          intro F hF; simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; exact hF.symm)
      have h2 : GProof (([.all x Q, P], []) :: ([Q, P], []) :: π₀) :=
        h1.allL (by rw [hQsub]; exact List.mem_cons_self) hdisjQ hx_not_Q
      have h3 : GProof (([P, .all x Q], []) :: ([.all x Q, P], []) :: ([Q, P], []) :: π₀) :=
        h2.subL List.mem_cons_self (by
          intro F hF; simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; exact hF.symm)
      have h4 : GProof (([.ex x P, .all x Q], []) :: ([P, .all x Q], []) ::
          ([.all x Q, P], []) :: ([Q, P], []) :: π₀) :=
        h3.exL (by rw [hPsub]; exact List.mem_cons_self) hx_not_P hx_not_P
          (fun F hF => by rw [List.mem_singleton.1 hF]; simp [QBF.freeVars_all])
          (by simp) (by simp [QBF.freeVars_ex])
      refine ⟨_, h4, List.mem_cons_self, ?_⟩
      simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, QBF.size, List.length_cons, hPsz, hQsz] at hsz₀ ⊢
      nlinarith

/-- **Theorem 4 (true QBFs, general quantifier-free matrix, `mainlncs.tex:2102`)**: if a closed
prenex QBF `Π A` has a **G** proof `π` of `⊢ Π A`, then `IndExtFrege + ∀red` refutes the dual
QBF `(dualPrenex P, [Proposition.neg (qbfToProp A)])` in `O((gProofSize π)^6)` steps and
`O((gProofSize π)^2)` max formula size. -/
theorem indExtFrege_psim_G_true_qf :
    ∃ k B : ℕ, ∀ {P : PrenexPrefix ℕ} {A : QBF ℕ} {π : List (GSequent ℕ)},
      qbfBoundVars A = ∅ →
      A.freeVars ⊆ (P.binders.map Prod.snd).toFinset →
      GProof π →
      ([], [prenexToQBF P.binders A]) ∈ π →
      ∃ pfx' L' s',
        s' ≤ k * (gProofSize π) ^ 6 ∧
        IndExtFregeProof (dualPrenex P).toDQBFPrefix [Proposition.neg (qbfToProp A)] pfx' L' s' ∧
        .falsum ∈ L' ∧
        ∀ F ∈ L', propSize F ≤ B * (gProofSize π) ^ 2 := by
  obtain ⟨kF, BF, hF⟩ := indExtFrege_psim_G_false_qf
  refine ⟨70 ^ 3 * kF + 1, 70 * BF + 1, fun {P A π} hqf hAsub hproof hmem => ?_⟩
  obtain ⟨π_d, hpd, hmd, hszd⟩ := gProof_prenex_dual P.binders A P.nodup hqf
  have happ : GProof (π_d ++ π) := hproof.append hpd
  have hcut : GProof (([prenexToQBF (dualPrenex P).binders (.not A)], []) :: (π_d ++ π)) := by
    have hc := happ.cut (Γ := []) (Λ := [prenexToQBF (dualPrenex P).binders (.not A)])
      (Ψ := []) (Δ := []) (A := prenexToQBF P.binders A)
      (List.mem_append_right _ hmem) (List.mem_append_left _ hmd)
    simpa only [List.nil_append] using hc
  have hAsub' : (QBF.not A).freeVars ⊆ ((dualPrenex P).binders.map Prod.snd).toFinset := by
    have hmap : (dualPrenex P).binders.map Prod.snd = P.binders.map Prod.snd := by
      simp [dualBinders_eq_map, Function.comp_def]
    rw [hmap, QBF.freeVars_not]; exact hAsub
  obtain ⟨pfx', L', s', hs', hpr, hbot, hsz⟩ :=
    hF (P := dualPrenex P) (A := .not A) (by simpa using hqf) hAsub' hcut
      List.mem_cons_self
  set N := gProofSize π
  have hN1 : 1 ≤ N := by simp [N, gProofSize_eq_sum]
  have hM_le : P.binders.length + A.size ≤ N := by
    have h1 := gSequentSize_le_gProofSize hmem
    simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      qbfSize_prenexToQBF] at h1
    omega
  have hsz_comb : gProofSize (([prenexToQBF (dualPrenex P).binders (.not A)], []) :: (π_d ++ π)) ≤
      70 * N ^ 2 := by
    have h1 : gProofSize (π_d ++ π) + 1 = gProofSize π_d + gProofSize π := by
      simp only [gProofSize_eq_sum, List.map_append, List.sum_append]; omega
    have h2 : gSequentSize ([prenexToQBF (dualPrenex P).binders (.not A)], []) =
        P.binders.length + A.size + 2 := by
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        qbfSize_prenexToQBF, dualPrenex_binders, dualBinders_eq_map, List.length_map,
          QBF.size]; omega
    have h3 : (P.binders.length + A.size + 1) ^ 2 ≤ (2 * N) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h4 : gProofSize (([prenexToQBF (dualPrenex P).binders (.not A)], []) :: (π_d ++ π)) =
        gSequentSize ([prenexToQBF (dualPrenex P).binders (.not A)], []) +
          gProofSize (π_d ++ π) := by
      simp only [gProofSize_eq_sum, List.map_cons, List.sum_cons]; omega
    have hN2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN1
    nlinarith
  refine ⟨pfx', L', s', ?_, hpr, hbot, fun F hF' => ?_⟩
  · have hpow : (gProofSize (([prenexToQBF (dualPrenex P).binders (.not A)], []) ::
        (π_d ++ π))) ^ 3 ≤ (70 * N ^ 2) ^ 3 := Nat.pow_le_pow_left hsz_comb 3
    calc s' ≤ kF * (70 * N ^ 2) ^ 3 := hs'.trans (Nat.mul_le_mul_left kF hpow)
      _ = (70 ^ 3 * kF) * N ^ 6 := by ring
      _ ≤ (70 ^ 3 * kF + 1) * N ^ 6 := Nat.mul_le_mul_right _ (by omega)
  · calc propSize F ≤ BF * (70 * N ^ 2) := (hsz F hF').trans (Nat.mul_le_mul_left BF hsz_comb)
      _ = (70 * BF) * N ^ 2 := by ring
      _ ≤ (70 * BF + 1) * N ^ 2 := Nat.mul_le_mul_right _ (by omega)

/-- **Theorem 4 (true QBFs, CNF matrix, `mainlncs.tex:2102`)**: if a closed prenex CNF QBF
`(P, φ)` has a **G** proof `π` of `⊢ Π φ`, then `IndExtFrege + ∀red` refutes the dual QBF
`(dualPrenex P, [Proposition.neg (propConj (φ.map clauseToProp))])` in `O((gProofSize π)^6)`
steps and `O((gProofSize π)^2)` max formula size. -/
theorem indExtFrege_psim_G_true :
    ∃ k B : ℕ, ∀ {P : PrenexPrefix ℕ} {φ : CNF ℕ} {π : List (GSequent ℕ)},
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ P.toDQBFPrefix.allVars) →
      GProof π →
      ([], [prenexToQBF P.binders (cnfToQBF φ)]) ∈ π →
      ∃ pfx' L' s',
        s' ≤ k * (gProofSize π) ^ 6 ∧
        IndExtFregeProof (dualPrenex P).toDQBFPrefix
          [Proposition.neg (propConj (φ.map clauseToProp))] pfx' L' s' ∧
        .falsum ∈ L' ∧
        ∀ F ∈ L', propSize F ≤ B * (gProofSize π) ^ 2 := by
  obtain ⟨k, B, h⟩ := indExtFrege_psim_G_true_qf
  refine ⟨k, B, fun {P φ π} hφV hproof hmem => ?_⟩
  have hAsub : (cnfToQBF φ).freeVars ⊆ (P.binders.map Prod.snd).toFinset := by
    refine qbfFreeVars_cnfToQBF_subset φ fun C hC l hl => ?_
    rcases Finset.mem_union.1 (hφV C hC l hl) with hU | hE
    · exact List.mem_toFinset.2 (List.mem_map.2 ⟨(false, l.1), (P.mem_univVars_iff l.1).1 hU, rfl⟩)
    · exact List.mem_toFinset.2 (List.mem_map.2 ⟨(true, l.1), (P.mem_existVars_iff l.1).1 hE, rfl⟩)
  simpa only [qbfToProp_cnfToQBF] using h (qbfBoundVars_cnfToQBF φ) hAsub hproof hmem

end Papers.arxiv_2505_20069

