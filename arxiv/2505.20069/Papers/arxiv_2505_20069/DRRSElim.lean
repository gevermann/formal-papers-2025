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

public import Papers.arxiv_2505_20069.DRRSGroup3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repaired Lemma 8 (`mainlncs.tex:1556–1605`): Simulating `D^{rrs}` Dependency Removal

This module completes the simulation of the reflexive resolution path dependency scheme (`D^{rrs}`)
in `IndExtFrege + ∀red`:
- `drrs_elim_one_side`: eliminates any subset `G ⊆ S` whose variables are unreachable from
  `ul.negate` (covering both Cases 1/2/4 for `u` and symmetrically for `¬u`) via independent
  extension `x' = x^{¬ul}` followed by DQBF EUR (`lem_mixedred_active`).
- `lem_drrs_sim` (**Repaired Lemma 8**, `mainlncs.tex:1556–1605`): combines Phase 1
  (`drrs_elim_group3`) with two applications of `drrs_elim_one_side` (for `u` and `¬u`) to remove
  universal variable `u` from the dependency set of every `x ∈ S` with `(u, x) ∉ D^{rrs}` while
  keeping `D_{x'} = D_x` for dependent variables `(u, x) ∈ D^{rrs}`.
- `lem_drrs_prefix_sim`: iterates `lem_drrs_sim` over all universal variables `u ∈ pfx1.univVars`
  to obtain a bijection `ρ` onto fresh existential variables whose dependency sets match
  `drrsPrefix pfx1 φ` verbatim.

## Main results

- `Papers.arxiv_2505_20069.drrs_elim_one_side`: one-sided Case 1/2/4 `D^{rrs}` elimination.
- `Papers.arxiv_2505_20069.lem_drrs_sim`: **Repaired Lemma 8 (`mainlncs.tex:1556`)** (active-set
  form).
- `Papers.arxiv_2505_20069.lem_drrs_prefix_sim`: full-prefix `D^{rrs}` simulation across all
  universal variables.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. Propositional helpers and bijection transfer for `drrsLitSet` -/

private theorem sch_cond_imp_pos_os :
    IsTautology (Proposition.imp
      (.imp (.and (.atom (0 : Fin 3)) Proposition.verum)
        (propIff (.atom 1) (.and (.atom 2) Proposition.verum)))
      (.imp (.atom 0) (.imp (.atom 2) (.atom 1)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_cond_imp_neg_os :
    IsTautology (Proposition.imp
      (.imp (.and (.atom (0 : Fin 3)) Proposition.verum)
        (propIff (.atom 1) (.and (.atom 2) Proposition.verum)))
      (.imp (.atom 0) (.imp (Proposition.neg (.atom 2)) (Proposition.neg (.atom 1))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_apply_cond_clause_pos :
    IsTautology (Proposition.imp (.atom (0 : Fin 3))
      (.imp (.imp (Proposition.neg (.atom 1)) (.imp (.atom 0) (.atom 2)))
        (.or (.atom 1) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_apply_cond_clause_neg :
    IsTautology (Proposition.imp (.atom (0 : Fin 3))
      (.imp (.imp (.atom 1) (.imp (.atom 0) (.atom 2)))
        (.or (Proposition.neg (.atom 1)) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

/-- If `f` pulls `S₁` back into `S₀`, is injective on `S₀` against all clause variables, and fixes
`ul.1` uniquely, then every literal in `drrsLitSet (φ.map (substClauseVars f)) S₁ ul` pulls back
along `f` into `drrsLitSet φ S₀ ul`. -/
theorem drrsLitSet_map_pullback {φ : CNF ℕ} {S₀ S₁ : Finset ℕ} {ul : Literal ℕ}
    {f : ℕ → ℕ}
    (hf_u_ne : ∀ D ∈ φ, ∀ l ∈ D, f l.1 = ul.1 → l.1 = ul.1)
    (hf_inv : ∀ D ∈ φ, ∀ l ∈ D, f l.1 ∈ S₁ → l.1 ∈ S₀)
    (hf_inj : ∀ x ∈ S₀, ∀ D ∈ φ, ∀ l ∈ D, f l.1 = f x → l.1 = x) :
    ∀ r ∈ drrsLitSet (φ.map (substClauseVars f)) S₁ ul,
      ∃ x ∈ S₀, f x = r.1 ∧ (x, r.2) ∈ drrsLitSet φ S₀ ul := by
  have hfp := rpath_fixpoint φ (clausesWithLit φ ul) S₀
  have hind := rpath_induction
    (φ := φ.map (substClauseVars f))
    (χ := clausesWithLit (φ.map (substClauseVars f)) ul) (S := S₁)
    (PL := fun r => ∃ x ∈ S₀, f x = r.1 ∧ (x, r.2) ∈ drrsLitSet φ S₀ ul)
    (PC := fun _ => True)
    (fun C hC r hr hrS₁ => by
      obtain ⟨hCm, hulC⟩ := List.mem_filter.1 hC
      simp only [decide_eq_true_eq] at hulC
      obtain ⟨D, hDφ, rfl⟩ := List.mem_map.1 hCm
      obtain ⟨lu, hluD, hluEq⟩ := List.mem_map.1 hulC
      have hlu_eq : lu = ul := by
        rcases lu with ⟨lv, lb⟩; rcases ul with ⟨uv, ub⟩
        have h1 := (Prod.mk.inj hluEq).1
        have h2 := (Prod.mk.inj hluEq).2
        dsimp only at h1 h2; subst h2
        have := hf_u_ne D hDφ (lv, lb) hluD h1
        subst this; rfl
      have hulD : ul ∈ D := hlu_eq ▸ hluD
      obtain ⟨l, hlD, rfl⟩ := List.mem_map.1 hr
      have hlS₀ : l.1 ∈ S₀ := hf_inv D hDφ l hlD hrS₁
      exact ⟨l.1, hlS₀, rfl,
        hfp.2.1 D (List.mem_filter.2 ⟨hDφ, decide_eq_true hulD⟩) l hlD hlS₀⟩)
    (fun _ _ => trivial)
    (fun C hC p hp hpn q hq hne hqS₁ => by
      obtain ⟨D, hDφ, rfl⟩ := List.mem_map.1 hC
      obtain ⟨x, hxS₀, hfx, hxL⟩ := hp
      obtain ⟨lp, hlpD, hlpEq⟩ := List.mem_map.1 hpn
      obtain ⟨lq, hlqD, rfl⟩ := List.mem_map.1 hq
      have hlp_f : f lp.1 = f x := (Prod.mk.inj hlpEq).1.trans hfx.symm
      have hlp_v : lp.1 = x := hf_inj x hxS₀ D hDφ lp hlpD hlp_f
      have hlp_b : lp.2 = !p.2 := (Prod.mk.inj hlpEq).2
      have hxneg_D : (x, !p.2) ∈ D := by
        rcases lp with ⟨lv, lb⟩; dsimp only at hlp_v hlp_b; subst hlp_v; subst hlp_b; exact hlpD
      have hlqS₀ : lq.1 ∈ S₀ := hf_inv D hDφ lq hlqD hqS₁
      have hlq_ne : lq ≠ (x, !p.2) := fun hEq => by
        apply hne
        rcases p with ⟨pv, pb⟩; rcases lq with ⟨qv, qb⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact Prod.ext hfx rfl
      exact ⟨lq.1, hlqS₀, rfl,
        (hfp.2.2.1 (x, p.2) hxL D hDφ (by simpa [Std.Sat.Literal.negate] using hxneg_D)).2
          lq hlqD (by simpa [Std.Sat.Literal.negate] using hlq_ne) hlqS₀⟩)
    (fun _ _ _ _ _ => trivial)
  exact hind.1

/-- Forward image of `drrsLitSet` along a variable renaming `f` that maps `S₀` into `S₁` and
fixes `ul.1`. -/
theorem drrsLitSet_map_pushforward {φ : CNF ℕ} {S₀ S₁ : Finset ℕ} {ul : Literal ℕ}
    {f : ℕ → ℕ}
    (hf_u : f ul.1 = ul.1)
    (hf_S : ∀ x ∈ S₀, f x ∈ S₁)
    (hf_inj : ∀ x ∈ S₀, ∀ y ∈ S₀, f x = f y → x = y) :
    ∀ r ∈ drrsLitSet φ S₀ ul, (f r.1, r.2) ∈ drrsLitSet (φ.map (substClauseVars f)) S₁ ul := by
  have hfp := rpath_fixpoint (φ.map (substClauseVars f))
    (clausesWithLit (φ.map (substClauseVars f)) ul) S₁
  have hind := rpath_induction
    (φ := φ) (χ := clausesWithLit φ ul) (S := S₀)
    (PL := fun r => r.1 ∈ S₀ ∧ (f r.1, r.2) ∈ drrsLitSet (φ.map (substClauseVars f)) S₁ ul)
    (PC := fun _ => True)
    (fun C hC l hl hlS₀ => by
      obtain ⟨hCφ, hulC⟩ := List.mem_filter.1 hC
      simp only [decide_eq_true_eq] at hulC
      have hul_sub : ul ∈ substClauseVars f C :=
        List.mem_map.2 ⟨ul, hulC, by rcases ul with ⟨uv, ub⟩; simp [hf_u]⟩
      exact ⟨hlS₀, hfp.2.1 (substClauseVars f C)
        (List.mem_filter.2 ⟨List.mem_map.2 ⟨C, hCφ, rfl⟩, decide_eq_true hul_sub⟩)
        (f l.1, l.2) (List.mem_map.2 ⟨l, hl, rfl⟩) (hf_S l.1 hlS₀)⟩)
    (fun _ _ => trivial)
    (fun D hD p hp hpn q hq hne hqS₀ => by
      have hp_sub : Std.Sat.Literal.negate (f p.1, p.2) ∈ substClauseVars f D :=
        List.mem_map.2 ⟨p.negate, hpn, by rcases p with ⟨pv, pb⟩; rfl⟩
      have hq_ne : (f q.1, q.2) ≠ Std.Sat.Literal.negate (f p.1, p.2) := fun hEq => by
        apply hne
        rcases p with ⟨pv, pb⟩; rcases q with ⟨qv, qb⟩
        simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hEq ⊢
        exact ⟨hf_inj qv hqS₀ pv hp.1 hEq.1, hEq.2⟩
      exact ⟨hqS₀, (hfp.2.2.1 (f p.1, p.2) hp.2 (substClauseVars f D)
        (List.mem_map.2 ⟨D, hD, rfl⟩) hp_sub).2 (f q.1, q.2)
        (List.mem_map.2 ⟨q, hq, rfl⟩) hq_ne (hf_S q.1 hqS₀)⟩)
    (fun _ _ _ _ _ => trivial)
  exact fun r hr => (hind.1 r hr).2

/-! ### 2. Phase 2 / Phase 3: One-Sided `D^{rrs}` Elimination (`drrs_elim_one_side`) -/

/-- One-sided elimination for Lemma 8: given universal literal `ul = (u, b)` and subset `G ⊆ S`
such that no literal of `G` is reachable from `ul.negate` in `φ` via `S`, replaces every `x ∈ G`
by a fresh variable `rep x` with `D_{rep x} = D_x \ {u}` and every `y ∈ S \ G` by a fresh-or-kept
variable `rep y` with `D_{rep y} = D_y` (injective on `Eact`), deriving every substituted clause
of `φ` in `O(M^5)` steps and `O(M^2)` max formula size via `IndExt` + DQBF EUR
(`lem_mixedred_active`). -/
theorem drrs_elim_one_side :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ₀ L₁ : List (Proposition ℕ)}
      {φ : CNF ℕ} {ul : Literal ℕ} (Eact G : Finset ℕ) (Ubound : ℕ),
      VarsInPrefix pfx0 φ₀ →
      VarsInPrefix pfx1 L₁ →
      pfx0.Extends pfx1 →
      Eact ⊆ pfx1.existVars →
      (∀ x ∈ Eact, (pfx1.deps x).card ≤ Ubound) →
      ul.1 ∈ pfx1.univVars →
      (∀ D ∈ φ, clauseToProp D ∈ L₁) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.allVars) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.existVars → r.1 ∈ Eact) →
      let S := depExistVarsIn pfx1 Eact ul.1
      G ⊆ S →
      (∀ x ∈ G, (x, true) ∉ drrsLitSet φ S ul.negate ∧ (x, false) ∉ drrsLitSet φ S ul.negate) →
      let M := cnfSize φ + Eact.card + Ubound + 1
      ∃ (pfx2 : DQBFPrefix ℕ) (L₂ : List (Proposition ℕ)) (f : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfx2 L₂ (k * M ^ 5) (B * M ^ 2) ∧
        pfx2.univVars = pfx1.univVars ∧
        (∀ v ∈ pfx1.univVars ∪ (Eact \ S), f v = v) ∧
        (∀ x ∈ Eact, f x ∈ pfx2.existVars ∧
          pfx2.deps (f x) = if x ∈ G then pfx1.deps x \ {ul.1} else pfx1.deps x) ∧
        (∀ x ∈ Eact, ∀ y ∈ Eact, f x = f y → x = y) ∧
        ∀ D ∈ φ, clauseToProp (substClauseVars f D) ∈ L₂ := by
  obtain ⟨kMR, BMR, hMR⟩ := lem_mixedred_active
  obtain ⟨kCS, BCS, hCS⟩ := frege_cond_clause_subst
  obtain ⟨kCW, BCW, hCW⟩ := frege_clause_weaken
  obtain ⟨nCP, BCP, hCP⟩ := frege_taut3 _ sch_cond_imp_pos_os
  obtain ⟨nCN, BCN, hCN⟩ := frege_taut3 _ sch_cond_imp_neg_os
  obtain ⟨nAP, BAP, hAP⟩ := frege_taut3 _ sch_apply_cond_clause_pos
  obtain ⟨nAN, BAN, hAN⟩ := frege_taut3 _ sch_apply_cond_clause_neg
  let kAlloc := nCP + nCN + 16
  let BAlloc := 64 * (BCP + BCN + 16)
  let kInit := 16 * (kCS + kCW + nAP + nAN + 16)
  let BInit := 64 * (BCS + BCW + BAP + BAN + 16)
  let kStep := 32 * kMR + 16
  let BStep := 16 * BMR + 16
  refine ⟨kAlloc + kInit + kStep + 8, BAlloc + BInit + BStep + 8,
    fun {pfx0 pfx1 φ₀ L₁ φ ul} Eact G Ubound hφ₀ hL₁ hext0 hEact hUbound hulU hφL hφV hφE => ?_⟩
  intro S hGS hG_not M
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  have hM3 : M ^ 2 ≤ M ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 2) hM1
  have hM4 : M ^ 3 ≤ M ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 3) hM1
  have hM5 : M ^ 4 ≤ M ^ 5 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 4) hM1
  have hS_sub_E : S ⊆ Eact := Finset.filter_subset _ _
  have hG_sub_E : G ⊆ Eact := hGS.trans hS_sub_E
  have hG_card : G.card ≤ M := (Finset.card_le_card hG_sub_E).trans (by omega)
  have hφ_len : φ.length ≤ M := (length_le_cnfSize φ).trans (by omega)
  have hD_len : ∀ D ∈ φ, D.length ≤ M := fun D hD => (clause_length_le_cnfSize hD).trans (by omega)
  have hfp_neg := rpath_fixpoint φ (clausesWithLit φ ul.negate) S
  -- Step 1: allocate fresh `nuVar x` (`¬ul → (nuVar x ↔ x)`, `deps = deps x \ {ul.1}`) for `x ∈ G`.
  have halloc_G : ∀ (xs : List ℕ), xs.Nodup → (∀ x ∈ xs, x ∈ G) →
      ∃ (pfxA : DQBFPrefix ℕ) (LA : List (Proposition ℕ)) (nuVar : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfxA LA (xs.length * kAlloc) BAlloc ∧
        pfxA.univVars = pfx1.univVars ∧
        (∀ x ∈ xs, nuVar x ∉ pfx1.allVars ∧ nuVar x ∈ pfxA.existVars ∧
          pfxA.deps (nuVar x) = pfx1.deps x \ {ul.1} ∧
          ∀ b : Bool, Proposition.imp (litToProp ul.negate)
            (.imp (litToProp (x, b)) (litToProp (nuVar x, b))) ∈ LA) ∧
        (∀ x ∈ xs, ∀ y ∈ xs, nuVar x = nuVar y → x = y) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _
      exact ⟨pfx1, L₁, id, IndExtGrows.refl.mono (by simp) (Nat.zero_le _), rfl,
        fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
    | cons x rest ih =>
      intro hnd hxs
      obtain ⟨hx_not_rest, hnd_rest⟩ := List.nodup_cons.1 hnd
      obtain ⟨pfxR, LR, nuR, hgR, hUR, hinfoR, hinjR⟩ :=
        ih hnd_rest (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      have hxG : x ∈ G := hxs x List.mem_cons_self
      have hxE1 : x ∈ pfx1.existVars := hEact (hG_sub_E hxG)
      have hLRv : VarsInPrefix pfxR LR := hgR.varsInPrefix hL₁
      have hext0R : pfx0.Extends pfxR := hext0.trans hgR.1
      have hulUR : ul.1 ∈ pfxR.univVars := hgR.1.1 hulU
      have hxER : x ∈ pfxR.existVars := hgR.1.2.1 hxE1
      let v := pfxR.freshVar
      have hvU : v ∉ pfxR.univVars := pfxR.freshVar_not_mem_univ
      have hvE : v ∉ pfxR.existVars := pfxR.freshVar_not_mem_exist
      have hv_not1 : v ∉ pfx1.allVars := fun h =>
        (Finset.mem_union.1 ((Finset.union_subset_union hgR.1.1 hgR.1.2.1) h)).elim hvU hvE
      have hv_notR : ∀ y ∈ rest, nuR y ≠ v := fun y hy hEq => hvE (hEq ▸ (hinfoR y hy).2.1)
      have hvAll : v ∉ pfxR.allVars := fun h => (Finset.mem_union.1 h).elim hvU hvE
      have hg1 := IndExtGrows.addIndExtAnd (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxR) (L₁ := LR)
        (α := [ul.negate]) (v := v) (Y := [(x, true)]) hφ₀ hLRv hext0R hvAll
        (fun l hl => by rw [List.mem_singleton.1 hl]; simpa [Std.Sat.Literal.negate] using hulUR)
        (fun l hl => by rw [List.mem_singleton.1 hl]; exact Finset.mem_union_right _ hxER)
      set pfxB := pfxR.addExist v (indExtDepSet pfxR [ul.negate] [(x, true)]) hvU hvE
        (indExtDepSet_subset_univ _ _ _)
      set LB := indExtAndFormula [ul.negate] v [(x, true)] :: LR
      have hLBv : VarsInPrefix pfxB LB := hg1.varsInPrefix hLRv
      have hv_deps : pfxB.deps v = pfx1.deps x \ {ul.1} := by
        ext w
        simp [pfxB, indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps,
          pfxR.depSet_exist hxER, hgR.1.2.2 x hxE1, Std.Sat.Literal.negate]
      have hdef_eq : indExtAndFormula [ul.negate] v [(x, true)] =
          .imp (.and (litToProp ul.negate) Proposition.verum)
            (propIff (.atom v) (.and (.atom x) Proposition.verum)) := by
        simp [indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true]
      have hszu : propSize (litToProp ul.negate) ≤ 3 := propSize_litToProp_le _
      have hFBp : FregeBounded LB (.imp (litToProp ul.negate) (.imp (.atom x) (.atom v)))
          (nCP + 2) (max (3 * BCP) 48) := by
        have h := hCP LB (litToProp ul.negate) (.atom v) (.atom x)
        change FregeBounded LB (.imp
          (.imp (.and (litToProp ul.negate) Proposition.verum)
            (propIff (.atom v) (.and (.atom x) Proposition.verum)))
          (.imp (litToProp ul.negate) (.imp (.atom x) (.atom v)))) _ _ at h
        rw [← hdef_eq] at h
        refine (h.mp (FregeBounded.hyp List.mem_cons_self)).mono (fun _ h' => h') (by omega) ?_
        have hsz1 := propSize_indExtAndFormula_le [ul.negate] v [(x, true)]
        simp only [List.length_singleton, propSize_atom, propSize_imp] at hsz1 ⊢
        have h3B : max (propSize (litToProp ul.negate)) (max 1 1) * BCP ≤ 3 * BCP :=
          Nat.mul_le_mul_right BCP (by omega)
        omega
      have hFBn : FregeBounded LB (.imp (litToProp ul.negate)
          (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom v))))
          (nCN + 2) (max (3 * BCN) 48) := by
        have h := hCN LB (litToProp ul.negate) (.atom v) (.atom x)
        change FregeBounded LB (.imp
          (.imp (.and (litToProp ul.negate) Proposition.verum)
            (propIff (.atom v) (.and (.atom x) Proposition.verum)))
          (.imp (litToProp ul.negate)
            (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom v))))) _ _ at h
        rw [← hdef_eq] at h
        refine (h.mp (FregeBounded.hyp List.mem_cons_self)).mono (fun _ h' => h') (by omega) ?_
        have hsz1 := propSize_indExtAndFormula_le [ul.negate] v [(x, true)]
        simp only [List.length_singleton, propSize_atom, propSize_imp, propSize_bot] at hsz1 ⊢
        have h3B : max (propSize (litToProp ul.negate)) (max 1 1) * BCN ≤ 3 * BCN :=
          Nat.mul_le_mul_right BCN (by omega)
        omega
      have hu_v : ul.1 ∈ pfxB.allVars := Finset.mem_union_left _ (hg1.1.1 hulUR)
      have hx_v : x ∈ pfxB.allVars := Finset.mem_union_right _ (hg1.1.2.1 hxER)
      have hv_v : v ∈ pfxB.allVars := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      obtain ⟨LC1, hgc1, hmp⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfxB) (L₁ := LB) (fun _ h => h) hLBv
        (by intro w hw; simp only [propVars_imp, propVars_litToProp, propVars_atom,
              Finset.mem_union, Finset.mem_singleton, Std.Sat.Literal.negate] at hw
            rcases hw with rfl | rfl | rfl <;> assumption) hFBp
      obtain ⟨LC2, hgc2, hmn⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfxB) (L₁ := LC1) (fun _ h => hgc1.subset h) hLBv
        (by intro w hw; simp only [propVars_imp, propVars_litToProp, propVars_atom, propVars_bot,
              Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false,
              Std.Sat.Literal.negate] at hw
            rcases hw with rfl | rfl | rfl <;> assumption) hFBn
      let hgStep := (hg1.trans (hgc1.trans hgc2))
      refine ⟨pfxB, LC2, Function.update nuR x v, (hgR.trans hgStep).mono ?_ ?_,
        by simp [pfxB, hUR], ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; dsimp only [kAlloc]; omega
      · have hsz1 := propSize_indExtAndFormula_le [ul.negate] v [(x, true)]
        simp only [List.length_singleton] at hsz1 ⊢
        dsimp only [BAlloc]; omega
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · simp only [Function.update_self]
          refine ⟨hv_not1, Finset.mem_insert_self _ _, hv_deps, fun b => ?_⟩
          cases b
          · simpa only [litToProp_false] using hmn
          · simpa only [litToProp_true] using hgc2.subset hmp
        · have hne : y ≠ x := fun h => hx_not_rest (h ▸ hy)
          simp only [Function.update_of_ne hne]
          obtain ⟨h1, h2, h3, h4⟩ := hinfoR y hy
          refine ⟨h1, hg1.1.2.1 h2, (hg1.1.2.2 _ h2).trans h3,
            fun b => hgStep.subset (h4 b)⟩
      · intro a ha b hb hEq
        rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
        · rfl
        · have hne : b ≠ a := fun h => hx_not_rest (h ▸ hb')
          simp only [Function.update_self, Function.update_of_ne hne] at hEq
          exact absurd hEq.symm (hv_notR b hb')
        · have hne : a ≠ b := fun h => hx_not_rest (h ▸ ha')
          simp only [Function.update_self, Function.update_of_ne hne] at hEq
          exact absurd hEq (hv_notR a ha')
        · have hnea : a ≠ x := fun h => hx_not_rest (h ▸ ha')
          have hneb : b ≠ x := fun h => hx_not_rest (h ▸ hb')
          simp only [Function.update_of_ne hnea, Function.update_of_ne hneb] at hEq
          exact hinjR a ha' b hb' hEq
  obtain ⟨pfxA, LA, nuVar, hgA, hUA, hnu_info_list, hnu_inj_list⟩ :=
    halloc_G G.toList G.nodup_toList (fun _ h => Finset.mem_toList.1 h)
  have hnu_info : ∀ x ∈ G, _ := fun x hx => hnu_info_list x (Finset.mem_toList.2 hx)
  have hnu_inj : ∀ x ∈ G, ∀ y ∈ G, nuVar x = nuVar y → x = y := fun x hx y hy =>
    hnu_inj_list x (Finset.mem_toList.2 hx) y (Finset.mem_toList.2 hy)
  let fG : ℕ → ℕ := fun v => if v ∈ G then nuVar v else v
  have hall1A : pfx1.allVars ⊆ pfxA.allVars := Finset.union_subset_union hgA.1.1 hgA.1.2.1
  have hLAv : VarsInPrefix pfxA LA := hgA.varsInPrefix hL₁
  have hEA_in : ∀ x ∈ Eact, fG x ∈ pfxA.existVars ∧
      pfxA.deps (fG x) = if x ∈ G then pfx1.deps x \ {ul.1} else pfx1.deps x := by
    intro x hx
    by_cases hxG : x ∈ G
    · simp only [fG, hxG, ↓reduceIte]; exact ⟨(hnu_info x hxG).2.1, (hnu_info x hxG).2.2.1⟩
    · simp only [fG, hxG, ↓reduceIte]; exact ⟨hgA.1.2.1 (hEact hx), hgA.1.2.2 x (hEact hx)⟩
  have hfG_inj : ∀ x ∈ Eact, ∀ y ∈ Eact, fG x = fG y → x = y := by
    intro x hx y hy hEq
    by_cases hxG : x ∈ G <;> by_cases hyG : y ∈ G
    · simp only [fG, hxG, hyG, ↓reduceIte] at hEq; exact hnu_inj x hxG y hyG hEq
    · simp only [fG, hxG, hyG, ↓reduceIte] at hEq
      exact absurd (hEq ▸ Finset.mem_union_right _ (hEact hy)) (hnu_info x hxG).1
    · simp only [fG, hxG, hyG, ↓reduceIte] at hEq
      exact absurd (hEq.symm ▸ Finset.mem_union_right _ (hEact hx)) (hnu_info y hyG).1
    · simp only [fG, hxG, hyG, ↓reduceIte] at hEq; exact hEq
  -- Step 2: for every `D ∈ φ`, derive either `fG D` (if `D` has no `G`-var or `ul ∈ D`)
  -- or `ul :: fG D` (if `D` has a `G`-var and `ul ∉ D`).
  let needsStrip : Clause ℕ → Bool := fun D => decide ((∃ l ∈ D, l.1 ∈ G) ∧ ul ∉ D)
  have hderive_init : ∀ (xs : CNF ℕ), (∀ D ∈ xs, D ∈ φ) →
      ∃ LB, IndExtGrows pfx0 φ₀ pfxA LA pfxA LB (xs.length * (kInit * M ^ 2)) (BInit * M) ∧
        ∀ D ∈ xs, if needsStrip D then clauseToProp (ul :: substClauseVars fG D) ∈ LB
          else clauseToProp (substClauseVars fG D) ∈ LB := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨LA, IndExtGrows.refl.mono (by simp) (Nat.zero_le _),
        fun _ h => absurd h List.not_mem_nil⟩
    | cons D rest ih =>
      intro hxs
      obtain ⟨Lr, hgr, hmemr⟩ := ih fun E hE => hxs E (List.mem_cons_of_mem _ hE)
      have hDφ : D ∈ φ := hxs D List.mem_cons_self
      have hDlen : D.length ≤ M := hD_len D hDφ
      have hLrv : VarsInPrefix pfxA Lr := hgr.varsInPrefix hLAv
      have hfGD_vars : propVars (clauseToProp (substClauseVars fG D)) ⊆ pfxA.allVars := by
        intro w hw
        obtain ⟨r, hr, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
        by_cases hlG : l.1 ∈ G
        · simp only [fG, hlG, ↓reduceIte]; exact Finset.mem_union_right _ (hnu_info l.1 hlG).2.1
        · simp only [fG, hlG, ↓reduceIte]; exact hall1A (hφV D hDφ l hl)
      have hsubst_id : substClauseVars id D = D := by simp [substClauseVars_eq_map]
      have hcond_D : FregeBounded Lr (.imp (litToProp ul.negate)
          (.imp (clauseToProp D) (clauseToProp (substClauseVars fG D))))
          (2 * kCS * M) (5 * BCS * M) := by
        have h := hCS Lr (litToProp ul.negate) D id fG fun l _ => by
          by_cases hlG : l.1 ∈ G
          · right; simp only [id_eq, fG, hlG, ↓reduceIte]
            exact hgr.subset ((hnu_info l.1 hlG).2.2.2 l.2)
          · left; simp [fG, hlG]
        rw [hsubst_id] at h
        have hszu := propSize_litToProp_le ul.negate
        refine h.mono (fun _ h' => h') ?_ ?_
        · calc kCS * (D.length + 1) ≤ kCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * kCS * M := by ring
        · calc BCS * (propSize (litToProp ul.negate) + D.length + 1) ≤ BCS * (5 * M) :=
                Nat.mul_le_mul_left _ (by omega)
            _ = 5 * BCS * M := by ring
      have hul_fGD_FB : FregeBounded Lr (clauseToProp (ul :: substClauseVars fG D))
          ((2 * kCS + nAP + nAN + 6) * M) ((5 * BCS + 5 * BAP + 5 * BAN + 32) * M) := by
        rw [clauseToProp_cons]
        have hD_in : clauseToProp D ∈ Lr := hgr.subset (hgA.subset (hφL D hDφ))
        have hszD : propSize (clauseToProp D) ≤ 5 * M :=
          (propSize_clauseToProp_le D).trans (by omega)
        have hszfGD : propSize (clauseToProp (substClauseVars fG D)) ≤ 5 * M := by
          have := propSize_clauseToProp_le (substClauseVars fG D)
          rw [substClauseVars_length] at this; omega
        rcases ul with ⟨uv, ub⟩; cases ub
        · simp only [Std.Sat.Literal.negate, Bool.not_false, litToProp_true] at hcond_D
          rw [litToProp_false]
          have ha := hAN Lr (clauseToProp D) (.atom uv) (clauseToProp (substClauseVars fG D))
          change FregeBounded Lr (.imp (clauseToProp D)
            (.imp (.imp (.atom uv) (.imp (clauseToProp D) (clauseToProp (substClauseVars fG D))))
              (.or (Proposition.neg (.atom uv)) (clauseToProp (substClauseVars fG D))))) _ _ at ha
          refine ((ha.mp (FregeBounded.hyp hD_in)).mp hcond_D).mono (fun _ h => h) ?_ ?_
          · have := Nat.le_mul_of_pos_right (nAN + 4) hM1
            simp only [Nat.add_mul, Nat.mul_assoc] at *; omega
          · have hBA : max (propSize (clauseToProp D))
                (max 1 (propSize (clauseToProp (substClauseVars fG D)))) * BAN ≤ (5 * BAN) * M := by
              calc _ ≤ (5 * M) * BAN := Nat.mul_le_mul_right BAN (by omega)
                _ = (5 * BAN) * M := by ring
            have h32 : 32 * M ≤ (5 * BCS + 5 * BAP + 5 * BAN + 32) * M :=
              Nat.mul_le_mul_right M (by omega)
            simp only [propSize_atom, propSize_imp, propSize_or, propSize_bot]
            repeat' apply max_le
            all_goals
              first
              | exact hBA.trans (Nat.mul_le_mul_right M (by omega))
              | exact Nat.mul_le_mul_right M (by omega)
              | omega
        · simp only [Std.Sat.Literal.negate, Bool.not_true, litToProp_false] at hcond_D
          rw [litToProp_true]
          have ha := hAP Lr (clauseToProp D) (.atom uv) (clauseToProp (substClauseVars fG D))
          change FregeBounded Lr (.imp (clauseToProp D)
            (.imp (.imp (Proposition.neg (.atom uv))
                (.imp (clauseToProp D) (clauseToProp (substClauseVars fG D))))
              (.or (.atom uv) (clauseToProp (substClauseVars fG D))))) _ _ at ha
          refine ((ha.mp (FregeBounded.hyp hD_in)).mp hcond_D).mono (fun _ h => h) ?_ ?_
          · have := Nat.le_mul_of_pos_right (nAP + 4) hM1
            simp only [Nat.add_mul, Nat.mul_assoc] at *; omega
          · have hBA : max (propSize (clauseToProp D))
                (max 1 (propSize (clauseToProp (substClauseVars fG D)))) * BAP ≤ (5 * BAP) * M := by
              calc _ ≤ (5 * M) * BAP := Nat.mul_le_mul_right BAP (by omega)
                _ = (5 * BAP) * M := by ring
            have h32 : 32 * M ≤ (5 * BCS + 5 * BAP + 5 * BAN + 32) * M :=
              Nat.mul_le_mul_right M (by omega)
            simp only [propSize_atom, propSize_imp, propSize_or, propSize_bot]
            repeat' apply max_le
            all_goals
              first
              | exact hBA.trans (Nat.mul_le_mul_right M (by omega))
              | exact Nat.mul_le_mul_right M (by omega)
              | omega
      have hns_case : ∃ Lx, IndExtGrows pfx0 φ₀ pfxA Lr pfxA Lx (kInit * M ^ 2) (BInit * M) ∧
          (if needsStrip D then clauseToProp (ul :: substClauseVars fG D) ∈ Lx
            else clauseToProp (substClauseVars fG D) ∈ Lx) := by
        by_cases hns : needsStrip D = true
        · simp only [hns, ↓reduceIte]
          obtain ⟨Lx, hgx, hmx⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
            (pfx1 := pfxA) (L₁ := Lr) (fun _ h => h) hLrv
            (by intro w hw; rw [clauseToProp_cons, propVars_or, propVars_litToProp] at hw
                rcases Finset.mem_union.1 hw with hw | hw
                · exact Finset.mem_union_left _ (Finset.mem_singleton.1 hw ▸ hgA.1.1 hulU)
                · exact hfGD_vars hw)
            hul_fGD_FB
          refine ⟨Lx, hgx.mono ?_ ?_, hmx⟩
          · calc (2 * kCS + nAP + nAN + 6) * M ≤ kInit * M :=
                  Nat.mul_le_mul_right M (by dsimp only [kInit]; omega)
              _ ≤ kInit * M ^ 2 := Nat.mul_le_mul_left _ hM2
          · exact Nat.mul_le_mul_right M (by dsimp only [BInit]; omega)
        · simp only [hns, Bool.false_eq_true, ↓reduceIte]
          have hnot_and : ¬ ((∃ l ∈ D, l.1 ∈ G) ∧ ul ∉ D) := by
            simpa [needsStrip] using hns
          by_cases hhasG : ∃ l ∈ D, l.1 ∈ G
          · have hulD : ul ∈ D := by by_contra h; exact hnot_and ⟨hhasG, h⟩
            have hul_notG : ul.1 ∉ G := fun h =>
              Finset.disjoint_left.1 pfx1.disjoint hulU (hEact (hG_sub_E h))
            have hul_sub : ul :: substClauseVars fG D ⊆ substClauseVars fG D := by
              intro r hr
              rcases List.mem_cons.1 hr with hEq | hr
              · rw [hEq]; exact List.mem_map.2 ⟨ul, hulD, by simp [fG, hul_notG]⟩
              · exact hr
            have hFB := (hCW Lr (ul :: substClauseVars fG D) (substClauseVars fG D) hul_sub).mp
              hul_fGD_FB
            obtain ⟨Lx, hgx, hmx⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
              (pfx1 := pfxA) (L₁ := Lr) (fun _ h => h) hLrv hfGD_vars hFB
            refine ⟨Lx, hgx.mono ?_ ?_, hmx⟩
            · simp only [List.length_cons, substClauseVars_length]
              have h1 : kCW * (D.length + 1 + 1) * (D.length + 1) ≤ 6 * kCW * M ^ 2 := by
                calc _ ≤ kCW * (3 * M) * (2 * M) :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
                  _ = 6 * kCW * M ^ 2 := by ring
              have h2 : (2 * kCS + nAP + nAN + 6) * M ≤ (2 * kCS + nAP + nAN + 6) * M ^ 2 :=
                Nat.mul_le_mul_left _ hM2
              have h3 : 1 ≤ M ^ 2 := hM1.trans hM2
              have hsum : (6 * kCW + (2 * kCS + nAP + nAN + 6) + 4) * M ^ 2 ≤ kInit * M ^ 2 :=
                Nat.mul_le_mul_right _ (by dsimp only [kInit]; omega)
              rw [Nat.add_mul, Nat.add_mul] at hsum; omega
            · simp only [List.length_cons, substClauseVars_length]
              have hB1 : BCW * (D.length + 1 + D.length + 1) ≤ (4 * BCW) * M := by
                calc _ ≤ BCW * (4 * M) := Nat.mul_le_mul_left _ (by omega)
                  _ = (4 * BCW) * M := by ring
              have hszfGD : propSize (clauseToProp (substClauseVars fG D)) ≤ 5 * M := by
                have := propSize_clauseToProp_le (substClauseVars fG D)
                rw [substClauseVars_length] at this; omega
              have h64 : 64 * M ≤ BInit * M :=
                Nat.mul_le_mul_right M (by dsimp only [BInit]; omega)
              exact max_le
                (max_le (hB1.trans (Nat.mul_le_mul_right M (by dsimp only [BInit]; omega)))
                (Nat.mul_le_mul_right M (by dsimp only [BInit]; omega))) (by omega)
          · -- No `G`-variable in `D`: `substClauseVars fG D = D ∈ Lr` directly!
            have heq : substClauseVars fG D = D := by
              have haux : ∀ C : Clause ℕ, (∀ l ∈ C, l.1 ∉ G) → substClauseVars fG C = C := by
                intro C; induction C with
                | nil => intro _; rfl
                | cons l cs ihc =>
                  intro hC
                  have hl : l.1 ∉ G := hC l List.mem_cons_self
                  simp only [substClauseVars_cons, fG, hl, ↓reduceIte, Prod.mk.eta,
                    ihc (fun r hr => hC r (List.mem_cons_of_mem _ hr))]
              exact haux D (fun l hl hlG => hhasG ⟨l, hl, hlG⟩)
            rw [heq]
            exact ⟨Lr, IndExtGrows.refl.mono (Nat.zero_le _) (Nat.zero_le _),
              hgr.subset (hgA.subset (hφL D hDφ))⟩
      obtain ⟨Lx, hgx, hmx⟩ := hns_case
      refine ⟨Lx, (hgr.trans hgx).mono ?_ (max_le le_rfl le_rfl), fun E hE => ?_⟩
      · have hrhs : (D :: rest).length * (kInit * M ^ 2) =
            rest.length * (kInit * M ^ 2) + kInit * M ^ 2 := by
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        rw [hrhs]
      · rcases List.mem_cons.1 hE with rfl | hE'
        · exact hmx
        · have := hmemr E hE'
          split_ifs at this ⊢ <;> exact hgx.subset this
  obtain ⟨LB, hgB, hB_mem⟩ := hderive_init φ (fun _ h => h)
  -- Step 3: strip `ul` from every clause `D ∈ φ` with `needsStrip D = true` using
  -- `lem_mixedred_active` (DQBF EUR, vacuous UP hypothesis via `rpath_induction`!).
  let stripList : CNF ℕ := φ.filter needsStrip
  let keepList : CNF ℕ := φ.filter (fun D => !needsStrip D)
  have hstrip_len : stripList.length ≤ M := (List.length_filter_le _ _).trans hφ_len
  -- Induct on `todo` (remaining clauses from `stripList` to strip) with `done` already stripped.
  have hstrip_loop : ∀ (todo done : CNF ℕ),
      (∀ D ∈ todo, D ∈ φ ∧ needsStrip D = true) →
      (∀ D ∈ done, D ∈ φ) →
      (∀ D ∈ φ, D ∈ done ∨ D ∈ todo) →
      cnfSize (done ++ todo) ≤ cnfSize φ →
      ∀ (pfxC : DQBFPrefix ℕ) (LC : List (Proposition ℕ)) (hmap : ℕ → ℕ),
      VarsInPrefix pfxC LC →
      pfxA.Extends pfxC →
      pfxC.univVars = pfx1.univVars →
      (∀ v ∈ pfx1.univVars ∪ (Eact \ S), hmap v = v) →
      (∀ x ∈ Eact, hmap x ∈ pfxC.existVars ∧
        pfxC.deps (hmap x) = if x ∈ G then pfx1.deps x \ {ul.1} else pfx1.deps x) →
      (∀ x ∈ Eact, ∀ y ∈ Eact, hmap x = hmap y → x = y) →
      (∀ D ∈ done, clauseToProp (substClauseVars hmap D) ∈ LC) →
      (∀ D ∈ todo, clauseToProp (ul :: substClauseVars hmap D) ∈ LC) →
      ∃ (pfxF : DQBFPrefix ℕ) (LF : List (Proposition ℕ)) (fF : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfxC LC pfxF LF (todo.length * (kStep * M ^ 4)) (BStep * M ^ 2) ∧
        pfxF.univVars = pfx1.univVars ∧
        (∀ v ∈ pfx1.univVars ∪ (Eact \ S), fF v = v) ∧
        (∀ x ∈ Eact, fF x ∈ pfxF.existVars ∧
          pfxF.deps (fF x) = if x ∈ G then pfx1.deps x \ {ul.1} else pfx1.deps x) ∧
        (∀ x ∈ Eact, ∀ y ∈ Eact, fF x = fF y → x = y) ∧
        ∀ D ∈ φ, clauseToProp (substClauseVars fF D) ∈ LF := by
    intro todo
    induction todo with
    | nil =>
      intro done _ _ hcov _ pfxC LC hmap _ _ hUC hfix hEinfo hinj hdone _
      refine ⟨pfxC, LC, hmap, IndExtGrows.refl.mono (by simp) (Nat.zero_le _), hUC, hfix, hEinfo,
        hinj, fun D hD => hdone D ((hcov D hD).resolve_right List.not_mem_nil)⟩
    | cons D₀ todo' ih =>
      intro done htodo hdone_φ hcov hsz_le pfxC LC hmap hLCv hextAC hUC hfix hEinfo hinj
        hdone_in htodo_in
      obtain ⟨hD₀φ, hD₀ns⟩ := htodo D₀ List.mem_cons_self
      have hD₀_hasG : ∃ l ∈ D₀, l.1 ∈ G := (of_decide_eq_true hD₀ns).1
      have hD₀_no_ul : ul ∉ D₀ := (of_decide_eq_true hD₀ns).2
      have hD₀_no_neg : ul.negate ∉ D₀ := fun hneg => by
        obtain ⟨l₀, hl₀D, hl₀G⟩ := hD₀_hasG
        have hl₀L := hfp_neg.2.1 D₀ (List.mem_filter.2 ⟨hD₀φ, decide_eq_true hneg⟩)
          l₀ hl₀D (hGS hl₀G)
        rcases l₀ with ⟨v, b⟩; cases b
        · exact (hG_not v hl₀G).2 hl₀L
        · exact (hG_not v hl₀G).1 hl₀L
      let Ecur : Finset ℕ := Eact.image hmap
      have hEcur_sub : Ecur ⊆ pfxC.existVars := by
        intro w hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        exact (hEinfo x hx).1
      have hEcur_card : Ecur.card ≤ Eact.card := Finset.card_image_le
      have hUbound_cur : ∀ w ∈ Ecur, (pfxC.deps w).card ≤ Ubound := by
        intro w hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        rw [(hEinfo x hx).2]
        split_ifs
        · exact (Finset.card_le_card Finset.sdiff_subset).trans (hUbound x hx)
        · exact hUbound x hx
      have hulUC : ul.1 ∈ pfxC.univVars := hUC.symm ▸ hulU
      have hhmap_ul : hmap ul.1 = ul.1 := hfix ul.1 (Finset.mem_union_left _ hulU)
      let Scur : Finset ℕ := depExistVarsIn pfxC Ecur ul.1
      have hScur_eq : Scur = (S \ G).image hmap := by
        ext w
        simp only [Scur, depExistVarsIn_eq_filter, Ecur, Finset.mem_filter, Finset.mem_image,
          Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨x, hxE, rfl⟩, huw⟩
          rw [(hEinfo x hxE).2] at huw
          by_cases hxG : x ∈ G
          · simp only [hxG, ↓reduceIte, Finset.mem_sdiff, Finset.mem_singleton] at huw
            exact False.elim (huw.2 trivial)
          · simp only [hxG, ↓reduceIte] at huw
            exact ⟨x, ⟨Finset.mem_filter.2 ⟨hxE, huw⟩, hxG⟩, rfl⟩
        · rintro ⟨x, ⟨hxS, hxG⟩, rfl⟩
          have hxE : x ∈ Eact := hS_sub_E hxS
          refine ⟨⟨x, hxE, rfl⟩, ?_⟩
          rw [(hEinfo x hxE).2]; simp only [hxG, ↓reduceIte]
          exact (Finset.mem_filter.1 hxS).2
      let Ccur : Clause ℕ := substClauseVars hmap D₀
      let φcur : CNF ℕ := done.map (substClauseVars hmap) ++
        todo'.map (fun D => ul :: substClauseVars hmap D)
      have hCcur_no_neg : ul.negate ∉ Ccur := fun h => by
        obtain ⟨l, hlD, hEq⟩ := List.mem_map.1 h
        have h1 : hmap l.1 = ul.1 := (Prod.mk.inj hEq).1
        have h2 : l.2 = !ul.2 := (Prod.mk.inj hEq).2
        have hlU : l.1 ∈ pfx1.univVars := by
          rcases Finset.mem_union.1 (hφV D₀ hD₀φ l hlD) with hU | hE
          · exact hU
          · exact absurd (h1 ▸ (hEinfo l.1 (hφE D₀ hD₀φ l hlD hE)).1)
              (Finset.disjoint_left.1 pfxC.disjoint hulUC)
        rw [hfix l.1 (Finset.mem_union_left _ hlU)] at h1
        rcases l with ⟨lv, lb⟩; rcases ul with ⟨uv, ub⟩
        dsimp only [Std.Sat.Literal.negate] at h1 h2; subst h1; subst h2
        exact hD₀_no_neg hlD
      have hmap_all : ∀ D ∈ φ, ∀ r ∈ substClauseVars hmap D, r.1 ∈ pfxC.allVars := by
        intro D hD r hr
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
        rcases Finset.mem_union.1 (hφV D hD l hl) with hU | hE
        · rw [hfix l.1 (Finset.mem_union_left _ hU)]; exact Finset.mem_union_left _ (hUC.symm ▸ hU)
        · exact Finset.mem_union_right _ (hEinfo l.1 (hφE D hD l hl hE)).1
      have hmap_Eact : ∀ D ∈ φ, ∀ r ∈ substClauseVars hmap D,
          r.1 ∈ pfxC.existVars → r.1 ∈ Ecur := by
        intro D hD r hr hrE
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
        rcases Finset.mem_union.1 (hφV D hD l hl) with hU | hE
        · rw [hfix l.1 (Finset.mem_union_left _ hU)] at hrE
          exact absurd (hUC.symm ▸ hU) (Finset.disjoint_right.1 pfxC.disjoint hrE)
        · exact Finset.mem_image.2 ⟨l.1, hφE D hD l hl hE, rfl⟩
      -- Key EUR property: no clause in `rpathC ((ul :: Ccur) :: φcur) [ul :: Ccur] Scur`
      -- contains `ul.negate`!
      have hno_neg_rpath :
          ∀ E ∈ rpathC ((ul :: Ccur) :: φcur) [ul :: Ccur] Scur, ul.negate ∉ E := by
        have hpull_mem : ∀ D ∈ φ, ∀ y ∈ S \ G, ∀ b : Bool,
            (hmap y, b) ∈ substClauseVars hmap D → (y, b) ∈ D := by
          intro D hD y hy b hm
          obtain ⟨l, hlD, hEq⟩ := List.mem_map.1 hm
          have h1 : hmap l.1 = hmap y := (Prod.mk.inj hEq).1
          have h2 : l.2 = b := (Prod.mk.inj hEq).2
          have hyE : y ∈ Eact := hS_sub_E (Finset.mem_sdiff.1 hy).1
          have hlE : l.1 ∈ Eact := by
            rcases Finset.mem_union.1 (hφV D hD l hlD) with hU | hE
            · rw [hfix l.1 (Finset.mem_union_left _ hU)] at h1
              exact absurd (h1 ▸ (hEinfo y hyE).1)
                (Finset.disjoint_left.1 pfxC.disjoint (hUC.symm ▸ hU))
            · exact hφE D hD l hlD hE
          have hly : l.1 = y := hinj l.1 hlE y hyE h1
          rcases l with ⟨lv, lb⟩; dsimp only at hly h2; subst hly; subst h2; exact hlD
        have hind := rpath_induction
          (φ := (ul :: Ccur) :: φcur) (χ := [ul :: Ccur]) (S := Scur)
          (PL := fun r => ∃ y ∈ S \ G, hmap y = r.1 ∧ (y, !r.2) ∉ drrsLitSet φ S ul.negate)
          (PC := fun E => ul.negate ∉ E)
          (fun C hC r hr hrS => by
            rw [List.mem_singleton.1 hC] at hr
            rw [hScur_eq] at hrS
            obtain ⟨y, hySG, hfy⟩ := Finset.mem_image.1 hrS
            have hrC : r ∈ Ccur := by
              rcases List.mem_cons.1 hr with rfl | hr
              · exact absurd (hfy ▸ (hEinfo y (hS_sub_E (Finset.mem_sdiff.1 hySG).1)).1)
                  (Finset.disjoint_left.1 pfxC.disjoint hulUC)
              · exact hr
            have hyD₀ : (y, r.2) ∈ D₀ := hpull_mem D₀ hD₀φ y hySG r.2 (by rwa [hfy])
            refine ⟨y, hySG, hfy, fun hnegL => ?_⟩
            obtain ⟨l₀, hl₀D, hl₀G⟩ := hD₀_hasG
            have hl₀_ne : l₀ ≠ (y, r.2) := fun h =>
              (Finset.mem_sdiff.1 hySG).2 (by rw [h] at hl₀G; exact hl₀G)
            have hl₀L := (hfp_neg.2.2.1 (y, !r.2) hnegL D₀ hD₀φ
              (by simpa [Std.Sat.Literal.negate] using hyD₀)).2 l₀ hl₀D
              (by simpa [Std.Sat.Literal.negate] using hl₀_ne) (hGS hl₀G)
            rcases l₀ with ⟨v, b⟩; cases b
            · exact (hG_not v hl₀G).2 hl₀L
            · exact (hG_not v hl₀G).1 hl₀L)
          (fun C hC => by
            rw [List.mem_singleton.1 hC]
            intro h
            rcases List.mem_cons.1 h with hEq | hC'
            · rcases ul with ⟨uv, ub⟩; cases ub <;> simp [Std.Sat.Literal.negate] at hEq
            · exact hCcur_no_neg hC')
          (fun E hE p hp hpn q hq hne hqS => by
            obtain ⟨y, hySG, hfy, hyNot⟩ := hp
            rw [hScur_eq] at hqS
            obtain ⟨z, hzSG, hfz⟩ := Finset.mem_image.1 hqS
            have hE_src : ∃ D ∈ φ,
                (E = substClauseVars hmap D ∨ E = ul :: substClauseVars hmap D) := by
              rcases List.mem_cons.1 hE with rfl | hE'
              · exact ⟨D₀, hD₀φ, Or.inr rfl⟩
              · rcases List.mem_append.1 hE' with h1 | h2
                · obtain ⟨D, hD, rfl⟩ := List.mem_map.1 h1
                  exact ⟨D, hdone_φ D hD, Or.inl rfl⟩
                · obtain ⟨D, hD, rfl⟩ := List.mem_map.1 h2
                  exact ⟨D, (htodo D (List.mem_cons_of_mem _ hD)).1, Or.inr rfl⟩
            obtain ⟨D, hDφ, hEeq⟩ := hE_src
            have hp_in_sub : p.negate ∈ substClauseVars hmap D := by
              rcases hEeq with rfl | rfl
              · exact hpn
              · rcases List.mem_cons.1 hpn with hEq | h'
                · exact absurd (hfy ▸ (hEinfo y (hS_sub_E (Finset.mem_sdiff.1 hySG).1)).1)
                    (Finset.disjoint_left.1 pfxC.disjoint (by
                      have : p.1 = ul.1 := (Prod.mk.inj hEq).1
                      rwa [this]))
                · exact h'
            have hq_in_sub : q ∈ substClauseVars hmap D := by
              rcases hEeq with rfl | rfl
              · exact hq
              · rcases List.mem_cons.1 hq with hEq | h'
                · exact absurd (hfz ▸ (hEinfo z (hS_sub_E (Finset.mem_sdiff.1 hzSG).1)).1)
                    (Finset.disjoint_left.1 pfxC.disjoint (by
                      have : q.1 = ul.1 := (Prod.mk.inj hEq).1
                      rwa [this]))
                · exact h'
            have hyD : (y, !p.2) ∈ D := hpull_mem D hDφ y hySG (!p.2) (by
              have : (hmap y, !p.2) = p.negate := by
                rcases p with ⟨pv, pb⟩; dsimp only [Std.Sat.Literal.negate] at hfy ⊢; rw [hfy]
              rwa [this])
            have hzD : (z, q.2) ∈ D := hpull_mem D hDφ z hzSG q.2 (by rwa [hfz])
            refine ⟨z, hzSG, hfz, fun hzNeg => ?_⟩
            have hyz_ne : (y, !p.2) ≠ (z, q.2) := fun hEq => by
              apply hne
              rcases p with ⟨pv, pb⟩; rcases q with ⟨qv, qb⟩
              dsimp only [Std.Sat.Literal.negate] at hfy hfz ⊢
              rcases Prod.mk.inj hEq with ⟨hyz, hpb⟩
              have h1 : qv = pv := by rw [← hfz, ← hfy, hyz]
              exact Prod.ext h1 hpb.symm
            exact hyNot ((hfp_neg.2.2.1 (z, !q.2) hzNeg D hDφ
              (by simpa [Std.Sat.Literal.negate] using hzD)).2 (y, !p.2) hyD
              (by simpa [Std.Sat.Literal.negate] using hyz_ne) (Finset.mem_sdiff.1 hySG).1))
          (fun E hE p hp hpn => by
            obtain ⟨y, hySG, hfy, hyNot⟩ := hp
            have hE_src : ∃ D ∈ φ,
                (E = substClauseVars hmap D ∨ E = ul :: substClauseVars hmap D) := by
              rcases List.mem_cons.1 hE with rfl | hE'
              · exact ⟨D₀, hD₀φ, Or.inr rfl⟩
              · rcases List.mem_append.1 hE' with h1 | h2
                · obtain ⟨D, hD, rfl⟩ := List.mem_map.1 h1
                  exact ⟨D, hdone_φ D hD, Or.inl rfl⟩
                · obtain ⟨D, hD, rfl⟩ := List.mem_map.1 h2
                  exact ⟨D, (htodo D (List.mem_cons_of_mem _ hD)).1, Or.inr rfl⟩
            obtain ⟨D, hDφ, hEeq⟩ := hE_src
            have hp_in_sub : p.negate ∈ substClauseVars hmap D := by
              rcases hEeq with rfl | rfl
              · exact hpn
              · rcases List.mem_cons.1 hpn with hEq | h'
                · exact absurd (hfy ▸ (hEinfo y (hS_sub_E (Finset.mem_sdiff.1 hySG).1)).1)
                    (Finset.disjoint_left.1 pfxC.disjoint (by
                      have : p.1 = ul.1 := (Prod.mk.inj hEq).1
                      rwa [this]))
                · exact h'
            have hyD : (y, !p.2) ∈ D := hpull_mem D hDφ y hySG (!p.2) (by
              have : (hmap y, !p.2) = p.negate := by
                rcases p with ⟨pv, pb⟩; dsimp only [Std.Sat.Literal.negate] at hfy ⊢; rw [hfy]
              rwa [this])
            intro hnegE
            have hneg_sub : ul.negate ∈ substClauseVars hmap D := by
              rcases hEeq with rfl | rfl
              · exact hnegE
              · rcases List.mem_cons.1 hnegE with hEq | h'
                · rcases ul with ⟨uv, ub⟩; cases ub <;> simp [Std.Sat.Literal.negate] at hEq
                · exact h'
            obtain ⟨lu, hluD, hluEq⟩ := List.mem_map.1 hneg_sub
            have hluU : lu.1 ∈ pfx1.univVars := by
              rcases Finset.mem_union.1 (hφV D hDφ lu hluD) with hU | hE
              · exact hU
              · exact absurd ((Prod.mk.inj hluEq).1 ▸ (hEinfo _ (hφE D hDφ lu hluD hE)).1)
                  (Finset.disjoint_left.1 pfxC.disjoint hulUC)
            have hlu_eq : lu = ul.negate := by
              have h1 : hmap lu.1 = ul.1 := (Prod.mk.inj hluEq).1
              have h2 : lu.2 = !ul.2 := (Prod.mk.inj hluEq).2
              rw [hfix lu.1 (Finset.mem_union_left _ hluU)] at h1
              rcases lu with ⟨lv, lb⟩; rcases ul with ⟨uv, ub⟩
              dsimp only [Std.Sat.Literal.negate] at h1 h2 ⊢; subst h1; subst h2; rfl
            exact hyNot (hfp_neg.2.1 D (List.mem_filter.2 ⟨hDφ, decide_eq_true (hlu_eq ▸ hluD)⟩)
              (y, !p.2) hyD (Finset.mem_sdiff.1 hySG).1))
        exact hind.2
      -- Apply `lem_mixedred_active` to strip `ul` from `ul :: Ccur` in `φcur`!
      obtain ⟨pfxN, LN, primeVar, hgMR, hUN, hpv_info, hpv_inj, hCcur_p, hφcur_p⟩ :=
        hMR (pfx0 := pfx0) (pfx1 := pfxC) (φ₀ := φ₀) (L₁ := LC) (φ := φcur) (C := Ccur) (u := ul)
          Ecur Ubound hφ₀ hLCv (hext0.trans (hgA.1.trans hextAC)) hEcur_sub hUbound_cur hulUC
          hCcur_no_neg
          (fun K hK => by
            rcases List.mem_append.1 hK with h1 | h2
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.1 h1; exact hdone_in D hD
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.1 h2
              exact htodo_in D (List.mem_cons_of_mem _ hD))
          (htodo_in D₀ List.mem_cons_self)
          (fun K hK r hr => by
            rcases List.mem_append.1 hK with h1 | h2
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.1 h1; exact hmap_all D (hdone_φ D hD) r hr
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.1 h2
              rcases List.mem_cons.1 hr with rfl | hr
              · exact Finset.mem_union_left _ hulUC
              · exact hmap_all D (htodo D (List.mem_cons_of_mem _ hD)).1 r hr)
          (hmap_all D₀ hD₀φ)
          (fun K hK r hr hrE => by
            rcases List.mem_append.1 hK with h1 | h2
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.1 h1; exact hmap_Eact D (hdone_φ D hD) r hr hrE
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.1 h2
              rcases List.mem_cons.1 hr with rfl | hr
              · exact absurd hulUC (Finset.disjoint_right.1 pfxC.disjoint hrE)
              · exact hmap_Eact D (htodo D (List.mem_cons_of_mem _ hD)).1 r hr hrE)
          (hmap_Eact D₀ hD₀φ)
          (fun K hK _ hneg => absurd hneg (hno_neg_rpath K hK))
      let fStep : ℕ → ℕ := fun v => if v ∈ Scur then primeVar v else v
      let hmap' : ℕ → ℕ := fStep ∘ hmap
      have hsubst_comp : ∀ D : Clause ℕ,
          substClauseVars fStep (substClauseVars hmap D) = substClauseVars hmap' D := by
        intro D; simp [substClauseVars_eq_map, List.map_map, Function.comp_def, hmap']
      have hfStep_ul : fStep ul.1 = ul.1 := by
        have : ul.1 ∉ Scur := fun h =>
          Finset.disjoint_left.1 pfxC.disjoint hulUC (hEcur_sub (Finset.mem_filter.1 h).1)
        simp [fStep, this]
      have hEinfo' : ∀ x ∈ Eact, hmap' x ∈ pfxN.existVars ∧
          pfxN.deps (hmap' x) = if x ∈ G then pfx1.deps x \ {ul.1} else pfx1.deps x := by
        intro x hx
        by_cases hxS : hmap x ∈ Scur
        · simp only [hmap', Function.comp_apply, fStep, hxS, ↓reduceIte]
          exact ⟨(hpv_info _ hxS).2.1, ((hpv_info _ hxS).2.2).trans (hEinfo x hx).2⟩
        · simp only [hmap', Function.comp_apply, fStep, hxS, ↓reduceIte]
          exact ⟨hgMR.1.2.1 (hEinfo x hx).1, (hgMR.1.2.2 _ (hEinfo x hx).1).trans (hEinfo x hx).2⟩
      have hinj' : ∀ x ∈ Eact, ∀ y ∈ Eact, hmap' x = hmap' y → x = y := by
        intro x hx y hy hEq
        by_cases hxS : hmap x ∈ Scur <;> by_cases hyS : hmap y ∈ Scur
        · simp only [hmap', Function.comp_apply, fStep, hxS, hyS, ↓reduceIte] at hEq
          exact hinj x hx y hy (hpv_inj _ hxS _ hyS hEq)
        · simp only [hmap', Function.comp_apply, fStep, hxS, hyS, ↓reduceIte] at hEq
          exact absurd (hEq ▸ Finset.mem_union_right _ (hEinfo y hy).1) (hpv_info _ hxS).1
        · simp only [hmap', Function.comp_apply, fStep, hxS, hyS, ↓reduceIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_union_right _ (hEinfo x hx).1) (hpv_info _ hyS).1
        · simp only [hmap', Function.comp_apply, fStep, hxS, hyS, ↓reduceIte] at hEq
          exact hinj x hx y hy hEq
      have hfix' : ∀ v ∈ pfx1.univVars ∪ (Eact \ S), hmap' v = v := by
        intro v hv
        have hv1 : hmap v = v := hfix v hv
        have hv_not_Scur : v ∉ Scur := by
          rw [hScur_eq]; intro hm
          obtain ⟨y, hySG, hyEq⟩ := Finset.mem_image.1 hm
          have hyE : y ∈ Eact := hS_sub_E (Finset.mem_sdiff.1 hySG).1
          rcases Finset.mem_union.1 hv with hU | hES
          · exact Finset.disjoint_left.1 pfxC.disjoint (hUC.symm ▸ hU) (hyEq ▸ (hEinfo y hyE).1)
          · obtain ⟨hvE, hvS⟩ := Finset.mem_sdiff.1 hES
            exact hvS ((hinj y hyE v hvE (hyEq.trans hv1.symm)) ▸ (Finset.mem_sdiff.1 hySG).1)
        simp [hmap', fStep, hv1, hv_not_Scur]
      -- Wait: check `cnfSize` bound for `φcur` and `Ccur`!
      have hsz_done_todo' : cnfSize ((D₀ :: done) ++ todo') ≤ cnfSize φ := by
        have h1 : cnfSize ((D₀ :: done) ++ todo') = cnfSize (done ++ D₀ :: todo') := by
          simp [cnfSize_eq_sum, List.map_append, List.sum_append]; omega
        rw [h1]; exact hsz_le
      obtain ⟨pfxF, LF, fF, hgRest, hUF, hfixF, hEinfoF, hinjF, hφF⟩ :=
        ih (D₀ :: done) (fun D hD => htodo D (List.mem_cons_of_mem _ hD))
          (fun D hD => (List.mem_cons.1 hD).elim (fun h => h ▸ hD₀φ) (hdone_φ D))
          (fun D hD => by
            rcases hcov D hD with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · rcases List.mem_cons.1 h with rfl | h'
              · exact Or.inl List.mem_cons_self
              · exact Or.inr h')
          hsz_done_todo' pfxN LN hmap' (hgMR.varsInPrefix hLCv) (hextAC.trans hgMR.1)
          (hUN.trans hUC) hfix' hEinfo' hinj'
          (fun D hD => by
            rcases List.mem_cons.1 hD with rfl | hD
            · rwa [← hsubst_comp]
            · have := hφcur_p (substClauseVars hmap D)
                (List.mem_append_left _ (List.mem_map.2 ⟨D, hD, rfl⟩))
              rwa [hsubst_comp] at this)
          (fun D hD => by
            have := hφcur_p (ul :: substClauseVars hmap D)
              (List.mem_append_right _ (List.mem_map.2 ⟨D, hD, rfl⟩))
            change clauseToProp (substClauseVars fStep (ul :: substClauseVars hmap D)) ∈ LN at this
            rw [substClauseVars_cons, hfStep_ul, Prod.mk.eta, hsubst_comp] at this
            exact this)
      have hMcur_le : cnfSize φcur + Ccur.length + Ecur.card + Ubound + 1 ≤ 2 * M := by
        have hcs_sub : ∀ (xs : CNF ℕ), cnfSize (xs.map (substClauseVars hmap)) = cnfSize xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons C rs ihc =>
            simp only [List.map_cons, cnfSize_eq_sum, List.map_cons, List.sum_cons,
              substClauseVars_length] at ihc ⊢; omega
        have hcs_cons : ∀ (xs : CNF ℕ),
            cnfSize (xs.map (fun D => ul :: substClauseVars hmap D)) = cnfSize xs + xs.length := by
          intro xs; induction xs with
          | nil => rfl
          | cons C rs ihc =>
            simp only [List.map_cons, cnfSize_eq_sum, List.map_cons, List.sum_cons,
              List.length_cons,
              substClauseVars_length] at ihc ⊢; omega
        have hcs_app : cnfSize φcur = cnfSize done + cnfSize todo' + todo'.length := by
          simp only [φcur, cnfSize_eq_sum, List.map_append, List.sum_append]
          have h1 := hcs_sub done; have h2 := hcs_cons todo'
          simp only [cnfSize_eq_sum] at h1 h2; omega
        have hcs_tot : cnfSize (done ++ D₀ :: todo') =
            cnfSize done + (D₀.length + 1) + cnfSize todo' := by
          simp only [cnfSize_eq_sum, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          omega
        have ht_le : todo'.length ≤ cnfSize todo' := length_le_cnfSize todo'
        have hCcur_len : Ccur.length = D₀.length := substClauseVars_length _ _
        omega
      refine ⟨pfxF, LF, fF, (hgMR.trans hgRest).mono ?_ ?_, hUF, hfixF, hEinfoF, hinjF, hφF⟩
      · have hpow4 : (cnfSize φcur + Ccur.length + Ecur.card + Ubound + 1) ^ 4 ≤ 16 * M ^ 4 := by
          calc _ ≤ (2 * M) ^ 4 := Nat.pow_le_pow_left hMcur_le 4
            _ = 16 * M ^ 4 := by ring
        have h1 : kMR * (cnfSize φcur + Ccur.length + Ecur.card + Ubound + 1) ^ 4 ≤
            kStep * M ^ 4 := by
          calc _ ≤ kMR * (16 * M ^ 4) := Nat.mul_le_mul_left _ hpow4
            _ = (16 * kMR) * M ^ 4 := by ring
            _ ≤ kStep * M ^ 4 := Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
        have hrhs : (D₀ :: todo').length * (kStep * M ^ 4) =
            todo'.length * (kStep * M ^ 4) + kStep * M ^ 4 := by
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        rw [hrhs]; omega
      · have hpow2 : (cnfSize φcur + Ccur.length + Ecur.card + Ubound + 1) ^ 2 ≤ 4 * M ^ 2 := by
          calc _ ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left hMcur_le 2
            _ = 4 * M ^ 2 := by ring
        have h1 : BMR * (cnfSize φcur + Ccur.length + Ecur.card + Ubound + 1) ^ 2 ≤
            BStep * M ^ 2 := by
          calc _ ≤ BMR * (4 * M ^ 2) := Nat.mul_le_mul_left _ hpow2
            _ = (4 * BMR) * M ^ 2 := by ring
            _ ≤ BStep * M ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
        exact max_le h1 le_rfl
  -- Run `hstrip_loop` starting from `todo := stripList`, `done := keepList`, `hmap := fG`.
  have hcs_split : cnfSize (keepList ++ stripList) ≤ cnfSize φ := by
    have haux : ∀ (xs : CNF ℕ),
        cnfSize (xs.filter (fun D => !needsStrip D) ++ xs.filter needsStrip) = cnfSize xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons D rs ih =>
        simp only [List.filter_cons, cnfSize_eq_sum, List.map_append, List.sum_append] at ih ⊢
        cases needsStrip D <;> simp at ih ⊢ <;> omega
    exact (haux φ).le
  obtain ⟨pfxF, LF, fF, hgS, hUF, hfixF, hEinfoF, hinjF, hφF⟩ :=
    hstrip_loop stripList keepList
      (fun D hD => by have := List.mem_filter.1 hD; exact ⟨this.1, this.2⟩)
      (fun D hD => (List.mem_filter.1 hD).1)
      (fun D hD => by
        cases hns : needsStrip D
        · exact Or.inl (List.mem_filter.2 ⟨hD, by simp [hns]⟩)
        · exact Or.inr (List.mem_filter.2 ⟨hD, hns⟩))
      hcs_split pfxA LB fG (hgB.varsInPrefix hLAv) (DQBFPrefix.Extends.refl _) hUA
      (fun v hv => by
        rcases Finset.mem_union.1 hv with hU | hES
        · have : v ∉ G := fun h => Finset.disjoint_left.1 pfx1.disjoint hU (hEact (hG_sub_E h))
          simp [fG, this]
        · have : v ∉ G := fun h => (Finset.mem_sdiff.1 hES).2 (hGS h)
          simp [fG, this]) hEA_in hfG_inj
      (fun D hD => by
        obtain ⟨hDφ, hns⟩ := List.mem_filter.1 hD
        have hnsF : needsStrip D = false := by simpa using hns
        have := hB_mem D hDφ
        simpa [hnsF] using this)
      (fun D hD => by
        obtain ⟨hDφ, hns⟩ := List.mem_filter.1 hD
        have := hB_mem D hDφ
        simpa [hns] using this)
  refine ⟨pfxF, LF, fF, ((hgA.trans hgB).trans hgS).mono ?_ ?_, hUF, hfixF, hEinfoF, hinjF, hφF⟩
  · have h1 : G.toList.length * kAlloc ≤ kAlloc * M ^ 5 := by
      rw [Finset.length_toList]
      calc G.card * kAlloc ≤ M * kAlloc := Nat.mul_le_mul_right _ hG_card
        _ = kAlloc * M := by ring
        _ ≤ kAlloc * M ^ 5 := Nat.mul_le_mul_left _ (hM2.trans (hM3.trans (hM4.trans hM5)))
    have h2 : φ.length * (kInit * M ^ 2) ≤ kInit * M ^ 5 := by
      calc _ ≤ M * (kInit * M ^ 2) := Nat.mul_le_mul_right _ hφ_len
        _ = kInit * M ^ 3 := by ring
        _ ≤ kInit * M ^ 5 := Nat.mul_le_mul_left _ (hM4.trans hM5)
    have h3 : stripList.length * (kStep * M ^ 4) ≤ kStep * M ^ 5 := by
      calc _ ≤ M * (kStep * M ^ 4) := Nat.mul_le_mul_right _ hstrip_len
        _ = kStep * M ^ 5 := by ring
    calc G.toList.length * kAlloc + φ.length * (kInit * M ^ 2) +
          stripList.length * (kStep * M ^ 4)
        ≤ kAlloc * M ^ 5 + kInit * M ^ 5 + kStep * M ^ 5 :=
          Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ = (kAlloc + kInit + kStep) * M ^ 5 := by ring
      _ ≤ (kAlloc + kInit + kStep + 8) * M ^ 5 := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · have h1 : BAlloc ≤ BAlloc * M ^ 2 := Nat.le_mul_of_pos_right _ (hM1.trans hM2)
    have h2 : BInit * M ≤ BInit * M ^ 2 := Nat.mul_le_mul_left _ hM2
    have hBA : BAlloc ≤ BAlloc + BInit + BStep + 8 :=
      Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hBI : BInit ≤ BAlloc + BInit + BStep + 8 :=
      Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hBS : BStep ≤ BAlloc + BInit + BStep + 8 :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    refine max_le (max_le (h1.trans (Nat.mul_le_mul_right _ hBA))
      (h2.trans (Nat.mul_le_mul_right _ hBI)))
      (Nat.mul_le_mul_right _ hBS)

end Papers.arxiv_2505_20069
