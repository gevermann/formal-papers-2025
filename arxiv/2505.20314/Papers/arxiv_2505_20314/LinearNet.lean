module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Augusto Rizzi Salvadori, "$Δ$-Nets:
   Interaction-Based System for Optimal Parallel $λ$-Reduction", arXiv:2505.20314,
   https://arxiv.org/abs/2505.20314. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20314.LinearTree

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# $\Delta L$-Nets: Exact $\beta$-Bisimulation and Normalization (`arXiv:2505.20314`)

This module formalizes Section 4 (`main.tex:619-621`) and Definition 2 (`main.tex:847-849`) for
the linear subsystem $\Delta L$-Nets. Because the only interaction rule in $\Delta L$-Nets is
fan–fan annihilation, every interaction on a canonical $\Delta L$-net corresponds 1-to-1 with a
full $\beta$-reduction step in $\lambda L$, all proper $\Delta L$-nets are canonical
($\Delta_L^p = \Delta_L^c$), and $n$ $\beta$-reductions normalize $t \in \Lambda_L$ if and only if
$n$ $\Delta L$-interactions normalize $\phi_L(t)$.

## Main definitions

- `omegaL`: total canonicalizing normalizer $\Omega_L : \Delta_L^p \to \Delta_L^c$ (Definition 2).

## Main results

- `coreStepQ_L_iff_fullBeta`: exact 1-step bisimulation between `CoreStepQ .L` and `Term.FullBeta`.
- `properCoreNet_L_iff_canonical`: $\Delta_L^p = \Delta_L^c$ (`main.tex:621`).
- `coreStepQ_L_steps_iff_fullBeta_steps`, `linear_normalization_step_count_iff` (`main.tex:620`).
- `terminating_coreStepQ_L_on_proper`: strong normalization of $\Delta L$-Nets on $\Delta_L^p$.
- `omegaL_reaches`, `omegaL_normal`, `omegaL_unique`, `omegaL_idempotent`,
  `omegaL_def2` (Definition 2 for $S = L$, `main.tex:848`).
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-! ### Variable Substitution and Redex Contraction on `LinearTree` -/

private theorem linearTree_drop_unused {Var : Type u} {N N' : DeltaNet Var}
    {W : Finset ℕ} {e : Port} {pre suf : List Port} {p_drop : Port} {t a : Term Var}
    (ht : LinearTree N W e (pre ++ p_drop :: suf) t) (h0 : countBVar pre.length t = 0)
    (hn : ∀ w ∈ W, w ∈ N'.nodes) (hk' : ∀ w ∈ W, N'.kind w = N.kind w)
    (htop : N'.mate e = N.mate e)
    (hin : ∀ w ∈ W, ∀ j < (N.kind w).numPorts, (w, j) ≠ N.mate e → N'.mate (w, j) = N.mate (w, j)) :
    LinearTree N' W e (pre ++ suf) (dbSubst pre.length a t) := by
  generalize heq : pre ++ p_drop :: suf = eL at ht
  induction ht generalizing pre a with
  | @bvar e eL i p hget hme =>
    subst heq
    have hne : i ≠ pre.length := by
      intro h; subst h; simp at h0
    simp only [dbSubst_bvar, hne, ↓reduceIte]
    by_cases hlt : pre.length < i
    · simp only [hlt, ↓reduceIte]
      refine LinearTree.bvar (p := p) ?_ (htop.trans hme)
      rw [List.getElem?_append_right (by omega)] at hget ⊢
      have : i - pre.length = (i - 1 - pre.length) + 1 := by omega
      rw [this, List.getElem?_cons_succ] at hget; exact hget
    · simp only [hlt, ↓reduceIte]
      refine LinearTree.bvar (p := p) ?_ (htop.trans hme)
      have hi : i < pre.length := by omega
      rw [List.getElem?_append_left hi] at hget ⊢; exact hget
  | fvar _ hk hme =>
    exact LinearTree.fvar (hn _ (Finset.mem_singleton_self _))
      (by rw [hk' _ (Finset.mem_singleton_self _), hk]) (htop.trans hme)
  | @app e eL L R w WL WR _ hk hme hwL hwR hdj _ _ ihL ihR =>
    subst heq
    simp only [countBVar_app] at h0
    have hw : w ∈ insert w (WL ∪ WR) := Finset.mem_insert_self w _
    refine LinearTree.app (hn w hw) (by rw [hk' w hw, hk]) (htop.trans hme) hwL hwR hdj
      (ihL (by omega)
        (fun z hz ↦ hn z (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)))
        (fun z hz ↦ hk' z (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)))
        (hin w hw 0 (by simp [hk]) (by rw [hme]; simp))
        (fun z hz j hj _ ↦ hin z (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)) j hj
          (by rw [hme]; intro heq'; exact hwL ((Prod.mk.inj heq').1 ▸ hz))) rfl)
      (ihR (by omega)
        (fun z hz ↦ hn z (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)))
        (fun z hz ↦ hk' z (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)))
        (hin w hw 2 (by simp [hk]) (by rw [hme]; simp))
        (fun z hz j hj _ ↦ hin z (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)) j hj
          (by rw [hme]; intro heq'; exact hwR ((Prod.mk.inj heq').1 ▸ hz))) rfl)
  | @abs e eL bd w WB' _ hk hme hwB hcnt0 _ ihbd =>
    subst heq
    have hw : w ∈ insert w WB' := Finset.mem_insert_self w _
    rw [countBVar_abs] at h0
    have hcnt' : countBVar 0 (dbSubst (pre.length + 1) (dbShift 0 a) bd) = 1 := by
      rw [countBVar_dbSubst_lt bd _ (pre.length + 1) 0 (Nat.zero_lt_succ _),
        h0, zero_mul, add_zero, hcnt0]
    exact LinearTree.abs (hn w hw) (by rw [hk' w hw, hk]) (htop.trans hme) hwB hcnt'
      (ihbd (pre := (w, 2) :: pre) (a := dbShift 0 a) h0
        (fun z hz ↦ hn z (Finset.mem_insert_of_mem hz))
        (fun z hz ↦ hk' z (Finset.mem_insert_of_mem hz))
        (hin w hw 1 (by simp [hk]) (by rw [hme]; simp))
        (fun z hz j hj _ ↦ hin z (Finset.mem_insert_of_mem hz) j hj
          (by rw [hme]; intro heq'; exact hwB ((Prod.mk.inj heq').1 ▸ hz))) (by simp))

private theorem linearTree_subst_var {Var : Type u} {N N' : DeltaNet Var}
    {VB VN : Finset ℕ} {e_old e_new p_var : Port} {env_pre env_suf : List Port}
    {body arg : Term Var} {b : ℕ}
    (hB : LinearTree N VB e_old (env_pre ++ (b, 2) :: env_suf) body)
    (hcnt : countBVar env_pre.length body = 1)
    (hpv : N.mate p_var = (b, 2))
    (harg : LinearTree N' VN (if e_old = p_var then e_new else p_var) (env_pre ++ env_suf) arg)
    (hdisj : Disjoint VB VN)
    (hnodes : ∀ v ∈ VB, v ∈ N'.nodes)
    (hkind : ∀ v ∈ VB, N'.kind v = N.kind v)
    (hm_top : e_old ≠ p_var → N'.mate e_new = N.mate e_old)
    (hm_inner : ∀ v ∈ VB, ∀ j < (N.kind v).numPorts,
      (v, j) ≠ N.mate e_old → (v, j) ≠ p_var → N'.mate (v, j) = N.mate (v, j))
    (henv_out : ∀ p ∈ env_pre ++ (b, 2) :: env_suf, p.1 ∉ VB) :
    LinearTree N' (VB ∪ VN) e_new (env_pre ++ env_suf) (dbSubst env_pre.length arg body) := by
  generalize henv : env_pre ++ (b, 2) :: env_suf = env at hB
  induction hB generalizing env_pre arg e_new with
  | @bvar e_old env i p hget hm =>
    subst henv
    have hik : i = env_pre.length := by
      by_contra h; simp [h] at hcnt
    subst hik
    have hp_eq : p = (b, 2) := by
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
      exact Option.some.inj hget.symm
    subst hp_eq
    have heq_pv : e_old = p_var := by
      have := congrArg N.mate (hm.trans hpv.symm)
      rwa [N.mate_involutive, N.mate_involutive] at this
    simp only [heq_pv, ↓reduceIte] at harg
    simpa using harg
  | fvar => simp at hcnt
  | @app e_old env M Nterm v VM VN_r hv hk hm hvM hvN hdisjMN hM hN ihM ihN =>
    subst henv
    simp only [countBVar_app] at hcnt
    have hdisj_sub : Disjoint VM VN ∧ Disjoint VN_r VN :=
      ⟨Finset.disjoint_of_subset_left
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)) hdisj,
       Finset.disjoint_of_subset_left
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)) hdisj⟩
    have hv_mem : v ∈ insert v (VM ∪ VN_r) := Finset.mem_insert_self v _
    have hv_not_VN : v ∉ VN := Finset.disjoint_left.1 hdisj hv_mem
    have hpv_ne_old : e_old ≠ p_var := by
      intro h; subst h; rw [hm] at hpv
      exact henv_out (b, 2) (by simp) (by rw [← congrArg Prod.fst hpv]; exact hv_mem)
    simp only [hpv_ne_old, ↓reduceIte] at harg
    have hget_b2 : (env_pre ++ (b, 2) :: env_suf)[env_pre.length]? = some (b, 2) := by
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    have hcases : (countBVar env_pre.length M = 1 ∧ countBVar env_pre.length Nterm = 0) ∨
        (countBVar env_pre.length M = 0 ∧ countBVar env_pre.length Nterm = 1) := by omega
    have hne01 : (v, 0) ≠ N.mate e_old := by
      rw [hm]; intro h; exact absurd (Prod.mk.inj h).2 (by decide)
    have hne21 : (v, 2) ≠ N.mate e_old := by
      rw [hm]; intro h; exact absurd (Prod.mk.inj h).2 (by decide)
    have hnp0 : 0 < (N.kind v).numPorts := by simp only [hk, AgentKind.numPorts_fan]; omega
    have hnp2 : 2 < (N.kind v).numPorts := by simp only [hk, AgentKind.numPorts_fan]; omega
    rcases hcases with ⟨hM1, hN0⟩ | ⟨hM0, hN1⟩
    · obtain ⟨q, hq, hmq⟩ := linearTree_bvar_port hM hM1 hget_b2
      have hpv_eq_q : p_var = q := by
        have := congrArg N.mate (hpv.trans hmq.symm)
        rwa [N.mate_involutive, N.mate_involutive] at this
      have hpv_ne_v2 : (v, 2) ≠ p_var := by
        rw [hpv_eq_q]; rcases hq with rfl | hqM
        · intro h; exact absurd (Prod.mk.inj h).2 (by omega)
        · intro h; exact hvM (by rw [show v = q.1 from congrArg Prod.fst h]; exact hqM)
      have hpv_not_VN_r : ∀ w ∈ VN_r, ∀ j, (w, j) ≠ p_var := by
        rw [hpv_eq_q]; intro w hw j heq
        rcases hq with hq0 | hqM
        · have h1 : w = v := (Prod.mk.inj (heq.trans hq0)).1
          exact hvN (h1 ▸ hw)
        · have h1 : w = q.1 := congrArg Prod.fst heq
          exact Finset.disjoint_left.1 hdisjMN (h1.symm ▸ hqM) hw
      have hN_unch := linearTree_drop_unused (a := arg) hN hN0
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (hm_inner v hv_mem 2 hnp2 hne21 hpv_ne_v2)
        (fun w hw j hj _ ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
          j hj (by rw [hm]; intro h; exact hvN ((Prod.mk.inj h).1 ▸ hw)) (hpv_not_VN_r w hw j))
      have hargM : LinearTree N' VN (if (v, 0) = p_var then (v, 0) else p_var)
          (env_pre ++ env_suf) arg := by
        split_ifs with h0
        · rwa [h0]
        · exact harg
      have hM_rec := ihM (e_new := (v, 0)) hM1 hargM hdisj_sub.1
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (fun hne ↦ hm_inner v hv_mem 0 hnp0 hne01 hne)
        (fun w hw j hj _ hnpv ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))
          j hj (by rw [hm]; intro h; exact hvM ((Prod.mk.inj h).1 ▸ hw)) hnpv)
        (fun p hp hpM ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM))) rfl
      rw [Finset.insert_union, Finset.union_right_comm]
      exact LinearTree.app (hnodes v hv_mem) (by rw [hkind v hv_mem, hk])
        ((hm_top hpv_ne_old).trans hm)
        (Finset.notMem_union.2 ⟨hvM, hv_not_VN⟩) hvN
        (Finset.disjoint_union_left.2 ⟨hdisjMN, hdisj_sub.2.symm⟩) hM_rec hN_unch
    · obtain ⟨q, hq, hmq⟩ := linearTree_bvar_port hN hN1 hget_b2
      have hpv_eq_q : p_var = q := by
        have := congrArg N.mate (hpv.trans hmq.symm)
        rwa [N.mate_involutive, N.mate_involutive] at this
      have hpv_ne_v0 : (v, 0) ≠ p_var := by
        rw [hpv_eq_q]; rcases hq with rfl | hqN
        · intro h; exact absurd (Prod.mk.inj h).2 (by omega)
        · intro h; exact hvN (by rw [show v = q.1 from congrArg Prod.fst h]; exact hqN)
      have hpv_not_VM : ∀ w ∈ VM, ∀ j, (w, j) ≠ p_var := by
        rw [hpv_eq_q]; intro w hw j heq
        rcases hq with hq2 | hqN
        · have h1 : w = v := (Prod.mk.inj (heq.trans hq2)).1
          exact hvM (h1 ▸ hw)
        · have h1 : w = q.1 := congrArg Prod.fst heq
          exact Finset.disjoint_left.1 hdisjMN hw (h1.symm ▸ hqN)
      have hM_unch := linearTree_drop_unused (a := arg) hM hM0
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
        (hm_inner v hv_mem 0 hnp0 hne01 hpv_ne_v0)
        (fun w hw j hj _ ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))
          j hj (by rw [hm]; intro h; exact hvM ((Prod.mk.inj h).1 ▸ hw)) (hpv_not_VM w hw j))
      have hargN : LinearTree N' VN (if (v, 2) = p_var then (v, 2) else p_var)
          (env_pre ++ env_suf) arg := by
        split_ifs with h2
        · rwa [h2]
        · exact harg
      have hN_rec := ihN (e_new := (v, 2)) hN1 hargN hdisj_sub.2
        (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (fun w hw ↦ hkind w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
        (fun hne ↦ hm_inner v hv_mem 2 hnp2 hne21 hne)
        (fun w hw j hj _ hnpv ↦ hm_inner w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
          j hj (by rw [hm]; intro h; exact hvN ((Prod.mk.inj h).1 ▸ hw)) hnpv)
        (fun p hp hpN ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
        rfl
      rw [Finset.insert_union, Finset.union_assoc]
      exact LinearTree.app (hnodes v hv_mem) (by rw [hkind v hv_mem, hk])
        ((hm_top hpv_ne_old).trans hm)
        hvM (Finset.notMem_union.2 ⟨hvN, hv_not_VN⟩)
        (Finset.disjoint_union_right.2 ⟨hdisjMN, hdisj_sub.1⟩) hM_unch hN_rec
  | @abs e_old env bd v VB' hv hk hm hvB hcnt0 hbd ihB =>
    subst henv
    have hv_mem : v ∈ insert v VB' := Finset.mem_insert_self v _
    have hv_not_VN : v ∉ VN := Finset.disjoint_left.1 hdisj hv_mem
    have hdisj' : Disjoint VB' VN :=
      Finset.disjoint_of_subset_left (fun x hx ↦ Finset.mem_insert_of_mem hx) hdisj
    have hpv_ne_old : e_old ≠ p_var := by
      intro h; subst h; rw [hm] at hpv
      exact henv_out (b, 2) (by simp) (by rw [← congrArg Prod.fst hpv]; exact hv_mem)
    simp only [hpv_ne_old, ↓reduceIte] at harg
    have harg_shift : LinearTree N' VN p_var ((v, 2) :: (env_pre ++ env_suf)) (dbShift 0 arg) :=
      linearTree_dbShift (env_pre := []) (env_suf := env_pre ++ env_suf) (q := (v, 2)) harg
    have hcnt' : countBVar 0 (dbSubst (env_pre.length + 1) (dbShift 0 arg) bd) = 1 := by
      rw [countBVar_dbSubst_lt bd (dbShift 0 arg) (env_pre.length + 1) 0 (Nat.zero_lt_succ _),
        countBVar_dbShift_eq arg 0, mul_zero, add_zero, hcnt0]
    have hargB : LinearTree N' VN (if (v, 1) = p_var then (v, 1) else p_var)
        (((v, 2) :: env_pre) ++ env_suf) (dbShift 0 arg) := by
      split_ifs with h1
      · rwa [h1]
      · exact harg_shift
    have hne10 : (v, 1) ≠ N.mate e_old := by
      rw [hm]; intro h; exact absurd (Prod.mk.inj h).2 (by decide)
    have hnp1 : 1 < (N.kind v).numPorts := by simp only [hk, AgentKind.numPorts_fan]; omega
    have hrec := ihB (env_pre := (v, 2) :: env_pre) (arg := dbShift 0 arg) (e_new := (v, 1))
      hcnt hargB hdisj'
      (fun w hw ↦ hnodes w (Finset.mem_insert_of_mem hw))
      (fun w hw ↦ hkind w (Finset.mem_insert_of_mem hw))
      (fun hne ↦ hm_inner v hv_mem 1 hnp1 hne10 hne)
      (fun w hw j hj _ hnpv ↦ hm_inner w (Finset.mem_insert_of_mem hw) j hj
        (by rw [hm]; intro h; exact hvB ((Prod.mk.inj h).1 ▸ hw)) hnpv)
      (fun p hp hpB ↦ by
        simp only [List.cons_append, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hvB hpB
        · exact henv_out p hp' (Finset.mem_insert_of_mem hpB)) (by simp)
    rw [Finset.insert_union]
    exact LinearTree.abs (hnodes v hv_mem) (by rw [hkind v hv_mem, hk])
      ((hm_top hpv_ne_old).trans hm) (Finset.notMem_union.2 ⟨hvB, hv_not_VN⟩) hcnt' hrec

private theorem annSpec_beta_redex_exact {Var : Type u} {N : DeltaNet Var}
    {V VM VN VB : Finset ℕ} {entry : Port} {env : List Port} {body arg : Term Var} {a b : ℕ}
    (ha : a ∈ N.nodes) (hka : N.kind a = .fan) (hma : N.mate entry = (a, 1))
    (haM : a ∉ VM) (haN : a ∉ VN) (hdisj : Disjoint VM VN)
    (hb : b ∈ N.nodes) (hkb : N.kind b = .fan) (hmb : N.mate (a, 0) = (b, 0))
    (hbB : b ∉ VB) (hcnt : countBVar 0 body = 1)
    (hVM : VM = insert b VB) (hV : V = insert a (VM ∪ VN))
    (hB : LinearTree N VB (b, 1) ((b, 2) :: env) body)
    (hN : LinearTree N VN (a, 2) env arg)
    (he_out : entry.1 ∉ V) (henv_out : ∀ p ∈ env, p.1 ∉ V) :
    ∃ (_ : IsActivePair N a b) (hv : ValidSpec N (annSpec a b 2)),
      let N' := applySpec N (annSpec a b 2) hv
      N'.nodes = N.nodes \ {a, b} ∧ N'.loops = N.loops ∧
      (∀ v ∈ N'.nodes, N'.kind v = N.kind v) ∧
      (∀ x : Port, x.1 ∉ V → (N.mate x).1 ∉ V → N'.mate x = N.mate x) ∧
      LinearTree N' (V \ {a, b}) entry env (dbSubst 0 arg body) := by
  subst hVM; subst hV
  have hab : a ≠ b := fun heq ↦ haM (heq ▸ Finset.mem_insert_self b VB)
  have haB : a ∉ VB := fun hmem ↦ haM (Finset.mem_insert_of_mem hmem)
  have hbN : b ∉ VN := Finset.disjoint_left.1 hdisj (Finset.mem_insert_self b VB)
  have hdisjBN : Disjoint VB VN :=
    Finset.disjoint_of_subset_left (fun x hx ↦ Finset.mem_insert_of_mem hx) hdisj
  have hap : IsActivePair N a b :=
    ⟨ha, hb, hab, by simp [hka], by simp [hkb], hmb⟩
  have hv : ValidSpec N (annSpec a b 2) :=
    validSpec_annSpec hap (by simp [hka]) (by simp [hkb])
  let N' := applySpec N (annSpec a b 2) hv
  have haV : a ∈ insert a (insert b VB ∪ VN) := Finset.mem_insert_self a _
  have hbV : b ∈ insert a (insert b VB ∪ VN) :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self b _))
  have hV_sdiff : insert a (insert b VB ∪ VN) \ {a, b} = VB ∪ VN := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨(rfl | (rfl | h1) | h2), hna, hnb⟩
      · exact absurd rfl hna
      · exact absurd rfl hnb
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (h1 | h2)
      · exact ⟨Or.inr (Or.inl (Or.inr h1)), fun h ↦ haB (h ▸ h1), fun h ↦ hbB (h ▸ h1)⟩
      · exact ⟨Or.inr (Or.inr h2), fun h ↦ haN (h ▸ h2), fun h ↦ hbN (h ▸ h2)⟩
  have hnodes_eq : N'.nodes = N.nodes \ {a, b} := by
    simp [N', applySpec_nodes]
  have hkind_eq : ∀ v ∈ N'.nodes, N'.kind v = N.kind v := fun v _ ↦ by
    simp [N', applySpec_kind]
  set m0 := unwireOne (a, 0) (b, 0) N.mate
  set g1 := glueOne (a, 1) (b, 1) (m0, N.loops)
  have hmate_eq : ∀ x, N'.mate x = (glueOne (a, 2) (b, 2) g1).1 x := fun x ↦ by
    simp only [N', applySpec_mate, annSpec_internalWires, unionWiring_eval, pairPorts_nil,
      List.toFinset_nil, Finset.notMem_empty, ↓reduceIte, annSpec_boundaryMap, swapList_nil,
      conjWiring_fst, Equiv.refl_symm, Equiv.refl_apply, annSpec_gluePairs, annSpec_unwireEdges,
      List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, glueList_cons, glueList_nil, List.foldl_cons, List.foldl_nil, g1, m0]
  have hloops_pair : N'.loops = (glueOne (a, 2) (b, 2) g1).2 := by
    simp only [N', applySpec_loops, annSpec_gluePairs, annSpec_unwireEdges,
      List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, glueList_cons, glueList_nil, List.foldl_cons, List.foldl_nil, g1, m0]
  have hma1 : N.mate (a, 1) = entry := by rw [← hma, N.mate_involutive]
  have hm0_eq : ∀ x : Port, x ≠ (a, 0) → x ≠ (b, 0) → m0 x = N.mate x := fun x h1 h2 ↦ by
    simp [m0, unwireOne_eval, h1, h2]
  have he_ne_a : entry.1 ≠ a := fun h ↦ he_out (h ▸ haV)
  have he_ne_b : entry.1 ≠ b := fun h ↦ he_out (h ▸ hbV)
  have hm0_a1 : m0 (a, 1) = entry := by rw [hm0_eq (a, 1) (by simp) (by simp [hab]), hma1]
  have hm0_b1 : m0 (b, 1) = N.mate (b, 1) := hm0_eq (b, 1) (by simp [hab.symm]) (by simp)
  have hm0_a2 : m0 (a, 2) = N.mate (a, 2) := hm0_eq (a, 2) (by simp) (by simp [hab])
  have hm0_b2 : m0 (b, 2) = N.mate (b, 2) := hm0_eq (b, 2) (by simp [hab.symm]) (by simp)
  have hne_e_b1 : entry ≠ (b, 1) := fun h ↦ he_ne_b (congrArg Prod.fst h)
  have hne_b2_e : (b, 2) ≠ entry := fun h ↦ he_ne_b (congrArg Prod.fst h).symm
  have hne_e_a1 : entry ≠ (a, 1) := fun h ↦ he_ne_a (congrArg Prod.fst h)
  have hne_e_a2 : entry ≠ (a, 2) := fun h ↦ he_ne_a (congrArg Prod.fst h)
  have hne_e_b2 : entry ≠ (b, 2) := fun h ↦ he_ne_b (congrArg Prod.fst h)
  have hqb_ne_a : (N.mate (b, 1)).1 ≠ a := by
    rcases linearTree_top_mate hB with h1 | h2
    · exact fun h ↦ haB (h ▸ h1)
    · simp only [List.mem_cons] at h2
      rcases h2 with h2 | h2
      · rw [h2]; exact hab.symm
      · exact fun h ↦ henv_out _ h2 (by rw [h]; exact haV)
  have hqa_ne_a : (N.mate (a, 2)).1 ≠ a := by
    rcases linearTree_top_mate hN with h1 | h2
    · exact fun h ↦ haN (h ▸ h1)
    · exact fun h ↦ henv_out _ h2 (by rw [h]; exact haV)
  have hqa_ne_b : (N.mate (a, 2)).1 ≠ b := by
    rcases linearTree_top_mate hN with h1 | h2
    · exact fun h ↦ hbN (h ▸ h1)
    · exact fun h ↦ henv_out _ h2 (by rw [h]; exact hbV)
  have hqa_ne_e : N.mate (a, 2) ≠ entry := fun h ↦ by
    have := congrArg N.mate (h.trans hma1.symm)
    rw [N.mate_involutive, N.mate_involutive] at this; simp at this
  have hqa_ne_b2 : N.mate (a, 2) ≠ (b, 2) := fun h ↦ hqa_ne_b (congrArg Prod.fst h)
  have hg1_l : g1.2 = N.loops := by simp [g1, glueOne_snd_eval, hm0_a1, hne_e_b1]
  have hg1_a2 : g1.1 (a, 2) = N.mate (a, 2) := by
    have h1 : (a, 2) ≠ entry := fun h ↦ he_ne_a (congrArg Prod.fst h).symm
    have h2 : (a, 2) ≠ N.mate (b, 1) := fun h ↦ hqb_ne_a (congrArg Prod.fst h).symm
    simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hab, h1, hm0_b1, h2, hm0_a2]
  have hloops_eq : N'.loops = N.loops :=
    hloops_pair.trans (by simp [glueOne_snd_eval, hg1_a2, hqa_ne_b2, hg1_l])
  have hN'_other : ∀ x : Port, x.1 ≠ a → x.1 ≠ b → x ≠ entry →
      x ≠ N.mate (b, 1) → x ≠ N.mate (a, 2) → x ≠ N.mate (b, 2) →
      N'.mate x = N.mate x := by
    intro x hxa hxb hxe hxqb hxqa hxpb
    have h1 : g1.1 x = N.mate x := by
      have hna1 : x ≠ (a, 1) := fun h ↦ hxa (congrArg Prod.fst h)
      have hnb1 : x ≠ (b, 1) := fun h ↦ hxb (congrArg Prod.fst h)
      simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hna1, hnb1, hxe, hm0_b1, hxqb,
        hm0_eq x (fun h ↦ hxa (congrArg Prod.fst h)) (fun h ↦ hxb (congrArg Prod.fst h))]
    have hg1_b2 : g1.1 (b, 2) = if N.mate (b, 1) = (b, 2) then entry else N.mate (b, 2) := by
      split_ifs with heqb
      · simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hab.symm, hm0_b1, heqb]
      · simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hab.symm, hne_b2_e, hm0_b1, Ne.symm heqb,
          hm0_b2]
    have hna2 : x ≠ (a, 2) := fun h ↦ hxa (congrArg Prod.fst h)
    have hnb2 : x ≠ (b, 2) := fun h ↦ hxb (congrArg Prod.fst h)
    rw [hmate_eq]
    simp only [glueOne_fst_eval, hg1_a2, hqa_ne_b2, ↓reduceIte, hna2, hnb2, or_self, hxqa]
    by_cases heqb : N.mate (b, 1) = (b, 2)
    · rw [hg1_b2]; simp only [heqb, ↓reduceIte, hxe, h1]
    · rw [hg1_b2]; simp only [heqb, ↓reduceIte, hxpb, h1]
  have hout_pres : ∀ x : Port, x.1 ∉ insert a (insert b VB ∪ VN) →
      (N.mate x).1 ∉ insert a (insert b VB ∪ VN) → N'.mate x = N.mate x := by
    intro x hxV hmxV
    refine hN'_other x (fun h ↦ hxV (h ▸ haV)) (fun h ↦ hxV (h ▸ hbV))
      (fun h ↦ hmxV (by rw [h, hma]; exact haV))
      (fun h ↦ hmxV (by rw [h, N.mate_involutive]; exact hbV))
      (fun h ↦ hmxV (by rw [h, N.mate_involutive]; exact haV))
      (fun h ↦ hmxV (by rw [h, N.mate_involutive]; exact hbV))
  refine ⟨hap, hv, hnodes_eq, hloops_eq, hkind_eq, hout_pres, ?_⟩
  rw [hV_sdiff]
  obtain ⟨q, hq, hmq⟩ := linearTree_bvar_port hB hcnt rfl
  have hmb2 : N.mate (b, 2) = q := by rw [← hmq, N.mate_involutive]
  by_cases hb0 : N.mate (b, 1) = (b, 2)
  · have hq_eq : q = (b, 1) := by rw [← hmb2, ← hb0, N.mate_involutive]
    have hm'_e : N'.mate entry = N.mate (a, 2) := by
      have hg1_b2 : g1.1 (b, 2) = entry := by
        simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hab.symm, hm0_b1, hb0]
      rw [hmate_eq]
      simp [glueOne_fst_eval, hg1_a2, hqa_ne_b2, hg1_b2, hqa_ne_e.symm, hne_e_a2, hne_e_b2]
    have hN'_arg : LinearTree N' VN entry env arg := by
      refine linearTree_reentry hN
        (fun w hw ↦ by
          rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hN hw, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ haN (h ▸ hw), fun h ↦ hbN (h ▸ hw)⟩⟩)
        (fun w hw ↦ hkind_eq w (by
          rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hN hw, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ haN (h ▸ hw), fun h ↦ hbN (h ▸ hw)⟩⟩))
        hm'_e (fun w hw j _ hne_qa ↦ ?_)
      exact hN'_other (w, j) (fun h ↦ haN (h ▸ hw)) (fun h ↦ hbN (h ▸ hw))
        (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (by rw [show entry.1 = w from (congrArg Prod.fst h).symm]; exact hw))))
        (by rw [hb0]; intro h; exact hbN ((Prod.mk.inj h).1 ▸ hw)) hne_qa
        (by rw [hmb2, hq_eq]; intro h; exact hbN ((Prod.mk.inj h).1 ▸ hw))
    exact linearTree_subst_var (env_pre := []) (e_old := (b, 1)) (e_new := entry)
      (p_var := q) hB hcnt hmq (by simp only [hq_eq.symm, ↓reduceIte]; exact hN'_arg) hdisjBN
      (fun w hw ↦ by
        rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hB hw, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ haB (h ▸ hw), fun h ↦ hbB (h ▸ hw)⟩⟩)
      (fun w hw ↦ hkind_eq w (by
        rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hB hw, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ haB (h ▸ hw), fun h ↦ hbB (h ▸ hw)⟩⟩))
      (fun hne ↦ absurd hq_eq.symm hne)
      (fun w hw j _ _ _ ↦ by
        have hwqa : (w, j) ≠ N.mate (a, 2) := by
          intro h; rcases linearTree_top_mate hN with h1 | h2
          · exact Finset.disjoint_left.1 hdisjBN hw
              (by rw [show w = (N.mate (a, 2)).1 from congrArg Prod.fst h]; exact h1)
          · exact henv_out _ h2 (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_insert_of_mem
                (by rw [show (N.mate (a, 2)).1 = w from (congrArg Prod.fst h).symm]; exact hw))))
        exact hN'_other (w, j) (fun h ↦ haB (h ▸ hw)) (fun h ↦ hbB (h ▸ hw))
          (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_insert_of_mem
              (by rw [show entry.1 = w from (congrArg Prod.fst h).symm]; exact hw)))))
          (by rw [hb0]; intro h; exact hbB ((Prod.mk.inj h).1 ▸ hw)) hwqa
          (by rw [hmb2, hq_eq]; intro h; exact hbB ((Prod.mk.inj h).1 ▸ hw)))
      (fun p hp hpB ↦ by
        simp only [List.nil_append, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hbB hpB
        · exact henv_out p hp' (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_insert_of_mem hpB))))
  · have hq_in_VB : q.1 ∈ VB := by
      rcases hq with rfl | hqB
      · exact absurd hmq hb0
      · exact hqB
    have hq_ne_b1 : (b, 1) ≠ q := fun h ↦
      hbB (by rw [show b = q.1 from congrArg Prod.fst h]; exact hq_in_VB)
    have hqa_ne_q : q ≠ N.mate (a, 2) := fun h ↦ by
      have h1 : N.mate (N.mate (a, 2)) = (b, 2) := by rw [← h, hmq]
      rw [N.mate_involutive] at h1
      exact hab (congrArg Prod.fst h1)
    have hq_ne_a : q.1 ≠ a := fun h ↦ haB (h ▸ hq_in_VB)
    have hq_ne_b : q.1 ≠ b := fun h ↦ hbB (h ▸ hq_in_VB)
    have hq_ne_a2 : q ≠ (a, 2) := fun h ↦ hq_ne_a (congrArg Prod.fst h)
    have hq_ne_b2 : q ≠ (b, 2) := fun h ↦ hq_ne_b (congrArg Prod.fst h)
    have hq_ne_e : q ≠ entry := fun h ↦ he_out (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (by rw [show entry.1 = q.1 from (congrArg Prod.fst h).symm]; exact hq_in_VB))))
    have hg1_b2 : g1.1 (b, 2) = q := by
      simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hab.symm, hne_b2_e, hm0_b1, Ne.symm hb0,
        hm0_b2, hmb2]
    have hm'_q : N'.mate q = N.mate (a, 2) := by
      rw [hmate_eq]
      simp [glueOne_fst_eval, hg1_a2, hqa_ne_b2, hg1_b2, hqa_ne_q, hq_ne_a2, hq_ne_b2]
    have hm'_e : N'.mate entry = N.mate (b, 1) := by
      have hg1_e : g1.1 entry = N.mate (b, 1) := by
        simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hne_e_a1, hm0_b1]
      rw [hmate_eq]
      simp [glueOne_fst_eval, hg1_a2, hqa_ne_b2, hg1_b2, hqa_ne_e.symm, hq_ne_e.symm,
        hne_e_a2, hne_e_b2, hg1_e]
    have hN'_arg : LinearTree N' VN q env arg := by
      refine linearTree_reentry hN
        (fun w hw ↦ by
          rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hN hw, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ haN (h ▸ hw), fun h ↦ hbN (h ▸ hw)⟩⟩)
        (fun w hw ↦ hkind_eq w (by
          rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hN hw, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ haN (h ▸ hw), fun h ↦ hbN (h ▸ hw)⟩⟩))
        hm'_q (fun w hw j _ hne_qa ↦ ?_)
      have hwqb : (w, j) ≠ N.mate (b, 1) := by
        intro h; rcases linearTree_top_mate hB with h1 | h2
        · exact Finset.disjoint_left.1 hdisjBN
            (by rw [show w = (N.mate (b, 1)).1 from congrArg Prod.fst h]; exact h1) hw
        · simp only [List.mem_cons] at h2
          rcases h2 with h2 | h2
          · exact hbN ((Prod.mk.inj (h.trans h2)).1 ▸ hw)
          · exact henv_out _ h2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (by rw [show (N.mate (b, 1)).1 = w from (congrArg Prod.fst h).symm]; exact hw)))
      have hwq : (w, j) ≠ N.mate (b, 2) := by
        rw [hmb2]; intro h
        exact Finset.disjoint_left.1 hdisjBN
          (by rw [show w = q.1 from congrArg Prod.fst h]; exact hq_in_VB) hw
      exact hN'_other (w, j) (fun h ↦ haN (h ▸ hw)) (fun h ↦ hbN (h ▸ hw))
        (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (by rw [show entry.1 = w from (congrArg Prod.fst h).symm]; exact hw))))
        hwqb hne_qa hwq
    exact linearTree_subst_var (env_pre := []) (e_old := (b, 1)) (e_new := entry)
      (p_var := q) hB hcnt hmq (by simp only [hq_ne_b1, ↓reduceIte]; exact hN'_arg) hdisjBN
      (fun w hw ↦ by
        rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hB hw, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ haB (h ▸ hw), fun h ↦ hbB (h ▸ hw)⟩⟩)
      (fun w hw ↦ hkind_eq w (by
        rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hB hw, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ haB (h ▸ hw), fun h ↦ hbB (h ▸ hw)⟩⟩))
      (fun _ ↦ hm'_e)
      (fun w hw j _ hnqb hnq ↦ by
        have hwqa : (w, j) ≠ N.mate (a, 2) := by
          intro h; rcases linearTree_top_mate hN with h1 | h2
          · exact Finset.disjoint_left.1 hdisjBN hw
              (by rw [show w = (N.mate (a, 2)).1 from congrArg Prod.fst h]; exact h1)
          · exact henv_out _ h2 (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_insert_of_mem
                (by rw [show (N.mate (a, 2)).1 = w from (congrArg Prod.fst h).symm]; exact hw))))
        exact hN'_other (w, j) (fun h ↦ haB (h ▸ hw)) (fun h ↦ hbB (h ▸ hw))
          (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_insert_of_mem
              (by rw [show entry.1 = w from (congrArg Prod.fst h).symm]; exact hw)))))
          hnqb hwqa (by rwa [hmb2]))
      (fun p hp hpB ↦ by
        simp only [List.nil_append, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hbB hpB
        · exact henv_out p hp' (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_insert_of_mem hpB))))

/-! ### Forward (`DirectBeta` → `CoreStep .L`) and Backward (`CoreStep .L` → `DirectBeta`) -/

private theorem linearTree_step_of_directBeta {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {u u' : Term Var}
    (h : LinearTree N V entry env u) (hdb : DirectBeta u u')
    (he_out : entry.1 ∉ V) (henv_out : ∀ p ∈ env, p.1 ∉ V) :
    ∃ (a b : ℕ) (_ : IsActivePair N a b) (hv : ValidSpec N (annSpec a b 2)),
      a ∈ V ∧ b ∈ V ∧ N.kind a = .fan ∧ N.kind b = .fan ∧
      let N' := applySpec N (annSpec a b 2) hv
      N'.nodes = N.nodes \ {a, b} ∧ N'.loops = N.loops ∧
      (∀ v ∈ N'.nodes, N'.kind v = N.kind v) ∧
      (∀ x : Port, x.1 ∉ V → (N.mate x).1 ∉ V → N'.mate x = N.mate x) ∧
      LinearTree N' (V \ {a, b}) entry env u' := by
  induction hdb generalizing V entry env with
  | beta body arg =>
    cases h with
    | @app _ _ _ _ a VM VN ha hka hma haM haN hdisj hM hN =>
      cases hM with
      | @abs _ _ _ b VB hb hkb hmb hbB hcnt hB =>
        obtain ⟨hap, hv, hnodes, hloops, hkind, hout, htr⟩ :=
          annSpec_beta_redex_exact ha hka hma haM haN hdisj hb hkb hmb hbB hcnt rfl rfl hB hN
            he_out henv_out
        exact ⟨a, b, hap, hv, Finset.mem_insert_self a _,
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self b _)),
          hka, hkb, hnodes, hloops, hkind, hout, htr⟩
  | @appL _ _ r _ ih =>
    cases h with
    | @app _ _ _ _ v VM VN hv hk hm hvM hvN hdisj hM hN =>
      obtain ⟨a, b, hap, hvs, haM, hbM, hka, hkb, hnodes, hloops, hkind, hout, hM'⟩ :=
        ih hM hvM (fun p hp hpM ↦
          henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
      let N' := applySpec N (annSpec a b 2) hvs
      have haV : a ∈ insert v (VM ∪ VN) := Finset.mem_insert_of_mem (Finset.mem_union_left _ haM)
      have hbV : b ∈ insert v (VM ∪ VN) := Finset.mem_insert_of_mem (Finset.mem_union_left _ hbM)
      have hne_va : v ≠ a := fun h ↦ hvM (h ▸ haM)
      have hne_vb : v ≠ b := fun h ↦ hvM (h ▸ hbM)
      have hv_N' : v ∈ N'.nodes := by
        rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hv, by simp [hne_va, hne_vb]⟩
      have hSet : insert v (VM ∪ VN) \ {a, b} = insert v ((VM \ {a, b}) ∪ VN) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
          Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨(rfl | h1 | h2), hna, hnb⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨h1, hna, hnb⟩)
          · exact Or.inr (Or.inr h2)
        · rintro (rfl | ⟨h1, hna, hnb⟩ | h2)
          · exact ⟨Or.inl rfl, hne_va, hne_vb⟩
          · exact ⟨Or.inr (Or.inl h1), hna, hnb⟩
          · exact ⟨Or.inr (Or.inr h2), fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ haM) h2,
              fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ hbM) h2⟩
      have hmv2_out : (N.mate (v, 2)).1 ∉ VM := by
        rcases linearTree_top_mate hN with h1 | h2
        · exact Finset.disjoint_right.1 hdisj h1
        · exact fun h ↦ henv_out _ h2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have hN' : LinearTree N' VN (v, 2) env r := by
        refine linearTree_reentry hN
          (fun w hw ↦ by
            rw [hnodes]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hN hw, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ haM) hw,
                fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ hbM) hw⟩⟩)
          (fun w hw ↦ hkind w (by
            rw [hnodes]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hN hw, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ haM) hw,
                fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ hbM) hw⟩⟩))
          (hout (v, 2) hvM hmv2_out)
          (fun w hw j hj _ ↦ hout (w, j) (Finset.disjoint_right.1 hdisj hw) (by
            rcases linearTree_mate_mem hN (p := (w, j)) hw hj with h1 | h2 | h3
            · rw [h1]; exact hvM
            · exact Finset.disjoint_right.1 hdisj h2
            · exact fun h ↦ henv_out _ h3 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))))
      refine ⟨a, b, hap, hvs, haV, hbV, hka, hkb, hnodes, hloops, hkind,
        fun x hxV hmxV ↦ hout x
          (fun h ↦ hxV (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
          (fun h ↦ hmxV (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))), ?_⟩
      rw [hSet]
      exact LinearTree.app hv_N' (by rw [hkind v hv_N', hk])
        ((hout entry (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
          (by rw [hm]; exact hvM)).trans hm)
        (fun h ↦ hvM (Finset.mem_sdiff.1 h).1) hvN
        (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj) hM' hN'
  | @appR l _ _ _ ih =>
    cases h with
    | @app _ _ _ _ v VM VN hv hk hm hvM hvN hdisj hM hN =>
      obtain ⟨a, b, hap, hvs, haN, hbN, hka, hkb, hnodes, hloops, hkind, hout, hN'⟩ :=
        ih hN hvN (fun p hp hpN ↦
          henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
      let N' := applySpec N (annSpec a b 2) hvs
      have haV : a ∈ insert v (VM ∪ VN) := Finset.mem_insert_of_mem (Finset.mem_union_right _ haN)
      have hbV : b ∈ insert v (VM ∪ VN) := Finset.mem_insert_of_mem (Finset.mem_union_right _ hbN)
      have hne_va : v ≠ a := fun h ↦ hvN (h ▸ haN)
      have hne_vb : v ≠ b := fun h ↦ hvN (h ▸ hbN)
      have hv_N' : v ∈ N'.nodes := by
        rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hv, by simp [hne_va, hne_vb]⟩
      have hSet : insert v (VM ∪ VN) \ {a, b} = insert v (VM ∪ (VN \ {a, b})) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
          Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨(rfl | h1 | h2), hna, hnb⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨h2, hna, hnb⟩)
        · rintro (rfl | h1 | ⟨h2, hna, hnb⟩)
          · exact ⟨Or.inl rfl, hne_va, hne_vb⟩
          · exact ⟨Or.inr (Or.inl h1), fun h ↦ Finset.disjoint_left.1 hdisj h1 (h ▸ haN),
              fun h ↦ Finset.disjoint_left.1 hdisj h1 (h ▸ hbN)⟩
          · exact ⟨Or.inr (Or.inr h2), hna, hnb⟩
      have hmv0_out : (N.mate (v, 0)).1 ∉ VN := by
        rcases linearTree_top_mate hM with h1 | h2
        · exact Finset.disjoint_left.1 hdisj h1
        · exact fun h ↦ henv_out _ h2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have hM' : LinearTree N' VM (v, 0) env l := by
        refine linearTree_reentry hM
          (fun w hw ↦ by
            rw [hnodes]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hM hw, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ Finset.disjoint_left.1 hdisj hw (h ▸ haN),
                fun h ↦ Finset.disjoint_left.1 hdisj hw (h ▸ hbN)⟩⟩)
          (fun w hw ↦ hkind w (by
            rw [hnodes]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hM hw, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ Finset.disjoint_left.1 hdisj hw (h ▸ haN),
                fun h ↦ Finset.disjoint_left.1 hdisj hw (h ▸ hbN)⟩⟩))
          (hout (v, 0) hvN hmv0_out)
          (fun w hw j hj _ ↦ hout (w, j) (Finset.disjoint_left.1 hdisj hw) (by
            rcases linearTree_mate_mem hM (p := (w, j)) hw hj with h1 | h2 | h3
            · rw [h1]; exact hvN
            · exact Finset.disjoint_left.1 hdisj h2
            · exact fun h ↦ henv_out _ h3 (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))))
      refine ⟨a, b, hap, hvs, haV, hbV, hka, hkb, hnodes, hloops, hkind,
        fun x hxV hmxV ↦ hout x
          (fun h ↦ hxV (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
          (fun h ↦ hmxV (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))), ?_⟩
      rw [hSet]
      exact LinearTree.app hv_N' (by rw [hkind v hv_N', hk])
        ((hout entry (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
          (by rw [hm]; exact hvN)).trans hm)
        hvM (fun h ↦ hvN (Finset.mem_sdiff.1 h).1)
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj) hM' hN'
  | @abs _ bd' hsub ih =>
    cases h with
    | @abs _ _ _ v VB hv hk hm hvB hcnt hB =>
      obtain ⟨a, b, hap, hvs, haB, hbB, hka, hkb, hnodes, hloops, hkind, hout, hB'⟩ :=
        ih hB hvB (fun p hp hpB ↦ by
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact hvB hpB
          · exact henv_out p hp' (Finset.mem_insert_of_mem hpB))
      let N' := applySpec N (annSpec a b 2) hvs
      have haV : a ∈ insert v VB := Finset.mem_insert_of_mem haB
      have hbV : b ∈ insert v VB := Finset.mem_insert_of_mem hbB
      have hne_va : v ≠ a := fun h ↦ hvB (h ▸ haB)
      have hne_vb : v ≠ b := fun h ↦ hvB (h ▸ hbB)
      have hv_N' : v ∈ N'.nodes := by
        rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hv, by simp [hne_va, hne_vb]⟩
      have hSet : insert v VB \ {a, b} = insert v (VB \ {a, b}) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨(rfl | h1), hna, hnb⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, hna, hnb⟩
        · rintro (rfl | ⟨h1, hna, hnb⟩)
          · exact ⟨Or.inl rfl, hne_va, hne_vb⟩
          · exact ⟨Or.inr h1, hna, hnb⟩
      have hcnt' : countBVar 0 bd' = 1 :=
        (countBVar_directBeta hsub 0 (linearTree_isCalculus_L hB)).trans hcnt
      refine ⟨a, b, hap, hvs, haV, hbV, hka, hkb, hnodes, hloops, hkind,
        fun x hxV hmxV ↦ hout x
          (fun h ↦ hxV (Finset.mem_insert_of_mem h))
          (fun h ↦ hmxV (Finset.mem_insert_of_mem h)), ?_⟩
      rw [hSet]
      exact LinearTree.abs hv_N' (by rw [hkind v hv_N', hk])
        ((hout entry (fun h ↦ he_out (Finset.mem_insert_of_mem h))
          (by rw [hm]; exact hvB)).trans hm)
        (fun h ↦ hvB (Finset.mem_sdiff.1 h).1) hcnt' hB'

private theorem linearTree_of_annSpec_activePair {Var : Type u} {N : DeltaNet Var} :
    ∀ {V : Finset ℕ} {entry : Port} {env : List Port} {u : Term Var} {a b : ℕ}
      (_ : LinearTree N V entry env u), IsActivePair N a b →
      N.kind a = .fan → N.kind b = .fan →
      ∀ (hv : ValidSpec N (annSpec a b 2)),
      a ∈ V → b ∈ V → entry.1 ∉ V → (∀ p ∈ env, p.1 ∉ V) → (∀ p ∈ env, p.2 = 2) →
      ∃ u', DirectBeta u u' ∧
        let N' := applySpec N (annSpec a b 2) hv
        N'.nodes = N.nodes \ {a, b} ∧ N'.loops = N.loops ∧
        (∀ v ∈ N'.nodes, N'.kind v = N.kind v) ∧
        (∀ x : Port, x.1 ∉ V → (N.mate x).1 ∉ V → N'.mate x = N.mate x) ∧
        LinearTree N' (V \ {a, b}) entry env u' := by
  intro V entry env u a b h
  induction h with
  | bvar => intro _ _ _ _ ha; cases ha
  | fvar _ hk _ =>
    intro _ hka _ _ ha; rw [Finset.mem_singleton.1 ha, hk] at hka; cases hka
  | @abs entry env body v VB hvn hk hm hvB hcnt hB ihB =>
    intro hap hka hkb hvs haV hbV he_out henv_out henv_p2
    have hna : a ≠ v := by
      intro h; subst h
      have hm0 : N.mate (a, 0) = entry := by rw [← hm, N.mate_involutive]
      rw [hap.2.2.2.2.2] at hm0
      exact he_out (hm0 ▸ hbV)
    have hnb : b ≠ v := by
      intro h; subst h
      have hm0 : N.mate (b, 0) = entry := by rw [← hm, N.mate_involutive]
      have hba : N.mate (b, 0) = (a, 0) := by rw [← hap.2.2.2.2.2, N.mate_involutive]
      rw [hba] at hm0
      exact he_out (hm0 ▸ haV)
    have haB : a ∈ VB := (Finset.mem_insert.1 haV).resolve_left hna
    have hbB : b ∈ VB := (Finset.mem_insert.1 hbV).resolve_left hnb
    have henv_out' : ∀ p ∈ (v, 2) :: env, p.1 ∉ VB := by
      intro p hp hpB; simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hvB hpB
      · exact henv_out p hp' (Finset.mem_insert_of_mem hpB)
    have henv_p2' : ∀ p ∈ (v, 2) :: env, p.2 = 2 := by
      intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · rfl
      · exact henv_p2 p hp'
    obtain ⟨bd', hdb, hnodes, hloops, hkind, hout, hB'⟩ :=
      ihB hap hka hkb hvs haB hbB hvB henv_out' henv_p2'
    let N' := applySpec N (annSpec a b 2) hvs
    have hv_N' : v ∈ N'.nodes := by
      rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hvn, by simp [hna.symm, hnb.symm]⟩
    have hSet : insert v VB \ {a, b} = insert v (VB \ {a, b}) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨(rfl | h1), h1', h2'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h1', h2'⟩
      · rintro (rfl | ⟨h1, h1', h2'⟩)
        · exact ⟨Or.inl rfl, hna.symm, hnb.symm⟩
        · exact ⟨Or.inr h1, h1', h2'⟩
    have hcnt' : countBVar 0 bd' = 1 :=
      (countBVar_directBeta hdb 0 (linearTree_isCalculus_L hB)).trans hcnt
    refine ⟨.abs bd', DirectBeta.abs hdb, hnodes, hloops, hkind,
      fun x hxV hmxV ↦ hout x (fun h ↦ hxV (Finset.mem_insert_of_mem h))
        (fun h ↦ hmxV (Finset.mem_insert_of_mem h)), ?_⟩
    rw [hSet]
    exact LinearTree.abs hv_N' (by rw [hkind v hv_N', hk])
      ((hout entry (fun h ↦ he_out (Finset.mem_insert_of_mem h)) (by rw [hm]; exact hvB)).trans hm)
      (fun h ↦ hvB (Finset.mem_sdiff.1 h).1) hcnt' hB'
  | @app entry env M Nterm v VM VN hvn hk hm hvM hvN hdisj hM hN ihM ihN =>
    intro hap hka hkb hvs haV hbV he_out henv_out henv_p2
    by_cases hav : a = v
    · subst hav
      cases hM with
      | bvar hget hm0 =>
        rw [hap.2.2.2.2.2] at hm0
        have := henv_p2 _ (List.mem_of_getElem? hget)
        rw [← hm0] at this; simp at this
      | fvar _ hkf hm0 =>
        rw [hap.2.2.2.2.2] at hm0
        have hb_eq : b = _ := congrArg Prod.fst hm0
        rw [hb_eq, hkf] at hkb; cases hkb
      | app _ _ hm0 _ _ _ _ _ =>
        rw [hap.2.2.2.2.2] at hm0; simp at hm0
      | @abs _ _ body b' VB hb' hkb' hmb' hbB hcnt hB =>
        rw [hap.2.2.2.2.2] at hmb'
        have hbb : b = b' := congrArg Prod.fst hmb'
        subst hbb
        obtain ⟨_, hv', hnodes, hloops, hkind, hout, htr⟩ :=
          annSpec_beta_redex_exact hvn hk hm hvM hvN hdisj hb' hkb' hap.2.2.2.2.2 hbB hcnt
            rfl rfl hB hN he_out henv_out
        exact ⟨dbSubst 0 Nterm body, DirectBeta.beta body Nterm, hnodes, hloops, hkind, hout, htr⟩
    · by_cases hbv : b = v
      · subst hbv
        have hba : N.mate (b, 0) = (a, 0) := by rw [← hap.2.2.2.2.2, N.mate_involutive]
        have hap' : IsActivePair N b a :=
          ⟨hap.2.1, hap.1, hap.2.2.1.symm, hap.2.2.2.2.1, hap.2.2.2.1, hba⟩
        have hvs' : ValidSpec N (annSpec b a 2) :=
          validSpec_annSpec hap' (by simp [hkb]) (by simp [hka])
        have hsymm : applySpec N (annSpec a b 2) hvs = applySpec N (annSpec b a 2) hvs' :=
          applySpec_annSpec_symm hvs hvs'
        cases hM with
        | bvar hget hm0 =>
          rw [hba] at hm0
          have := henv_p2 _ (List.mem_of_getElem? hget)
          rw [← hm0] at this; simp at this
        | fvar _ hkf hm0 =>
          rw [hba] at hm0
          have ha_eq : a = _ := congrArg Prod.fst hm0
          rw [ha_eq, hkf] at hka; cases hka
        | app _ _ hm0 _ _ _ _ _ =>
          rw [hba] at hm0; simp at hm0
        | @abs _ _ body a' VB ha' hka' hma' haB hcnt hB =>
          rw [hba] at hma'
          have haa : a = a' := congrArg Prod.fst hma'
          subst haa
          obtain ⟨_, hv'', hnodes, hloops, hkind, hout, htr⟩ :=
            annSpec_beta_redex_exact hvn hk hm hvM hvN hdisj ha' hka' hba haB hcnt
              rfl rfl hB hN he_out henv_out
          have hpair_comm : ({a, b} : Finset ℕ) = {b, a} := Finset.pair_comm a b
          refine ⟨dbSubst 0 Nterm body, DirectBeta.beta body Nterm, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsymm, hpair_comm]; exact hnodes
          · rw [hsymm]; exact hloops
          · intro w hw; rw [hsymm] at hw ⊢; exact hkind w hw
          · intro x hx1 hx2; rw [hsymm]; exact hout x hx1 hx2
          · rw [hsymm, hpair_comm]; exact htr
      · have haMN : a ∈ VM ∨ a ∈ VN :=
        Finset.mem_union.1 ((Finset.mem_insert.1 haV).resolve_left hav)
        have hbMN : b ∈ VM ∨ b ∈ VN :=
          Finset.mem_union.1 ((Finset.mem_insert.1 hbV).resolve_left hbv)
        rcases haMN with haM | haN
        · have hbM : b ∈ VM := by
            rcases linearTree_mate_mem hM (p := (a, 0)) haM (by simp [hka]) with
              h1 | h2 | h3
            · rw [hap.2.2.2.2.2] at h1; exact absurd (congrArg Prod.fst h1) hbv
            · rwa [hap.2.2.2.2.2] at h2
            · rw [hap.2.2.2.2.2] at h3; exact absurd hbV (henv_out _ h3)
          obtain ⟨M', hdb, hnodes, hloops, hkind, hout, hM'⟩ :=
            ihM hap hka hkb hvs haM hbM hvM
              (fun p hp hpM ↦
                henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
              henv_p2
          let N' := applySpec N (annSpec a b 2) hvs
          have hv_N' : v ∈ N'.nodes := by
            rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hvn, by simp [Ne.symm hav, Ne.symm hbv]⟩
          have hSet : insert v (VM ∪ VN) \ {a, b} = insert v ((VM \ {a, b}) ∪ VN) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
              Finset.mem_singleton, not_or]
            constructor
            · rintro ⟨(rfl | h1 | h2), h1', h2'⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl ⟨h1, h1', h2'⟩)
              · exact Or.inr (Or.inr h2)
            · rintro (rfl | ⟨h1, h1', h2'⟩ | h2)
              · exact ⟨Or.inl rfl, Ne.symm hav, Ne.symm hbv⟩
              · exact ⟨Or.inr (Or.inl h1), h1', h2'⟩
              · exact ⟨Or.inr (Or.inr h2), fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ haM) h2,
                  fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ hbM) h2⟩
          have hmv2_out : (N.mate (v, 2)).1 ∉ VM := by
            rcases linearTree_top_mate hN with h1 | h2
            · exact Finset.disjoint_right.1 hdisj h1
            · exact fun h ↦ henv_out _ h2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
          have hN' : LinearTree N' VN (v, 2) env Nterm := by
            refine linearTree_reentry hN
              (fun w hw ↦ by
                rw [hnodes]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hN hw, by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ haM) hw,
                    fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ hbM) hw⟩⟩)
              (fun w hw ↦ hkind w (by
                rw [hnodes]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hN hw, by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ haM) hw,
                    fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ hbM) hw⟩⟩))
              (hout (v, 2) hvM hmv2_out)
              (fun w hw j hj _ ↦ hout (w, j) (Finset.disjoint_right.1 hdisj hw) (by
                rcases linearTree_mate_mem hN (p := (w, j)) hw hj with h1 | h2 | h3
                · rw [h1]; exact hvM
                · exact Finset.disjoint_right.1 hdisj h2
                · exact fun h ↦
                    henv_out _ h3 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))))
          refine ⟨.app M' Nterm, DirectBeta.appL hdb, hnodes, hloops, hkind,
            fun x hxV hmxV ↦ hout x
              (fun h ↦ hxV (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
              (fun h ↦ hmxV (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))), ?_⟩
          rw [hSet]
          exact LinearTree.app hv_N' (by rw [hkind v hv_N', hk])
            ((hout entry (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
              (by rw [hm]; exact hvM)).trans hm)
            (fun h ↦ hvM (Finset.mem_sdiff.1 h).1) hvN
            (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj) hM' hN'
        · have hbN : b ∈ VN := by
            rcases linearTree_mate_mem hN (p := (a, 0)) haN (by simp [hka]) with
              h1 | h2 | h3
            · rw [hap.2.2.2.2.2] at h1; simp at h1
            · rwa [hap.2.2.2.2.2] at h2
            · rw [hap.2.2.2.2.2] at h3; exact absurd hbV (henv_out _ h3)
          obtain ⟨N', hdb, hnodes, hloops, hkind, hout, hN'⟩ :=
            ihN hap hka hkb hvs haN hbN hvN
              (fun p hp hpN ↦
                henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
              henv_p2
          let Nnet' := applySpec N (annSpec a b 2) hvs
          have hv_N' : v ∈ Nnet'.nodes := by
            rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hvn, by simp [Ne.symm hav, Ne.symm hbv]⟩
          have hSet : insert v (VM ∪ VN) \ {a, b} = insert v (VM ∪ (VN \ {a, b})) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
              Finset.mem_singleton, not_or]
            constructor
            · rintro ⟨(rfl | h1 | h2), h1', h2'⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr ⟨h2, h1', h2'⟩)
            · rintro (rfl | h1 | ⟨h2, h1', h2'⟩)
              · exact ⟨Or.inl rfl, Ne.symm hav, Ne.symm hbv⟩
              · exact ⟨Or.inr (Or.inl h1), fun h ↦ Finset.disjoint_left.1 hdisj h1 (h ▸ haN),
                  fun h ↦ Finset.disjoint_left.1 hdisj h1 (h ▸ hbN)⟩
              · exact ⟨Or.inr (Or.inr h2), h1', h2'⟩
          have hmv0_out : (N.mate (v, 0)).1 ∉ VN := by
            rcases linearTree_top_mate hM with h1 | h2
            · exact Finset.disjoint_left.1 hdisj h1
            · exact fun h ↦ henv_out _ h2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
          have hM' : LinearTree Nnet' VM (v, 0) env M := by
            refine linearTree_reentry hM
              (fun w hw ↦ by
                rw [hnodes]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hM hw, by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h ↦ Finset.disjoint_left.1 hdisj hw (h ▸ haN),
                    fun h ↦ Finset.disjoint_left.1 hdisj hw (h ▸ hbN)⟩⟩)
              (fun w hw ↦ hkind w (by
                rw [hnodes]; exact Finset.mem_sdiff.2 ⟨linearTree_subset_nodes hM hw, by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h ↦ Finset.disjoint_left.1 hdisj hw (h ▸ haN),
                    fun h ↦ Finset.disjoint_left.1 hdisj hw (h ▸ hbN)⟩⟩))
              (hout (v, 0) hvN hmv0_out)
              (fun w hw j hj _ ↦ hout (w, j) (Finset.disjoint_left.1 hdisj hw) (by
                rcases linearTree_mate_mem hM (p := (w, j)) hw hj with h1 | h2 | h3
                · rw [h1]; exact hvN
                · exact Finset.disjoint_left.1 hdisj h2
                · exact fun h ↦
                    henv_out _ h3 (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))))
          refine ⟨.app M N', DirectBeta.appR hdb, hnodes, hloops, hkind,
            fun x hxV hmxV ↦ hout x
              (fun h ↦ hxV (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
              (fun h ↦ hmxV (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))), ?_⟩
          rw [hSet]
          exact LinearTree.app hv_N' (by rw [hkind v hv_N', hk])
            ((hout entry (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
              (by rw [hm]; exact hvN)).trans hm)
            hvM (fun h ↦ hvN (Finset.mem_sdiff.1 h).1)
            (Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj) hM' hN'

/-! ### Exact Bisimulation, $\Delta_L^p = \Delta_L^c$, Step-Count Equality, and $\Omega_L$ -/

/-- Exact 1-step bisimulation in $\Delta L$-Nets (`main.tex:619-620`): a single $\Delta L$
interaction from $\phi_L(t)$ reaches $q$ if and only if $t \to_\beta t'$ for some $t' \in \Lambda_L$
with $q = \phi_L(t')$. -/
theorem coreStepQ_L_iff_fullBeta {Var : Type u} [HasFresh Var] (t : LambdaTerm .L Var)
    (q : DeltaNetQ Var) :
    CoreStepQ .L (phiQ .L t) q ↔
      ∃ t' : LambdaTerm .L Var, t.term ⭢βᶠ t'.term ∧ q = phiQ .L t' := by
  constructor
  · rintro ⟨N₁, N₂, hq1, rfl, hsys, a, b, base, rk, sp, hap, hfresh, hspec, rfl⟩
    obtain ⟨e⟩ := toNetQ_eq_iff.1 hq1
    have hlr1 : LinearRootedNet N₁ t.term :=
      linearRootedNet_of_netIso e (linearRootedNet_translateTerm_L t)
    obtain ⟨r, V, hr, hkr, hrV, hnodes1, hloops1, htree1⟩ := hlr1
    have hka_sys : InSystemKind .L (N₁.kind a) := hsys a hap.1
    have hkb_sys : InSystemKind .L (N₁.kind b) := hsys b hap.2.1
    have hka_ag := hap.2.2.2.1
    have hkb_ag := hap.2.2.2.2.1
    have hka_fan : N₁.kind a = .fan := by
      cases hk : N₁.kind a <;> (try exact rfl) <;>
        simp [hk, inSystemKind_eraser_iff, inSystemKind_replicator_iff] at hka_sys hka_ag
    have hkb_fan : N₁.kind b = .fan := by
      cases hk : N₁.kind b <;> (try exact rfl) <;>
        simp [hk, inSystemKind_eraser_iff, inSystemKind_replicator_iff] at hkb_sys hkb_ag
    have hsp_eq : sp = annSpec a b 2 := by
      rw [coreSpec_fan_fan hka_fan hkb_fan] at hspec
      simp only [Option.some.injEq, Prod.mk.injEq] at hspec
      exact hspec.2.symm
    subst hsp_eq
    have haV : a ∈ V := by
      have ha_in : a ∈ insert r V := hnodes1 ▸ hap.1
      rcases Finset.mem_insert.1 ha_in with rfl | h
      · rw [hkr] at hka_fan; cases hka_fan
      · exact h
    have hbV : b ∈ V := by
      have hb_in : b ∈ insert r V := hnodes1 ▸ hap.2.1
      rcases Finset.mem_insert.1 hb_in with rfl | h
      · rw [hkr] at hkb_fan; cases hkb_fan
      · exact h
    have hvs : ValidSpec N₁ (annSpec a b 2) := validSpec_coreSpec hap hfresh hspec
    obtain ⟨u', hdb, hnodes2, hloops2, hkind2, _, htree2⟩ :=
      linearTree_of_annSpec_activePair htree1 hap hka_fan hkb_fan hvs haV hbV hrV
        (by simp) (by simp)
    have hfb : t.term ⭢βᶠ u' := fullBeta_of_directBeta t.lc hdb
    let t' : LambdaTerm .L Var := LambdaTerm.ofInLambda (inLambda_of_fullBeta t.inLambda hfb)
    refine ⟨t', hfb, toNetQ_eq_phiQ_of_linearRootedNet (t := t') ?_⟩
    have hr_ne_a : r ≠ a := fun h ↦ hrV (h ▸ haV)
    have hr_ne_b : r ≠ b := fun h ↦ hrV (h ▸ hbV)
    have hr2 : r ∈ (applySpec N₁ (annSpec a b 2) hvs).nodes := by
      rw [hnodes2]; exact Finset.mem_sdiff.2 ⟨hr, by simp [hr_ne_a, hr_ne_b]⟩
    refine ⟨r, V \ {a, b}, hr2, by rw [hkind2 r hr2, hkr], fun h ↦ hrV (Finset.mem_sdiff.1 h).1, ?_,
      hloops2.trans hloops1, htree2⟩
    rw [hnodes2, hnodes1]
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨(rfl | h1), h1', h2'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, h1', h2'⟩
    · rintro (rfl | ⟨h1, h1', h2'⟩)
      · exact ⟨Or.inl rfl, hr_ne_a, hr_ne_b⟩
      · exact ⟨Or.inr h1, h1', h2'⟩
  · rintro ⟨t', hfb, rfl⟩
    have hdb : DirectBeta t.term t'.term := directBeta_of_fullBeta hfb
    set N := translateTerm .L t
    obtain ⟨r, V, hr, hkr, hrV, hnodes1, hloops1, htree1⟩ := linearRootedNet_translateTerm_L t
    obtain ⟨a, b, hap, hvs, haV, hbV, hka, hkb, hnodes2, hloops2, hkind2, _, htree2⟩ :=
      linearTree_step_of_directBeta htree1 hdb hrV (by simp)
    have hspec : coreSpec N a b N.freshId = some (.fanAnn, annSpec a b 2) :=
      coreSpec_fan_fan hka hkb
    have hstep : CoreStep .L N (applySpec N (annSpec a b 2)
        (validSpec_coreSpec hap (fun k _ ↦ N.freshId_add_not_mem k) hspec)) :=
      ⟨inSystem_translateTerm .L t, a, b, N.freshId, .fanAnn, annSpec a b 2, hap,
        fun k _ ↦ N.freshId_add_not_mem k, hspec, rfl⟩
    have hr_ne_a : r ≠ a := fun h ↦ hrV (h ▸ haV)
    have hr_ne_b : r ≠ b := fun h ↦ hrV (h ▸ hbV)
    have hr2 : r ∈ (applySpec N (annSpec a b 2) hvs).nodes := by
      rw [hnodes2]; exact Finset.mem_sdiff.2 ⟨hr, by simp [hr_ne_a, hr_ne_b]⟩
    have hlr2 : LinearRootedNet (applySpec N (annSpec a b 2) hvs) t'.term := by
      refine ⟨r, V \ {a, b}, hr2, by rw [hkind2 r hr2, hkr], fun h ↦ hrV (Finset.mem_sdiff.1 h).1,
        ?_, hloops2.trans hloops1, htree2⟩
      rw [hnodes2, hnodes1]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨(rfl | h1), h1', h2'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h1', h2'⟩
      · rintro (rfl | ⟨h1, h1', h2'⟩)
        · exact ⟨Or.inl rfl, hr_ne_a, hr_ne_b⟩
        · exact ⟨Or.inr h1, h1', h2'⟩
    exact ⟨N, applySpec N (annSpec a b 2) hvs, rfl,
      (toNetQ_eq_phiQ_of_linearRootedNet hlr2).symm, hstep⟩

/-- All proper $\Delta L$-nets are canonical: $\Delta_L^p = \Delta_L^c$ (`main.tex:621`). -/
theorem properCoreNet_L_iff_canonical {Var : Type u} [HasFresh Var] (q : DeltaNetQ Var) :
    ProperCoreNet .L q ↔ CanonicalNet .L q := by
  refine ⟨?_, canonical_imp_properCore⟩
  rintro ⟨q₀, hc, hsteps⟩
  induction hsteps with
  | refl => exact hc
  | tail _ hstep ih =>
    obtain ⟨t, rfl⟩ := ih
    obtain ⟨t', _, rfl⟩ := (coreStepQ_L_iff_fullBeta t _).1 hstep
    exact ⟨t', rfl⟩

private theorem relatesInSteps_to_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α} {n : ℕ}
    (h : Relation.RelatesInSteps r a b n) : Relation.ReflTransGen r a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ _ _ _ hstep ih => exact Relation.ReflTransGen.tail ih hstep

private theorem reflTransGen_to_exists_relatesInSteps {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) : ∃ n, Relation.RelatesInSteps r a b n := by
  induction h with
  | refl => exact ⟨0, Relation.RelatesInSteps.refl a⟩
  | tail _ hstep ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, Relation.RelatesInSteps.tail _ _ _ n hn hstep⟩

/-- Exact $n$-step correspondence between $\Delta L$-interactions and $\lambda L$
$\beta$-reductions (`main.tex:620`). -/
theorem coreStepQ_L_steps_iff_fullBeta_steps {Var : Type u} [HasFresh Var] :
    ∀ {n : ℕ} (t t' : LambdaTerm .L Var),
      Relation.RelatesInSteps (CoreStepQ .L) (phiQ .L t) (phiQ .L t') n ↔
        Relation.RelatesInSteps Term.FullBeta t.term t'.term n
  | 0, t, t' => by
    constructor
    · intro h
      have heq := phiQ_injective .L h.zero
      subst heq; exact Relation.RelatesInSteps.refl t.term
    · intro h
      have heq : t = t' := LambdaTerm.ext h.zero
      subst heq; exact Relation.RelatesInSteps.refl (phiQ .L t)
  | n + 1, t, t' => by
    constructor
    · intro h
      obtain ⟨q₁, hstep, hrest⟩ := h.succ'
      obtain ⟨t₁, hfb, rfl⟩ := (coreStepQ_L_iff_fullBeta t q₁).1 hstep
      exact Relation.RelatesInSteps.head t.term t₁.term t'.term n hfb
        ((coreStepQ_L_steps_iff_fullBeta_steps t₁ t').1 hrest)
    · intro h
      obtain ⟨u₁, hfb, hrest⟩ := h.succ'
      let t₁ : LambdaTerm .L Var := LambdaTerm.ofInLambda (inLambda_of_fullBeta t.inLambda hfb)
      have hstep : CoreStepQ .L (phiQ .L t) (phiQ .L t₁) :=
        (coreStepQ_L_iff_fullBeta t (phiQ .L t₁)).2 ⟨t₁, hfb, rfl⟩
      exact Relation.RelatesInSteps.head (phiQ .L t) (phiQ .L t₁) (phiQ .L t') n hstep
        ((coreStepQ_L_steps_iff_fullBeta_steps t₁ t').2 hrest)

/-- Exact normalization step-count theorem for $\Delta L$-Nets (`main.tex:620`): $n$
$\beta$-reductions normalize a $\lambda L$-term $t$ if and only if $n$ $\Delta L$-interactions
normalize $\phi_L(t)$. -/
theorem linear_normalization_step_count_iff {Var : Type u} [HasFresh Var]
    (t : LambdaTerm .L Var) (n : ℕ) :
    (∃ u : Term Var, Relation.RelatesInSteps Term.FullBeta t.term u n ∧ BetaNormal u) ↔
      (∃ q : DeltaNetQ Var, Relation.RelatesInSteps (CoreStepQ .L) (phiQ .L t) q n ∧
        Relation.Normal (CoreStepQ .L) q) := by
  constructor
  · rintro ⟨u, hsteps, hnorm⟩
    have hrt : t.term ↠βᶠ u := relatesInSteps_to_reflTransGen hsteps
    let tu : LambdaTerm .L Var := LambdaTerm.ofInLambda (inLambda_of_fullBeta_steps t.inLambda hrt)
    refine ⟨phiQ .L tu, (coreStepQ_L_steps_iff_fullBeta_steps t tu).2 hsteps,
      (normal_coreStepQ_phiQ_iff .L tu).2 hnorm⟩
  · rintro ⟨q, hsteps, hnorm⟩
    have hrt : Relation.ReflTransGen (CoreStepQ .L) (phiQ .L t) q :=
      relatesInSteps_to_reflTransGen hsteps
    obtain ⟨tu, rfl⟩ := (properCoreNet_L_iff_canonical q).1 ⟨phiQ .L t, ⟨t, rfl⟩, hrt⟩
    exact ⟨tu.term, (coreStepQ_L_steps_iff_fullBeta_steps t tu).1 hsteps,
      (normal_coreStepQ_phiQ_iff .L tu).1 hnorm⟩

/-- Multi-step correspondence between `CoreStepQ .L` and `Term.FullBeta` on $\Lambda_L$. -/
theorem coreStepQ_L_reflTrans_iff_fullBeta {Var : Type u} [HasFresh Var]
    (t t' : LambdaTerm .L Var) :
    Relation.ReflTransGen (CoreStepQ .L) (phiQ .L t) (phiQ .L t') ↔ t.term ↠βᶠ t'.term := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := reflTransGen_to_exists_relatesInSteps h
    exact relatesInSteps_to_reflTransGen
      ((coreStepQ_L_steps_iff_fullBeta_steps t t').1 hn)
  · intro h
    obtain ⟨n, hn⟩ := reflTransGen_to_exists_relatesInSteps h
    exact relatesInSteps_to_reflTransGen
      ((coreStepQ_L_steps_iff_fullBeta_steps t t').2 hn)

/-- Strong normalization of `CoreStepQ .L` restricted to proper $\Delta L$-nets. -/
theorem terminating_coreStepQ_L_on_proper {Var : Type u} [HasFresh Var] :
    Relation.Terminating (fun q₁ q₂ : { q : DeltaNetQ Var // ProperCoreNet .L q } ↦
      CoreStepQ .L q₁.1 q₂.1) := by
  let measure : { q : DeltaNetQ Var // ProperCoreNet .L q } → ℕ :=
    fun q ↦ termSize (phiInv .L ⟨q.1, (properCoreNet_L_iff_canonical q.1).1 q.2⟩).term
  refine Subrelation.wf (r := InvImage (· < ·) measure) ?_ (InvImage.wf _ wellFounded_lt)
  intro q₂ q₁ hstep
  let t₁ := phiInv .L ⟨q₁.1, (properCoreNet_L_iff_canonical q₁.1).1 q₁.2⟩
  let t₂ := phiInv .L ⟨q₂.1, (properCoreNet_L_iff_canonical q₂.1).1 q₂.2⟩
  have h1 : phiQ .L t₁ = q₁.1 := phiQ_phiInv .L ⟨q₁.1, (properCoreNet_L_iff_canonical q₁.1).1 q₁.2⟩
  have h2 : phiQ .L t₂ = q₂.1 := phiQ_phiInv .L ⟨q₂.1, (properCoreNet_L_iff_canonical q₂.1).1 q₂.2⟩
  dsimp only at hstep
  rw [← h1] at hstep
  obtain ⟨t', hfb, ht'⟩ := (coreStepQ_L_iff_fullBeta t₁ q₂.1).1 hstep
  have hteq : t₂ = t' := phiQ_injective .L (h2.trans ht')
  change termSize t₂.term < termSize t₁.term
  rw [hteq]
  exact termSize_lt_of_fullBeta_affine (inLambda_L_imp_A t₁.inLambda).2 hfb

/-- Every proper $\Delta L$-net reaches a unique normal canonical $\Delta L$-net. -/
theorem existsUnique_normal_L {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperCoreNet .L q }) :
    ∃! q' : { q : DeltaNetQ Var // CanonicalNet .L q },
      Relation.ReflTransGen (CoreStepQ .L) q.1 q'.1 ∧ Relation.Normal (CoreStepQ .L) q'.1 := by
  obtain ⟨t, ht⟩ := (properCoreNet_L_iff_canonical q.1).1 q.2
  obtain ⟨n, ⟨hsteps, hnorm⟩, honly⟩ := existsUnique_betaNormal_L t
  refine ⟨⟨phiQ .L n, ⟨n, rfl⟩⟩,
    ⟨by rw [ht]; exact (coreStepQ_L_reflTrans_iff_fullBeta t n).2 hsteps,
     (normal_coreStepQ_phiQ_iff .L n).2 hnorm⟩, ?_⟩
  rintro ⟨q', hq'⟩ ⟨hs', hn'⟩
  obtain ⟨m, rfl⟩ := hq'
  rw [ht] at hs'
  have hm_eq : m = n := honly m
    ⟨(coreStepQ_L_reflTrans_iff_fullBeta t m).1 hs', (normal_coreStepQ_phiQ_iff .L m).1 hn'⟩
  subst hm_eq; rfl

/-- Total canonicalizing normalizer $\Omega_L : \Delta_L^p \to \Delta_L^c$
(Definition 2, `main.tex:848`). -/
noncomputable def omegaL {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperCoreNet .L q }) :
    { q : DeltaNetQ Var // CanonicalNet .L q } :=
  Classical.choose (existsUnique_normal_L q)

/-- `omegaL q` is reachable from `q` via $\Delta L$-interactions. -/
theorem omegaL_reaches {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperCoreNet .L q }) :
    Relation.ReflTransGen (CoreStepQ .L) q.1 (omegaL q).1 :=
  (Classical.choose_spec (existsUnique_normal_L q)).1.1

/-- `omegaL q` is normal under $\Delta L$-interactions. -/
theorem omegaL_normal {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperCoreNet .L q }) :
    Relation.Normal (CoreStepQ .L) (omegaL q).1 :=
  (Classical.choose_spec (existsUnique_normal_L q)).1.2

/-- Uniqueness of `omegaL q`: any normal canonical net reachable from `q` equals `omegaL q`. -/
theorem omegaL_unique {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperCoreNet .L q })
    (q' : { q : DeltaNetQ Var // CanonicalNet .L q })
    (hr : Relation.ReflTransGen (CoreStepQ .L) q.1 q'.1)
    (hn : Relation.Normal (CoreStepQ .L) q'.1) : q' = omegaL q :=
  (Classical.choose_spec (existsUnique_normal_L q)).2 q' ⟨hr, hn⟩

/-- Idempotence of $\Omega_L$ (`main.tex:852`). -/
theorem omegaL_idempotent {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperCoreNet .L q }) :
    omegaL ⟨(omegaL q).1, canonical_imp_properCore (omegaL q).2⟩ = omegaL q :=
  (omegaL_unique ⟨(omegaL q).1, canonical_imp_properCore (omegaL q).2⟩ (omegaL q)
    Relation.ReflTransGen.refl (omegaL_normal q)).symm

/-- Definition 2 (`main.tex:848`) for $S = L$: every $t \in \Lambda_L$ $\beta$-reduces to the
normal form $\phi_L^{-1}(\Omega_L(\phi_L(t)))$. -/
theorem omegaL_def2 {Var : Type u} [HasFresh Var] (t : LambdaTerm .L Var) :
    let nf := phiInv .L (omegaL ⟨phiQ .L t, canonical_imp_properCore ⟨t, rfl⟩⟩)
    t.term ↠βᶠ nf.term ∧ BetaNormal nf.term := by
  intro nf
  set q₀ : { q : DeltaNetQ Var // ProperCoreNet .L q } :=
    ⟨phiQ .L t, canonical_imp_properCore ⟨t, rfl⟩⟩
  have hphi : phiQ .L nf = (omegaL q₀).1 := phiQ_phiInv .L (omegaL q₀)
  have hsteps : Relation.ReflTransGen (CoreStepQ .L) (phiQ .L t) (phiQ .L nf) := by
    rw [hphi]; exact omegaL_reaches q₀
  have hnorm : Relation.Normal (CoreStepQ .L) (phiQ .L nf) := by
    rw [hphi]; exact omegaL_normal q₀
  exact ⟨(coreStepQ_L_reflTrans_iff_fullBeta t nf).1 hsteps,
    (normal_coreStepQ_phiQ_iff .L nf).1 hnorm⟩

end Papers.arxiv_2505_20314
