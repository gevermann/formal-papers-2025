module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Dransfeld, Marvin Künnemann, Mirza
   Redzic, Marcus Wunderlich, "Engineering Dominating Patterns: A Fine-grained Case Study",
   arXiv:2510.12232, https://arxiv.org/abs/2510.12232. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.CoreOps.JoinNeighborhood
public import Papers.arxiv_2510_12232.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# SAT, Ladder, and ILP Encodings for Dominating $H$-Patterns

Formalizes the generic SAT and ILP baseline encodings of Section 2.2
(`ssec:baseline-approaches`, `main.tex:267-274`) of
*Engineering Dominating Patterns: A Fine-grained Case Study* (`arXiv:2510.12232`), built directly
on `Cslib.Logic.PL.CNF` and `Cslib.Logic.PL.CNF.exactlyOne`.

## Main definitions

- `literalDomPatternCNFOfList`: the literal three-group SAT encoding stated in `main.tex:270`
  (assignment, domination, and edge/non-edge contradiction clauses).
- `domPatternCNFOfList`, `domPatternCNF`: the repaired SAT encoding adding the per-host-vertex
  injectivity `≤ 1` constraint.
- `IsDomPatternILPSol`: the `0-1` Integer Linear Program formulation (`main.tex:268-270`).
- `ladderAtMostOne`: the linear-size Hölldobler–Nguyen ladder encoding for `≤ 1` constraints
  (`main.tex:272`).

## Main results

- `literalDomPatternCNF_spurious_path3_counterexample`,
  `literalDomPatternCNF_spurious_cycle4_counterexample`: concrete counterexamples on `K_2`
  showing that the literal `main.tex:270` clause list without per-host-vertex injectivity admits
  spurious satisfying assignments for `P_3` and `C_4`.
- `domPatternCNFOfList_satisfiable_iff`, `domPatternCNF_satisfiable_iff`: exact equisatisfiability
  of the repaired SAT encoding with `HasDominatingPattern G H`.
- `exists_domPatternILPSol_iff`: exact equivalence of the ILP formulation with
  `HasDominatingPattern G H`.
- `length_atMostOne_eq`: exact quadratic clause count `n * (n - 1)` of pairwise `CNF.atMostOne`
  (`main.tex:272`).
- `ladderAtMostOne_equisat`, `ladderAtMostOne_length_le`: exact equisatisfiability and linear
  clause-count bound `≤ 3 * n` of the ladder encoding (`main.tex:272`).
-/

public section

namespace Papers.arxiv_2510_12232

open SimpleGraph SimpleGraph.CoreOps Cslib.Logic.PL

section SATEncoding

variable {V W : Type*}

/-- Assignment clauses (`main.tex:270`): for every pattern vertex `p`, exactly one host vertex `v`
satisfies `x_{v,p}`. -/
def assignClauses [DecidableEq V] [DecidableEq W] (vsG : List V) (vsH : List W) :
    CNF (V × W) :=
  vsH.flatMap fun p ↦ CNF.exactlyOne (vsG.map (·, p))

/-- Domination clauses (`main.tex:270`): for every host vertex `v`, at least one pair
`(u, p) ∈ N_G[v] × V(H)` is true. -/
def dominationClauses [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (vsG : List V) (vsH : List W) : CNF (V × W) :=
  vsG.flatMap fun v ↦
    CNF.atLeastOne
      ((vsG.filter fun u ↦ decide (u = v ∨ G.Adj v u)).flatMap fun u ↦ vsH.map (u, ·))

/-- Contradicting-pair clauses (`main.tex:270`): forbids assigning `(v, p)` and `(u, q)` when
`{p, q} ∈ E(H)` and `{u, v} ∉ E(G)` or when `{p, q} ∉ E(H)` (`p ≠ q`) and `{u, v} ∈ E(G)`. -/
def adjacencyClauses [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (vsG : List V) (vsH : List W) : CNF (V × W) :=
  vsH.flatMap fun p ↦
    vsH.flatMap fun q ↦
      vsG.flatMap fun u ↦
        vsG.flatMap fun v ↦
          if (H.Adj p q ∧ ¬ G.Adj u v) ∨ (p ≠ q ∧ ¬ H.Adj p q ∧ G.Adj u v) then
            CNF.atMostOne [(v, p), (u, q)] ++ CNF.atMostOne [(u, p), (v, q)]
          else []

/-- Per-host-vertex injectivity clauses: at most one pattern vertex `p` is assigned to each host
vertex `v`. -/
def injectivityClauses [DecidableEq V] [DecidableEq W] (vsG : List V) (vsH : List W) :
    CNF (V × W) :=
  vsG.flatMap fun v ↦ CNF.atMostOne (vsH.map (v, ·))

/-- The literal three-group SAT encoding from `main.tex:270` (without per-host-vertex
injectivity). -/
def literalDomPatternCNFOfList [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (vsG : List V) (vsH : List W) : CNF (V × W) :=
  assignClauses vsG vsH ++ dominationClauses G vsG vsH ++ adjacencyClauses G H vsG vsH

/-- The repaired SAT encoding for Dominating `H`-Pattern, adding per-host-vertex injectivity
(`main.tex:270`). -/
def domPatternCNFOfList [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (vsG : List V) (vsH : List W) : CNF (V × W) :=
  literalDomPatternCNFOfList G H vsG vsH ++ injectivityClauses vsG vsH

/-- Noncomputable canonical SAT encoding over all vertices of finite graphs `G` and `H`. -/
noncomputable def domPatternCNF [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] : CNF (V × W) :=
  domPatternCNFOfList G H Finset.univ.toList Finset.univ.toList

private lemma eval_assignClauses_iff [DecidableEq V] [DecidableEq W]
    {vsG : List V} {vsH : List W} (hG : ∀ v, v ∈ vsG) (hH : ∀ p, p ∈ vsH)
    (α : V × W → Bool) :
    (assignClauses vsG vsH).eval α = true ↔
      ∀ p : W, ∃! v : V, α (v, p) = true := by
  rw [assignClauses, CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro h p
    have hp := (CNF.eval_exactlyOne α (vsG.map (·, p))).1 (h p (hH p))
    obtain ⟨⟨x, hx, hαx⟩, huniq⟩ := hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx
    refine ⟨v, hαx, fun v' hv' ↦ ?_⟩
    have heq := huniq (v', p) (List.mem_map.2 ⟨v', hG v', rfl⟩)
      (v, p) (List.mem_map.2 ⟨v, hG v, rfl⟩) hv' hαx
    exact congrArg Prod.fst heq
  · intro h p _
    obtain ⟨v, hv, huniq⟩ := h p
    refine CNF.eval_exactlyOne_map_of_iff (fun _ _ heq ↦ congrArg Prod.fst heq) (hG v) ?_
    intro u _
    exact ⟨fun hu ↦ huniq u hu, fun heq ↦ heq ▸ hv⟩

private lemma eval_dominationClauses_iff [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {vsG : List V} {vsH : List W}
    (hG : ∀ v, v ∈ vsG) (hH : ∀ p, p ∈ vsH) (α : V × W → Bool) :
    (dominationClauses G vsG vsH).eval α = true ↔
      ∀ v : V, ∃ u : V, (u = v ∨ G.Adj v u) ∧ ∃ p : W, α (u, p) = true := by
  rw [dominationClauses, CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro h v
    obtain ⟨x, hx, hαx⟩ := (CNF.eval_atLeastOne α _).1 (h v (hG v))
    obtain ⟨u, hu, hx'⟩ := List.mem_flatMap.1 hx
    obtain ⟨_, hudec⟩ := List.mem_filter.1 hu
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx'
    exact ⟨u, of_decide_eq_true hudec, p, hαx⟩
  · intro h v _
    obtain ⟨u, huv, p, hα⟩ := h v
    refine (CNF.eval_atLeastOne α _).2 ⟨(u, p), ?_, hα⟩
    refine List.mem_flatMap.2 ⟨u, List.mem_filter.2 ⟨hG u, decide_eq_true huv⟩, ?_⟩
    exact List.mem_map.2 ⟨p, hH p, rfl⟩

private lemma eval_injectivityClauses_iff [DecidableEq V] [DecidableEq W]
    {vsG : List V} {vsH : List W} (hG : ∀ v, v ∈ vsG) (hH : ∀ p, p ∈ vsH)
    (α : V × W → Bool) :
    (injectivityClauses vsG vsH).eval α = true ↔
      ∀ v : V, ∀ p q : W, α (v, p) = true → α (v, q) = true → p = q := by
  rw [injectivityClauses, CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro h v p q hp hq
    have hv := (CNF.eval_atMostOne α (vsH.map (v, ·))).1 (h v (hG v))
    have heq := hv (v, p) (List.mem_map.2 ⟨p, hH p, rfl⟩)
      (v, q) (List.mem_map.2 ⟨q, hH q, rfl⟩) hp hq
    exact congrArg Prod.snd heq
  · intro h v _
    refine (CNF.eval_atMostOne α _).2 fun x hx y hy hαx hαy ↦ ?_
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hy
    exact congrArg (v, ·) (h v p q hαx hαy)

private lemma eval_pair_atMostOne [DecidableEq V] [DecidableEq W]
    (α : V × W → Bool) (a b : V × W) (hne : a ≠ b) :
    (CNF.atMostOne [a, b]).eval α = true ↔ ¬ (α a = true ∧ α b = true) := by
  rw [CNF.eval_atMostOne]
  constructor
  · rintro h ⟨ha, hb⟩
    exact hne (h a (by simp) b (by simp) ha hb)
  · intro h x hx y hy hαx hαy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact False.elim (h ⟨hαx, hαy⟩)
    · exact False.elim (h ⟨hαy, hαx⟩)
    · rfl

private lemma eval_adjacencyClauses_iff [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {vsG : List V} {vsH : List W} (hG : ∀ v, v ∈ vsG) (hH : ∀ p, p ∈ vsH)
    (α : V × W → Bool) :
    (adjacencyClauses G H vsG vsH).eval α = true ↔
      ∀ p q : W, ∀ u v : V,
        ((H.Adj p q ∧ ¬ G.Adj u v) ∨ (p ≠ q ∧ ¬ H.Adj p q ∧ G.Adj u v)) →
        ¬ (α (v, p) = true ∧ α (u, q) = true) := by
  rw [adjacencyClauses]
  simp only [CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro h p q u v hcond
    have hpq : p ≠ q := by
      rcases hcond with ⟨hadj, _⟩ | ⟨hne, _⟩
      · exact hadj.ne
      · exact hne
    have hcell := h p (hH p) q (hH q) u (hG u) v (hG v)
    simp only [hcond, ite_true, CNF.eval_append, Bool.and_eq_true] at hcell
    have hne : (v, p) ≠ (u, q) := fun heq ↦ hpq (congrArg Prod.snd heq)
    exact (eval_pair_atMostOne α (v, p) (u, q) hne).1 hcell.1
  · intro h p _ q _ u _ v _
    split_ifs with hcond
    · have hpq : p ≠ q := by
        rcases hcond with ⟨hadj, _⟩ | ⟨hne, _⟩
        · exact hadj.ne
        · exact hne
      have hcond' : (H.Adj p q ∧ ¬ G.Adj v u) ∨ (p ≠ q ∧ ¬ H.Adj p q ∧ G.Adj v u) := by
        simpa [SimpleGraph.adj_comm] using hcond
      rw [CNF.eval_append, Bool.and_eq_true]
      refine ⟨(eval_pair_atMostOne α (v, p) (u, q) (fun heq ↦ hpq (congrArg Prod.snd heq))).2
        (h p q u v hcond),
        (eval_pair_atMostOne α (u, p) (v, q) (fun heq ↦ hpq (congrArg Prod.snd heq))).2
        (h p q v u hcond')⟩
    · simp

/-- **Formalization Note Counterexample (`main.tex:270`, `P_3` on `K_2`)**: the literal three-group
SAT formulation of `main.tex:270` (without per-host-vertex injectivity `≤ 1` clauses) is
satisfiable for host graph `K_2` and pattern `P_3`, even though `K_2` has no dominating `P_3`
pattern. -/
theorem literalDomPatternCNF_spurious_path3_counterexample :
    (literalDomPatternCNFOfList (⊤ : SimpleGraph (Fin 2)) (pathPattern 3)
      (List.finRange 2) (List.finRange 3)).Satisfiable ∧
    ¬ HasDominatingPattern (⊤ : SimpleGraph (Fin 2)) (pathPattern 3) := by
  constructor
  · let α : Fin 2 × Fin 3 → Bool := fun vp ↦
      decide ((vp.2 = 0 ∧ vp.1 = 0) ∨ (vp.2 = 1 ∧ vp.1 = 1) ∨ (vp.2 = 2 ∧ vp.1 = 0))
    refine ⟨α, ?_⟩
    rw [literalDomPatternCNFOfList, CNF.eval_append, CNF.eval_append,
      Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [eval_assignClauses_iff List.mem_finRange List.mem_finRange]
      intro p
      fin_cases p
      · exact ⟨0, by decide, fun v hv ↦ by fin_cases v <;> simp_all [α]⟩
      · exact ⟨1, by decide, fun v hv ↦ by fin_cases v <;> simp_all [α]⟩
      · exact ⟨0, by decide, fun v hv ↦ by fin_cases v <;> simp_all [α]⟩
    · rw [eval_dominationClauses_iff List.mem_finRange List.mem_finRange]
      intro v
      fin_cases v
      · exact ⟨0, Or.inl rfl, 0, by decide⟩
      · exact ⟨1, Or.inl rfl, 1, by decide⟩
    · rw [eval_adjacencyClauses_iff List.mem_finRange List.mem_finRange]
      intro p q u v hcond ⟨hvp, huq⟩
      fin_cases p <;> fin_cases q <;> fin_cases u <;> fin_cases v <;>
        simp [α, SimpleGraph.pathGraph_adj] at hcond hvp huq
  · intro hhas
    obtain ⟨σ, -⟩ := hasDominatingPattern_iff_exists_emb.1 hhas
    have hle := Fintype.card_le_of_injective σ σ.injective
    simp at hle

/-- **Formalization Note Counterexample (`main.tex:270`, `C_4` on `K_2`)**: the literal three-group
SAT formulation of `main.tex:270` is also satisfiable for host graph `K_2` and pattern `C_4`,
even though `K_2` has no dominating `C_4` pattern. -/
theorem literalDomPatternCNF_spurious_cycle4_counterexample :
    (literalDomPatternCNFOfList (⊤ : SimpleGraph (Fin 2)) (cyclePattern 4)
      (List.finRange 2) (List.finRange 4)).Satisfiable ∧
    ¬ HasDominatingPattern (⊤ : SimpleGraph (Fin 2)) (cyclePattern 4) := by
  constructor
  · let α : Fin 2 × Fin 4 → Bool := fun vp ↦
      decide (vp.1.val = vp.2.val % 2)
    refine ⟨α, ?_⟩
    rw [literalDomPatternCNFOfList, CNF.eval_append, CNF.eval_append,
      Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [eval_assignClauses_iff List.mem_finRange List.mem_finRange]
      intro p
      fin_cases p
      · exact ⟨0, by decide, fun v hv ↦ by fin_cases v <;> simp_all [α]⟩
      · exact ⟨1, by decide, fun v hv ↦ by fin_cases v <;> simp_all [α]⟩
      · exact ⟨0, by decide, fun v hv ↦ by fin_cases v <;> simp_all [α]⟩
      · exact ⟨1, by decide, fun v hv ↦ by fin_cases v <;> simp_all [α]⟩
    · rw [eval_dominationClauses_iff List.mem_finRange List.mem_finRange]
      intro v
      fin_cases v
      · exact ⟨0, Or.inl rfl, 0, by decide⟩
      · exact ⟨1, Or.inl rfl, 1, by decide⟩
    · rw [eval_adjacencyClauses_iff List.mem_finRange List.mem_finRange]
      intro p q u v hcond ⟨hvp, huq⟩
      fin_cases p <;> fin_cases q <;> fin_cases u <;> fin_cases v <;>
        (simp only [α, SimpleGraph.cycleGraph_adj', SimpleGraph.top_adj,
          decide_eq_true_eq] at hcond hvp huq; revert hcond hvp huq; decide)
  · intro hhas
    obtain ⟨σ, -⟩ := hasDominatingPattern_iff_exists_emb.1 hhas
    have hle := Fintype.card_le_of_injective σ σ.injective
    simp at hle

/-- **SAT Encoding Correctness (`main.tex:270`, repaired with per-host-vertex injectivity)**:
`domPatternCNFOfList G H vsG vsH` is satisfiable iff `G` has a dominating `H`-pattern. -/
theorem domPatternCNFOfList_satisfiable_iff [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {vsG : List V} {vsH : List W} (hG : ∀ v, v ∈ vsG) (hH : ∀ p, p ∈ vsH) :
    (domPatternCNFOfList G H vsG vsH).Satisfiable ↔ HasDominatingPattern G H := by
  rw [hasDominatingPattern_iff_exists_emb]
  constructor
  · rintro ⟨α, hα⟩
    rw [domPatternCNFOfList, literalDomPatternCNFOfList, CNF.eval_append, CNF.eval_append,
      CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hα
    obtain ⟨⟨⟨hassign, hdom⟩, hadj⟩, hinj⟩ := hα
    rw [eval_assignClauses_iff hG hH] at hassign
    rw [eval_dominationClauses_iff hG hH] at hdom
    rw [eval_adjacencyClauses_iff hG hH] at hadj
    rw [eval_injectivityClauses_iff hG hH] at hinj
    let f : W → V := fun p ↦ Classical.choose (hassign p)
    have hf_true : ∀ p : W, α (f p, p) = true := fun p ↦ (Classical.choose_spec (hassign p)).1
    have hf_eq : ∀ {v : V} {p : W}, α (v, p) = true → v = f p := fun {v p} hv ↦
      (Classical.choose_spec (hassign p)).2 v hv
    have hf_inj : Function.Injective f := fun p q heq ↦
      hinj (f q) p q (heq ▸ hf_true p) (hf_true q)
    let σ : H ↪g G :=
      { toFun := f
        inj' := hf_inj
        map_rel_iff' := fun {p q} ↦ by
          constructor
          · intro hg
            by_contra hh
            have hpq : p ≠ q := fun heq ↦ by subst heq; exact G.loopless.irrefl _ hg
            exact hadj p q (f q) (f p) (Or.inr ⟨hpq, hh, hg.symm⟩) ⟨hf_true p, hf_true q⟩
          · intro hh
            by_contra hg
            exact hadj p q (f q) (f p) (Or.inl ⟨hh, fun h ↦ hg h.symm⟩) ⟨hf_true p, hf_true q⟩ }
    refine ⟨σ, isDominatingPatternEmb_iff.2 (SimpleGraph.isDominatingSet_iff.2 fun v ↦ ?_)⟩
    obtain ⟨u, huv, p, hαup⟩ := hdom v
    have hfp : f p = u := (hf_eq hαup).symm
    rcases huv with rfl | hg
    · exact Or.inl ⟨p, hfp⟩
    · exact Or.inr ⟨u, ⟨p, hfp⟩, hg⟩
  · rintro ⟨σ, hσ⟩
    let α : V × W → Bool := fun vp ↦ decide (σ vp.2 = vp.1)
    refine ⟨α, ?_⟩
    rw [domPatternCNFOfList, literalDomPatternCNFOfList, CNF.eval_append, CNF.eval_append,
      CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [eval_assignClauses_iff hG hH]
      intro p
      exact ⟨σ p, by simp [α], fun v hv ↦ by simp only [α, decide_eq_true_eq] at hv; exact hv.symm⟩
    · rw [eval_dominationClauses_iff hG hH]
      intro v
      rcases SimpleGraph.isDominatingSet_iff.1 (isDominatingPatternEmb_iff.1 hσ) v with
        ⟨p, hp⟩ | ⟨u, ⟨p, hp⟩, hg⟩
      · exact ⟨v, Or.inl rfl, p, by simp [α, hp]⟩
      · exact ⟨u, Or.inr hg, p, by simp [α, hp]⟩
    · rw [eval_adjacencyClauses_iff hG hH]
      intro p q u v hcond ⟨hvp, huq⟩
      simp only [α, decide_eq_true_eq] at hvp huq
      rcases hcond with ⟨hh, hng⟩ | ⟨_, hnh, hg⟩
      · exact hng (huq ▸ hvp ▸ (σ.map_rel_iff.2 hh.symm))
      · exact hnh (σ.map_rel_iff.1 (huq.symm ▸ hvp.symm ▸ hg.symm))
    · rw [eval_injectivityClauses_iff hG hH]
      intro v p q hp hq
      simp only [α, decide_eq_true_eq] at hp hq
      exact σ.injective (hp.trans hq.symm)

/-- Canonical finite-graph SAT encoding equivalence (`main.tex:270`). -/
theorem domPatternCNF_satisfiable_iff [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (domPatternCNF G H).Satisfiable ↔ HasDominatingPattern G H :=
  domPatternCNFOfList_satisfiable_iff
    (fun v ↦ Finset.mem_toList.2 (Finset.mem_univ v))
    (fun p ↦ Finset.mem_toList.2 (Finset.mem_univ p))

end SATEncoding

section ILPEncoding

variable {V W : Type*}

/-- Feasibility predicate for the `0-1` Integer Linear Program formulation of Dominating `H`-Pattern
(`main.tex:268-270`, including per-host-vertex injectivity). -/
def IsDomPatternILPSol [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    (x : V × W → ℕ) : Prop :=
  (∀ v p, x (v, p) ≤ 1) ∧
  (∀ p : W, ∑ v : V, x (v, p) = 1) ∧
  (∀ v : V, 1 ≤ ∑ u ∈ closedNeighborFinsetOf G v, ∑ p : W, x (u, p)) ∧
  (∀ p q : W, ∀ u v : V, H.Adj p q → ¬ G.Adj u v → x (v, p) + x (u, q) ≤ 1) ∧
  (∀ p q : W, ∀ u v : V, p ≠ q → ¬ H.Adj p q → G.Adj u v → x (v, p) + x (u, q) ≤ 1) ∧
  (∀ v : V, ∑ p : W, x (v, p) ≤ 1)

/-- **ILP Encoding Correctness (`main.tex:268-270`)**: the `0-1` ILP is feasible iff `G` has a
dominating `H`-pattern. -/
theorem exists_domPatternILPSol_iff [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) :
    (∃ x : V × W → ℕ, IsDomPatternILPSol G H x) ↔ HasDominatingPattern G H := by
  classical
  rw [hasDominatingPattern_iff_exists_emb]
  constructor
  · rintro ⟨x, hbin, hrow, hdom, hedge, hnonedge, hinj⟩
    have hex : ∀ p : W, ∃ v : V, x (v, p) = 1 := by
      intro p
      by_contra hnone
      push Not at hnone
      have hzero : ∀ v : V, x (v, p) = 0 := fun v ↦ by
        have hle := hbin v p
        have hne := hnone v
        omega
      have hsum := hrow p
      simp [hzero] at hsum
    let f : W → V := fun p ↦ Classical.choose (hex p)
    have hf1 : ∀ p : W, x (f p, p) = 1 := fun p ↦ Classical.choose_spec (hex p)
    have hf_uniq : ∀ {v : V} {p : W}, x (v, p) = 1 → v = f p := by
      intro v p hv
      by_contra hne
      have hsum : x (v, p) + x (f p, p) ≤ ∑ u : V, x (u, p) := by
        have hpair : ({v, f p} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := fun u ↦ x (u, p)) hpair
        rwa [Finset.sum_pair hne] at hle
      rw [hv, hf1 p, hrow p] at hsum
      omega
    have hf_inj : Function.Injective f := by
      intro p q heq
      by_contra hne
      have hsum : x (f q, p) + x (f q, q) ≤ ∑ r : W, x (f q, r) := by
        have hpair : ({p, q} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := fun r ↦ x (f q, r)) hpair
        rwa [Finset.sum_pair hne] at hle
      have h1 : x (f q, p) = 1 := heq ▸ hf1 p
      have h2 : x (f q, q) = 1 := hf1 q
      have hle := hinj (f q)
      omega
    let σ : H ↪g G :=
      { toFun := f
        inj' := hf_inj
        map_rel_iff' := fun {p q} ↦ by
          constructor
          · intro hg
            by_contra hh
            have hpq : p ≠ q := fun h ↦ by subst h; exact G.loopless.irrefl _ hg
            have hle := hnonedge p q (f q) (f p) hpq hh hg.symm
            rw [hf1 p, hf1 q] at hle
            omega
          · intro hh
            by_contra hg
            have hle := hedge p q (f q) (f p) hh (fun h ↦ hg h.symm)
            rw [hf1 p, hf1 q] at hle
            omega }
    refine ⟨σ, isDominatingPatternEmb_iff.2 (SimpleGraph.isDominatingSet_iff.2 fun v ↦ ?_)⟩
    have hpos : 0 < ∑ u ∈ closedNeighborFinsetOf G v, ∑ p : W, x (u, p) := by
      have := hdom v
      omega
    obtain ⟨u, huN, hupos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    obtain ⟨p, _, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hupos
    have hxp1 : x (u, p) = 1 := by
      have := hbin u p
      omega
    have hfp : f p = u := (hf_uniq hxp1).symm
    rcases (mem_closedNeighborFinsetOf G v u).1 huN with rfl | hg
    · exact Or.inl ⟨p, hfp⟩
    · exact Or.inr ⟨u, ⟨p, hfp⟩, hg⟩
  · rintro ⟨σ, hσ⟩
    let x : V × W → ℕ := fun vp ↦ if σ vp.2 = vp.1 then 1 else 0
    refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v p
      dsimp [x]
      split_ifs <;> omega
    · intro p
      simp [x]
    · intro v
      rcases SimpleGraph.isDominatingSet_iff.1 (isDominatingPatternEmb_iff.1 hσ) v with
        ⟨p, hp⟩ | ⟨u, ⟨p, hp⟩, hg⟩
      · have hmem : v ∈ closedNeighborFinsetOf G v :=
          (mem_closedNeighborFinsetOf G v v).2 (Or.inl rfl)
        have h1 : x (v, p) ≤ ∑ q : W, x (v, q) :=
          Finset.single_le_sum (f := fun q ↦ x (v, q)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
        have h2 : ∑ q : W, x (v, q) ≤ ∑ u ∈ closedNeighborFinsetOf G v, ∑ q : W, x (u, q) :=
          Finset.single_le_sum (f := fun u ↦ ∑ q : W, x (u, q))
            (fun _ _ ↦ Nat.zero_le _) hmem
        have hxv : x (v, p) = 1 := by simp [x, hp]
        omega
      · have hmem : u ∈ closedNeighborFinsetOf G v :=
          (mem_closedNeighborFinsetOf G v u).2 (Or.inr hg)
        have h1 : x (u, p) ≤ ∑ q : W, x (u, q) :=
          Finset.single_le_sum (f := fun q ↦ x (u, q)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
        have h2 : ∑ q : W, x (u, q) ≤ ∑ w ∈ closedNeighborFinsetOf G v, ∑ q : W, x (w, q) :=
          Finset.single_le_sum (f := fun w ↦ ∑ q : W, x (w, q))
            (fun _ _ ↦ Nat.zero_le _) hmem
        have hxu : x (u, p) = 1 := by simp [x, hp]
        omega
    · intro p q u v hh hng
      dsimp [x]
      split_ifs with h1 h2
      · exact False.elim (hng (h2 ▸ h1 ▸ (σ.map_rel_iff.2 hh.symm)))
      · omega
      · omega
      · omega
    · intro p q u v _ hnh hg
      dsimp [x]
      split_ifs with h1 h2
      · exact False.elim (hnh (σ.map_rel_iff.1 (h2.symm ▸ h1.symm ▸ hg.symm)))
      · omega
      · omega
      · omega
    · intro v
      by_cases hex : ∃ p : W, σ p = v
      · obtain ⟨p, hp⟩ := hex
        have hsum : ∑ q : W, x (v, q) = x (v, p) := by
          refine Finset.sum_eq_single p ?_ (fun h ↦ False.elim (h (Finset.mem_univ p)))
          intro q _ hqp
          dsimp [x]
          have hne : σ q ≠ v := fun h ↦ hqp (σ.injective (h.trans hp.symm))
          simp [hne]
        rw [hsum]
        dsimp [x]
        simp [hp]
      · have hzero : ∀ q : W, x (v, q) = 0 := fun q ↦ by
          dsimp [x]
          have hne : σ q ≠ v := fun h ↦ hex ⟨q, h⟩
          simp [hne]
        simp [hzero]

end ILPEncoding

section LadderEncoding

variable {α : Type*}

private lemma length_filter_ne_of_nodup [DecidableEq α] {l : List α} (hnd : l.Nodup) {x : α}
    (hx : x ∈ l) : (l.filter (· ≠ x)).length = l.length - 1 := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    by_cases hax : a = x
    · subst hax
      have hfilt : rest.filter (· ≠ a) = rest := by
        rw [List.filter_eq_self]
        intro y hy
        simp only [decide_eq_true_eq]
        exact fun h ↦ hnd.1 (h ▸ hy)
      have ha_dec : decide (a ≠ a) = false := by simp
      rw [ha_dec]
      simp only [Bool.false_eq_true, ↓reduceIte, hfilt, List.length_cons, Nat.add_sub_cancel]
    · have hxrest : x ∈ rest := (List.mem_cons.1 hx).resolve_left (Ne.symm hax)
      have hlen := ih hnd.2 hxrest
      have hpos : 0 < rest.length := List.length_pos_of_mem hxrest
      have ha_dec : decide (a ≠ x) = true := decide_eq_true hax
      rw [ha_dec]
      simp only [↓reduceIte, List.length_cons, hlen]
      omega

private lemma sum_map_const_nat (l : List α) (c : ℕ) :
    (l.map (fun _ ↦ c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ rest ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Exact quadratic clause count `n * (n - 1)` of the pairwise `≤ 1` encoding `CNF.atMostOne` on
a duplicate-free list of length `n` (`main.tex:272`). -/
theorem length_atMostOne_eq [DecidableEq α] {vs : List α} (hnd : vs.Nodup) :
    (CNF.atMostOne vs).length = vs.length * (vs.length - 1) := by
  rw [CNF.atMostOne, List.length_flatMap]
  have hmap : vs.map (fun x ↦ ((vs.filter (· ≠ x)).map fun y ↦ [(x, false), (y, false)]).length) =
      vs.map (fun _ ↦ vs.length - 1) := by
    refine List.map_congr_left fun x hx ↦ ?_
    rw [List.length_map, length_filter_ne_of_nodup hnd hx]
  rw [hmap, sum_map_const_nat]

/-- Ladder-validity clauses `y_i → y_{i+1}` for `0 ≤ i < n - 2` (`main.tex:272`). -/
def ladderValidityClauses (n : ℕ) : CNF (α ⊕ Fin (n - 1)) :=
  (List.finRange (n - 2)).map fun i ↦
    [(Sum.inr ⟨i.val, by omega⟩, false), (Sum.inr ⟨i.val + 1, by omega⟩, true)]

/-- Forward channelling clauses `x_i → y_i` for `0 ≤ i < n - 1` (`main.tex:272`). -/
def ladderForwardClauses (vs : List α) : CNF (α ⊕ Fin (vs.length - 1)) :=
  (List.finRange (vs.length - 1)).map fun i ↦
    [(Sum.inl (vs.get ⟨i.val, by omega⟩), false), (Sum.inr i, true)]

/-- Backward channelling clauses `x_{i+1} → ¬ y_i` for `0 ≤ i < n - 1` (`main.tex:272`). -/
def ladderBackwardClauses (vs : List α) : CNF (α ⊕ Fin (vs.length - 1)) :=
  (List.finRange (vs.length - 1)).map fun i ↦
    [(Sum.inl (vs.get ⟨i.val + 1, by omega⟩), false), (Sum.inr i, false)]

/-- The Hölldobler–Nguyen **ladder encoding** of an at-most-one (`≤ 1`) constraint over `vs`
using `vs.length - 1` auxiliary ladder variables (`main.tex:272`). -/
def ladderAtMostOne (vs : List α) : CNF (α ⊕ Fin (vs.length - 1)) :=
  ladderValidityClauses vs.length ++ ladderForwardClauses vs ++ ladderBackwardClauses vs

/-- Exact clause count of `ladderAtMostOne vs`: `(n - 2) + 2 * (n - 1)`, which is linear in `n`
(`main.tex:272`). -/
theorem ladderAtMostOne_length (vs : List α) :
    (ladderAtMostOne vs).length = (vs.length - 2) + (vs.length - 1) + (vs.length - 1) := by
  simp only [ladderAtMostOne, ladderValidityClauses, ladderForwardClauses, ladderBackwardClauses,
    List.length_append, List.length_map, List.length_finRange]

/-- Linear upper bound `(ladderAtMostOne vs).length ≤ 3 * vs.length` (`main.tex:272`). -/
theorem ladderAtMostOne_length_le (vs : List α) :
    (ladderAtMostOne vs).length ≤ 3 * vs.length := by
  rw [ladderAtMostOne_length]
  omega

private lemma eval_ladderValidity_iff {n : ℕ} (σ : α → Bool) (aux : Fin (n - 1) → Bool) :
    (ladderValidityClauses (α := α) n).eval (Sum.elim σ aux) = true ↔
      ∀ i : Fin (n - 2), aux ⟨i.val, by omega⟩ = true → aux ⟨i.val + 1, by omega⟩ = true := by
  rw [ladderValidityClauses, CNF.eval_map_eq_true_iff]
  constructor
  · intro h i hi
    have hc := (Clause.eval_eq_true_iff _ _).1 (h i (List.mem_finRange i))
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      Sum.elim_inr] at hc
    rcases hc with hfalse | htrue
    · rw [hi] at hfalse
      cases hfalse
    · exact htrue
  · intro h i _
    rw [Clause.eval_eq_true_iff]
    by_cases hi : aux ⟨i.val, by omega⟩ = true
    · exact ⟨(Sum.inr ⟨i.val + 1, by omega⟩, true), by simp, h i hi⟩
    · have hfalse : aux ⟨i.val, by omega⟩ = false := Bool.eq_false_iff.2 hi
      exact ⟨(Sum.inr ⟨i.val, by omega⟩, false), by simp, hfalse⟩

private lemma ladder_mono {n : ℕ} {aux : Fin (n - 1) → Bool}
    (hval : ∀ i : Fin (n - 2), aux ⟨i.val, by omega⟩ = true → aux ⟨i.val + 1, by omega⟩ = true)
    {a b : ℕ} (hab : a ≤ b) (hb : b < n - 1) (ha : aux ⟨a, by omega⟩ = true) :
    aux ⟨b, hb⟩ = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact ha
  | succ k ih =>
    have hk : a + k < n - 1 := by omega
    have hprev := ih (by omega) hk ha
    exact hval ⟨a + k, by omega⟩ hprev

/-- **Ladder Encoding Equisatisfiability (`main.tex:272`)**: for any duplicate-free variable list
`vs` and assignment `σ`, `σ` extends to a satisfying assignment of `ladderAtMostOne vs` iff `σ`
satisfies the pairwise `CNF.atMostOne vs` constraint. -/
theorem ladderAtMostOne_equisat [DecidableEq α] {vs : List α} (hnd : vs.Nodup) (σ : α → Bool) :
    (∃ aux : Fin (vs.length - 1) → Bool,
      (ladderAtMostOne vs).eval (Sum.elim σ aux) = true) ↔
    (CNF.atMostOne vs).eval σ = true := by
  rw [CNF.eval_atMostOne]
  constructor
  · rintro ⟨aux, hsat⟩ x hx y hy hσx hσy
    rw [ladderAtMostOne, CNF.eval_append, CNF.eval_append, Bool.and_eq_true,
      Bool.and_eq_true] at hsat
    obtain ⟨⟨hval, hfwd⟩, hbwd⟩ := hsat
    rw [eval_ladderValidity_iff] at hval
    obtain ⟨ix, rfl⟩ := List.mem_iff_get.1 hx
    obtain ⟨iy, rfl⟩ := List.mem_iff_get.1 hy
    by_contra hne
    have hne_val : ix.val ≠ iy.val := fun h ↦ hne (congrArg vs.get (Fin.ext h))
    suffices hlt_contra : ∀ a b : Fin vs.length, a.val < b.val →
        σ (vs.get a) = true → σ (vs.get b) = true → False by
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hlt_contra ix iy hlt hσx hσy
      · exact hlt_contra iy ix hgt hσy hσx
    intro a b hab hσa hσb
    have hfa : aux ⟨a.val, by omega⟩ = true := by
      rw [ladderForwardClauses, CNF.eval_map_eq_true_iff] at hfwd
      have hc := (Clause.eval_eq_true_iff _ _).1
        (hfwd ⟨a.val, by omega⟩ (List.mem_finRange _))
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        Sum.elim_inl, Sum.elim_inr] at hc
      rcases hc with hfalse | htrue
      · have heq : (⟨a.val, by omega⟩ : Fin vs.length) = a := Fin.ext rfl
        rw [heq, hσa] at hfalse
        cases hfalse
      · exact htrue
    have hbb : aux ⟨b.val - 1, by omega⟩ = false := by
      rw [ladderBackwardClauses, CNF.eval_map_eq_true_iff] at hbwd
      have hc := (Clause.eval_eq_true_iff _ _).1
        (hbwd ⟨b.val - 1, by omega⟩ (List.mem_finRange _))
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        Sum.elim_inl, Sum.elim_inr] at hc
      rcases hc with hfalse | htrue
      · have heq : (⟨b.val - 1 + 1, by omega⟩ : Fin vs.length) = b := Fin.ext (by dsimp; omega)
        rw [heq, hσb] at hfalse
        cases hfalse
      · exact htrue
    have hmono := ladder_mono hval (a := a.val) (b := b.val - 1) (by omega) (by omega) hfa
    rw [hbb] at hmono
    cases hmono
  · intro hamo
    by_cases hex : ∃ k : Fin vs.length, σ (vs.get k) = true
    · obtain ⟨k, hk⟩ := hex
      let aux : Fin (vs.length - 1) → Bool := fun i ↦ decide (k.val ≤ i.val)
      refine ⟨aux, ?_⟩
      rw [ladderAtMostOne, CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [eval_ladderValidity_iff]
        intro i hi
        simp only [aux, decide_eq_true_eq] at hi ⊢
        omega
      · rw [ladderForwardClauses, CNF.eval_map_eq_true_iff]
        intro i _
        rw [Clause.eval_eq_true_iff]
        by_cases hσi : σ (vs.get ⟨i.val, by omega⟩) = true
        · have heq : vs.get ⟨i.val, by omega⟩ = vs.get k :=
            hamo _ (List.get_mem _ _) _ (List.get_mem _ _) hσi hk
          have hik : i.val = k.val := congrArg Fin.val (hnd.get_inj_iff.1 heq)
          exact ⟨(Sum.inr i, true), by simp, by simp [aux, hik]⟩
        · exact ⟨(Sum.inl (vs.get ⟨i.val, by omega⟩), false), by simp, Bool.eq_false_iff.2 hσi⟩
      · rw [ladderBackwardClauses, CNF.eval_map_eq_true_iff]
        intro i _
        rw [Clause.eval_eq_true_iff]
        by_cases hσi : σ (vs.get ⟨i.val + 1, by omega⟩) = true
        · have heq : vs.get ⟨i.val + 1, by omega⟩ = vs.get k :=
            hamo _ (List.get_mem _ _) _ (List.get_mem _ _) hσi hk
          have hik : i.val + 1 = k.val := congrArg Fin.val (hnd.get_inj_iff.1 heq)
          exact ⟨(Sum.inr i, false), by simp, by simp [aux]; omega⟩
        · exact ⟨(Sum.inl (vs.get ⟨i.val + 1, by omega⟩), false), by simp,
            Bool.eq_false_iff.2 hσi⟩
    · push Not at hex
      let aux : Fin (vs.length - 1) → Bool := fun _ ↦ false
      refine ⟨aux, ?_⟩
      rw [ladderAtMostOne, CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [eval_ladderValidity_iff]
        intro i hi
        cases hi
      · rw [ladderForwardClauses, CNF.eval_map_eq_true_iff]
        intro i _
        rw [Clause.eval_eq_true_iff]
        exact ⟨(Sum.inl (vs.get ⟨i.val, by omega⟩), false), by simp,
          Bool.eq_false_iff.2 (hex ⟨i.val, by omega⟩)⟩
      · rw [ladderBackwardClauses, CNF.eval_map_eq_true_iff]
        intro i _
        rw [Clause.eval_eq_true_iff]
        exact ⟨(Sum.inl (vs.get ⟨i.val + 1, by omega⟩), false), by simp,
          Bool.eq_false_iff.2 (hex ⟨i.val + 1, by omega⟩)⟩

end LadderEncoding

end Papers.arxiv_2510_12232
