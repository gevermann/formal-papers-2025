module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01733.Encoding

import Mathlib.Tactic.Basic

/-!
# PSPACE-Hardness of Quantified Model Checking and UEG Reduction (Section 3.2)

This module formalizes the hardness side of Section 3.2 of Liang and Wáng (`arXiv:2504.01733`):
* Undirected Edge Geography (`UEG`, `UEGWins`, `encUEG`),
* Induced model `M_G` (`main.tex:1039`) and induced formula `φ_G` (Definition `def:indf`,
  `main.tex:1084`),
* Lemma (`main.tex:1163`): Player I wins UEG on `(G, d)` iff `M_G, d ⊨ φ_G`,
* Corollary `lem:red-gg2cua` (`main.tex:1260`): `UEG ≤_p ModelChecking LangMask.LBoxPlus`,
* Remark `rem:red` (`main.tex:1264`): analogous polynomial-time reductions to `L_{\Box}` and
  `L_{\boxminus}`,
* Unconditional `PSPACEHard encMCInstance (ModelChecking m)` for every mask `m` containing at
  least one quantifier (`⊞`, `⊟`, or `□`), proved via a direct polynomial-time reduction from
  `TQBFCNF`.
-/

public section

namespace Papers.arxiv_2504_01733

open Turing.MultiTapeTM

/-! ### Undirected Edge Geography (UEG) -/

/-- A finite nonempty undirected graph `G = (D, R)` with vertices `0, ..., numVerts`
(`|D| = numVerts + 1 ≥ 1`) and undirected edges represented as pairs `{u, v}` with `u < v`. -/
@[ext]
structure UEGInstance where
  /-- One less than the number of vertices (`|D| = numVerts + 1`). -/
  numVerts : ℕ
  /-- Undirected edges `(u, v)`; normalized to `min u v < max u v` and `< numVerts + 1`. -/
  edges : List (ℕ × ℕ)
  /-- Starting root vertex `d`. -/
  root : ℕ
  deriving DecidableEq, Repr, Inhabited

namespace UEGInstance

/-- Canonical unordered edge representation `(min u v, max u v)`. -/
@[expose] def normEdge (e : ℕ × ℕ) : ℕ × ℕ :=
  if e.1 ≤ e.2 then (e.1, e.2) else (e.2, e.1)

theorem normEdge_symm (u v : ℕ) : normEdge (u, v) = normEdge (v, u) := by
  unfold normEdge
  by_cases h : u ≤ v
  · by_cases h' : v ≤ u
    · have : u = v := le_antisymm h h'
      subst this; simp
    · simp [h, h']
  · have h' : v ≤ u := by omega
    simp [h, h']

/-- Whether `{u, v}` is a valid irreflexive undirected edge of `G`. -/
@[expose] def hasEdge (G : UEGInstance) (u v : ℕ) : Bool :=
  decide (u ≠ v) && decide (u < G.numVerts + 1) && decide (v < G.numVerts + 1) &&
    G.edges.any fun e => normEdge e == normEdge (u, v)

theorem hasEdge_symm (G : UEGInstance) (u v : ℕ) : G.hasEdge u v = G.hasEdge v u := by
  unfold hasEdge
  simp only [normEdge_symm u v]
  by_cases h1 : u = v
  · subst h1; simp
  · have h2 : v ≠ u := Ne.symm h1
    simp only [h1, h2, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    cases decide (u < G.numVerts + 1) <;> cases decide (v < G.numVerts + 1) <;> simp

theorem hasEdge_irrefl (G : UEGInstance) (u : ℕ) : G.hasEdge u u = false := by
  simp [hasEdge]

/-- Polynomial-time deduplication of edge pairs via `foldl`. -/
@[expose] def dedupPairs (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (l.foldl (fun acc x => if acc.elem x then acc else x :: acc) []).reverse

theorem mem_dedupPairs_iff (l : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    e ∈ dedupPairs l ↔ e ∈ l := by
  have hgen : ∀ (l acc : List (ℕ × ℕ)),
      e ∈ l.foldl (fun a x => if a.elem x then a else x :: a) acc ↔ e ∈ acc ∨ e ∈ l := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih]
      by_cases hx : x ∈ acc
      · simp only [List.elem_eq_mem, hx, decide_true, ↓reduceIte, List.mem_cons]
        exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr (Or.inr h')),
          fun h => h.elim Or.inl (fun h' => h'.elim (fun heq => Or.inl (heq ▸ hx)) Or.inr)⟩
      · simp only [List.elem_eq_mem, hx, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons]
        tauto
  simpa [dedupPairs] using hgen l []

/-- Canonical deduplicated list of valid undirected edges of `G` (each as `(u, v)` with `u < v`). -/
@[expose] def validEdges (G : UEGInstance) : List (ℕ × ℕ) :=
  dedupPairs ((G.edges.map normEdge).filter fun e =>
    decide (e.1 < e.2) && decide (e.2 < G.numVerts + 1))

theorem mem_validEdges_iff (G : UEGInstance) (u v : ℕ) :
    normEdge (u, v) ∈ G.validEdges ↔ G.hasEdge u v = true := by
  unfold validEdges hasEdge
  simp only [mem_dedupPairs_iff, List.mem_filter, List.mem_map, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨e, he, hEq⟩, hlt, hbd⟩
    unfold normEdge at hlt hbd
    split_ifs at hlt hbd
    · refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, e, he, hEq⟩
    · refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, e, he, hEq⟩
  · rintro ⟨⟨⟨hne, hu⟩, hv⟩, e, he, hEq⟩
    refine ⟨⟨e, he, hEq⟩, ?_, ?_⟩
    · unfold normEdge; split_ifs <;> omega
    · unfold normEdge; split_ifs <;> omega

/-- Pair encoding of an edge `(u, v)` (`u < v`) as a unique skill `s_{\{u, v\}} = (u, v)` via
Cantor-like pairing `(numVerts + 1) * min u v + max u v + 1`. -/
@[expose] def edgeSkill (numVerts u v : ℕ) : ℕ :=
  let e := normEdge (u, v)
  (numVerts + 1) * e.1 + e.2 + 1

theorem edgeSkill_symm (numVerts u v : ℕ) :
    edgeSkill numVerts u v = edgeSkill numVerts v u := by
  simp [edgeSkill, normEdge_symm]

theorem edgeSkill_normEdge (numVerts u v : ℕ) :
    edgeSkill numVerts (normEdge (u, v)).1 (normEdge (u, v)).2 = edgeSkill numVerts u v := by
  unfold edgeSkill normEdge
  split_ifs <;> simp_all; omega

theorem edgeSkill_inj {N u₁ v₁ u₂ v₂ : ℕ}
    (hu₁ : u₁ < N + 1) (hv₁ : v₁ < N + 1) (hu₂ : u₂ < N + 1) (hv₂ : v₂ < N + 1)
    (h : edgeSkill N u₁ v₁ = edgeSkill N u₂ v₂) :
    normEdge (u₁, v₁) = normEdge (u₂, v₂) := by
  unfold edgeSkill at h
  dsimp only at h
  have h1 : (normEdge (u₁, v₁)).2 < N + 1 := by unfold normEdge; split_ifs <;> omega
  have h2 : (normEdge (u₂, v₂)).2 < N + 1 := by unfold normEdge; split_ifs <;> omega
  have hmul : (N + 1) * (normEdge (u₁, v₁)).1 + (normEdge (u₁, v₁)).2 =
      (N + 1) * (normEdge (u₂, v₂)).1 + (normEdge (u₂, v₂)).2 := by omega
  have hq : (normEdge (u₁, v₁)).1 = (normEdge (u₂, v₂)).1 := by
    have := congrArg (· / (N + 1)) hmul
    rw [Nat.mul_add_div (Nat.succ_pos N), Nat.mul_add_div (Nat.succ_pos N),
      Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.add_zero, Nat.add_zero] at this
    exact this
  have hr : (normEdge (u₁, v₁)).2 = (normEdge (u₂, v₂)).2 := by
    rw [hq] at hmul; omega
  exact Prod.ext hq hr

/-- Convert a `UEGInstance` to a flat tuple for binary encoding (vertices in unary to match
`|D|` in the graph size). -/
@[expose] def toTuple (G : UEGInstance) : ℕ × List (ℕ × ℕ) × ℕ :=
  (G.numVerts, G.edges, G.root)

theorem toTuple_injective : Function.Injective toTuple := by
  intro a b h
  cases a; cases b
  simp only [toTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

end UEGInstance

/-- Binary encoding of `UEGInstance` (`numVerts` in unary, `edges` and `root` in binary). -/
@[expose] def encUEG : UEGInstance ↪ List Bool :=
  (⟨UEGInstance.toTuple, UEGInstance.toTuple_injective⟩ :
    UEGInstance ↪ ℕ × List (ℕ × ℕ) × ℕ).trans
    (encPair encUnary (encPair (encList (encPair encNat encNat)) encNat))

/-- Recursive UEG game winning predicate (`main.tex:1014-1019`): Player to move wins at `d` with
available edge set `avail` (given fuel `k`) iff there exists an edge `{d, d'} ∈ avail` such that
the opponent loses at `d'` with `avail \ {{d, d'}}`. -/
@[expose] def UEGWinsFuel (N : ℕ) : ℕ → List (ℕ × ℕ) → ℕ → Prop
  | 0, _, _ => False
  | k + 1, avail, d =>
    ∃ d' : ℕ, d' < N + 1 ∧ d' ≠ d ∧ UEGInstance.normEdge (d, d') ∈ avail ∧
      ¬ UEGWinsFuel N k (avail.filter fun e => e != UEGInstance.normEdge (d, d')) d'

/-- Player I has a winning strategy in the UEG game on `(G, G.root)`. -/
@[expose] def UEGWins (G : UEGInstance) : Prop :=
  G.root < G.numVerts + 1 ∧ UEGWinsFuel G.numVerts G.validEdges.length G.validEdges G.root

/-- The Undirected Edge Geography decision problem. -/
@[expose] def UEG : Set UEGInstance := {G | UEGWins G}

private theorem filter_length_lt_of_mem {α : Type} [DecidableEq α] {l : List α} {x : α}
    (hx : x ∈ l) : (l.filter fun e => e != x).length < l.length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | hl
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · split_ifs
      · simp only [List.length_cons]
        exact Nat.succ_lt_succ (ih hl)
      · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem UEGWinsFuel_mono {N : ℕ} {k₁ k₂ : ℕ} {avail : List (ℕ × ℕ)} {d : ℕ}
    (hk₁ : avail.length ≤ k₁) (hk₂ : avail.length ≤ k₂) :
    UEGWinsFuel N k₁ avail d ↔ UEGWinsFuel N k₂ avail d := by
  induction hlen : avail.length using Nat.strong_induction_on generalizing avail k₁ k₂ d with
  | ind m ih =>
    subst hlen
    cases k₁ with
    | zero =>
      have hnil : avail = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk₁)
      subst hnil
      cases k₂ <;> simp [UEGWinsFuel]
    | succ k₁ =>
      cases k₂ with
      | zero =>
        have hnil : avail = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk₂)
        subst hnil
        simp [UEGWinsFuel]
      | succ k₂ =>
        simp only [UEGWinsFuel]
        refine exists_congr fun d' => and_congr_right fun _ => and_congr_right fun _ =>
          and_congr_right fun hmem => not_congr ?_
        have hlt := filter_length_lt_of_mem hmem
        exact ih _ hlt (by omega) (by omega) rfl

/-! ### Induced model `M_G` (`main.tex:1039`) and induced formula `φ_G` (Def `def:indf`) -/

/-- Quantifier mode for the UEG reduction (Corollary `lem:red-gg2cua` and Remark `rem:red`). -/
inductive UEGQuantMode where
  | boxPlus
  | boxReskill
  | boxMinus
  deriving DecidableEq, Repr

/-- Number of move-pairs `m` such that `2 * m` is the smallest positive even integer `≥ |R|`
(Definition `def:indf`, `main.tex:1085`). -/
@[expose] def uegNumPairs (numEdges : ℕ) : ℕ :=
  max 1 ((numEdges + 1) / 2)

theorem le_two_mul_uegNumPairs (k : ℕ) : k ≤ 2 * uegNumPairs k := by
  unfold uegNumPairs
  omega

/-- All edge skills `{s_{\{x, y\}} | x < y ≤ numVerts}` (initial `C(a_i)` in Remark `rem:red` for
`L_{\boxminus}`). -/
@[expose] def uegAllEdgeSkills (G : UEGInstance) : List ℕ :=
  G.validEdges.map fun e => UEGInstance.edgeSkill G.numVerts e.1 e.2

/-- Induced model `M_G` (`main.tex:1039-1052`, with Remark `rem:red` `C(a_i)` initialization for
`boxMinus`). -/
@[expose] def inducedModel (mode : UEGQuantMode) (G : UEGInstance) : FinModel where
  numWorlds := G.numVerts
  edges := G.validEdges.map fun e => (e.1, e.2, [UEGInstance.edgeSkill G.numVerts e.1 e.2])
  caps :=
    match mode with
    | .boxMinus =>
      let n := 2 * uegNumPairs G.validEdges.length
      let sks := uegAllEdgeSkills G
      (List.range n).map fun i => (i, sks)
    | _ => []
  vals := (List.range (G.numVerts + 1)).map fun x => (x, [x])

/-- Formula `ψ_i := ¬K_{a_i} ⊥ ∧ ⋁_{x ∈ D} K_{a_i} p_x` (Definition `def:indf`, `main.tex:1087`). -/
@[expose] def uegPsi (numVerts i : ℕ) : Formula :=
  Formula.and (.neg (.know i .bot))
    (Formula.bigOr ((List.range (numVerts + 1)).map fun x => .know i (.atom x)))

/-- Formula `χ_i := ⋁_{x ≠ y ∈ D, j < i} (p_x ∧ K̂_{a_j} p_y ∧ K_{a_i} p_y)`
(Definition `def:indf`, `main.tex:1088`). -/
@[expose] def uegChi (numVerts i : ℕ) : Formula :=
  Formula.bigOr ((List.range i).flatMap fun j =>
    (List.range (numVerts + 1)).flatMap fun x =>
      ((List.range (numVerts + 1)).filter fun y => decide (x ≠ y)).map fun y =>
        Formula.and (.atom x) (Formula.and (Formula.hatK j (.atom y)) (.know i (.atom y))))

/-- Universal quantifier wrapper for `mode`. -/
@[expose] def quantBox (mode : UEGQuantMode) (a : ℕ) (φ : Formula) : Formula :=
  match mode with
  | .boxPlus => .boxPlus a φ
  | .boxReskill => .boxReskill a φ
  | .boxMinus => .boxMinus a φ

/-- Existential quantifier wrapper for `mode`. -/
@[expose] def quantDia (mode : UEGQuantMode) (a : ℕ) (φ : Formula) : Formula :=
  match mode with
  | .boxPlus => Formula.diaPlus a φ
  | .boxReskill => Formula.diaReskill a φ
  | .boxMinus => Formula.diaMinus a φ

/-- Suffix formula `φ_{tail}(t, k)` encoding `k` remaining alternating rounds starting at agent `t`.
For `t = 0` and `k = uegNumPairs |R|`, this is the exact induced formula `φ_G = φ_{2k}` of
Definition `def:indf` (`main.tex:1090-1102`). -/
@[expose] def uegFormulaTail (mode : UEGQuantMode) (numVerts : ℕ) : ℕ → ℕ → Formula
  | _, 0 => .bot
  | t, 1 =>
    quantDia mode t
      (Formula.and (uegPsi numVerts t)
        (Formula.and (.neg (uegChi numVerts t))
          (.know t (quantBox mode (t + 1)
            (Formula.or (.neg (uegPsi numVerts (t + 1))) (uegChi numVerts (t + 1)))))))
  | t, k + 2 =>
    quantDia mode t
      (Formula.and (uegPsi numVerts t)
        (Formula.and (.neg (uegChi numVerts t))
          (.know t (quantBox mode (t + 1)
            (Formula.or (.neg (uegPsi numVerts (t + 1)))
              (Formula.or (uegChi numVerts (t + 1))
                (Formula.hatK (t + 1) (uegFormulaTail mode numVerts (t + 2) (k + 1)))))))))

/-- Induced formula `φ_G` of Definition `def:indf` (`main.tex:1102`). -/
@[expose] def inducedFormula (mode : UEGQuantMode) (G : UEGInstance) : Formula :=
  uegFormulaTail mode G.numVerts 0 (uegNumPairs G.validEdges.length)

/-! ### Semantic equivalence: Lemma (`main.tex:1163`) and Remark `rem:red` -/

private theorem inducedModel_val_iff (mode : UEGQuantMode) (G : UEGInstance)
    (x : Fin (G.numVerts + 1)) (p : ℕ) :
    p ∈ (inducedModel mode G).toWeightedModel.val x ↔ p = x.1 := by
  simp only [FinModel.toWeightedModel_val, FinModel.valAtoms_def, inducedModel, Set.mem_ofPred_eq,
    List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨w, ps⟩, ⟨⟨y, _, hEq⟩, hwx⟩, hp⟩
    cases hEq
    simp only [List.mem_singleton] at hp
    omega
  · rintro rfl
    exact ⟨(x.1, [x.1]), ⟨⟨x.1, x.2, rfl⟩, rfl⟩, by simp⟩

private theorem inducedModel_edge_iff (mode : UEGQuantMode) (G : UEGInstance)
    (u v : Fin (G.numVerts + 1)) (s : ℕ) :
    s ∈ (inducedModel mode G).toWeightedModel.E u v ↔
      G.hasEdge u.1 v.1 = true ∧ s = UEGInstance.edgeSkill G.numVerts u.1 v.1 := by
  simp only [FinModel.toWeightedModel_E, FinModel.edgeSkills_def, inducedModel, Set.mem_ofPred_eq,
    List.mem_flatMap, List.mem_filter, List.mem_map, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b, sks⟩, ⟨⟨e, he, hEq⟩, hor⟩, hs⟩
    cases hEq
    simp only [List.mem_singleton] at hs
    have hnorm : UEGInstance.normEdge (u.1, v.1) = e := by
      have he_valid := he
      simp only [UEGInstance.validEdges, UEGInstance.mem_dedupPairs_iff, List.mem_filter,
        List.mem_map, Bool.and_eq_true, decide_eq_true_eq] at he_valid
      rcases he_valid with ⟨_, hlt, _⟩
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only at h1 h2; rw [← h1, ← h2]; unfold UEGInstance.normEdge; simp [Nat.le_of_lt hlt]
      · dsimp only at h1 h2; rw [← h1, ← h2, UEGInstance.normEdge_symm]
        unfold UEGInstance.normEdge; simp [Nat.le_of_lt hlt]
    rw [← G.mem_validEdges_iff]
    refine ⟨hnorm ▸ he, ?_⟩
    rw [hs]
    unfold UEGInstance.edgeSkill
    rw [hnorm]
    have he_valid := he
    simp only [UEGInstance.validEdges, UEGInstance.mem_dedupPairs_iff, List.mem_filter,
      List.mem_map, Bool.and_eq_true, decide_eq_true_eq] at he_valid
    unfold UEGInstance.normEdge
    simp [Nat.le_of_lt he_valid.2.1]
  · rintro ⟨hedge, rfl⟩
    have hmem : UEGInstance.normEdge (u.1, v.1) ∈ G.validEdges :=
      (G.mem_validEdges_iff u.1 v.1).mpr hedge
    refine ⟨((UEGInstance.normEdge (u.1, v.1)).1, (UEGInstance.normEdge (u.1, v.1)).2,
      [UEGInstance.edgeSkill G.numVerts (UEGInstance.normEdge (u.1, v.1)).1
        (UEGInstance.normEdge (u.1, v.1)).2]),
      ⟨⟨UEGInstance.normEdge (u.1, v.1), hmem, rfl⟩, ?_⟩, ?_⟩
    · unfold UEGInstance.normEdge
      split_ifs <;> simp
    · simp only [List.mem_singleton]
      exact (UEGInstance.edgeSkill_normEdge G.numVerts u.1 v.1).symm

/-- In `inducedModel`, a skill set `S` satisfies `uegPsi` at world `d` (when `numVerts ≥ 1` or
`S ≠ ∅`) iff `S = {edgeSkill d d'}` for some valid edge `{d, d'}`. -/
private theorem models_uegPsi_iff (mode : UEGQuantMode) (G : UEGInstance)
    (C : ℕ → Set ℕ) (i : ℕ) (d : Fin ((inducedModel mode G).numWorlds + 1)) :
    Models ((inducedModel mode G).toWeightedModel.withCap C) d (uegPsi G.numVerts i) ↔
      (G.numVerts = 0 ∧ C i = ∅) ∨
      ∃ d' : Fin ((inducedModel mode G).numWorlds + 1), G.hasEdge d.1 d'.1 = true ∧
        C i = {UEGInstance.edgeSkill G.numVerts d.1 d'.1} := by
  let M := (inducedModel mode G).toWeightedModel.withCap C
  have hE : ∀ u v s, s ∈ M.E u v ↔
      G.hasEdge u.1 v.1 = true ∧ s = UEGInstance.edgeSkill G.numVerts u.1 v.1 :=
    inducedModel_edge_iff mode G
  have hV : ∀ u p, p ∈ M.val u ↔ p = u.1 := inducedModel_val_iff mode G
  change Models M d (uegPsi G.numVerts i) ↔ _
  rw [uegPsi, models_and, models_bigOr]
  simp only [Models_neg, Models_know, models_bot, imp_false, not_forall, not_not,
    List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨u, hu⟩, _, ⟨x, hx, rfl⟩, hKx⟩
    by_cases hE0 : C i = ∅
    · by_cases hN0 : G.numVerts = 0
      · exact Or.inl ⟨hN0, hE0⟩
      · exfalso
        have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin ((inducedModel mode G).numWorlds + 1)).1 = x := by
          have := hKx ⟨0, Nat.zero_lt_succ _⟩ (by simp [M, hE0])
          exact (hV _ x).mp this |>.symm
        have h1 : (⟨1, by change 1 < G.numVerts + 1; omega⟩ :
            Fin ((inducedModel mode G).numWorlds + 1)).1 = x := by
          have := hKx ⟨1, by change 1 < G.numVerts + 1; omega⟩
            (by simp [M, hE0])
          exact (hV _ x).mp this |>.symm
        dsimp at h0 h1
        omega
    · right
      obtain ⟨s, hs⟩ := Set.nonempty_iff_ne_empty.mpr hE0
      have hsu : s ∈ M.E d u := hu hs
      rcases (hE d u s).mp hsu with ⟨hedge, rfl⟩
      refine ⟨u, hedge, ?_⟩
      ext t
      simp only [Set.mem_singleton_iff]
      constructor
      · intro ht
        exact ((hE d u t).mp (hu ht)).2
      · rintro rfl
        exact hs
  · rintro (⟨hN0, hC0⟩ | ⟨d', hedge, hCeq⟩)
    · refine ⟨⟨d, by simp [M, hC0]⟩, .know i (.atom d.1),
        ⟨d.1, d.2, rfl⟩, fun u _ => ?_⟩
      change d.1 ∈ M.val u
      rw [hV]
      have hd0 : d.1 < G.numVerts + 1 := d.2
      have hu0 : u.1 < G.numVerts + 1 := u.2
      omega
    · refine ⟨⟨d', fun s hs => ?_⟩, .know i (.atom d'.1), ⟨d'.1, d'.2, rfl⟩, fun u hu => ?_⟩
      · simp only [M, WeightedModel.withCap_C, hCeq, Set.mem_singleton_iff] at hs
        subst hs
        exact (hE d d' _).mpr ⟨hedge, rfl⟩
      · have hs : UEGInstance.edgeSkill G.numVerts d.1 d'.1 ∈ M.E d u := by
          apply hu
          simp [M, hCeq]
        rcases (hE d u _).mp hs with ⟨hedge_u, hsk_eq⟩
        have hnorm := UEGInstance.edgeSkill_inj d.2 d'.2 d.2 u.2 hsk_eq
        have hne1 : d.1 ≠ d'.1 := by
          simp only [UEGInstance.hasEdge, Bool.and_eq_true, decide_eq_true_eq] at hedge
          exact hedge.1.1.1
        have hne2 : d.1 ≠ u.1 := by
          simp only [UEGInstance.hasEdge, Bool.and_eq_true, decide_eq_true_eq] at hedge_u
          exact hedge_u.1.1.1
        have heq : d'.1 = u.1 := by
          unfold UEGInstance.normEdge at hnorm
          split_ifs at hnorm <;> simp only [Prod.mk.injEq] at hnorm <;> omega
        exact (hV u d'.1).mpr heq

/-- Initial capability predicate for unused agents in `inducedModel mode G`. -/
private def UEGInitCap (mode : UEGQuantMode) (G : UEGInstance) (S : Set ℕ) : Prop :=
  match mode with
  | .boxMinus => S = {s | s ∈ uegAllEdgeSkills G}
  | _ => S = ∅

/-- Capability invariant during the `t`-th move of the UEG simulation (with `2 * k` remaining
moves `t, ..., t + 2 * k - 1`). -/
private def UEGCapInv (mode : UEGQuantMode) (G : UEGInstance) (t lim : ℕ) (used : List (ℕ × ℕ))
    (C : ℕ → Set ℕ) : Prop :=
  (∀ e ∈ used, ∃ j < t, C j = {UEGInstance.edgeSkill G.numVerts e.1 e.2}) ∧
  (∀ j < t, ∃ e ∈ used, e ∈ G.validEdges ∧ C j = {UEGInstance.edgeSkill G.numVerts e.1 e.2}) ∧
  (∀ i, t ≤ i → i < lim → UEGInitCap mode G (C i))

/-- For a valid edge move `C i = {edgeSkill d d'}`, `uegChi` detects exactly whether
`normEdge (d, d') ∈ used`. -/
private theorem models_uegChi_iff (mode : UEGQuantMode) (G : UEGInstance) (t lim : ℕ)
    (used : List (ℕ × ℕ)) (C : ℕ → Set ℕ) (hinv : UEGCapInv mode G t lim used C)
    (d d' : Fin ((inducedModel mode G).numWorlds + 1)) (hedge : G.hasEdge d.1 d'.1 = true)
    (hCi : C t = {UEGInstance.edgeSkill G.numVerts d.1 d'.1}) :
    Models ((inducedModel mode G).toWeightedModel.withCap C) d (uegChi G.numVerts t) ↔
      UEGInstance.normEdge (d.1, d'.1) ∈ used := by
  let M := (inducedModel mode G).toWeightedModel.withCap C
  have hE : ∀ u v s, s ∈ M.E u v ↔
      G.hasEdge u.1 v.1 = true ∧ s = UEGInstance.edgeSkill G.numVerts u.1 v.1 :=
    inducedModel_edge_iff mode G
  have hV : ∀ u p, p ∈ M.val u ↔ p = u.1 := inducedModel_val_iff mode G
  have hne : d.1 ≠ d'.1 := by
    simp only [UEGInstance.hasEdge, Bool.and_eq_true, decide_eq_true_eq] at hedge
    exact hedge.1.1.1
  have hCt_unique : ∀ u : Fin ((inducedModel mode G).numWorlds + 1), M.C t ⊆ M.E d u ↔ u = d' := by
    intro u
    constructor
    · intro hsub
      have hs : UEGInstance.edgeSkill G.numVerts d.1 d'.1 ∈ M.E d u :=
        hsub (by simp [M, hCi])
      rcases (hE d u _).mp hs with ⟨hu_e, hsk⟩
      have hne_u : d.1 ≠ u.1 := by
        simp only [UEGInstance.hasEdge, Bool.and_eq_true, decide_eq_true_eq] at hu_e
        exact hu_e.1.1.1
      have hnorm := UEGInstance.edgeSkill_inj d.2 d'.2 d.2 u.2 hsk
      apply Fin.ext
      unfold UEGInstance.normEdge at hnorm
      split_ifs at hnorm <;> simp only [Prod.mk.injEq] at hnorm <;> omega
    · intro hud s hs
      subst hud
      simp only [M, WeightedModel.withCap_C, hCi, Set.mem_singleton_iff] at hs
      subst hs
      exact (hE d u _).mpr ⟨hedge, rfl⟩
  change Models M d (uegChi G.numVerts t) ↔ _
  rw [uegChi, models_bigOr]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨j, hj, x, hx, y, ⟨hy, hxy⟩, rfl⟩, hmod⟩
    simp only [models_and, models_hatK, Models_atom, Models_know] at hmod
    rcases hmod with ⟨hpx, ⟨u, hju, huy⟩, hKy⟩
    have hxd : x = d.1 := (hV d x).mp hpx
    have hyd' : y = d'.1 := (hV d' y).mp (hKy d' ((hCt_unique d').mpr rfl))
    have huy_eq : y = u.1 := (hV u y).mp huy
    have hud' : u = d' := Fin.ext (by omega)
    rw [hud'] at hju
    rcases hinv.2.1 j hj with ⟨e, he_used, he_valid, hCj⟩
    have hs : UEGInstance.edgeSkill G.numVerts e.1 e.2 ∈ M.E d d' :=
      hju (by simp [M, hCj])
    rcases (hE d d' _).mp hs with ⟨_, hsk⟩
    have he_lt : e.1 < G.numVerts + 1 ∧ e.2 < G.numVerts + 1 := by
      simp only [UEGInstance.validEdges, UEGInstance.mem_dedupPairs_iff, List.mem_filter,
        List.mem_map, Bool.and_eq_true, decide_eq_true_eq] at he_valid
      omega
    have hnorm := UEGInstance.edgeSkill_inj he_lt.1 he_lt.2 d.2 d'.2 hsk
    have he_eq : UEGInstance.normEdge (e.1, e.2) = e := by
      simp only [UEGInstance.validEdges, UEGInstance.mem_dedupPairs_iff, List.mem_filter,
        List.mem_map, Bool.and_eq_true, decide_eq_true_eq] at he_valid
      unfold UEGInstance.normEdge
      simp [Nat.le_of_lt he_valid.2.1]
    rw [he_eq] at hnorm
    rwa [← hnorm]
  · intro hmem
    rcases hinv.1 _ hmem with ⟨j, hj, hCj⟩
    refine ⟨_, ⟨j, hj, d.1, d.2, d'.1, ⟨d'.2, hne⟩, rfl⟩, ?_⟩
    simp only [models_and, models_hatK, Models_atom, Models_know]
    refine ⟨(hV d d.1).mpr rfl, ⟨d', ?_, (hV d' d'.1).mpr rfl⟩, fun u hu => ?_⟩
    · intro s hs
      simp only [M, WeightedModel.withCap_C, hCj, Set.mem_singleton_iff] at hs
      subst hs
      refine (hE d d' _).mpr ⟨hedge, ?_⟩
      exact UEGInstance.edgeSkill_normEdge G.numVerts d.1 d'.1
    · rw [(hCt_unique u).mp hu]
      exact (hV d' d'.1).mpr rfl

/-- Helper: universal quantification over `quantBox mode t` ranges over all valid `C'` differing
only at `t` by a subset of `uegAllEdgeSkills G` (for `boxMinus`) or arbitrary `S` (for
`boxPlus`/`boxReskill`). -/
private theorem models_quantBox_ueg (mode : UEGQuantMode) (G : UEGInstance) (t : ℕ)
    (C : ℕ → Set ℕ) (hCt : UEGInitCap mode G (C t))
    (d : Fin ((inducedModel mode G).numWorlds + 1)) (φ : Formula) :
    Models ((inducedModel mode G).toWeightedModel.withCap C) d (quantBox mode t φ) ↔
      ∀ S : Set ℕ, (mode = .boxMinus → S ⊆ {s | s ∈ uegAllEdgeSkills G}) →
        Models ((inducedModel mode G).toWeightedModel.withCap (updAssign C t S)) d φ := by
  cases mode with
  | boxPlus =>
    simp only [UEGInitCap] at hCt
    simp only [quantBox, Models_boxPlus, WeightedModel.withUpdUnion_def,
      WeightedModel.withCap_withCap, WeightedModel.withCap_C, reduceCtorEq, false_implies,
      forall_const]
    refine forall_congr' fun S => ?_
    have heq : updUnion C t S = updAssign C t S := by
      funext x
      simp only [updUnion_def, updAssign_def]
      split_ifs with h
      · subst h; rw [hCt, Set.empty_union]
      · rfl
    rw [heq]
  | boxReskill =>
    simp only [quantBox, Models_boxReskill, WeightedModel.withUpdAssign_def,
      WeightedModel.withCap_withCap, WeightedModel.withCap_C, reduceCtorEq, false_implies,
      forall_const]
  | boxMinus =>
    simp only [UEGInitCap] at hCt
    simp only [quantBox, Models_boxMinus, WeightedModel.withUpdDiff_def,
      WeightedModel.withCap_withCap, WeightedModel.withCap_C, forall_const]
    constructor
    · intro h S hS
      have heq : updDiff C t ({s | s ∈ uegAllEdgeSkills G} \ S) = updAssign C t S := by
        funext x
        simp only [updDiff_def, updAssign_def]
        split_ifs with hx
        · subst hx; rw [hCt]
          ext s; simp only [Set.mem_sdiff, not_and, not_not]
          exact ⟨fun ⟨h1, h2⟩ => h2 h1, fun hs => ⟨hS hs, fun _ => hs⟩⟩
        · rfl
      rw [← heq]
      exact h ({s | s ∈ uegAllEdgeSkills G} \ S)
    · intro h S
      have heq : updDiff C t S = updAssign C t (C t \ S) := by
        funext x; simp only [updDiff_def, updAssign_def]
      rw [heq]
      apply h
      rw [hCt]
      exact Set.sdiff_subset

private theorem models_quantDia_ueg (mode : UEGQuantMode) (G : UEGInstance) (t : ℕ)
    (C : ℕ → Set ℕ) (hCt : UEGInitCap mode G (C t))
    (d : Fin ((inducedModel mode G).numWorlds + 1)) (φ : Formula) :
    Models ((inducedModel mode G).toWeightedModel.withCap C) d (quantDia mode t φ) ↔
      ∃ S : Set ℕ, (mode = .boxMinus → S ⊆ {s | s ∈ uegAllEdgeSkills G}) ∧
        Models ((inducedModel mode G).toWeightedModel.withCap (updAssign C t S)) d φ := by
  have h := models_quantBox_ueg mode G t C hCt d (.neg φ)
  have hdia : quantDia mode t φ = .neg (quantBox mode t (.neg φ)) := by
    cases mode <;> rfl
  rw [hdia]
  simp only [Models_neg] at h ⊢
  rw [h]
  simp only [not_forall, not_not, exists_prop]

private theorem uegCapInv_step (mode : UEGQuantMode) (G : UEGInstance) {t lim : ℕ}
    {used : List (ℕ × ℕ)} {C : ℕ → Set ℕ} (hinv : UEGCapInv mode G t lim used C)
    {d d' : Fin ((inducedModel mode G).numWorlds + 1)} (hedge : G.hasEdge d.1 d'.1 = true) :
    UEGCapInv mode G (t + 1) lim (UEGInstance.normEdge (d.1, d'.1) :: used)
      (updAssign C t {UEGInstance.edgeSkill G.numVerts d.1 d'.1}) := by
  have hnorm_mem : UEGInstance.normEdge (d.1, d'.1) ∈ G.validEdges :=
    (G.mem_validEdges_iff d.1 d'.1).mpr hedge
  have hsk_norm := UEGInstance.edgeSkill_normEdge G.numVerts d.1 d'.1
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he_old
    · refine ⟨t, Nat.lt_succ_self t, ?_⟩
      simp [updAssign_def, hsk_norm]
    · rcases hinv.1 e he_old with ⟨j, hj, hCj⟩
      refine ⟨j, Nat.lt_succ_of_lt hj, ?_⟩
      simp [updAssign_def, Nat.ne_of_lt hj, hCj]
  · intro j hj
    by_cases hjt : j = t
    · subst hjt
      refine ⟨UEGInstance.normEdge (d.1, d'.1), List.mem_cons_self .., hnorm_mem, ?_⟩
      simp [updAssign_def, hsk_norm]
    · have hj' : j < t := by omega
      rcases hinv.2.1 j hj' with ⟨e, heu, hev, hCj⟩
      refine ⟨e, List.mem_cons_of_mem _ heu, hev, ?_⟩
      simp [updAssign_def, hjt, hCj]
  · intro i hi hlt
    have hne : i ≠ t := by omega
    simpa [updAssign_def, hne] using hinv.2.2 i (by omega) hlt

/-- Main inductive equivalence between `UEGWinsFuel` and `uegFormulaTail` for all three quantifier
modes (`boxPlus`, `boxReskill`, `boxMinus`). -/
private theorem uegWinsFuel_iff_tail (mode : UEGQuantMode) (G : UEGInstance) :
    ∀ (k : ℕ) (t lim : ℕ) (used avail : List (ℕ × ℕ)) (C : ℕ → Set ℕ)
      (d : Fin ((inducedModel mode G).numWorlds + 1)),
      1 ≤ k →
      t + 2 * k ≤ lim →
      avail.length ≤ 2 * k →
      (∀ e, e ∈ avail ↔ e ∈ G.validEdges ∧ e ∉ used) →
      UEGCapInv mode G t lim used C →
      (UEGWinsFuel G.numVerts (2 * k) avail d.1 ↔
        Models ((inducedModel mode G).toWeightedModel.withCap C) d
          (uegFormulaTail mode G.numVerts t k))
  | 0, _, _, _, _, _, _, hk, _, _, _, _ => by omega
  | k + 1, t, lim, used, avail, C, d, _, hlim, hlen, havail, hinv => by
    have hE : ∀ u v s, s ∈ (inducedModel mode G).toWeightedModel.E u v ↔
        G.hasEdge u.1 v.1 = true ∧ s = UEGInstance.edgeSkill G.numVerts u.1 v.1 :=
      inducedModel_edge_iff mode G
    have hCt : UEGInitCap mode G (C t) := hinv.2.2 t le_rfl (by omega)
    have hEdgeSub : ∀ u v : Fin ((inducedModel mode G).numWorlds + 1), G.hasEdge u.1 v.1 = true →
        ({UEGInstance.edgeSkill G.numVerts u.1 v.1} : Set ℕ) ⊆ {s | s ∈ uegAllEdgeSkills G} := by
      intro u v hedge s hs
      simp only [Set.mem_singleton_iff] at hs
      subst hs
      simp only [Set.mem_ofPred_eq, uegAllEdgeSkills, List.mem_map]
      refine ⟨UEGInstance.normEdge (u.1, v.1), (G.mem_validEdges_iff u.1 v.1).mpr hedge, ?_⟩
      exact UEGInstance.edgeSkill_normEdge G.numVerts u.1 v.1
    have hUniqueStep : ∀ (C' : ℕ → Set ℕ) (i : ℕ) (u v : Fin ((inducedModel mode G).numWorlds + 1)),
        G.hasEdge u.1 v.1 = true → C' i = {UEGInstance.edgeSkill G.numVerts u.1 v.1} →
        ∀ z : Fin ((inducedModel mode G).numWorlds + 1),
          C' i ⊆ (inducedModel mode G).toWeightedModel.E u z ↔ z = v := by
      intro C' i u v hedge hCi z
      constructor
      · intro hsub
        have hs : UEGInstance.edgeSkill G.numVerts u.1 v.1 ∈
            (inducedModel mode G).toWeightedModel.E u z := hsub (by simp [hCi])
        rcases (hE u z _).mp hs with ⟨hz_e, hsk⟩
        have hne1 : u.1 ≠ v.1 := by
          simp only [UEGInstance.hasEdge, Bool.and_eq_true, decide_eq_true_eq] at hedge
          exact hedge.1.1.1
        have hne2 : u.1 ≠ z.1 := by
          simp only [UEGInstance.hasEdge, Bool.and_eq_true, decide_eq_true_eq] at hz_e
          exact hz_e.1.1.1
        have hnorm := UEGInstance.edgeSkill_inj u.2 v.2 u.2 z.2 hsk
        apply Fin.ext
        unfold UEGInstance.normEdge at hnorm
        split_ifs at hnorm <;> simp only [Prod.mk.injEq] at hnorm <;> omega
      · intro hzv s hs
        subst hzv
        simp only [hCi, Set.mem_singleton_iff] at hs
        subst hs
        exact (hE u z _).mpr ⟨hedge, rfl⟩
    cases k with
    | zero =>
      simp only [uegFormulaTail]
      rw [models_quantDia_ueg mode G t C hCt d]
      simp only [models_and, Models_neg, Models_know]
      constructor
      · rintro ⟨d'n, hd'lt, hne, hmem, hnotwin⟩
        let d' : Fin ((inducedModel mode G).numWorlds + 1) := ⟨d'n, hd'lt⟩
        have ⟨hval, hnotused⟩ := (havail _).mp hmem
        have hedge : G.hasEdge d.1 d'.1 = true := (G.mem_validEdges_iff d.1 d'.1).mp hval
        let S : Set ℕ := {UEGInstance.edgeSkill G.numVerts d.1 d'.1}
        let C1 := updAssign C t S
        have hC1t : C1 t = S := by simp [C1, updAssign_def]
        refine ⟨S, fun _ => hEdgeSub d d' hedge, ?_, ?_, ?_⟩
        · exact (models_uegPsi_iff mode G C1 t d).mpr (Or.inr ⟨d', hedge, hC1t⟩)
        · rw [models_uegChi_iff mode G t 0 used C1
            ⟨fun e he => by
                rcases hinv.1 e he with ⟨j, hj, hCj⟩
                exact ⟨j, hj, by simp [C1, updAssign_def, Nat.ne_of_lt hj, hCj]⟩,
             fun j hj => by
                rcases hinv.2.1 j hj with ⟨e, heu, hev, hCj⟩
                exact ⟨e, heu, hev, by simp [C1, updAssign_def, Nat.ne_of_lt hj, hCj]⟩,
             fun _ _ h0 => by omega⟩ d d' hedge hC1t]
          exact hnotused
        · intro u hu
          have hud' : u = d' := (hUniqueStep C1 t d d' hedge hC1t u).mp hu
          subst hud'
          have hinv1 := uegCapInv_step mode G hinv hedge
          have hC1t1 := hinv1.2.2 (t + 1) le_rfl (by omega)
          rw [models_quantBox_ueg mode G (t + 1) C1 hC1t1 d']
          intro S' _
          let C2 := updAssign C1 (t + 1) S'
          rw [models_or, Models_neg]
          by_cases hpsi2 : Models ((inducedModel mode G).toWeightedModel.withCap C2) d'
              (uegPsi G.numVerts (t + 1))
          · right
            rcases (models_uegPsi_iff mode G C2 (t + 1) d').mp hpsi2 with
              ⟨hN0, _⟩ | ⟨d'', hedge2, hC2eq⟩
            · exfalso
              have hd0 : d.1 < G.numVerts + 1 := d.2
              have hd'0 : d'.1 < G.numVerts + 1 := d'.2
              omega
            · rw [models_uegChi_iff mode G (t + 1) 0 (UEGInstance.normEdge (d.1, d'.1) :: used)
                    C2 ⟨fun e he => by
                      rcases hinv1.1 e he with ⟨j, hj, hCj⟩
                      exact ⟨j, hj, by
                        simp only [C2, updAssign_def, Nat.ne_of_lt hj, ↓reduceIte]; exact hCj⟩,
                    fun j hj => by
                      rcases hinv1.2.1 j hj with ⟨e, heu, hev, hCj⟩
                      exact ⟨e, heu, hev, by
                        simp only [C2, updAssign_def, Nat.ne_of_lt hj, ↓reduceIte]; exact hCj⟩,
                    fun _ _ h0 => by omega⟩ d' d'' hedge2 hC2eq]
              by_contra hnotu1
              apply hnotwin
              have hne2 : d''.1 ≠ d'.1 := by
                simp only [UEGInstance.hasEdge, Bool.and_eq_true, decide_eq_true_eq] at hedge2
                exact Ne.symm hedge2.1.1.1
              have hmem2 : UEGInstance.normEdge (d'.1, d''.1) ∈
                  avail.filter fun e => e != UEGInstance.normEdge (d.1, d'.1) := by
                simp only [List.mem_filter, bne_iff_ne, ne_eq]
                refine ⟨(havail _).mpr ⟨(G.mem_validEdges_iff d'.1 d''.1).mpr hedge2,
                  fun h => hnotu1 (List.mem_cons_of_mem _ h)⟩,
                  fun h => hnotu1 (h ▸ List.mem_cons_self ..)⟩
              refine ⟨d''.1, d''.2, hne2, hmem2, ?_⟩
              have hlen1 := filter_length_lt_of_mem hmem
              have hlen2 := filter_length_lt_of_mem hmem2
              dsimp only [d'] at hlen2
              have hnil : ((avail.filter fun e => e != UEGInstance.normEdge (d.1, d'.1)).filter
                  fun e => e != UEGInstance.normEdge (d'.1, d''.1)) = [] :=
                List.eq_nil_of_length_eq_zero (by dsimp only [d']; omega)
              rw [hnil]
              simp [UEGWinsFuel]
          · exact Or.inl hpsi2
      · rintro ⟨S, _, hpsi1, hchi1, hK1⟩
        let C1 := updAssign C t S
        rcases (models_uegPsi_iff mode G C1 t d).mp hpsi1 with ⟨hN0, hC10⟩ | ⟨d', hedge, hC1eq⟩
        · exfalso
          have hacc : C1 t ⊆ (inducedModel mode G).toWeightedModel.E d d := by simp [hC10]
          have hbox := hK1 d hacc
          have hC1t1 : UEGInitCap mode G (C1 (t + 1)) := by
            have := hinv.2.2 (t + 1) (by omega) (by omega)
            simpa [C1, updAssign_def] using this
          rw [models_quantBox_ueg mode G (t + 1) C1 hC1t1 d] at hbox
          have h0 := hbox ∅ (fun _ => Set.empty_subset _)
          rw [models_or, Models_neg] at h0
          rcases h0 with hnotpsi2 | hchi2
          · apply hnotpsi2
            exact (models_uegPsi_iff mode G (updAssign C1 (t + 1) ∅) (t + 1) d).mpr
              (Or.inl ⟨hN0, by simp [updAssign_def]⟩)
          · rw [uegChi, models_bigOr] at hchi2
            simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              decide_eq_true_eq] at hchi2
            rcases hchi2 with ⟨_, ⟨_, _, x, hx, y, ⟨hy, hxy⟩, _⟩, _⟩
            omega
        · have hne : d'.1 ≠ d.1 := by
            simp only [UEGInstance.hasEdge, Bool.and_eq_true, decide_eq_true_eq] at hedge
            exact Ne.symm hedge.1.1.1
          have hnotused : UEGInstance.normEdge (d.1, d'.1) ∉ used := by
            intro hmem
            apply hchi1
            rw [models_uegChi_iff mode G t 0 used C1
              ⟨fun e he => by
                  rcases hinv.1 e he with ⟨j, hj, hCj⟩
                  exact ⟨j, hj, by simp [C1, updAssign_def, Nat.ne_of_lt hj, hCj]⟩,
               fun j hj => by
                  rcases hinv.2.1 j hj with ⟨e, heu, hev, hCj⟩
                  exact ⟨e, heu, hev, by simp [C1, updAssign_def, Nat.ne_of_lt hj, hCj]⟩,
               fun _ _ h0 => by omega⟩ d d' hedge hC1eq]
            exact hmem
          have hmem : UEGInstance.normEdge (d.1, d'.1) ∈ avail :=
            (havail _).mpr ⟨(G.mem_validEdges_iff d.1 d'.1).mpr hedge, hnotused⟩
          refine ⟨d'.1, d'.2, hne, hmem, ?_⟩
          rintro ⟨d''n, hd''lt, hne2, hmem2, _⟩
          let d'' : Fin ((inducedModel mode G).numWorlds + 1) := ⟨d''n, hd''lt⟩
          simp only [List.mem_filter, bne_iff_ne, ne_eq] at hmem2
          have ⟨hval2, hnotu2⟩ := (havail _).mp hmem2.1
          have hedge2 : G.hasEdge d'.1 d''.1 = true := (G.mem_validEdges_iff d'.1 d''.1).mp hval2
          have hbox := hK1 d' ((hUniqueStep C1 t d d' hedge hC1eq d').mpr rfl)
          have hinv1 := uegCapInv_step mode G hinv hedge
          have hC1_eq : C1 = updAssign C t {UEGInstance.edgeSkill G.numVerts d.1 d'.1} := by
            funext x; simp only [C1, updAssign_def]; split_ifs with h
            · subst h; simpa [C1, updAssign_def] using hC1eq
            · rfl
          have hC1t1 : UEGInitCap mode G (C1 (t + 1)) := by
            rw [hC1_eq]; exact hinv1.2.2 (t + 1) le_rfl (by omega)
          rw [models_quantBox_ueg mode G (t + 1) C1 hC1t1 d'] at hbox
          let S' : Set ℕ := {UEGInstance.edgeSkill G.numVerts d'.1 d''.1}
          have h2 := hbox S' (fun _ => hEdgeSub d' d'' hedge2)
          let C2 := updAssign C1 (t + 1) S'
          rw [models_or, Models_neg] at h2
          rcases h2 with hnotpsi2 | hchi2
          · exact hnotpsi2 ((models_uegPsi_iff mode G C2 (t + 1) d').mpr
              (Or.inr ⟨d'', hedge2, by simp [C2, updAssign_def, S']⟩))
          · have hmem_u1 : UEGInstance.normEdge (d'.1, d''.1) ∈
                UEGInstance.normEdge (d.1, d'.1) :: used := by
              rw [← models_uegChi_iff mode G (t + 1) 0 (UEGInstance.normEdge (d.1, d'.1) :: used)
                C2 ⟨fun e he => by
                      rcases hinv1.1 e he with ⟨j, hj, hCj⟩
                      exact ⟨j, hj, by
                        simp only [C2, updAssign_def, Nat.ne_of_lt hj, ↓reduceIte, hC1_eq]
                        exact hCj⟩,
                    fun j hj => by
                      rcases hinv1.2.1 j hj with ⟨e, heu, hev, hCj⟩
                      exact ⟨e, heu, hev, by
                        simp only [C2, updAssign_def, Nat.ne_of_lt hj, ↓reduceIte, hC1_eq]
                        exact hCj⟩,
                    fun _ _ h0 => by omega⟩ d' d'' hedge2 (by simp [C2, updAssign_def, S'])]
              exact hchi2
            rcases List.mem_cons.mp hmem_u1 with heq | hold
            · exact hmem2.2 heq
            · exact hnotu2 hold
    | succ k' =>
      simp only [uegFormulaTail]
      rw [models_quantDia_ueg mode G t C hCt d]
      simp only [models_and, Models_neg, Models_know]
      constructor
      · rintro ⟨d'n, hd'lt, hne, hmem, hnotwin⟩
        let d' : Fin ((inducedModel mode G).numWorlds + 1) := ⟨d'n, hd'lt⟩
        have ⟨hval, hnotused⟩ := (havail _).mp hmem
        have hedge : G.hasEdge d.1 d'.1 = true := (G.mem_validEdges_iff d.1 d'.1).mp hval
        let S : Set ℕ := {UEGInstance.edgeSkill G.numVerts d.1 d'.1}
        let C1 := updAssign C t S
        have hC1t : C1 t = S := by simp [C1, updAssign_def]
        refine ⟨S, fun _ => hEdgeSub d d' hedge, ?_, ?_, ?_⟩
        · exact (models_uegPsi_iff mode G C1 t d).mpr (Or.inr ⟨d', hedge, hC1t⟩)
        · rw [models_uegChi_iff mode G t 0 used C1
            ⟨fun e he => by
                rcases hinv.1 e he with ⟨j, hj, hCj⟩
                exact ⟨j, hj, by simp [C1, updAssign_def, Nat.ne_of_lt hj, hCj]⟩,
             fun j hj => by
                rcases hinv.2.1 j hj with ⟨e, heu, hev, hCj⟩
                exact ⟨e, heu, hev, by simp [C1, updAssign_def, Nat.ne_of_lt hj, hCj]⟩,
             fun _ _ h0 => by omega⟩ d d' hedge hC1t]
          exact hnotused
        · intro u hu
          have hud' : u = d' := (hUniqueStep C1 t d d' hedge hC1t u).mp hu
          subst hud'
          have hinv1 := uegCapInv_step mode G hinv hedge
          have hC1t1 := hinv1.2.2 (t + 1) le_rfl (by omega)
          rw [models_quantBox_ueg mode G (t + 1) C1 hC1t1 d']
          intro S' _
          let C2 := updAssign C1 (t + 1) S'
          rw [models_or, Models_neg]
          by_cases hpsi2 : Models ((inducedModel mode G).toWeightedModel.withCap C2) d'
              (uegPsi G.numVerts (t + 1))
          · right
            rw [models_or]
            rcases (models_uegPsi_iff mode G C2 (t + 1) d').mp hpsi2 with
              ⟨hN0, _⟩ | ⟨d'', hedge2, hC2eq⟩
            · exfalso
              have hd0 : d.1 < G.numVerts + 1 := d.2
              have hd'0 : d'.1 < G.numVerts + 1 := d'.2
              omega
            · by_cases hmem_u1 : UEGInstance.normEdge (d'.1, d''.1) ∈
                  UEGInstance.normEdge (d.1, d'.1) :: used
              · left
                rw [models_uegChi_iff mode G (t + 1) 0 (UEGInstance.normEdge (d.1, d'.1) :: used)
                  C2 ⟨fun e he => by
                        rcases hinv1.1 e he with ⟨j, hj, hCj⟩
                        exact ⟨j, hj, by
                          simp only [C2, updAssign_def, Nat.ne_of_lt hj, ↓reduceIte]; exact hCj⟩,
                      fun j hj => by
                        rcases hinv1.2.1 j hj with ⟨e, heu, hev, hCj⟩
                        exact ⟨e, heu, hev, by
                          simp only [C2, updAssign_def, Nat.ne_of_lt hj, ↓reduceIte]; exact hCj⟩,
                      fun _ _ h0 => by omega⟩ d' d'' hedge2 hC2eq]
                exact hmem_u1
              · right
                rw [models_hatK]
                refine ⟨d'', (hUniqueStep C2 (t + 1) d' d'' hedge2 hC2eq d'').mpr rfl, ?_⟩
                have hne2 : d''.1 ≠ d'.1 := by
                  simp only [UEGInstance.hasEdge, Bool.and_eq_true, decide_eq_true_eq] at hedge2
                  exact Ne.symm hedge2.1.1.1
                let avail1 := avail.filter fun e => e != UEGInstance.normEdge (d.1, d'.1)
                have hmem2 : UEGInstance.normEdge (d'.1, d''.1) ∈ avail1 := by
                  simp only [avail1, List.mem_filter, bne_iff_ne, ne_eq]
                  refine ⟨(havail _).mpr ⟨(G.mem_validEdges_iff d'.1 d''.1).mpr hedge2,
                    fun h => hmem_u1 (List.mem_cons_of_mem _ h)⟩,
                    fun h => hmem_u1 (h ▸ List.mem_cons_self ..)⟩
                have hwin2 : UEGWinsFuel G.numVerts (2 * (k' + 1))
                    (avail1.filter fun e => e != UEGInstance.normEdge (d'.1, d''.1)) d''.1 := by
                  by_contra hnw
                  exact hnotwin ⟨d''.1, d''.2, hne2, hmem2, hnw⟩
                have hlen1 := filter_length_lt_of_mem hmem
                have hlen2 := filter_length_lt_of_mem hmem2
                dsimp only [d', avail1] at hlen2
                have hinv2 := uegCapInv_step mode G hinv1 hedge2
                have hS' : S' = {UEGInstance.edgeSkill G.numVerts d'.1 d''.1} := by
                  simpa [C2, updAssign_def] using hC2eq
                rw [hS']
                exact (uegWinsFuel_iff_tail mode G (k' + 1) (t + 2) lim
                  (UEGInstance.normEdge (d'.1, d''.1) :: UEGInstance.normEdge (d.1, d'.1) :: used)
                  (avail1.filter fun e => e != UEGInstance.normEdge (d'.1, d''.1))
                  (updAssign C1 (t + 1) {UEGInstance.edgeSkill G.numVerts d'.1 d''.1}) d''
                  (by omega) (by omega) (by dsimp only [avail1, d']; omega)
                  (fun e => by
                    simp only [avail1, List.mem_filter, bne_iff_ne, ne_eq, havail, List.mem_cons,
                      not_or]
                    tauto) hinv2).mp hwin2
          · exact Or.inl hpsi2
      · rintro ⟨S, hS_sub, hpsi1, hchi1, hK1⟩
        let C1 := updAssign C t S
        rcases (models_uegPsi_iff mode G C1 t d).mp hpsi1 with ⟨hN0, hC10⟩ | ⟨d', hedge, hC1eq⟩
        · exfalso
          have hN0_false : ∀ (m : ℕ) (t0 : ℕ) (C0 : ℕ → Set ℕ), 1 ≤ m → t0 + 2 * m ≤ lim →
              (∀ i, t0 ≤ i → i < lim → UEGInitCap mode G (C0 i)) →
              ¬ Models ((inducedModel mode G).toWeightedModel.withCap C0) d
                (uegFormulaTail mode G.numVerts t0 m) := by
            intro m
            induction m with
            | zero => intro _ _ hm; omega
            | succ m ihm =>
              intro t0 C0 _ hlim0 hC0_init hmod
              have hC0t : UEGInitCap mode G (C0 t0) := hC0_init t0 le_rfl (by omega)
              have hnoedge : ∀ u v : Fin ((inducedModel mode G).numWorlds + 1),
                  G.hasEdge u.1 v.1 = false := by
                intro u v
                have hu0 : u.1 < G.numVerts + 1 := u.2
                have hv0 : v.1 < G.numVerts + 1 := v.2
                have : u.1 = v.1 := by omega
                rw [this, UEGInstance.hasEdge_irrefl]
              cases m with
              | zero =>
                simp only [uegFormulaTail] at hmod
                rw [models_quantDia_ueg mode G t0 C0 hC0t d] at hmod
                rcases hmod with ⟨S0, _, hmod⟩
                simp only [models_and, Models_neg, Models_know] at hmod
                rcases hmod with ⟨hpsi0, _, hK0⟩
                rcases (models_uegPsi_iff mode G (updAssign C0 t0 S0) t0 d).mp hpsi0 with
                  ⟨_, hS0⟩ | ⟨u, hu, _⟩
                · have hbox0 := hK0 d (by simp [hS0])
                  have hC0t1 : UEGInitCap mode G (updAssign C0 t0 S0 (t0 + 1)) := by
                    simpa [updAssign_def] using hC0_init (t0 + 1) (by omega) (by omega)
                  rw [models_quantBox_ueg mode G (t0 + 1) _ hC0t1 d] at hbox0
                  have h0' := hbox0 ∅ (fun _ => Set.empty_subset _)
                  rw [models_or, Models_neg] at h0'
                  rcases h0' with hnp | hch
                  · exact hnp ((models_uegPsi_iff mode G _ (t0 + 1) d).mpr
                      (Or.inl ⟨hN0, by simp [updAssign_def]⟩))
                  · rw [uegChi, models_bigOr] at hch
                    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                      decide_eq_true_eq] at hch
                    rcases hch with ⟨_, ⟨_, _, x, hx, y, ⟨hy, hxy⟩, _⟩, _⟩
                    omega
                · simp [hnoedge] at hu
              | succ m' =>
                simp only [uegFormulaTail] at hmod
                rw [models_quantDia_ueg mode G t0 C0 hC0t d] at hmod
                rcases hmod with ⟨S0, _, hmod⟩
                simp only [models_and, Models_neg, Models_know] at hmod
                rcases hmod with ⟨hpsi0, _, hK0⟩
                rcases (models_uegPsi_iff mode G (updAssign C0 t0 S0) t0 d).mp hpsi0 with
                  ⟨_, hS0⟩ | ⟨u, hu, _⟩
                · have hbox0 := hK0 d (by simp [hS0])
                  have hC0t1 : UEGInitCap mode G (updAssign C0 t0 S0 (t0 + 1)) := by
                    simpa [updAssign_def] using hC0_init (t0 + 1) (by omega) (by omega)
                  rw [models_quantBox_ueg mode G (t0 + 1) _ hC0t1 d] at hbox0
                  have h0' := hbox0 ∅ (fun _ => Set.empty_subset _)
                  rw [models_or, Models_neg] at h0'
                  rcases h0' with hnp | hor'
                  · exact hnp ((models_uegPsi_iff mode G _ (t0 + 1) d).mpr
                      (Or.inl ⟨hN0, by simp [updAssign_def]⟩))
                  · rw [models_or] at hor'
                    rcases hor' with hch | hhat
                    · rw [uegChi, models_bigOr] at hch
                      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                        decide_eq_true_eq] at hch
                      rcases hch with ⟨_, ⟨_, _, x, hx, y, ⟨hy, hxy⟩, _⟩, _⟩
                      omega
                    · rw [models_hatK] at hhat
                      rcases hhat with ⟨u, _, htail⟩
                      have hu0 : u.1 < G.numVerts + 1 := u.2
                      have hd0 : d.1 < G.numVerts + 1 := d.2
                      have hud : u = d := Fin.ext (by omega)
                      subst hud
                      exact ihm (t0 + 2) _ (by omega) (by omega) (fun i hi hlt => by
                        have hne1 : i ≠ t0 + 1 := by omega
                        have hne0 : i ≠ t0 := by omega
                        simpa [updAssign_def, hne1, hne0] using hC0_init i (by omega) hlt) htail
                · simp [hnoedge] at hu
          exact hN0_false (k' + 2) t C (by omega) hlim hinv.2.2 (by
            rw [uegFormulaTail, models_quantDia_ueg mode G t C hCt d]
            exact ⟨S, hS_sub, by simp only [models_and, Models_neg, Models_know]
                                 exact ⟨hpsi1, hchi1, hK1⟩⟩)
        · have hne : d'.1 ≠ d.1 := by
            simp only [UEGInstance.hasEdge, Bool.and_eq_true, decide_eq_true_eq] at hedge
            exact Ne.symm hedge.1.1.1
          have hnotused : UEGInstance.normEdge (d.1, d'.1) ∉ used := by
            intro hmem
            apply hchi1
            rw [models_uegChi_iff mode G t 0 used C1
              ⟨fun e he => by
                  rcases hinv.1 e he with ⟨j, hj, hCj⟩
                  exact ⟨j, hj, by simp [C1, updAssign_def, Nat.ne_of_lt hj, hCj]⟩,
               fun j hj => by
                  rcases hinv.2.1 j hj with ⟨e, heu, hev, hCj⟩
                  exact ⟨e, heu, hev, by simp [C1, updAssign_def, Nat.ne_of_lt hj, hCj]⟩,
               fun _ _ h0 => by omega⟩ d d' hedge hC1eq]
            exact hmem
          have hmem : UEGInstance.normEdge (d.1, d'.1) ∈ avail :=
            (havail _).mpr ⟨(G.mem_validEdges_iff d.1 d'.1).mpr hedge, hnotused⟩
          refine ⟨d'.1, d'.2, hne, hmem, ?_⟩
          rintro ⟨d''n, hd''lt, hne2, hmem2, hnotwin2⟩
          let d'' : Fin ((inducedModel mode G).numWorlds + 1) := ⟨d''n, hd''lt⟩
          let avail1 := avail.filter fun e => e != UEGInstance.normEdge (d.1, d'.1)
          have hmem2' : UEGInstance.normEdge (d'.1, d''.1) ∈ avail1 := hmem2
          simp only [List.mem_filter, bne_iff_ne, ne_eq] at hmem2
          have ⟨hval2, hnotu2⟩ := (havail _).mp hmem2.1
          have hedge2 : G.hasEdge d'.1 d''.1 = true := (G.mem_validEdges_iff d'.1 d''.1).mp hval2
          have hbox := hK1 d' ((hUniqueStep C1 t d d' hedge hC1eq d').mpr rfl)
          have hinv1 := uegCapInv_step mode G hinv hedge
          have hC1_eq : C1 = updAssign C t {UEGInstance.edgeSkill G.numVerts d.1 d'.1} := by
            funext x; simp only [C1, updAssign_def]; split_ifs with h
            · subst h; simpa [C1, updAssign_def] using hC1eq
            · rfl
          have hC1t1 : UEGInitCap mode G (C1 (t + 1)) := by
            rw [hC1_eq]; exact hinv1.2.2 (t + 1) le_rfl (by omega)
          rw [models_quantBox_ueg mode G (t + 1) C1 hC1t1 d'] at hbox
          let S' : Set ℕ := {UEGInstance.edgeSkill G.numVerts d'.1 d''.1}
          have h2 := hbox S' (fun _ => hEdgeSub d' d'' hedge2)
          let C2 := updAssign C1 (t + 1) S'
          rw [models_or, Models_neg] at h2
          rcases h2 with hnotpsi2 | hor2
          · exact hnotpsi2 ((models_uegPsi_iff mode G C2 (t + 1) d').mpr
              (Or.inr ⟨d'', hedge2, by simp [C2, updAssign_def, S']⟩))
          · rw [models_or] at hor2
            rcases hor2 with hchi2 | hhat2
            · have hmem_u1 : UEGInstance.normEdge (d'.1, d''.1) ∈
                  UEGInstance.normEdge (d.1, d'.1) :: used := by
                rw [← models_uegChi_iff mode G (t + 1) 0 (UEGInstance.normEdge (d.1, d'.1) :: used)
                  C2 ⟨fun e he => by
                        rcases hinv1.1 e he with ⟨j, hj, hCj⟩
                        exact ⟨j, hj, by
                          simp only [C2, updAssign_def, Nat.ne_of_lt hj, ↓reduceIte, hC1_eq]
                          exact hCj⟩,
                      fun j hj => by
                        rcases hinv1.2.1 j hj with ⟨e, heu, hev, hCj⟩
                        exact ⟨e, heu, hev, by
                          simp only [C2, updAssign_def, Nat.ne_of_lt hj, ↓reduceIte, hC1_eq]
                          exact hCj⟩,
                      fun _ _ h0 => by omega⟩ d' d'' hedge2 (by simp [C2, updAssign_def, S'])]
                exact hchi2
              rcases List.mem_cons.mp hmem_u1 with heq | hold
              · exact hmem2.2 heq
              · exact hnotu2 hold
            · rw [models_hatK] at hhat2
              rcases hhat2 with ⟨z, hz, htail⟩
              have hzd'' : z = d'' :=
                (hUniqueStep C2 (t + 1) d' d'' hedge2 (by simp [C2, updAssign_def, S']) z).mp hz
              subst hzd''
              have hlen1 := filter_length_lt_of_mem hmem
              have hlen2 := filter_length_lt_of_mem hmem2'
              dsimp only [avail1] at hlen2
              have hinv2 := uegCapInv_step mode G hinv1 hedge2
              rw [hC1_eq] at htail
              have hwin2 := (uegWinsFuel_iff_tail mode G (k' + 1) (t + 2) lim
                (UEGInstance.normEdge (d'.1, d''.1) :: UEGInstance.normEdge (d.1, d'.1) :: used)
                (avail1.filter fun e => e != UEGInstance.normEdge (d'.1, d''.1))
                _ d'' (by omega) (by omega) (by dsimp only [avail1]; omega)
                (fun e => by
                  simp only [avail1, List.mem_filter, bne_iff_ne, ne_eq, havail, List.mem_cons,
                    not_or]
                  tauto) hinv2).mpr htail
              exact hnotwin2 hwin2

/-- **Lemma (`main.tex:1163`)** and **Remark `rem:red` (`main.tex:1264`)**: For any rooted
undirected graph `G` (with `G.root < G.numVerts + 1`) and any quantifier mode
`mode ∈ {boxPlus, boxReskill, boxMinus}`, Player I has a winning strategy in the UEG game on `G`
iff `M_G, d ⊨ φ_G`. -/
theorem lem_ueg_iff_models (mode : UEGQuantMode) (G : UEGInstance)
    (hroot : G.root < G.numVerts + 1) :
    UEGWins G ↔
      Models (inducedModel mode G).toWeightedModel ⟨G.root, hroot⟩ (inducedFormula mode G) := by
  have h1 : 1 ≤ uegNumPairs G.validEdges.length := le_max_left _ _
  have h2 : G.validEdges.length ≤ 2 * uegNumPairs G.validEdges.length :=
    le_two_mul_uegNumPairs G.validEdges.length
  have hinv0 : UEGCapInv mode G 0 (2 * uegNumPairs G.validEdges.length) []
      (inducedModel mode G).toWeightedModel.C := by
    refine ⟨by simp, by simp, fun i _ hlt => ?_⟩
    cases mode with
    | boxPlus =>
      dsimp only [UEGInitCap]
      ext s; simp [inducedModel, FinModel.capSkills_def]
    | boxReskill =>
      dsimp only [UEGInitCap]
      ext s; simp [inducedModel, FinModel.capSkills_def]
    | boxMinus =>
      dsimp only [UEGInitCap]
      ext s
      simp only [inducedModel, FinModel.toWeightedModel_C, FinModel.capSkills_def,
        Set.mem_ofPred_eq, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
        beq_iff_eq]
      constructor
      · rintro ⟨⟨a, sks⟩, ⟨⟨j, _, hEq⟩, _⟩, hs⟩
        cases hEq
        exact hs
      · intro hs
        exact ⟨(i, uegAllEdgeSkills G), ⟨⟨i, hlt, rfl⟩, rfl⟩, hs⟩
  unfold UEGWins inducedFormula
  simp only [hroot, true_and]
  rw [UEGWinsFuel_mono le_rfl h2]
  exact uegWinsFuel_iff_tail mode G (uegNumPairs G.validEdges.length) 0
    (2 * uegNumPairs G.validEdges.length) [] G.validEdges
    (inducedModel mode G).toWeightedModel.C ⟨G.root, hroot⟩ h1 (by omega) h2
    (fun e => by simp) hinv0

/-- Target language mask for `UEGQuantMode`. -/
@[expose] def UEGQuantMode.mask : UEGQuantMode → LangMask
  | .boxPlus => LangMask.LBoxPlus
  | .boxReskill => LangMask.LBoxReskill
  | .boxMinus => LangMask.LBoxMinus

theorem uegPsi_inLang (m : LangMask) (numVerts i : ℕ) : (uegPsi numVerts i).inLang m = true := by
  refine Formula.inLang_and rfl (Formula.inLang_bigOr ?_)
  intro φ hφ
  simp only [List.mem_map] at hφ
  rcases hφ with ⟨x, _, rfl⟩
  rfl

theorem uegChi_inLang (m : LangMask) (numVerts i : ℕ) : (uegChi numVerts i).inLang m = true := by
  refine Formula.inLang_bigOr ?_
  intro φ hφ
  simp only [List.mem_flatMap, List.mem_map] at hφ
  rcases hφ with ⟨j, _, x, _, y, _, rfl⟩
  rfl

theorem quantBox_inLang (mode : UEGQuantMode) {m : LangMask}
    (hm : mode.mask.subset m) (a : ℕ) {φ : Formula} (hφ : φ.inLang m = true) :
    (quantBox mode a φ).inLang m = true := by
  cases mode with
  | boxPlus =>
    have h : m.hasBoxPlus = true := hm.2.2.2.2.2.2.2.2.1 rfl
    simp [quantBox, h, hφ]
  | boxReskill =>
    have h : m.hasBoxReskill = true := hm.2.2.2.2.2.2.2.2.2.2.1 rfl
    simp [quantBox, h, hφ]
  | boxMinus =>
    have h : m.hasBoxMinus = true := hm.2.2.2.2.2.2.2.2.2.1 rfl
    simp [quantBox, h, hφ]

theorem quantDia_inLang (mode : UEGQuantMode) {m : LangMask}
    (hm : mode.mask.subset m) (a : ℕ) {φ : Formula} (hφ : φ.inLang m = true) :
    (quantDia mode a φ).inLang m = true := by
  have h : quantDia mode a φ = .neg (quantBox mode a (.neg φ)) := by cases mode <;> rfl
  rw [h]
  exact quantBox_inLang mode hm a hφ

theorem uegFormulaTail_inLang (mode : UEGQuantMode) {m : LangMask}
    (hm : mode.mask.subset m) (numVerts t k : ℕ) :
    (uegFormulaTail mode numVerts t k).inLang m = true := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      exact quantDia_inLang mode hm t (Formula.inLang_and (uegPsi_inLang m _ _)
        (Formula.inLang_and (uegChi_inLang m _ _)
          (quantBox_inLang mode hm (t + 1)
            (Formula.inLang_or (uegPsi_inLang m _ _) (uegChi_inLang m _ _)))))
    | succ k' =>
      exact quantDia_inLang mode hm t (Formula.inLang_and (uegPsi_inLang m _ _)
        (Formula.inLang_and (uegChi_inLang m _ _)
          (quantBox_inLang mode hm (t + 1)
            (Formula.inLang_or (uegPsi_inLang m _ _)
              (Formula.inLang_or (uegChi_inLang m _ _) (ih (t + 2)))))))

/-- Polynomial-time UEG reduction map `G ↦ (M_G, d, φ_G)`. -/
@[expose] def uegToMC (mode : UEGQuantMode) (G : UEGInstance) : MCInstance :=
  (inducedModel mode G, G.root, inducedFormula mode G)

theorem uegToMC_mem_iff (mode : UEGQuantMode) {m : LangMask} (hm : mode.mask.subset m)
    (G : UEGInstance) :
    G ∈ UEG ↔ uegToMC mode G ∈ ModelChecking m := by
  simp only [UEG, Set.mem_ofPred_eq, uegToMC, mem_ModelChecking, inducedFormula,
    uegFormulaTail_inLang mode hm, true_and]
  constructor
  · intro h
    exact ⟨h.1, (lem_ueg_iff_models mode G h.1).mp h⟩
  · rintro ⟨hroot, hmod⟩
    exact (lem_ueg_iff_models mode G hroot).mpr hmod

/-! ### Public equation API -/

section UEGAPI

theorem UEGInstance.normEdge_def (e : ℕ × ℕ) :
    UEGInstance.normEdge e = if e.1 ≤ e.2 then (e.1, e.2) else (e.2, e.1) := rfl
theorem UEGInstance.validEdges_def (G : UEGInstance) :
    G.validEdges =
      UEGInstance.dedupPairs ((G.edges.map UEGInstance.normEdge).filter fun e =>
        decide (e.1 < e.2) && decide (e.2 < G.numVerts + 1)) := rfl
theorem UEGQuantMode.mask_boxPlus : UEGQuantMode.boxPlus.mask = LangMask.LBoxPlus := rfl
theorem UEGQuantMode.mask_boxReskill : UEGQuantMode.boxReskill.mask = LangMask.LBoxReskill := rfl
theorem UEGQuantMode.mask_boxMinus : UEGQuantMode.boxMinus.mask = LangMask.LBoxMinus := rfl
theorem quantBox_boxPlus (a : ℕ) (φ : Formula) : quantBox .boxPlus a φ = .boxPlus a φ := rfl
theorem quantBox_boxReskill (a : ℕ) (φ : Formula) :
    quantBox .boxReskill a φ = .boxReskill a φ := rfl
theorem quantBox_boxMinus (a : ℕ) (φ : Formula) : quantBox .boxMinus a φ = .boxMinus a φ := rfl
theorem quantDia_boxPlus (a : ℕ) (φ : Formula) :
    quantDia .boxPlus a φ = Formula.diaPlus a φ := rfl
theorem quantDia_boxReskill (a : ℕ) (φ : Formula) :
    quantDia .boxReskill a φ = Formula.diaReskill a φ := rfl
theorem quantDia_boxMinus (a : ℕ) (φ : Formula) :
    quantDia .boxMinus a φ = Formula.diaMinus a φ := rfl
theorem uegNumPairs_def (n : ℕ) : uegNumPairs n = max 1 ((n + 1) / 2) := rfl
theorem uegAllEdgeSkills_def (G : UEGInstance) :
    uegAllEdgeSkills G = G.validEdges.map fun e => UEGInstance.edgeSkill G.numVerts e.1 e.2 := rfl
theorem uegPsi_def (numVerts i : ℕ) :
    uegPsi numVerts i =
      Formula.and (.neg (.know i .bot))
        (Formula.bigOr ((List.range (numVerts + 1)).map fun x => .know i (.atom x))) := rfl
theorem uegChi_def (numVerts i : ℕ) :
    uegChi numVerts i =
      Formula.bigOr ((List.range i).flatMap fun j =>
        (List.range (numVerts + 1)).flatMap fun x =>
          ((List.range (numVerts + 1)).filter fun y => decide (x ≠ y)).map fun y =>
            Formula.and (.atom x) (Formula.and (Formula.hatK j (.atom y)) (.know i (.atom y)))) :=
  rfl
theorem inducedFormula_def (mode : UEGQuantMode) (G : UEGInstance) :
    inducedFormula mode G = uegFormulaTail mode G.numVerts 0 (uegNumPairs G.validEdges.length) :=
  rfl
theorem uegFormulaTail_succ_succ (mode : UEGQuantMode) (numVerts t k : ℕ) :
    uegFormulaTail mode numVerts t (k + 2) =
      quantDia mode t
        (Formula.and (uegPsi numVerts t)
          (Formula.and (.neg (uegChi numVerts t))
            (.know t (quantBox mode (t + 1)
              (Formula.or (.neg (uegPsi numVerts (t + 1)))
                (Formula.or (uegChi numVerts (t + 1))
                  (Formula.hatK (t + 1) (uegFormulaTail mode numVerts (t + 2) (k + 1))))))))) :=
  rfl
theorem uegToMC_def (mode : UEGQuantMode) (G : UEGInstance) :
    uegToMC mode G = (inducedModel mode G, G.root, inducedFormula mode G) := rfl

end UEGAPI

end Papers.arxiv_2504_01733
