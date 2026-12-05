module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenji Saotome, Koji Nakazawa,
   "Admissibility of Substitution Rule in Cyclic-Proof Systems", arXiv:2510.14749,
   https://arxiv.org/abs/2510.14749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14749.AbstractCyclic

/-!
# Tree Unfolding from Cyclic Proofs to Infinitary Proofs (Lemma 2)

This module formalizes the infinite tree unfolding transformation from a cyclic proof `Pr_var`
to an infinitary proof `Pr^ω` and its correspondence map `f^ω` (Lemma 2 /
`lemm: prplus to promega`, `main.tex:555-571`) from Kenji Saotome and Koji Nakazawa,
*Admissibility of Substitution Rule in Cyclic-Proof Systems* (`arXiv:2510.14749`).

## Main definitions

* `unfoldNode`, `unfoldPreProof`, `unfoldMap`, `unfoldProof`: tree unfolding of a cyclic
  (pre-)proof into an infinitary (pre-)proof preserving the global trace condition.

## Main results

* `unfold_cyclic_to_inf`: Lemma 2 (`lemm: prplus to promega`) — every cyclic proof unfolds to an
  infinitary proof with the same conclusion, free variables, substitution set, rules, and traces.
-/

public section

namespace Papers.arxiv_2510_14749

open FirstOrder FirstOrder.Language

universe u v w

section TreeUnfolding

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] {S : CyclicSystem L Var}

/-- Single step of tree unfolding from a non-bud node `u` along child index `i`. -/
def unfoldStep (P : CyclicPreProof S) (cur : Option (List ℕ)) (i : ℕ) : Option (List ℕ) :=
  match cur with
  | none => none
  | some u =>
    if i < P.arity u then some (P.resolveBud (u ++ [i])) else none

/-- Unfolding map taking a tree address `p : List ℕ` in the infinite unfolding to the
corresponding non-bud node occurrence in `P` (identifying each bud with its companion). -/
def unfoldNode (P : CyclicPreProof S) (p : List ℕ) : Option (List ℕ) :=
  p.foldl (unfoldStep P) (some [])

@[simp]
theorem unfoldNode_nil (P : CyclicPreProof S) : unfoldNode P [] = some [] := by
  rfl

theorem unfoldNode_append_singleton (P : CyclicPreProof S) (p : List ℕ) (i : ℕ) :
    unfoldNode P (p ++ [i]) =
      match unfoldNode P p with
      | none => none
      | some u =>
        if i < P.arity u then some (P.resolveBud (u ++ [i])) else none := by
  simp only [unfoldNode, List.foldl_append, List.foldl_cons, List.foldl_nil, unfoldStep]
  rfl

theorem unfoldNode_spec (P : CyclicPreProof S) {p u : List ℕ} (h : unfoldNode P p = some u) :
    u ∈ P.nodes ∧ P.companion u = none := by
  induction p using List.reverseRecOn generalizing u with
  | nil =>
    rw [unfoldNode_nil] at h
    injection h with hu
    subst hu
    exact ⟨P.root_mem, P.companion_root_eq_none⟩
  | append_singleton p i ih =>
    rw [unfoldNode_append_singleton] at h
    cases hp : unfoldNode P p with
    | none => rw [hp] at h; cases h
    | some v =>
      rw [hp] at h
      rcases ih hp with ⟨hv_mem, hv_none⟩
      by_cases hlt : i < P.arity v
      · simp only [hlt, ↓reduceIte] at h
        injection h with hu
        subst hu
        have hchild : v ++ [i] ∈ P.nodes := (P.child_mem v hv_mem i).2 ⟨hv_none, hlt⟩
        exact ⟨P.resolveBud_mem hchild, P.companion_resolveBud hchild⟩
      · simp only [hlt, ↓reduceIte] at h
        cases h

theorem unfoldNode_of_mem (P : CyclicPreProof S) {u : List ℕ} (hu : u ∈ P.nodes) :
    unfoldNode P u = some (P.resolveBud u) := by
  induction u using List.reverseRecOn with
  | nil => simp [P.resolveBud_root]
  | append_singleton p i ih =>
    have hp : p ∈ P.nodes := P.parent_mem p i hu
    have hch := (P.child_mem p hp i).mp hu
    have hres : P.resolveBud p = p := P.resolveBud_of_none hch.1
    rw [unfoldNode_append_singleton, ih hp, hres]
    simp [hch.2]

/-- The correspondence function `f^ω : Ent(Pr^ω) → Ent(Pr_var)` on valid addresses. -/
def unfoldMapVal (P : CyclicPreProof S) (p : List ℕ) (hp : (unfoldNode P p).isSome) : List ℕ :=
  Option.get (unfoldNode P p) hp

theorem unfoldMapVal_eq (P : CyclicPreProof S) (p : List ℕ) (hp : (unfoldNode P p).isSome) :
    unfoldNode P p = some (unfoldMapVal P p hp) :=
  (Option.some_get hp).symm

theorem unfoldMapVal_child (P : CyclicPreProof S) (p : List ℕ) (hp : (unfoldNode P p).isSome)
    (i : ℕ) (hi : i < P.arity (unfoldMapVal P p hp))
    (hch : (unfoldNode P (p ++ [i])).isSome) :
    unfoldMapVal P (p ++ [i]) hch = P.resolveBud (unfoldMapVal P p hp ++ [i]) := by
  have heq : unfoldNode P (p ++ [i]) = some (P.resolveBud (unfoldMapVal P p hp ++ [i])) := by
    rw [unfoldNode_append_singleton, unfoldMapVal_eq P p hp]
    simp [hi]
  apply Option.some.inj
  rw [← unfoldMapVal_eq P (p ++ [i]) hch, heq]

/-- The infinitary pre-proof `Pr^ω` obtained by infinitely unfolding a cyclic pre-proof `P`. -/
@[expose]
def unfoldPreProof (P : CyclicPreProof S) : InfPreProof S where
  valid p := (unfoldNode P p).isSome
  valid_root := by simp
  valid_parent p i h := by
    rw [unfoldNode_append_singleton] at h
    cases hp : unfoldNode P p with
    | none => rw [hp] at h; simp at h
    | some _ => simp
  seq p hp := P.seq (unfoldMapVal P p hp)
  rule p hp := P.rule (unfoldMapVal P p hp)
  arity p hp := P.arity (unfoldMapVal P p hp)
  valid_child p hp i := by
    rw [unfoldNode_append_singleton, unfoldMapVal_eq P p hp]
    by_cases hlt : i < P.arity (unfoldMapVal P p hp) <;> simp [hlt]
  rule_valid p hp := by
    rcases unfoldNode_spec P (unfoldMapVal_eq P p hp) with ⟨hu_mem, hu_none⟩
    have hval := P.rule_valid (unfoldMapVal P p hp) hu_mem hu_none
    have hprems :
        (fun i : Fin (P.arity (unfoldMapVal P p hp)) =>
          P.seq (unfoldMapVal P (p ++ [i.val]) (by
            rw [unfoldNode_append_singleton, unfoldMapVal_eq P p hp]; simp [i.isLt]))) =
        (fun i : Fin (P.arity (unfoldMapVal P p hp)) =>
          P.seq (unfoldMapVal P p hp ++ [i.val])) := by
      funext i
      rw [unfoldMapVal_child P p hp i.val i.isLt]
      exact P.seq_resolveBud ((P.child_mem _ hu_mem i.val).2 ⟨hu_none, i.isLt⟩)
    simpa [hprems] using hval

/-- The correspondence function `f^ω : Ent(Pr^ω) → Ent(Pr_var)` on `unfoldPreProof P`. -/
abbrev unfoldMap (P : CyclicPreProof S) (p : List ℕ) (hp : (unfoldPreProof P).valid p) : List ℕ :=
  unfoldMapVal P p hp

theorem unfoldMap_spec (P : CyclicPreProof S) (p : List ℕ) (hp : (unfoldPreProof P).valid p) :
    unfoldNode P p = some (unfoldMap P p hp) ∧
      unfoldMap P p hp ∈ P.nodes ∧ P.companion (unfoldMap P p hp) = none := by
  have hget := unfoldMapVal_eq P p hp
  exact ⟨hget, unfoldNode_spec P hget⟩

theorem unfoldMap_child (P : CyclicPreProof S) (p : List ℕ) (hp : (unfoldPreProof P).valid p)
    (i : Fin ((unfoldPreProof P).arity p hp)) :
    unfoldMap P (p ++ [i.val]) (((unfoldPreProof P).valid_child p hp i.val).2 i.isLt) =
      P.resolveBud (unfoldMap P p hp ++ [i.val]) :=
  unfoldMapVal_child P p hp i.val i.isLt _

@[simp]
theorem unfoldPreProof_seq (P : CyclicPreProof S) (p : List ℕ) (hp : (unfoldPreProof P).valid p) :
    (unfoldPreProof P).seq p hp = P.seq (unfoldMap P p hp) := by
  rfl

@[simp]
theorem unfoldPreProof_rule (P : CyclicPreProof S) (p : List ℕ) (hp : (unfoldPreProof P).valid p) :
    (unfoldPreProof P).rule p hp = P.rule (unfoldMap P p hp) := by
  rfl

@[simp]
theorem unfoldPreProof_arity (P : CyclicPreProof S) (p : List ℕ) (hp : (unfoldPreProof P).valid p) :
    (unfoldPreProof P).arity p hp = P.arity (unfoldMap P p hp) := by
  rfl

theorem unfoldPreProof_prems (P : CyclicPreProof S) (p : List ℕ) (hp : (unfoldPreProof P).valid p) :
    (unfoldPreProof P).prems p hp = P.prems (unfoldMap P p hp) := by
  funext j
  have hspec := unfoldMap_spec P p hp
  have h1 := InfPreProof.prems_apply (unfoldPreProof P) p hp j
  have h2 := CyclicPreProof.prems_apply P (unfoldMap P p hp) j
  have hch := unfoldMap_child P p hp j
  rw [h1, h2, unfoldPreProof_seq, hch]
  exact P.seq_resolveBud ((P.child_mem _ hspec.2.1 j.val).2 ⟨hspec.2.2, j.isLt⟩)

private def expandStepLen (P : CyclicPreProof S)
    (π : InfPreProof.InfPath (unfoldPreProof P)) (k : ℕ) : ℕ :=
  if (P.companion (unfoldMap P (π.node k) (π.valid k) ++ [π.dir k])).isSome then 2 else 1

private def expandIdx (P : CyclicPreProof S)
    (π : InfPreProof.InfPath (unfoldPreProof P)) : ℕ → ℕ
  | 0 => 0
  | k + 1 => expandIdx P π k + expandStepLen P π k

private theorem expandIdx_succ (P : CyclicPreProof S)
    (π : InfPreProof.InfPath (unfoldPreProof P)) (k : ℕ) :
    expandIdx P π (k + 1) = expandIdx P π k + expandStepLen P π k := rfl

private theorem expandStepLen_pos (P : CyclicPreProof S)
    (π : InfPreProof.InfPath (unfoldPreProof P)) (k : ℕ) : 1 ≤ expandStepLen P π k := by
  unfold expandStepLen
  split_ifs <;> omega

private theorem expandIdx_strictMono (P : CyclicPreProof S)
    (π : InfPreProof.InfPath (unfoldPreProof P)) : StrictMono (expandIdx P π) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have := expandStepLen_pos P π k
  rw [expandIdx_succ]
  omega

private theorem expandIdx_le_self (P : CyclicPreProof S)
    (π : InfPreProof.InfPath (unfoldPreProof P)) (k : ℕ) : k ≤ expandIdx P π k := by
  induction k with
  | zero => exact le_refl 0
  | succ k ih =>
    have := expandStepLen_pos P π k
    rw [expandIdx_succ]
    omega

private theorem exists_expandBlock (P : CyclicPreProof S)
    (π : InfPreProof.InfPath (unfoldPreProof P)) (m : ℕ) :
    ∃ k, expandIdx P π k ≤ m ∧ m < expandIdx P π (k + 1) := by
  induction m with
  | zero =>
    have := expandStepLen_pos P π 0
    refine ⟨0, le_refl 0, ?_⟩
    change 0 < 0 + expandStepLen P π 0
    omega
  | succ m ih =>
    rcases ih with ⟨k, hlo, hhi⟩
    by_cases hlt : m + 1 < expandIdx P π (k + 1)
    · exact ⟨k, by omega, hlt⟩
    · have heq : m + 1 = expandIdx P π (k + 1) := by omega
      refine ⟨k + 1, le_of_eq heq.symm, ?_⟩
      rw [heq]
      exact expandIdx_strictMono P π (Nat.lt_succ_self (k + 1))

private theorem expandBlock_unique (P : CyclicPreProof S)
    (π : InfPreProof.InfPath (unfoldPreProof P)) {m k₁ k₂ : ℕ}
    (h₁ : expandIdx P π k₁ ≤ m ∧ m < expandIdx P π (k₁ + 1))
    (h₂ : expandIdx P π k₂ ≤ m ∧ m < expandIdx P π (k₂ + 1)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : expandIdx P π (k₁ + 1) ≤ expandIdx P π k₂ :=
      (expandIdx_strictMono P π).monotone hlt
    omega
  · have hle : expandIdx P π (k₂ + 1) ≤ expandIdx P π k₁ :=
      (expandIdx_strictMono P π).monotone hgt
    omega

private noncomputable def expandPath (P : CyclicPreProof S)
    (π : InfPreProof.InfPath (unfoldPreProof P)) : CyclicPreProof.CyclicPath P :=
  let block : ℕ → ℕ := fun m => Classical.choose (exists_expandBlock P π m)
  have hblock : ∀ m, expandIdx P π (block m) ≤ m ∧ m < expandIdx P π (block m + 1) :=
    fun m => Classical.choose_spec (exists_expandBlock P π m)
  let nodeFn : ℕ → List ℕ := fun m =>
    if m = expandIdx P π (block m) then
      unfoldMap P (π.node (block m)) (π.valid (block m))
    else
      unfoldMap P (π.node (block m)) (π.valid (block m)) ++ [π.dir (block m)]
  { node := nodeFn
    mem := fun m => by
      dsimp only [nodeFn]
      have hspec := unfoldMap_spec P (π.node (block m)) (π.valid (block m))
      split_ifs with heq
      · exact hspec.2.1
      · exact (P.child_mem _ hspec.2.1 (π.dir (block m))).2 ⟨hspec.2.2, π.dir_lt (block m)⟩
    step := fun m => by
      rw [CyclicPreProof.cyclicStep_iff]
      have hbm : expandIdx P π (block m) ≤ m ∧ m < expandIdx P π (block m + 1) := hblock m
      set k := block m with hk_def
      have hspec := unfoldMap_spec P (π.node k) (π.valid k)
      have hnext_u : unfoldMap P (π.node (k + 1)) (π.valid (k + 1)) =
          P.resolveBud (unfoldMap P (π.node k) (π.valid k) ++ [π.dir k]) := by
        have hst := π.step k
        have hch := unfoldMap_child P (π.node k) (π.valid k) ⟨π.dir k, π.dir_lt k⟩
        simpa [hst] using hch
      have hnext_lt : expandIdx P π (k + 1) < expandIdx P π (k + 1 + 1) :=
        expandIdx_strictMono P π (Nat.lt_succ_self (k + 1))
      by_cases hm0 : m = expandIdx P π k
      · have hnode_m : nodeFn m = unfoldMap P (π.node k) (π.valid k) := by
          dsimp only [nodeFn]
          have hbk : block m = k := hk_def.symm
          simp only [hbk]
          simp only [hm0, ↓reduceIte]
        by_cases hbud : (P.companion (unfoldMap P (π.node k) (π.valid k) ++ [π.dir k])).isSome
        · have hlen : expandIdx P π (k + 1) = expandIdx P π k + 2 := by
            simp [expandIdx_succ, expandStepLen, hbud]
          have hbk1 : block (m + 1) = k :=
            expandBlock_unique P π (hblock (m + 1)) ⟨by omega, by omega⟩
          have hne : m + 1 ≠ expandIdx P π k := by omega
          have hnode_m1 : nodeFn (m + 1) = unfoldMap P (π.node k) (π.valid k) ++ [π.dir k] := by
            dsimp only [nodeFn]
            simp only [hbk1]
            simp only [hne, ↓reduceIte]
          rw [hnode_m, hnode_m1]
          exact Or.inr ⟨hspec.2.2, ⟨π.dir k, π.dir_lt k⟩, rfl⟩
        · have hlen : expandIdx P π (k + 1) = expandIdx P π k + 1 := by
            simp [expandIdx_succ, expandStepLen, hbud]
          have hm1 : m + 1 = expandIdx P π (k + 1) := by omega
          have hbk1 : block (m + 1) = k + 1 :=
            expandBlock_unique P π (hblock (m + 1)) ⟨by omega, by omega⟩
          have hnode_m1 : nodeFn (m + 1) = unfoldMap P (π.node (k + 1)) (π.valid (k + 1)) := by
            dsimp only [nodeFn]
            simp only [hbk1]
            simp only [hm1, ↓reduceIte]
          have hnone : P.companion (unfoldMap P (π.node k) (π.valid k) ++ [π.dir k]) = none :=
            Option.not_isSome_iff_eq_none.mp hbud
          have hres : unfoldMap P (π.node (k + 1)) (π.valid (k + 1)) =
              unfoldMap P (π.node k) (π.valid k) ++ [π.dir k] := by
            rw [hnext_u, P.resolveBud_of_none hnone]
          rw [hnode_m, hnode_m1, hres]
          exact Or.inr ⟨hspec.2.2, ⟨π.dir k, π.dir_lt k⟩, rfl⟩
      · have hnode_m : nodeFn m = unfoldMap P (π.node k) (π.valid k) ++ [π.dir k] := by
          dsimp only [nodeFn]
          have hbk : block m = k := hk_def.symm
          simp only [hbk]
          simp only [hm0, ↓reduceIte]
        have hbud : (P.companion (unfoldMap P (π.node k) (π.valid k) ++ [π.dir k])).isSome := by
          by_contra hno
          have hlen : expandIdx P π (k + 1) = expandIdx P π k + 1 := by
            simp [expandIdx_succ, expandStepLen, hno]
          omega
        have hlen : expandIdx P π (k + 1) = expandIdx P π k + 2 := by
          simp [expandIdx_succ, expandStepLen, hbud]
        have hm1 : m + 1 = expandIdx P π (k + 1) := by omega
        have hbk1 : block (m + 1) = k + 1 :=
          expandBlock_unique P π (hblock (m + 1)) ⟨by omega, by omega⟩
        have hnode_m1 : nodeFn (m + 1) = unfoldMap P (π.node (k + 1)) (π.valid (k + 1)) := by
          dsimp only [nodeFn]
          simp only [hbk1]
          simp only [hm1, ↓reduceIte]
        rcases Option.isSome_iff_exists.mp hbud with ⟨c, hc⟩
        have hres : unfoldMap P (π.node (k + 1)) (π.valid (k + 1)) = c := by
          rw [hnext_u, P.resolveBud_of_some hc]
        rw [hnode_m, hnode_m1, hres]
        exact Or.inl hc }

private theorem expandPath_node_at_idx (P : CyclicPreProof S)
    (π : InfPreProof.InfPath (unfoldPreProof P)) (k : ℕ) :
    (expandPath P π).node (expandIdx P π k) = unfoldMap P (π.node k) (π.valid k) := by
  dsimp only [expandPath]
  have hb := Classical.choose_spec (exists_expandBlock P π (expandIdx P π k))
  have hbk : Classical.choose (exists_expandBlock P π (expandIdx P π k)) = k :=
    expandBlock_unique P π hb ⟨le_refl _, expandIdx_strictMono P π (Nat.lt_succ_self k)⟩
  simp only [hbk, ↓reduceIte]

private theorem expandPath_node_bud (P : CyclicPreProof S)
    (π : InfPreProof.InfPath (unfoldPreProof P)) (k : ℕ)
    (hbud : (P.companion (unfoldMap P (π.node k) (π.valid k) ++ [π.dir k])).isSome) :
    (expandPath P π).node (expandIdx P π k + 1) =
      unfoldMap P (π.node k) (π.valid k) ++ [π.dir k] := by
  dsimp only [expandPath]
  have hb := Classical.choose_spec (exists_expandBlock P π (expandIdx P π k + 1))
  have hlen : expandIdx P π (k + 1) = expandIdx P π k + 2 := by
    simp [expandIdx_succ, expandStepLen, hbud]
  have hbk : Classical.choose (exists_expandBlock P π (expandIdx P π k + 1)) = k :=
    expandBlock_unique P π hb ⟨by omega, by omega⟩
  have hne : expandIdx P π k + 1 ≠ expandIdx P π k := by omega
  simp only [hbk, hne, ↓reduceIte]

/-- The tree unfolding `unfoldPreProof P.pre` of a cyclic proof `P` satisfies the global trace
condition, hence forms an infinitary proof `Pr^ω`. -/
@[expose]
def unfoldProof (P : CyclicProof S) : InfProof S where
  pre := unfoldPreProof P.pre
  gtc := (InfPreProof.globalTraceCondition_iff _).mpr fun π => by
    rw [InfPreProof.hasInfProgressingTrace_iff]
    let π' := expandPath P.pre π
    rcases (CyclicPreProof.hasInfProgressingTrace_iff _ _).mp
        ((CyclicPreProof.globalTraceCondition_iff _).mp P.gtc π') with
      ⟨j', C', prog', hstep', hinf'⟩
    let j₀ := j'
    have hj₀ : j' ≤ expandIdx P.pre π j₀ := expandIdx_le_self P.pre π j'
    let shift : ℕ → ℕ := fun k => expandIdx P.pre π (j₀ + k) - j'
    have hshift_eq : ∀ k, j' + shift k = expandIdx P.pre π (j₀ + k) := by
      intro k
      have hle : j' ≤ expandIdx P.pre π (j₀ + k) :=
        le_trans hj₀ ((expandIdx_strictMono P.pre π).monotone (Nat.le_add_right j₀ k))
      dsimp only [shift]
      omega
    refine ⟨j₀, fun k => C' (shift k), fun k => prog' (shift k), ?_, ?_⟩
    · intro k
      have hspec := unfoldMap_spec P.pre (π.node (j₀ + k)) (π.valid (j₀ + k))
      have hst_k := (CyclicPreProof.cyclicStepTrace_iff _ _ _ _ _ _).mp (hstep' (shift k))
      rw [hshift_eq k, expandPath_node_at_idx P.pre π (j₀ + k)] at hst_k
      have hprems_eq := unfoldPreProof_prems P.pre (π.node (j₀ + k)) (π.valid (j₀ + k))
      by_cases hbud :
          (P.pre.companion (unfoldMap P.pre (π.node (j₀ + k)) (π.valid (j₀ + k)) ++
            [π.dir (j₀ + k)])).isSome
      · have hlen : expandIdx P.pre π (j₀ + k + 1) = expandIdx P.pre π (j₀ + k) + 2 := by
          simp [expandIdx_succ, expandStepLen, hbud]
        have hsh_succ : shift (k + 1) = shift k + 2 := by
          have h1 := hshift_eq k
          have h2 := hshift_eq (k + 1)
          have hadd : j₀ + (k + 1) = j₀ + k + 1 := Nat.add_assoc j₀ k 1
          rw [hadd, hlen] at h2
          omega
        have hnode1 := expandPath_node_bud P.pre π (j₀ + k) hbud
        have hst_bud := (CyclicPreProof.cyclicStepTrace_iff _ _ _ _ _ _).mp (hstep' (shift k + 1))
        have hidx1 : j' + (shift k + 1) = expandIdx P.pre π (j₀ + k) + 1 := by
          have := hshift_eq k; omega
        have hidx2 : expandIdx P.pre π (j₀ + k) + 1 + 1 = expandIdx P.pre π (j₀ + (k + 1)) := by
          have hadd : j₀ + (k + 1) = j₀ + k + 1 := Nat.add_assoc j₀ k 1
          rw [hadd, hlen]
        rw [hidx1, hnode1, hidx2, expandPath_node_at_idx P.pre π (j₀ + (k + 1))] at hst_bud
        rcases Option.isSome_iff_exists.mp hbud with ⟨c, hc⟩
        have hCeq : C' (shift (k + 1)) = C' (shift k + 1) := by
          rw [hsh_succ]
          rcases hst_bud with ⟨_, _, _, hba⟩ | ⟨hnone, _⟩
          · exact hba
          · rw [hc] at hnone; cases hnone
        have hnode1' : π'.node (expandIdx P.pre π (j₀ + k) + 1) =
            unfoldMap P.pre (π.node (j₀ + k)) (π.valid (j₀ + k)) ++ [π.dir (j₀ + k)] := hnode1
        have hst_k' := hst_k
        rw [hnode1'] at hst_k'
        rcases hst_k' with ⟨hbad, _⟩ | ⟨_, i, hieq, hts⟩
        · rw [hspec.2.2] at hbad; cases hbad
        · have hival : i.val = π.dir (j₀ + k) := by
            have := List.append_cancel_left hieq
            exact List.singleton_inj.mp this.symm
          have hi_eq : i = ⟨π.dir (j₀ + k), π.dir_lt (j₀ + k)⟩ := Fin.ext hival
          subst hi_eq
          dsimp only
          rw [unfoldPreProof_rule, unfoldPreProof_seq, hprems_eq, hCeq]
          exact hts
      · have hlen : expandIdx P.pre π (j₀ + k + 1) = expandIdx P.pre π (j₀ + k) + 1 := by
          simp [expandIdx_succ, expandStepLen, hbud]
        have hsh_succ : shift (k + 1) = shift k + 1 := by
          have h1 := hshift_eq k
          have h2 := hshift_eq (k + 1)
          have hadd : j₀ + (k + 1) = j₀ + k + 1 := Nat.add_assoc j₀ k 1
          rw [hadd, hlen] at h2
          omega
        have hnone : P.pre.companion
            (unfoldMap P.pre (π.node (j₀ + k)) (π.valid (j₀ + k)) ++ [π.dir (j₀ + k)]) = none :=
          Option.not_isSome_iff_eq_none.mp hbud
        have hnext_eq :
            π'.node (expandIdx P.pre π (j₀ + k) + 1) =
              unfoldMap P.pre (π.node (j₀ + k)) (π.valid (j₀ + k)) ++ [π.dir (j₀ + k)] := by
          have h1 : expandIdx P.pre π (j₀ + k) + 1 = expandIdx P.pre π (j₀ + (k + 1)) := by
            rw [← Nat.add_assoc, hlen]
          rw [h1, expandPath_node_at_idx P.pre π (j₀ + (k + 1))]
          have hch := unfoldMap_child P.pre (π.node (j₀ + k)) (π.valid (j₀ + k))
            ⟨π.dir (j₀ + k), π.dir_lt (j₀ + k)⟩
          have hst := π.step (j₀ + k)
          have hadd : j₀ + (k + 1) = j₀ + k + 1 := Nat.add_assoc j₀ k 1
          simp only [hadd, hst]
          simpa [P.pre.resolveBud_of_none hnone] using hch
        rw [hnext_eq] at hst_k
        rcases hst_k with ⟨hbad, _⟩ | ⟨_, i, hieq, hts⟩
        · rw [hspec.2.2] at hbad; cases hbad
        · have hival : i.val = π.dir (j₀ + k) := by
            have := List.append_cancel_left hieq
            exact List.singleton_inj.mp this.symm
          have hi_eq : i = ⟨π.dir (j₀ + k), π.dir_lt (j₀ + k)⟩ := Fin.ext hival
          subst hi_eq
          dsimp only
          rw [unfoldPreProof_rule, unfoldPreProof_seq, hprems_eq, hsh_succ]
          exact hts
    · intro N
      rcases hinf' (shift N) with ⟨m, hm_ge, hm_prog⟩
      rcases exists_expandBlock P.pre π (j' + m) with ⟨k, hk_lo, hk_hi⟩
      have hk_ge : j₀ + N ≤ k := by
        by_contra hlt
        push Not at hlt
        have h1 : expandIdx P.pre π (k + 1) ≤ expandIdx P.pre π (j₀ + N) :=
          (expandIdx_strictMono P.pre π).monotone hlt
        have h2 := hshift_eq N
        omega
      have hm_at_start : j' + m = expandIdx P.pre π k := by
        by_contra hne
        have hbud :
            (P.pre.companion (unfoldMap P.pre (π.node k) (π.valid k) ++ [π.dir k])).isSome := by
          by_contra hno
          have hlen : expandIdx P.pre π (k + 1) = expandIdx P.pre π k + 1 := by
            simp [expandIdx_succ, expandStepLen, hno]
          omega
        have hlen : expandIdx P.pre π (k + 1) = expandIdx P.pre π k + 2 := by
          simp [expandIdx_succ, expandStepLen, hbud]
        have hm1 : j' + m = expandIdx P.pre π k + 1 := by omega
        have hst_m := (CyclicPreProof.cyclicStepTrace_iff _ _ _ _ _ _).mp (hstep' m)
        rw [hm1, expandPath_node_bud P.pre π k hbud] at hst_m
        rcases Option.isSome_iff_exists.mp hbud with ⟨c, hc⟩
        rcases hst_m with ⟨_, hprog_false, _, _⟩ | ⟨hnone, _⟩
        · rw [hm_prog] at hprog_false; cases hprog_false
        · rw [hc] at hnone; cases hnone
      refine ⟨k - j₀, by omega, ?_⟩
      dsimp only
      have hsh : shift (k - j₀) = m := by
        have h1 := hshift_eq (k - j₀)
        have h2 : j₀ + (k - j₀) = k := by omega
        rw [h2] at h1
        omega
      rw [hsh]
      exact hm_prog

@[simp]
theorem unfoldProof_pre (P : CyclicProof S) : (unfoldProof P).pre = unfoldPreProof P.pre := by
  rfl

/-- Lemma 2 (`lemm: prplus to promega`, `main.tex:555-571`):
Every cyclic proof `P` unfolds to an infinitary proof `Pr^ω` with the same conclusion, free
variables, and substitution set, together with a mapping `f^ω` preserving sequents, inference
rules, and traces (identifying each bud with its companion). -/
theorem unfold_cyclic_to_inf (P : CyclicProof S) :
    ∃ (Pω : InfProof S) (fω : ∀ p, Pω.pre.valid p → List ℕ),
      Pω.pre.conclusion = P.pre.conclusion ∧
      Pω.pre.fvSet = (P.pre.fv : Set Var) ∧
      Pω.pre.prsubst = P.pre.prsubst ∧
      fω [] Pω.pre.valid_root = [] ∧
      (∀ p hp, fω p hp ∈ P.pre.nodes ∧ P.pre.companion (fω p hp) = none) ∧
      (∀ p hp, Pω.pre.seq p hp = P.pre.seq (fω p hp)) ∧
      (∀ p hp, Pω.pre.rule p hp = P.pre.rule (fω p hp)) ∧
      (∀ p hp, Pω.pre.arity p hp = P.pre.arity (fω p hp)) ∧
      (∀ p hp (i : Fin (Pω.pre.arity p hp)),
        fω (p ++ [i.val]) ((Pω.pre.valid_child p hp i.val).2 i.isLt) =
          P.pre.resolveBud (fω p hp ++ [i.val])) ∧
      (∀ p hp (i : Fin (Pω.pre.arity p hp)) (h : Pω.pre.arity p hp = P.pre.arity (fω p hp))
          a b prog,
        S.TraceStep (P.pre.rule (fω p hp)) (P.pre.seq (fω p hp)) (P.pre.prems (fω p hp))
          (Fin.cast h i) a b prog →
        S.TraceStep (Pω.pre.rule p hp) (Pω.pre.seq p hp) (Pω.pre.prems p hp)
          i a b prog) := by
  refine ⟨unfoldProof P, unfoldMap P.pre, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [InfPreProof.conclusion_eq, CyclicPreProof.conclusion_eq]
    rfl
  · ext x
    rw [InfPreProof.mem_fvSet_iff, Finset.mem_coe, CyclicPreProof.mem_fv_iff]
    constructor
    · rintro ⟨p, hp, hx⟩
      exact ⟨unfoldMap P.pre p hp, (unfoldMap_spec P.pre p hp).2.1, hx⟩
    · rintro ⟨u, hu, hx⟩
      have hvalid : (unfoldPreProof P.pre).valid u := by
        change (unfoldNode P.pre u).isSome
        rw [unfoldNode_of_mem P.pre hu]
        rfl
      refine ⟨u, hvalid, ?_⟩
      change x ∈ S.fv (P.pre.seq (unfoldMap P.pre u hvalid))
      have hmap : unfoldMap P.pre u hvalid = P.pre.resolveBud u := by
        apply Option.some.inj
        rw [← unfoldMapVal_eq P.pre u hvalid, unfoldNode_of_mem P.pre hu]
      rw [hmap, P.pre.seq_resolveBud hu]
      exact hx
  · ext θ
    rw [InfPreProof.mem_prsubst_iff, CyclicPreProof.mem_prsubst_iff]
    constructor
    · rintro ⟨p, hp, hsub⟩
      have hsp := unfoldMap_spec P.pre p hp
      exact ⟨unfoldMap P.pre p hp, hsp.2.1, hsp.2.2, hsub⟩
    · rintro ⟨u, hu, hnone, hsub⟩
      have hvalid : (unfoldPreProof P.pre).valid u := by
        change (unfoldNode P.pre u).isSome
        rw [unfoldNode_of_mem P.pre hu]
        rfl
      have hmap : unfoldMap P.pre u hvalid = u := by
        apply Option.some.inj
        rw [← unfoldMapVal_eq P.pre u hvalid, unfoldNode_of_mem P.pre hu,
          P.pre.resolveBud_of_none hnone]
      refine ⟨u, hvalid, ?_⟩
      change S.asSubst (P.pre.rule (unfoldMap P.pre u hvalid)) = some θ
      rw [hmap]
      exact hsub
  · intro p hp
    exact (unfoldMap_spec P.pre p hp).2
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
  · intro p hp i
    exact unfoldMap_child P.pre p hp i
  · intro p hp i _ a b prog hts
    have hp' : (unfoldPreProof P.pre).valid p := hp
    have hprems := unfoldPreProof_prems P.pre p hp'
    exact hprems.symm ▸ hts

end TreeUnfolding

end Papers.arxiv_2510_14749
