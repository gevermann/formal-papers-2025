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
import Papers.arxiv_2510_14749.LiftBase

/-!
# Finite Derivation Gadgets for Composite Substitution Elimination

This module defines `BridgeGadget`, a finite bud-free derivation tree bridging a conclusion
sequent `eTop` to a designated open exit leaf `eBot` with atomic-only internal `(Subst)` rules
and a deterministic non-progressing trace lift along its spine, together with atomic-step
construction (`BridgeGadget.ofAtomic`), boundary relabeling (`BridgeGadget.congr`), and vertical
composition (`BridgeGadget.trans`). It underpins both Lemma 1 (`CompositeElim.lean`) and the
cut-free `CLKID_- + (fresh L)` admissibility result (`OtherSystems.lean`).
-/

namespace Papers.arxiv_2510_14749

open FirstOrder (Language)

public section

section BridgeGadgets

universe u v w

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]

/-- Transport `S.ValidRule` across equal arities, rules, conclusions, and premises. -/
theorem validRule_cast {S : CyclicSystem L Var} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {r₁ r₂ : S.Rule} (hr : r₁ = r₂) {e₁ e₂ : S.Seq} (he : e₁ = e₂)
    {p₁ : Fin n₁ → S.Seq} {p₂ : Fin n₂ → S.Seq} (hp : ∀ i, p₁ i = p₂ (Fin.cast hn i))
    (hv : S.ValidRule r₂ e₂ p₂) : S.ValidRule r₁ e₁ p₁ := by
  subst hn hr he
  exact (congrArg (S.ValidRule r₁ e₁) (funext hp)).mpr hv

/-- A finite, bud-free derivation tree bridging conclusion `eTop` (at root `[]`) to a single open
leaf `exit ≠ []` labeled `eBot`, with all other leaves closed (`arity = 0`), all internal
`(Subst)` rules atomic, and a deterministic non-progressing trace lift along the unique spine
from `[]` to `exit`. -/
structure BridgeGadget (S : CyclicSystem L Var) (eTop eBot : S.Seq)
    (traceMap : S.IndAtom → S.IndAtom) where
  /-- Finite set of tree addresses in the gadget. -/
  nodes : Finset (List ℕ)
  /-- Root belongs to the gadget. -/
  root_mem : [] ∈ nodes
  /-- Addresses are closed under taking parents. -/
  parent_mem : ∀ p i, p ++ [i] ∈ nodes → p ∈ nodes
  /-- Sequent at each gadget node. -/
  seq : List ℕ → S.Seq
  /-- Rule applied at each non-exit node. -/
  rule : List ℕ → S.Rule
  /-- Number of premises at each non-exit node. -/
  arity : List ℕ → ℕ
  /-- Unique open exit address where the original premise subtree will be grafted. -/
  exit : List ℕ
  /-- Exit address belongs to `nodes`. -/
  exit_mem : exit ∈ nodes
  /-- Exit address is nonempty (at least one inference step). -/
  exit_ne_nil : exit ≠ []
  /-- Children of non-exit nodes match `0 .. arity p - 1`. -/
  child_mem : ∀ p ∈ nodes, p ≠ exit → ∀ i, (p ++ [i] ∈ nodes) ↔ i < arity p
  /-- The exit leaf has no children in the gadget. -/
  exit_no_child : ∀ i, exit ++ [i] ∉ nodes
  /-- Every non-exit node is a valid inference rule instance. -/
  rule_valid : ∀ p ∈ nodes, p ≠ exit →
    S.ValidRule (rule p) (seq p) (fun i : Fin (arity p) => seq (p ++ [i.val]))
  /-- Root sequent equals `eTop`. -/
  root_seq : seq [] = eTop
  /-- Exit sequent equals `eBot`. -/
  exit_seq : seq exit = eBot
  /-- Every `(Subst)` rule occurring inside the gadget is atomic. -/
  all_atomic : ∀ p ∈ nodes, p ≠ exit → ∀ σ, S.asSubst (rule p) = some σ → σ.IsAtomic
  /-- Non-progressing trace lift along the unique spine from `[]` to `exit`. -/
  spine_trace : ∀ a ∈ S.antAtoms eBot,
    ∃ f : Fin (exit.length + 1) → S.IndAtom,
      f ⟨0, Nat.zero_lt_succ _⟩ = traceMap a ∧
      f ⟨exit.length, Nat.lt_succ_self _⟩ = a ∧
      ∀ (k : Fin exit.length),
        ∃ (hlt : exit[k.val] < arity (exit.take k.val)),
          S.TraceStep (rule (exit.take k.val)) (seq (exit.take k.val))
            (fun i => seq (exit.take k.val ++ [i.val]))
            ⟨exit[k.val], hlt⟩ (f ⟨k.val, by omega⟩) (f ⟨k.val + 1, by omega⟩) false

namespace BridgeGadget

variable {S : CyclicSystem L Var} {eTop eBot : S.Seq} {traceMap : S.IndAtom → S.IndAtom}

theorem mem_of_append (G : BridgeGadget S eTop eBot traceMap) {l₁ l₂ : List ℕ}
    (h : l₁ ++ l₂ ∈ G.nodes) : l₁ ∈ G.nodes := by
  induction l₂ using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton l₂ i ih =>
    rw [← List.append_assoc] at h
    exact ih (G.parent_mem (l₁ ++ l₂) i h)

theorem eq_exit_of_prefix (G : BridgeGadget S eTop eBot traceMap) {g : List ℕ}
    (hg : g ∈ G.nodes) (hpfx : G.exit <+: g) : g = G.exit := by
  rcases hpfx with ⟨r, rfl⟩
  cases r with
  | nil => simp
  | cons a r' =>
    have hmem : G.exit ++ [a] ∈ G.nodes :=
      G.mem_of_append (l₁ := G.exit ++ [a]) (l₂ := r') (by simpa [List.append_assoc] using hg)
    exact absurd hmem (G.exit_no_child a)

theorem arity_root_pos (G : BridgeGadget S eTop eBot traceMap) : 0 < G.arity [] := by
  cases h : G.exit with
  | nil => exact absurd h G.exit_ne_nil
  | cons d rest =>
    have hmem : [] ++ [d] ∈ G.nodes :=
      G.mem_of_append (l₁ := [d]) (l₂ := rest) (by simpa [h] using G.exit_mem)
    have hlt := (G.child_mem [] G.root_mem G.exit_ne_nil.symm d).mp hmem
    omega

/-- A 1-step gadget consisting of a single atomic `(Subst σ)` rule. -/
def ofAtomic (e : S.Seq) (σ : Subst L Var) (hσ : σ.IsAtomic) :
    BridgeGadget S (S.substSeq e σ) e (fun a => S.substAtom a σ) where
  nodes := {[], [0]}
  root_mem := by simp
  parent_mem p i hp := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h1 | h2
    · cases p <;> simp at h1
    · cases p with
      | nil => simp
      | cons a p' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        rcases h2 with ⟨_, h2'⟩
        cases p' <;> simp at h2'
  seq p := if p = [] then S.substSeq e σ else e
  rule _ := S.mkSubst σ
  arity p := if p = [] then 1 else 0
  exit := [0]
  exit_mem := by simp
  exit_ne_nil := by decide
  child_mem p hp hne i := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simp only [List.nil_append, Finset.mem_insert, Finset.mem_singleton, List.cons_ne_self,
        false_or, List.cons.injEq, and_true, ↓reduceIte, Nat.lt_one_iff]
    · exact absurd rfl hne
  exit_no_child i h := by simp at h
  rule_valid p hp hne := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [S.validRule_subst_iff (S.asSubst_mkSubst σ)]
      exact ⟨rfl, rfl⟩
    · exact absurd rfl hne
  root_seq := by simp
  exit_seq := by simp
  all_atomic p _ _ τ hτ := by
    rw [S.asSubst_mkSubst] at hτ
    cases hτ
    exact hσ
  spine_trace a ha := by
    refine ⟨fun k => if k.val = 0 then S.substAtom a σ else a, by simp, by simp, ?_⟩
    intro k
    have hk : k.val = 0 := by have hlt : k.val < 1 := k.isLt; omega
    have h0 : k = ⟨0, by decide⟩ := Fin.ext hk
    subst h0
    refine ⟨by simp, ?_⟩
    have hval : S.ValidRule (S.mkSubst σ) (S.substSeq e σ) (fun (_ : Fin 1) => e) :=
      (S.validRule_subst_iff (S.asSubst_mkSubst σ)).mpr ⟨rfl, rfl⟩
    exact (S.traceStep_subst_iff (S.asSubst_mkSubst σ) hval).mpr ⟨rfl, ha, rfl⟩

@[simp]
theorem ofAtomic_rule (e : S.Seq) (σ : Subst L Var) (hσ : σ.IsAtomic) (p : List ℕ) :
    (ofAtomic (S := S) e σ hσ).rule p = S.mkSubst σ := by
  rfl

/-- Re-label the boundary sequents and trace map of a `BridgeGadget` along equalities. -/
def congr {eTop' eBot' : S.Seq} {map' : S.IndAtom → S.IndAtom}
    (G : BridgeGadget S eTop eBot traceMap)
    (hTop : eTop = eTop') (hBot : eBot = eBot')
    (hmap : ∀ a ∈ S.antAtoms eBot', traceMap a = map' a) :
    BridgeGadget S eTop' eBot' map' where
  nodes := G.nodes
  root_mem := G.root_mem
  parent_mem := G.parent_mem
  seq := G.seq
  rule := G.rule
  arity := G.arity
  exit := G.exit
  exit_mem := G.exit_mem
  exit_ne_nil := G.exit_ne_nil
  child_mem := G.child_mem
  exit_no_child := G.exit_no_child
  rule_valid := G.rule_valid
  root_seq := G.root_seq.trans hTop
  exit_seq := G.exit_seq.trans hBot
  all_atomic := G.all_atomic
  spine_trace a ha := by
    rcases G.spine_trace a (hBot ▸ ha) with ⟨f, hf0, hfe, hstep⟩
    exact ⟨f, hf0.trans (hmap a ha), hfe, hstep⟩

@[simp]
theorem congr_nodes {eTop' eBot' : S.Seq} {map' : S.IndAtom → S.IndAtom}
    (G : BridgeGadget S eTop eBot traceMap) (hTop : eTop = eTop') (hBot : eBot = eBot')
    (hmap : ∀ a ∈ S.antAtoms eBot', traceMap a = map' a) :
    (G.congr hTop hBot hmap).nodes = G.nodes := by
  rfl

@[simp]
theorem congr_exit {eTop' eBot' : S.Seq} {map' : S.IndAtom → S.IndAtom}
    (G : BridgeGadget S eTop eBot traceMap) (hTop : eTop = eTop') (hBot : eBot = eBot')
    (hmap : ∀ a ∈ S.antAtoms eBot', traceMap a = map' a) :
    (G.congr hTop hBot hmap).exit = G.exit := by
  rfl

@[simp]
theorem congr_rule {eTop' eBot' : S.Seq} {map' : S.IndAtom → S.IndAtom}
    (G : BridgeGadget S eTop eBot traceMap) (hTop : eTop = eTop') (hBot : eBot = eBot')
    (hmap : ∀ a ∈ S.antAtoms eBot', traceMap a = map' a) (p : List ℕ) :
    (G.congr hTop hBot hmap).rule p = G.rule p := by
  rfl

/-- Vertical composition of two `BridgeGadget`s by grafting `G₂` at `G₁.exit`. -/
def trans {e₁ e₂ e₃ : S.Seq} {map₁ map₂ : S.IndAtom → S.IndAtom}
    (G₁ : BridgeGadget S e₁ e₂ map₁) (G₂ : BridgeGadget S e₂ e₃ map₂)
    (hmap₂ : ∀ a ∈ S.antAtoms e₃, map₂ a ∈ S.antAtoms e₂) :
    BridgeGadget S e₁ e₃ (map₁ ∘ map₂) where
  nodes := G₁.nodes ∪ G₂.nodes.image (G₁.exit ++ ·)
  root_mem := Finset.mem_union_left _ G₁.root_mem
  parent_mem p i hp := by
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact Finset.mem_union_left _ (G₁.parent_mem p i h1)
    · rcases Finset.mem_image.mp h2 with ⟨g, hg, hEq⟩
      cases g using List.reverseRecOn with
      | nil =>
        simp only [List.append_nil] at hEq
        exact Finset.mem_union_left _ (G₁.parent_mem p i (hEq ▸ G₁.exit_mem))
      | append_singleton g' j =>
        rw [← List.append_assoc] at hEq
        have hEq' := List.append_inj_left' hEq rfl
        rw [← hEq']
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g', G₂.parent_mem g' j hg, rfl⟩)
  seq q := if G₁.exit <+: q then G₂.seq (q.drop G₁.exit.length) else G₁.seq q
  rule q := if G₁.exit <+: q then G₂.rule (q.drop G₁.exit.length) else G₁.rule q
  arity q := if G₁.exit <+: q then G₂.arity (q.drop G₁.exit.length) else G₁.arity q
  exit := G₁.exit ++ G₂.exit
  exit_mem := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨G₂.exit, G₂.exit_mem, rfl⟩)
  exit_ne_nil := fun h => G₁.exit_ne_nil (List.append_eq_nil_iff.mp h).1
  child_mem p hp hne i := by
    by_cases hpfx : G₁.exit <+: p
    · rcases hpfx with ⟨g, rfl⟩
      have hg_mem : g ∈ G₂.nodes := by
        rcases Finset.mem_union.mp hp with h1 | h2
        · have hg0 : G₁.exit ++ g = G₁.exit := G₁.eq_exit_of_prefix h1 ⟨g, rfl⟩
          have : g = [] := by simpa using hg0
          subst this; exact G₂.root_mem
        · rcases Finset.mem_image.mp h2 with ⟨g', hg', hEq⟩
          have : g' = g := List.append_cancel_left hEq
          exact this ▸ hg'
      have hg_ne : g ≠ G₂.exit := fun h => hne (by rw [h])
      have hpfx' : G₁.exit <+: G₁.exit ++ g := ⟨g, rfl⟩
      simp only [hpfx', ↓reduceIte, List.drop_left]
      constructor
      · intro hch
        rcases Finset.mem_union.mp hch with h1 | h2
        · have hEq := G₁.eq_exit_of_prefix h1 ⟨g ++ [i], by rw [List.append_assoc]⟩
          simp [List.append_assoc] at hEq
        · rcases Finset.mem_image.mp h2 with ⟨g', hg', hEq⟩
          rw [List.append_assoc] at hEq
          have : g' = g ++ [i] := List.append_cancel_left hEq
          exact (G₂.child_mem g hg_mem hg_ne i).mp (this ▸ hg')
      · intro hlt
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g ++ [i], ?_, by simp⟩)
        exact (G₂.child_mem g hg_mem hg_ne i).mpr hlt
    · have hp1 : p ∈ G₁.nodes := by
        rcases Finset.mem_union.mp hp with h1 | h2
        · exact h1
        · rcases Finset.mem_image.mp h2 with ⟨g, _, hEq⟩
          exact absurd ⟨g, hEq⟩ hpfx
      have hp_ne : p ≠ G₁.exit := fun h => hpfx (h ▸ List.prefix_refl _)
      simp only [hpfx, ↓reduceIte]
      constructor
      · intro hch
        rcases Finset.mem_union.mp hch with h1 | h2
        · exact (G₁.child_mem p hp1 hp_ne i).mp h1
        · rcases Finset.mem_image.mp h2 with ⟨g, hg, hEq⟩
          cases g using List.reverseRecOn with
          | nil =>
            simp only [List.append_nil] at hEq
            exact (G₁.child_mem p hp1 hp_ne i).mp (hEq ▸ G₁.exit_mem)
          | append_singleton g' j =>
            rw [← List.append_assoc] at hEq
            have hpEq := List.append_inj_left' hEq rfl
            exact absurd ⟨g', hpEq⟩ hpfx
      · intro hlt
        exact Finset.mem_union_left _ ((G₁.child_mem p hp1 hp_ne i).mpr hlt)
  exit_no_child i h := by
    rcases Finset.mem_union.mp h with h1 | h2
    · have hEq := G₁.eq_exit_of_prefix h1 ⟨G₂.exit ++ [i], by rw [List.append_assoc]⟩
      simp [List.append_assoc] at hEq
    · rcases Finset.mem_image.mp h2 with ⟨g, hg, hEq⟩
      rw [List.append_assoc] at hEq
      have : g = G₂.exit ++ [i] := List.append_cancel_left hEq
      exact G₂.exit_no_child i (this ▸ hg)
  rule_valid p hp hne := by
    by_cases hpfx : G₁.exit <+: p
    · rcases hpfx with ⟨g, rfl⟩
      have hg_mem : g ∈ G₂.nodes := by
        rcases Finset.mem_union.mp hp with h1 | h2
        · have hg0 : G₁.exit ++ g = G₁.exit := G₁.eq_exit_of_prefix h1 ⟨g, rfl⟩
          have : g = [] := by simpa using hg0
          subst this; exact G₂.root_mem
        · rcases Finset.mem_image.mp h2 with ⟨g', hg', hEq⟩
          exact (List.append_cancel_left hEq) ▸ hg'
      have hg_ne : g ≠ G₂.exit := fun h => hne (by rw [h])
      have hpfx' : G₁.exit <+: G₁.exit ++ g := ⟨g, rfl⟩
      refine validRule_cast (by simp only [hpfx', ↓reduceIte, List.drop_left])
        (by simp only [hpfx', ↓reduceIte, List.drop_left])
        (by simp only [hpfx', ↓reduceIte, List.drop_left]) ?_ (G₂.rule_valid g hg_mem hg_ne)
      intro i
      have hi : G₁.exit <+: (G₁.exit ++ g) ++ [i.val] := ⟨g ++ [i.val], by rw [List.append_assoc]⟩
      simp only [hi, ↓reduceIte]
      rw [List.append_assoc, List.drop_left]
      rfl
    · have hp1 : p ∈ G₁.nodes := by
        rcases Finset.mem_union.mp hp with h1 | h2
        · exact h1
        · rcases Finset.mem_image.mp h2 with ⟨g, _, hEq⟩
          exact absurd ⟨g, hEq⟩ hpfx
      have hp_ne : p ≠ G₁.exit := fun h => hpfx (h ▸ List.prefix_refl _)
      have har_eq : (if G₁.exit <+: p then G₂.arity (p.drop G₁.exit.length) else G₁.arity p) =
          G₁.arity p := by simp only [hpfx, ↓reduceIte]
      refine validRule_cast har_eq (by simp only [hpfx, ↓reduceIte])
        (by simp only [hpfx, ↓reduceIte]) ?_ (G₁.rule_valid p hp1 hp_ne)
      intro i
      by_cases hi : G₁.exit <+: p ++ [i.val]
      · have hmem : p ++ [i.val] ∈ G₁.nodes :=
          (G₁.child_mem p hp1 hp_ne i.val).mpr (Fin.cast har_eq i).isLt
        have hEq : p ++ [i.val] = G₁.exit := G₁.eq_exit_of_prefix hmem hi
        simp only [hi, ↓reduceIte]
        rw [hEq, List.drop_length, G₂.root_seq]
        exact G₁.exit_seq.symm.trans (congrArg G₁.seq hEq.symm)
      · simp only [hi, ↓reduceIte]; rfl
  root_seq := by
    have hnot : ¬ G₁.exit <+: [] := fun h => G₁.exit_ne_nil (List.eq_nil_of_prefix_nil h)
    simp only [hnot, ↓reduceIte]
    exact G₁.root_seq
  exit_seq := by
    have hpfx : G₁.exit <+: G₁.exit ++ G₂.exit := ⟨G₂.exit, rfl⟩
    simp only [hpfx, ↓reduceIte, List.drop_left]
    exact G₂.exit_seq
  all_atomic p hp hne σ hσ := by
    by_cases hpfx : G₁.exit <+: p
    · rcases hpfx with ⟨g, rfl⟩
      have hg_mem : g ∈ G₂.nodes := by
        rcases Finset.mem_union.mp hp with h1 | h2
        · have hg0 : G₁.exit ++ g = G₁.exit := G₁.eq_exit_of_prefix h1 ⟨g, rfl⟩
          have : g = [] := by simpa using hg0
          subst this; exact G₂.root_mem
        · rcases Finset.mem_image.mp h2 with ⟨g', hg', hEq⟩
          exact (List.append_cancel_left hEq) ▸ hg'
      have hg_ne : g ≠ G₂.exit := fun h => hne (by rw [h])
      have hpfx' : G₁.exit <+: G₁.exit ++ g := ⟨g, rfl⟩
      simp only [hpfx', ↓reduceIte, List.drop_left] at hσ
      exact G₂.all_atomic g hg_mem hg_ne σ hσ
    · have hp1 : p ∈ G₁.nodes := by
        rcases Finset.mem_union.mp hp with h1 | h2
        · exact h1
        · rcases Finset.mem_image.mp h2 with ⟨g, _, hEq⟩
          exact absurd ⟨g, hEq⟩ hpfx
      have hp_ne : p ≠ G₁.exit := fun h => hpfx (h ▸ List.prefix_refl _)
      simp only [hpfx, ↓reduceIte] at hσ
      exact G₁.all_atomic p hp1 hp_ne σ hσ
  spine_trace a ha := by
    rcases G₂.spine_trace a ha with ⟨f₂, hf₂0, hf₂e, hstep₂⟩
    rcases G₁.spine_trace (map₂ a) (hmap₂ a ha) with ⟨f₁, hf₁0, hf₁e, hstep₁⟩
    let f : Fin ((G₁.exit ++ G₂.exit).length + 1) → S.IndAtom := fun idx =>
      if h : idx.val ≤ G₁.exit.length then f₁ ⟨idx.val, by omega⟩
      else f₂ ⟨idx.val - G₁.exit.length, by have := idx.isLt; simp at this; omega⟩
    have hf0 : f ⟨0, Nat.zero_lt_succ _⟩ = (map₁ ∘ map₂) a := by
      dsimp only [f]
      simp only [Nat.zero_le, ↓reduceDIte]
      exact hf₁0
    have hfe : f ⟨(G₁.exit ++ G₂.exit).length, Nat.lt_succ_self _⟩ = a := by
      have hgt : ¬ (G₁.exit ++ G₂.exit).length ≤ G₁.exit.length := by
        have h2pos : 0 < G₂.exit.length := List.length_pos_of_ne_nil G₂.exit_ne_nil
        simp; omega
      dsimp only [f]
      simp only [hgt, ↓reduceDIte]
      have hsub : (G₁.exit ++ G₂.exit).length - G₁.exit.length = G₂.exit.length := by simp
      convert hf₂e using 2
      exact Fin.ext hsub
    refine ⟨f, hf0, hfe, ?_⟩
    intro k
    by_cases hk : k.val < G₁.exit.length
    · have htake : (G₁.exit ++ G₂.exit).take k.val = G₁.exit.take k.val := by
        rw [List.take_append_of_le_length (by omega)]
      have hget : (G₁.exit ++ G₂.exit)[k.val] = G₁.exit[k.val] :=
        List.getElem_append_left hk
      have hnotpfx : ¬ G₁.exit <+: G₁.exit.take k.val := by
        intro hp
        have hlen := hp.length_le
        rw [List.length_take_of_le (by omega)] at hlen
        omega
      rcases hstep₁ ⟨k.val, hk⟩ with ⟨hlt₁, hts₁⟩
      have har_eq : (if G₁.exit <+: (G₁.exit ++ G₂.exit).take k.val
          then G₂.arity (((G₁.exit ++ G₂.exit).take k.val).drop G₁.exit.length)
          else G₁.arity ((G₁.exit ++ G₂.exit).take k.val)) = G₁.arity (G₁.exit.take k.val) := by
        rw [htake]; simp only [hnotpfx, ↓reduceIte]
      refine ⟨by rw [hget, har_eq]; exact hlt₁, ?_⟩
      have hf_k : f ⟨k.val, by omega⟩ = f₁ ⟨k.val, by omega⟩ := by
        have hle : k.val ≤ G₁.exit.length := by omega
        dsimp only [f]; simp only [hle, ↓reduceDIte]
      have hf_k1 : f ⟨k.val + 1, by omega⟩ = f₁ ⟨k.val + 1, by omega⟩ := by
        have hle : k.val + 1 ≤ G₁.exit.length := by omega
        dsimp only [f]; simp only [hle, ↓reduceDIte]
      have hrule_eq : (if G₁.exit <+: (G₁.exit ++ G₂.exit).take k.val
          then G₂.rule (((G₁.exit ++ G₂.exit).take k.val).drop G₁.exit.length)
          else G₁.rule ((G₁.exit ++ G₂.exit).take k.val)) = G₁.rule (G₁.exit.take k.val) := by
        rw [htake]; simp only [hnotpfx, ↓reduceIte]
      have hseq_eq : (if G₁.exit <+: (G₁.exit ++ G₂.exit).take k.val
          then G₂.seq (((G₁.exit ++ G₂.exit).take k.val).drop G₁.exit.length)
          else G₁.seq ((G₁.exit ++ G₂.exit).take k.val)) = G₁.seq (G₁.exit.take k.val) := by
        rw [htake]; simp only [hnotpfx, ↓reduceIte]
      have htake_mem : G₁.exit.take k.val ∈ G₁.nodes :=
        G₁.mem_of_append (l₂ := G₁.exit.drop k.val) (by simpa using G₁.exit_mem)
      have htake_ne : G₁.exit.take k.val ≠ G₁.exit := by
        intro hEq
        have hlen := congrArg List.length hEq
        rw [List.length_take_of_le (by omega)] at hlen
        omega
      refine traceStep_cast har_eq hrule_eq hseq_eq ?_ hget hf_k hf_k1 hts₁
      intro i
      have hi_lt : i.val < G₁.arity (G₁.exit.take k.val) := har_eq ▸ i.isLt
      change (if G₁.exit <+: (G₁.exit ++ G₂.exit).take k.val ++ [i.val]
          then G₂.seq (((G₁.exit ++ G₂.exit).take k.val ++ [i.val]).drop G₁.exit.length)
          else G₁.seq ((G₁.exit ++ G₂.exit).take k.val ++ [i.val])) =
        G₁.seq (G₁.exit.take k.val ++ [i.val])
      generalize i.val = iv at hi_lt ⊢
      rw [htake]
      by_cases hi : G₁.exit <+: G₁.exit.take k.val ++ [iv]
      · have hmem : G₁.exit.take k.val ++ [iv] ∈ G₁.nodes :=
          (G₁.child_mem _ htake_mem htake_ne iv).mpr hi_lt
        have hEq := G₁.eq_exit_of_prefix hmem hi
        simp only [hi, ↓reduceIte]
        rw [hEq, List.drop_length, G₂.root_seq, G₁.exit_seq]
      · simp only [hi, ↓reduceIte]
    · have hk2 : k.val - G₁.exit.length < G₂.exit.length := by
        have := k.isLt; simp at this; omega
      have htake : (G₁.exit ++ G₂.exit).take k.val =
          G₁.exit ++ G₂.exit.take (k.val - G₁.exit.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      have hget : (G₁.exit ++ G₂.exit)[k.val] = G₂.exit[k.val - G₁.exit.length] :=
        List.getElem_append_right (by omega)
      have hpfx : G₁.exit <+: G₁.exit ++ G₂.exit.take (k.val - G₁.exit.length) := ⟨_, rfl⟩
      rcases hstep₂ ⟨k.val - G₁.exit.length, hk2⟩ with ⟨hlt₂, hts₂⟩
      have har_eq : (if G₁.exit <+: (G₁.exit ++ G₂.exit).take k.val
          then G₂.arity (((G₁.exit ++ G₂.exit).take k.val).drop G₁.exit.length)
          else G₁.arity ((G₁.exit ++ G₂.exit).take k.val)) =
          G₂.arity (G₂.exit.take (k.val - G₁.exit.length)) := by
        rw [htake]; simp only [hpfx, ↓reduceIte, List.drop_left]
      refine ⟨by rw [hget, har_eq]; exact hlt₂, ?_⟩
      have hf_k : f ⟨k.val, by omega⟩ = f₂ ⟨k.val - G₁.exit.length, by omega⟩ := by
        by_cases heq : k.val = G₁.exit.length
        · have hle : k.val ≤ G₁.exit.length := by omega
          dsimp only [f]; simp only [hle, ↓reduceDIte]
          have h1 : (⟨k.val, by omega⟩ : Fin (G₁.exit.length + 1)) =
              ⟨G₁.exit.length, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; exact heq)
          have h2 : (⟨k.val - G₁.exit.length, by omega⟩ : Fin (G₂.exit.length + 1)) =
              ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp only; omega)
          rw [h1, h2, hf₁e, hf₂0]
        · have hgt : ¬ k.val ≤ G₁.exit.length := by omega
          dsimp only [f]; simp only [hgt, ↓reduceDIte]
      have hf_k1 : f ⟨k.val + 1, by omega⟩ = f₂ ⟨k.val - G₁.exit.length + 1, by omega⟩ := by
        have hgt : ¬ k.val + 1 ≤ G₁.exit.length := by omega
        dsimp only [f]; simp only [hgt, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp only; omega)
      have hrule_eq : (if G₁.exit <+: (G₁.exit ++ G₂.exit).take k.val
          then G₂.rule (((G₁.exit ++ G₂.exit).take k.val).drop G₁.exit.length)
          else G₁.rule ((G₁.exit ++ G₂.exit).take k.val)) =
          G₂.rule (G₂.exit.take (k.val - G₁.exit.length)) := by
        rw [htake]; simp only [hpfx, ↓reduceIte, List.drop_left]
      have hseq_eq : (if G₁.exit <+: (G₁.exit ++ G₂.exit).take k.val
          then G₂.seq (((G₁.exit ++ G₂.exit).take k.val).drop G₁.exit.length)
          else G₁.seq ((G₁.exit ++ G₂.exit).take k.val)) =
          G₂.seq (G₂.exit.take (k.val - G₁.exit.length)) := by
        rw [htake]; simp only [hpfx, ↓reduceIte, List.drop_left]
      refine traceStep_cast har_eq hrule_eq hseq_eq ?_ hget hf_k hf_k1 hts₂
      intro i
      change (if G₁.exit <+: (G₁.exit ++ G₂.exit).take k.val ++ [i.val]
          then G₂.seq (((G₁.exit ++ G₂.exit).take k.val ++ [i.val]).drop G₁.exit.length)
          else G₁.seq ((G₁.exit ++ G₂.exit).take k.val ++ [i.val])) =
        G₂.seq (G₂.exit.take (k.val - G₁.exit.length) ++ [i.val])
      generalize i.val = iv
      rw [htake, List.append_assoc]
      have hi : G₁.exit <+: G₁.exit ++ (G₂.exit.take (k.val - G₁.exit.length) ++ [iv]) :=
        ⟨_, rfl⟩
      simp only [hi, ↓reduceIte, List.drop_left]

theorem trans_rule_mem {e₁ e₂ e₃ : S.Seq} {map₁ map₂ : S.IndAtom → S.IndAtom}
    (G₁ : BridgeGadget S e₁ e₂ map₁) (G₂ : BridgeGadget S e₂ e₃ map₂)
    (hmap₂ : ∀ a ∈ S.antAtoms e₃, map₂ a ∈ S.antAtoms e₂)
    {q : List ℕ} (hq : q ∈ (G₁.trans G₂ hmap₂).nodes) (hne : q ≠ (G₁.trans G₂ hmap₂).exit) :
    (∃ g₁ ∈ G₁.nodes, g₁ ≠ G₁.exit ∧ (G₁.trans G₂ hmap₂).rule q = G₁.rule g₁) ∨
    (∃ g₂ ∈ G₂.nodes, g₂ ≠ G₂.exit ∧ (G₁.trans G₂ hmap₂).rule q = G₂.rule g₂) := by
  by_cases hpfx : G₁.exit <+: q
  · rcases hpfx with ⟨g₂, rfl⟩
    right
    have hg₂ : g₂ ∈ G₂.nodes := by
      rcases Finset.mem_union.mp hq with h1 | h2
      · have : G₁.exit ++ g₂ = G₁.exit := G₁.eq_exit_of_prefix h1 ⟨g₂, rfl⟩
        have : g₂ = [] := by simpa using this
        subst this; exact G₂.root_mem
      · rcases Finset.mem_image.mp h2 with ⟨g', hg', hEq⟩
        exact (List.append_cancel_left hEq) ▸ hg'
    refine ⟨g₂, hg₂, fun h => hne (by simp [trans, h]), ?_⟩
    simp only [trans, show G₁.exit <+: G₁.exit ++ g₂ from ⟨g₂, rfl⟩, ↓reduceIte, List.drop_left]
  · left
    have hq1 : q ∈ G₁.nodes := by
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact h1
      · rcases Finset.mem_image.mp h2 with ⟨g, _, hEq⟩
        exact absurd ⟨g, hEq⟩ hpfx
    refine ⟨q, hq1, fun h => hpfx (h ▸ List.prefix_refl _), ?_⟩
    simp only [trans, hpfx, ↓reduceIte]

end BridgeGadget


end BridgeGadgets

end

end Papers.arxiv_2510_14749
