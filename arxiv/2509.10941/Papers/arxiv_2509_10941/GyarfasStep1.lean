module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, Erin Meger, "Cops and
   Robbers on Graphs with Path Constraints", arXiv:2509.10941v1,
   https://arxiv.org/abs/2509.10941v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10941.Defs
import Mathlib.Tactic.FinCases

/-!
# Shared Step 1 Gyárfás Path-Building Chase (`arXiv:2509.10941`)

This module formalizes the shared Step 1 Gyárfás path-building chase used in the cop-number upper
bounds for path-free graphs with forbidden induced subgraphs in Alexander Clow and Erin Meger,
*Cops and Robbers on Graphs with Path Constraints* (`arXiv:2509.10941`):

- `StrategyCop` and `finEquivStrategyCop`: indexing `m + 3` cops into three auxiliary cops
  (`up`, `down`, `ddown`) and `m` path cops (`path j`).
- `step1Config` and `step1Config_legal`: the stride-`s` cop formation advancing along an induced
  path `w 0, w 1, ...` while maintaining legal moves at every round.
- `Step1Verts` and `exists_next_gyarfas_step`: the shrinking residual graph
  `G_{i+1} = G_i - (N[w_i] \ {w_{i+1}})` and the shortest/last-exit path step preserving
  reachability to the robber.
- `gyarfas_step1_capture`: the general Step 1 reduction showing that any Step 2 winning strategy
  from a robber-adjacent induced path yields a winning strategy from the initial all-at-`w₀`
  configuration in any connected `P_k`-free graph (`k ≥ 2`).
- `copNumber_le_one_of_pathGraph_three_free`: the base bound `c(G) ≤ 1` for connected `P_k`-free
  graphs with `k ≤ 3`.

All results are proved under standard Lean axioms.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2509_10941

/-! ### 1. Induced Path Sequence Helpers -/

section InducedPathHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Adjacency characterization along an induced path sequence. -/
theorem IsInducedPathSeq.adj_iff {n : ℕ} {f : Fin n → V} (hf : IsInducedPathSeq G n f)
    (a b : Fin n) : G.Adj (f a) (f b) ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
  rw [(isInducedPathSeq_iff.mp hf).2 a b, SimpleGraph.pathGraph_adj]

/-- Consecutive vertices along an induced path sequence are adjacent. -/
theorem IsInducedPathSeq.adj_succ {n : ℕ} {f : Fin n → V} (hf : IsInducedPathSeq G n f)
    {a : ℕ} (ha : a + 1 < n) : G.Adj (f ⟨a, by omega⟩) (f ⟨a + 1, ha⟩) :=
  (hf.adj_iff ⟨a, by omega⟩ ⟨a + 1, ha⟩).mpr (.inl rfl)

/-- Vertices at index distance at least `2` along an induced path sequence are nonadjacent. -/
theorem IsInducedPathSeq.not_adj_of_two_le {n : ℕ} {f : Fin n → V} (hf : IsInducedPathSeq G n f)
    {a b : Fin n} (hab : a.1 + 2 ≤ b.1) : ¬ G.Adj (f a) (f b) := by
  rw [hf.adj_iff]
  omega

/-- Distinct indices along an induced path sequence map to distinct vertices. -/
theorem IsInducedPathSeq.ne_of_ne {n : ℕ} {f : Fin n → V} (hf : IsInducedPathSeq G n f)
    {a b : Fin n} (hab : a ≠ b) : f a ≠ f b :=
  fun h ↦ hab ((isInducedPathSeq_iff.mp hf).1 h)

/-- A contiguous segment of an induced path sequence is an induced path sequence. -/
theorem IsInducedPathSeq.subpath {n a m : ℕ} {f : Fin n → V} (hf : IsInducedPathSeq G n f)
    (ham : a + m ≤ n) :
    IsInducedPathSeq G m (fun i : Fin m ↦ f ⟨a + i.1, by omega⟩) := by
  rw [isInducedPathSeq_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · have h := (isInducedPathSeq_iff.mp hf).1 hij
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · rw [hf.adj_iff, SimpleGraph.pathGraph_adj]
    dsimp
    omega

/-- Extending an induced path sequence `f : Fin (n + 1) → V` by a vertex `u` adjacent to the
endpoint `f (Fin.last n)` and neither equal nor adjacent to any earlier vertex yields an induced
path sequence of length `n + 2`. -/
theorem IsInducedPathSeq.snoc {n : ℕ} {f : Fin (n + 1) → V} (hf : IsInducedPathSeq G (n + 1) f)
    {u : V} (hadj : G.Adj (f (Fin.last n)) u)
    (hprev : ∀ j : Fin n, u ≠ f j.castSucc ∧ ¬ G.Adj (f j.castSucc) u) :
    IsInducedPathSeq G (n + 2) (Fin.snoc f u) := by
  rw [isInducedPathSeq_iff]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · intro _; rfl
    · intro hab
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      revert hab
      refine Fin.lastCases ?_ (fun b'' ↦ ?_) b'
      · intro hab; exact (hadj.ne.symm hab).elim
      · intro hab; exact ((hprev b'').1 hab).elim
    · intro hab
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      revert hab
      refine Fin.lastCases ?_ (fun a'' ↦ ?_) a'
      · intro hab; exact (hadj.ne hab).elim
      · intro hab; exact ((hprev a'').1 hab.symm).elim
    · intro hab
      simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc ((isInducedPathSeq_iff.mp hf).1 hab)
  · rw [SimpleGraph.pathGraph_adj]
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · simp
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
      refine Fin.lastCases ?_ (fun b'' ↦ ?_) b'
      · simp [hadj.symm]
      · have hne : ¬ G.Adj u (f b''.castSucc) := fun h ↦ (hprev b'').2 h.symm
        simp only [Fin.val_castSucc, hne, false_iff]
        omega
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
      refine Fin.lastCases ?_ (fun a'' ↦ ?_) a'
      · simp [hadj]
      · have hne : ¬ G.Adj (f a''.castSucc) u := (hprev a'').2
        simp only [Fin.val_castSucc, hne, false_iff]
        omega
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      exact hf.adj_iff a' b'

end InducedPathHelpers

/-! ### 2. Cop Indexing and Step 1 Configuration -/

section StrategyCopConfig

/-- Cop index type for a strategy using three auxiliary cops (`up`, `down`, `ddown`) together
with `m` path cops (`path j`). -/
inductive StrategyCop (m : ℕ) : Type
  | up : StrategyCop m
  | down : StrategyCop m
  | ddown : StrategyCop m
  | path (j : Fin m) : StrategyCop m
  deriving DecidableEq

/-- Explicit equivalence between `Fin (m + 3)` and `StrategyCop m`. -/
def finEquivStrategyCop (m : ℕ) : Fin (m + 3) ≃ StrategyCop m where
  toFun i :=
    if h : i.1 < m then .path ⟨i.1, h⟩
    else if i.1 = m then .up
    else if i.1 = m + 1 then .down
    else .ddown
  invFun
    | .path j => ⟨j.1, by omega⟩
    | .up => ⟨m, by omega⟩
    | .down => ⟨m + 1, by omega⟩
    | .ddown => ⟨m + 2, by omega⟩
  left_inv i := by
    dsimp only
    split_ifs <;> apply Fin.ext <;> dsimp <;> omega
  right_inv c := by
    cases c with
    | up => simp
    | down => simp
    | ddown => simp
    | path j => simp [j.2]

/-- Step 1 cop configuration along a vertex sequence `w : ℕ → V` with stride `s`, `m` path cops,
at round `i`: `up` sits at `w i`, `down` and `ddown` sit at `w 0`, and `path j` sits at
`w (i - s * j.1)`. -/
def step1Config {V : Type*} (w : ℕ → V) (s m i : ℕ) : StrategyCop m → V
  | .up => w i
  | .down => w 0
  | .ddown => w 0
  | .path j => w (i - s * j.1)

/-- Definitional expansion of `step1Config`. -/
theorem step1Config_def {V : Type*} (w : ℕ → V) (s m i : ℕ) :
    step1Config w s m i = fun
      | .up => w i
      | .down => w 0
      | .ddown => w 0
      | .path j => w (i - s * j.1) := by
  funext c
  cases c <;> rfl

@[simp]
theorem step1Config_up {V : Type*} (w : ℕ → V) (s m i : ℕ) :
    step1Config w s m i .up = w i := by
  rw [step1Config_def]

@[simp]
theorem step1Config_down {V : Type*} (w : ℕ → V) (s m i : ℕ) :
    step1Config w s m i .down = w 0 := by
  rw [step1Config_def]

@[simp]
theorem step1Config_ddown {V : Type*} (w : ℕ → V) (s m i : ℕ) :
    step1Config w s m i .ddown = w 0 := by
  rw [step1Config_def]

@[simp]
theorem step1Config_path {V : Type*} (w : ℕ → V) (s m i : ℕ) (j : Fin m) :
    step1Config w s m i (.path j) = w (i - s * j.1) := by
  rw [step1Config_def]

@[simp]
theorem step1Config_zero {V : Type*} (w : ℕ → V) (s m : ℕ) (c : StrategyCop m) :
    step1Config w s m 0 c = w 0 := by
  cases c <;> simp

/-- `step1Config` at round `i` depends only on the prefix `w 0, ..., w i`. -/
theorem step1Config_congr {V : Type*} {w₁ w₂ : ℕ → V} {s m i : ℕ}
    (hw : ∀ a ≤ i, w₁ a = w₂ a) :
    step1Config w₁ s m i = step1Config w₂ s m i := by
  funext c
  cases c with
  | up => exact hw i (le_refl i)
  | down => exact hw 0 (Nat.zero_le i)
  | ddown => exact hw 0 (Nat.zero_le i)
  | path j => exact hw (i - s * j.1) (Nat.sub_le i (s * j.1))

/-- Advancing `step1Config` from round `i` to round `i + 1` is a legal cop step whenever every
consecutive transition `w a → w (a + 1)` for `a ≤ i` is a step-or-stay. -/
theorem step1Config_legal {V : Type*} {G : SimpleGraph V} {w : ℕ → V} {s m i : ℕ}
    (hw : ∀ a ≤ i, G.IsStepOrStay (w a) (w (a + 1))) :
    G.IsLegalCopStep (step1Config w s m i) (step1Config w s m (i + 1)) := by
  rw [SimpleGraph.isLegalCopStep_iff]
  intro c
  cases c with
  | up => exact hw i (le_refl i)
  | down => exact G.isStepOrStay_refl (w 0)
  | ddown => exact G.isStepOrStay_refl (w 0)
  | path j =>
    simp only [step1Config_path]
    by_cases h : s * j.1 ≤ i
    · have hsub : i + 1 - s * j.1 = i - s * j.1 + 1 := by omega
      rw [hsub]
      exact hw (i - s * j.1) (Nat.sub_le i (s * j.1))
    · have h1 : i - s * j.1 = 0 := by omega
      have h2 : i + 1 - s * j.1 = 0 := by omega
      rw [h1, h2]
      exact G.isStepOrStay_refl (w 0)

end StrategyCopConfig

/-! ### 3. Residual Vertex Set and Gyárfás Step Lemma -/

section ResidualGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Residual vertex set `V(G_i)` at step `i` of the Gyárfás path-building chase:
vertices `x` distinct from `w 0, ..., w (i - 1)` whose only possible adjacency to `w j` (`j < i`)
occurs when `x = w (j + 1)`. Equivalently, `G_0 = G` and
`G_{i+1} = G_i - (N[w_i] \ {w_{i+1}})`. -/
def Step1Verts (G : SimpleGraph V) (w : ℕ → V) (i : ℕ) : Set V :=
  {x | ∀ j < i, x ≠ w j ∧ (G.Adj (w j) x → x = w (j + 1))}

/-- Definitional expansion of `Step1Verts`. -/
theorem step1Verts_def (G : SimpleGraph V) (w : ℕ → V) (i : ℕ) :
    Step1Verts G w i = {x | ∀ j < i, x ≠ w j ∧ (G.Adj (w j) x → x = w (j + 1))} := by
  ext x
  exact .rfl

@[simp]
theorem mem_step1Verts_iff {w : ℕ → V} {i : ℕ} {x : V} :
    x ∈ Step1Verts G w i ↔ ∀ j < i, x ≠ w j ∧ (G.Adj (w j) x → x = w (j + 1)) := .rfl

@[simp]
theorem step1Verts_zero (G : SimpleGraph V) (w : ℕ → V) :
    Step1Verts G w 0 = Set.univ := by
  ext x
  simp

/-- One-step recurrence `V(G_{i+1}) = V(G_i) \ (N[w_i] \ {w_{i+1}})`. -/
theorem mem_step1Verts_succ_iff {w : ℕ → V} {i : ℕ} {x : V} :
    x ∈ Step1Verts G w (i + 1) ↔
      x ∈ Step1Verts G w i ∧ x ≠ w i ∧ (G.Adj (w i) x → x = w (i + 1)) := by
  simp only [mem_step1Verts_iff]
  constructor
  · intro h
    exact ⟨fun j hj ↦ h j (by omega), h i (Nat.lt_succ_self i)⟩
  · rintro ⟨hprev, hlast⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact hprev j hlt
    · exact hlast

/-- `Step1Verts G w i` depends only on the prefix `w 0, ..., w i`. -/
theorem step1Verts_congr {w₁ w₂ : ℕ → V} {i : ℕ} (hw : ∀ j ≤ i, w₁ j = w₂ j) :
    Step1Verts G w₁ i = Step1Verts G w₂ i := by
  ext x
  simp only [mem_step1Verts_iff]
  constructor <;> intro h j hj
  · rw [← hw j (by omega), ← hw (j + 1) (by omega)]
    exact h j hj
  · rw [hw j (by omega), hw (j + 1) (by omega)]
    exact h j hj

/-- Updating `w` at index `i + 1` to `u` yields `Step1Verts G (update w (i + 1) u) (i + 1)` as
`{x ∈ Step1Verts G w i | x ≠ w i ∧ (G.Adj (w i) x → x = u)}`. -/
theorem mem_step1Verts_update_succ_iff {w : ℕ → V} {i : ℕ} {u x : V} :
    x ∈ Step1Verts G (Function.update w (i + 1) u) (i + 1) ↔
      x ∈ Step1Verts G w i ∧ x ≠ w i ∧ (G.Adj (w i) x → x = u) := by
  have hcongr : Step1Verts G (Function.update w (i + 1) u) i = Step1Verts G w i :=
    step1Verts_congr fun j hj ↦ Function.update_of_ne (by omega) u w
  rw [mem_step1Verts_succ_iff, hcongr, Function.update_of_ne (by omega), Function.update_self]

/-- Under the Step 1 invariant, every prefix endpoint `w a` (`a ≤ i`) lies in
`Step1Verts G w a`. -/
theorem mem_step1Verts_self_of_step1Inv {w : ℕ → V} {i : ℕ}
    (hw : ∀ j < i, G.Adj (w j) (w (j + 1)) ∧ w (j + 1) ∈ Step1Verts G w j)
    {a : ℕ} (ha : a ≤ i) : w a ∈ Step1Verts G w a := by
  cases a with
  | zero => simp
  | succ b =>
    rw [mem_step1Verts_succ_iff]
    have hb := hw b (by omega)
    exact ⟨hb.2, hb.1.ne.symm, fun _ ↦ rfl⟩

/-- Under the Step 1 invariant, `w 0, ..., w i` is an induced path sequence of length `i + 1`. -/
theorem isInducedPathSeq_of_step1Inv {w : ℕ → V} {i : ℕ}
    (hw : ∀ j < i, G.Adj (w j) (w (j + 1)) ∧ w (j + 1) ∈ Step1Verts G w j) :
    IsInducedPathSeq G (i + 1) (fun a : Fin (i + 1) ↦ w a.1) := by
  have hlt : ∀ {a b : ℕ}, a < b → b ≤ i → w b ≠ w a ∧ (G.Adj (w a) (w b) ↔ a + 1 = b) := by
    intro a b hab hbi
    have hmem : w b ∈ Step1Verts G w b := mem_step1Verts_self_of_step1Inv hw hbi
    have ha := (mem_step1Verts_iff.mp hmem) a hab
    refine ⟨ha.1, ⟨fun hadj ↦ ?_, fun heq ↦ ?_⟩⟩
    · have heqw : w b = w (a + 1) := ha.2 hadj
      by_contra hne
      have ha1 : a + 1 < b := by omega
      exact ((mem_step1Verts_iff.mp hmem) (a + 1) ha1).1 heqw
    · subst heq
      exact (hw a (by omega)).1
  rw [isInducedPathSeq_iff]
  refine ⟨fun a b hab ↦ ?_, fun a b ↦ ?_⟩
  · rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact ((hlt h (by omega)).1 hab.symm).elim
    · exact Fin.ext h
    · exact ((hlt h (by omega)).1 hab).elim
  · rw [SimpleGraph.pathGraph_adj]
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · rw [(hlt h (by omega)).2]
      omega
    · have hab : a = b := Fin.ext h
      subst hab
      simp
    · rw [G.adj_comm, (hlt h (by omega)).2]
      omega

/-- Extending a Step 1 sequence `w` by a neighbor `u ∈ Step1Verts G w i` of `w i` preserves
the Step 1 invariant up to `i + 1`. -/
theorem step1Inv_update_succ {w : ℕ → V} {i : ℕ} {u : V}
    (hw : ∀ j < i, G.Adj (w j) (w (j + 1)) ∧ w (j + 1) ∈ Step1Verts G w j)
    (hu_mem : u ∈ Step1Verts G w i) (hu_adj : G.Adj (w i) u) :
    let w' := Function.update w (i + 1) u
    ∀ j < i + 1, G.Adj (w' j) (w' (j + 1)) ∧ w' (j + 1) ∈ Step1Verts G w' j := by
  intro w' j hj
  have hcongr : Step1Verts G w' j = Step1Verts G w j :=
    step1Verts_congr fun a ha ↦ Function.update_of_ne (by omega) u w
  rw [hcongr]
  dsimp only [w']
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hw j hlt
  · rw [Function.update_of_ne (by omega), Function.update_self]
    exact ⟨hu_adj, hu_mem⟩

private theorem walk_reachable_induce_of_support {S T : Set V} {a b : S}
    (p : (G.induce S).Walk a b) (hp : ∀ z ∈ p.support, z.1 ∈ T) :
    (G.induce T).Reachable ⟨a.1, hp a p.start_mem_support⟩ ⟨b.1, hp b p.end_mem_support⟩ := by
  induction p with
  | nil => exact .refl _
  | @cons x y z hxy q ih =>
    have hq : ∀ v ∈ q.support, v.1 ∈ T := fun v hv ↦ hp v (List.mem_cons_of_mem x hv)
    have hadj : (G.induce T).Adj ⟨x.1, hp x (List.mem_cons_self ..)⟩
        ⟨y.1, hq y q.start_mem_support⟩ := hxy
    exact hadj.reachable.trans (ih hq)

private theorem walk_last_exit_closed_nbhd {S : Set V} {c : V} {a b : S}
    (p : (G.induce S).Walk a b) (hb_ne : b.1 ≠ c) (hb_nadj : ¬ G.Adj c b.1) :
    (∀ z ∈ p.support, z.1 ≠ c ∧ ¬ G.Adj c z.1) ∨
      ∃ (u : V) (huS : u ∈ S) (hu_adj : G.Adj c u),
        (G.induce {z | z ∈ S ∧ z ≠ c ∧ (G.Adj c z → z = u)}).Reachable
          ⟨u, huS, hu_adj.ne.symm, fun _ ↦ rfl⟩
          ⟨b.1, b.2, hb_ne, fun h ↦ (hb_nadj h).elim⟩ := by
  induction p with
  | nil =>
    left
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨hb_ne, hb_nadj⟩
  | @cons x y z hxy rest ih =>
    rcases ih hb_ne hb_nadj with hrest | hres
    · by_cases hx : x.1 ≠ c ∧ ¬ G.Adj c x.1
      · left
        intro v hv
        simp only [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hx
        · exact hrest v hv
      · right
        have hy : y.1 ≠ c ∧ ¬ G.Adj c y.1 := hrest y rest.start_mem_support
        have hcx : G.Adj c x.1 := by
          by_cases hxc : x.1 = c
          · exact (hy.2 (hxc ▸ hxy)).elim
          · by_contra hnadj
            exact hx ⟨hxc, hnadj⟩
        let T : Set V := {v | v ∈ S ∧ v ≠ c ∧ (G.Adj c v → v = x.1)}
        have hsupp : ∀ v ∈ rest.support, v.1 ∈ T := fun v hv ↦
          ⟨v.2, (hrest v hv).1, fun h ↦ ((hrest v hv).2 h).elim⟩
        have hreach_yz : (G.induce T).Reachable ⟨y.1, hsupp y rest.start_mem_support⟩
            ⟨z.1, hsupp z rest.end_mem_support⟩ :=
          walk_reachable_induce_of_support rest hsupp
        have hadj_xy : (G.induce T).Adj ⟨x.1, x.2, hcx.ne.symm, fun _ ↦ rfl⟩
            ⟨y.1, hsupp y rest.start_mem_support⟩ := hxy
        exact ⟨x.1, x.2, hcx, hadj_xy.reachable.trans hreach_yz⟩
    · exact .inr hres

/-- **Gyárfás Step 1 next-vertex lemma**: given `v ∈ Step1Verts G w i` outside the closed
neighborhood of `w i` and reachable from `w i` in `G.induce (Step1Verts G w i)`, there exists a
neighbor `u ∈ Step1Verts G w i` of `w i` such that, after setting `w' := update w (i + 1) u`,
`v` remains reachable from `u` in `G.induce (Step1Verts G w' (i + 1))`. -/
theorem exists_next_gyarfas_step {w : ℕ → V} {i : ℕ} {v : V}
    (hw_mem : w i ∈ Step1Verts G w i) (hv_mem : v ∈ Step1Verts G w i)
    (hv_ne : v ≠ w i) (hv_nadj : ¬ G.Adj (w i) v)
    (hreach : (G.induce (Step1Verts G w i)).Reachable ⟨w i, hw_mem⟩ ⟨v, hv_mem⟩) :
    ∃ (u : V) (hu_mem : u ∈ Step1Verts G w i) (hu_adj : G.Adj (w i) u),
      let w' := Function.update w (i + 1) u
      (G.induce (Step1Verts G w' (i + 1))).Reachable
        ⟨u, mem_step1Verts_update_succ_iff.mpr ⟨hu_mem, hu_adj.ne.symm, fun _ ↦ rfl⟩⟩
        ⟨v, mem_step1Verts_update_succ_iff.mpr ⟨hv_mem, hv_ne, fun h ↦ (hv_nadj h).elim⟩⟩ := by
  obtain ⟨p⟩ := hreach
  rcases walk_last_exit_closed_nbhd p hv_ne hv_nadj with hall | ⟨u, hu_mem, hu_adj, hreach'⟩
  · exact ((hall ⟨w i, hw_mem⟩ p.start_mem_support).1 rfl).elim
  · refine ⟨u, hu_mem, hu_adj, ?_⟩
    dsimp only
    obtain ⟨q⟩ := hreach'
    exact walk_reachable_induce_of_support q fun z _ ↦ mem_step1Verts_update_succ_iff.mpr z.2

end ResidualGraph

/-! ### 4. Main Step 1 Reduction (`gyarfas_step1_capture`) -/

section Step1Capture

private theorem reachable_induce_of_forall_mem {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : ∀ x : V, x ∈ S) {u v : V} (hreach : G.Reachable u v) :
    (G.induce S).Reachable ⟨u, hS u⟩ ⟨v, hS v⟩ := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact .refl _
  | @cons x y z hxy _ ih =>
    exact (Adj.reachable (show (G.induce S).Adj ⟨x, hS x⟩ ⟨y, hS y⟩ from hxy)).trans ih

/-- **Shared Step 1 Gyárfás chase**: in any connected `P_k`-free graph (`k ≥ 2`), starting with
all `m + 3` cops at `w₀` and advancing in the stride-`s` formation `step1Config`, the cops either
force a Step 2 configuration on an induced path of length `t + 1` (`t ≤ k - 2`) whose closed
neighborhood contains the robber, or reach a contradiction to `P_k`-freeness. -/
theorem gyarfas_step1_capture {V : Type*} {G : SimpleGraph V} {k s m : ℕ}
    (hconn : G.Connected) (hPk : G.IsInducedSubgraphFree (pathGraph k))
    (hk : 2 ≤ k) (w₀ : V)
    (hStep2 : ∀ (t : ℕ) (w : ℕ → V) (r : V),
      t ≤ k - 2 →
      IsInducedPathSeq G (t + 1) (fun a : Fin (t + 1) ↦ w a.1) →
      (∃ q ≤ t, G.IsStepOrStay (w q) r) →
      CopFirstCaptures G (step1Config w s m t) r) :
    ∀ r₀ : V, CopFirstCaptures G (step1Config (fun _ ↦ w₀) s m 0) r₀ := by
  have hmain : ∀ (d i : ℕ), i ≤ k - 2 → k - 2 - i = d →
      ∀ (w : ℕ → V) (r : V)
        (hw : ∀ j < i, G.Adj (w j) (w (j + 1)) ∧ w (j + 1) ∈ Step1Verts G w j)
        (hr_mem : r ∈ Step1Verts G w i),
        (G.induce (Step1Verts G w i)).Reachable
          ⟨w i, mem_step1Verts_self_of_step1Inv hw (le_refl i)⟩ ⟨r, hr_mem⟩ →
        CopFirstCaptures G (step1Config w s m i) r := by
    intro d
    induction d with
    | zero =>
      intro i hi hdi w r hw hr_mem hreach
      by_cases hq : ∃ q ≤ i, G.IsStepOrStay (w q) r
      · exact hStep2 i w r hi (isInducedPathSeq_of_step1Inv hw) hq
      · push Not at hq
        have hr_ne : r ≠ w i := fun heq ↦
          hq i (le_refl i) (heq ▸ G.isStepOrStay_refl (w i))
        obtain ⟨p⟩ := hreach
        cases p with
        | nil => exact (hr_ne rfl).elim
        | @cons _ u _ hwu _ =>
          let w' := Function.update w (i + 1) u.1
          have hw' : ∀ j < i + 1, G.Adj (w' j) (w' (j + 1)) ∧
              w' (j + 1) ∈ Step1Verts G w' j :=
            step1Inv_update_succ hw u.2 hwu
          have hpath : IsInducedPathSeq G (i + 2) (fun a : Fin (i + 2) ↦ w' a.1) :=
            isInducedPathSeq_of_step1Inv hw'
          have hik : i + 2 = k := by omega
          have hpath_k : IsInducedPathSeq G k (fun a : Fin k ↦ w' a.1) := by
            subst hik
            exact hpath
          exact (not_isInducedPathSeq_of_free hPk hpath_k).elim
    | succ d' ih =>
      intro i hi hdi w r hw hr_mem hreach
      by_cases hq : ∃ q ≤ i, G.IsStepOrStay (w q) r
      · exact hStep2 i w r hi (isInducedPathSeq_of_step1Inv hw) hq
      · push Not at hq
        have hr_ne : r ≠ w i := fun heq ↦
          hq i (le_refl i) (heq ▸ G.isStepOrStay_refl (w i))
        have hr_nadj : ¬ G.Adj (w i) r := fun hadj ↦
          hq i (le_refl i) (SimpleGraph.IsStepOrStay.of_adj hadj)
        obtain ⟨u, hu_mem, hu_adj, hreach'⟩ :=
          exists_next_gyarfas_step (mem_step1Verts_self_of_step1Inv hw (le_refl i))
            hr_mem hr_ne hr_nadj hreach
        let w' := Function.update w (i + 1) u
        have hw' : ∀ j < i + 1, G.Adj (w' j) (w' (j + 1)) ∧
            w' (j + 1) ∈ Step1Verts G w' j :=
          step1Inv_update_succ hw hu_mem hu_adj
        have hcfg_eq : step1Config w s m i = step1Config w' s m i :=
          step1Config_congr fun a ha ↦ (Function.update_of_ne (by omega) u w).symm
        have hleg : G.IsLegalCopStep (step1Config w s m i) (step1Config w' s m (i + 1)) := by
          rw [hcfg_eq]
          exact step1Config_legal fun a ha ↦
            SimpleGraph.IsStepOrStay.of_adj (hw' a (by omega)).1
        refine CopFirstCaptures.of_step hleg fun r' hrr' ↦ ?_
        by_cases hq' : ∃ q ≤ i + 1, G.IsStepOrStay (w' q) r'
        · exact hStep2 (i + 1) w' r' (by omega) (isInducedPathSeq_of_step1Inv hw') hq'
        · push Not at hq'
          have hr'_mem : r' ∈ Step1Verts G w' (i + 1) := by
            rw [mem_step1Verts_iff]
            intro j hj
            have hnot := hq' j (by omega)
            rw [SimpleGraph.isStepOrStay_iff] at hnot
            push Not at hnot
            exact ⟨hnot.1.symm, fun hadj ↦ (hnot.2 hadj).elim⟩
          have hr_mem' : r ∈ Step1Verts G w' (i + 1) :=
            mem_step1Verts_update_succ_iff.mpr ⟨hr_mem, hr_ne, fun h ↦ (hr_nadj h).elim⟩
          have hreach_u : (G.induce (Step1Verts G w' (i + 1))).Reachable
              ⟨w' (i + 1), mem_step1Verts_self_of_step1Inv hw' (le_refl (i + 1))⟩
              ⟨r, hr_mem'⟩ := by
            simpa [w'] using hreach'
          have hreach_r' : (G.induce (Step1Verts G w' (i + 1))).Reachable
              ⟨w' (i + 1), mem_step1Verts_self_of_step1Inv hw' (le_refl (i + 1))⟩
              ⟨r', hr'_mem⟩ := by
            rw [SimpleGraph.isStepOrStay_iff] at hrr'
            rcases hrr' with rfl | hadj
            · exact hreach_u
            · exact hreach_u.trans (Adj.reachable (show (G.induce _).Adj ⟨r, hr_mem'⟩
                ⟨r', hr'_mem⟩ from hadj))
          exact ih (i + 1) (by omega) (by omega) w' r' hw' hr'_mem hreach_r'
  intro r₀
  have hreach0 : (G.induce (Step1Verts G (fun _ ↦ w₀) 0)).Reachable
      ⟨w₀, by simp⟩ ⟨r₀, by simp⟩ :=
    reachable_induce_of_forall_mem (fun _ ↦ by simp) (hconn.preconnected w₀ r₀)
  exact hmain (k - 2) 0 (Nat.zero_le _) (by omega) (fun _ ↦ w₀) r₀
    (fun j hj ↦ (Nat.not_lt_zero j hj).elim) (by simp) hreach0

end Step1Capture

/-! ### 5. Small-`k` Base Bound (`k ≤ 3`) -/

section SmallPathFree

private theorem adj_of_walk_of_pathGraph_three_free {V : Type*} {G : SimpleGraph V}
    (hP3 : G.IsInducedSubgraphFree (pathGraph 3)) {x y : V} (p : G.Walk x y) (hxy : x ≠ y) :
    G.Adj x y := by
  induction p with
  | nil => exact (hxy rfl).elim
  | @cons a b c hab rest ih =>
    by_cases hbc : b = c
    · exact hbc ▸ hab
    · have hadj_bc : G.Adj b c := ih hbc
      by_contra hnadj_ac
      have hpath : IsInducedPathSeq G 3 ![a, b, c] := by
        rw [isInducedPathSeq_iff]
        refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
        · fin_cases i <;> fin_cases j <;> dsimp at hij
          · rfl
          · exact (hab.ne hij).elim
          · exact (hxy hij).elim
          · exact (hab.ne hij.symm).elim
          · rfl
          · exact (hadj_bc.ne hij).elim
          · exact (hxy hij.symm).elim
          · exact (hadj_bc.ne hij.symm).elim
          · rfl
        · rw [SimpleGraph.pathGraph_adj]
          fin_cases i <;> fin_cases j <;> dsimp
          · simp
          · exact iff_of_true hab (by decide)
          · exact iff_of_false hnadj_ac (by decide)
          · exact iff_of_true hab.symm (by decide)
          · simp
          · exact iff_of_true hadj_bc (by decide)
          · exact iff_of_false (fun h ↦ hnadj_ac h.symm) (by decide)
          · exact iff_of_true hadj_bc.symm (by decide)
          · simp
      exact not_isInducedPathSeq_of_free hP3 hpath

/-- Every connected `P_k`-free graph with `k ≤ 3` has cop number at most `1`. -/
theorem copNumber_le_one_of_pathGraph_three_free {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hconn : G.Connected) (hPk : G.IsInducedSubgraphFree (pathGraph k)) (hk : k ≤ 3) :
    G.copNumber ≤ 1 := by
  obtain ⟨u⟩ := hconn.nonempty
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · exfalso
    exact not_isInducedPathSeq_of_free hPk (f := Fin.elim0)
      (isInducedPathSeq_iff.mpr ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩)
  · exfalso
    refine not_isInducedPathSeq_of_free hPk (f := fun _ ↦ u) (isInducedPathSeq_iff.mpr ?_)
    refine ⟨fun a b _ ↦ Subsingleton.elim a b, fun a b ↦ ?_⟩
    fin_cases a; fin_cases b
    simp
  · have hnadj : ∀ x y : V, ¬ G.Adj x y := by
      intro x y hxy
      refine not_isInducedPathSeq_of_free hPk (f := ![x, y]) (isInducedPathSeq_iff.mpr ?_)
      refine ⟨fun a b hab ↦ ?_, fun a b ↦ ?_⟩
      · fin_cases a <;> fin_cases b <;> dsimp at hab
        · rfl
        · exact (hxy.ne hab).elim
        · exact (hxy.ne hab.symm).elim
        · rfl
      · rw [SimpleGraph.pathGraph_adj]
        fin_cases a <;> fin_cases b <;> dsimp
        · simp
        · exact iff_of_true hxy (by decide)
        · exact iff_of_true hxy.symm (by decide)
        · simp
    have huniv : ∀ v : V, v ≠ u → G.Adj u v := by
      intro v hvu
      obtain ⟨p⟩ := hconn.preconnected u v
      cases p with
      | nil => exact (hvu rfl).elim
      | cons hadj _ => exact (hnadj _ _ hadj).elim
    exact (SimpleGraph.copNumber_eq_one_of_universal huniv).le
  · have huniv : ∀ v : V, v ≠ u → G.Adj u v := by
      intro v hvu
      obtain ⟨p⟩ := hconn.preconnected u v
      exact adj_of_walk_of_pathGraph_three_free hPk p hvu.symm
    exact (SimpleGraph.copNumber_eq_one_of_universal huniv).le

end SmallPathFree

end Papers.arxiv_2509_10941
