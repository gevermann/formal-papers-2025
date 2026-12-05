module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Near-Feasible Solutions to
   Complex Stable Matching Problems", arXiv:2502.02503, https://arxiv.org/abs/2502.02503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02503.SMFExistence

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Near-Feasible Stable Multicommodity Flows

Formalization of Section 5 (`main.tex:586-726`) of Gergely Csáji, *Near-Feasible Solutions to
Complex Stable Matching Problems* (`arXiv:2502.02503`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `UndirWalk`: an oriented arc-simple undirected trail of directed arcs in `I`, with
  `UndirWalk.IsCycle`, `UndirWalk.IsSTPath`, and flow augmentation `UndirWalk.augment`.
- `SMFInstance.roundedCap`, `SMFInstance.roundedCapComm`: modified capacities from Lemma 4
  (`lemma:smf-1`, `main.tex:615-625`).

## Main results

- `smf_exists_fractional_cycle_or_path`: **Claim 2** (`claim:smf-cyc`, `main.tex:597-605`).
- `SMFInstance.rounding_stable`: **Lemma 4** (`lemma:smf-1`, `main.tex:610-642`).
- `smf_agg_flow_size_lt_k_sub_one_counterexample`: concrete 3-vertex, 2-arc, `k = 2`
  counterexample to the literal aggregate-flow bound `||f| - |g|| < k - 1` stated in Theorem 4
  (`main.tex:698`): literal Algorithm 3 rounds `f ≡ 1/2` (`|f| = 1`) to `g ≡ 1` (`|g| = 2`),
  giving `||f| - |g|| = 1 ≥ k - 1 = 1`.
- `smf_near_feasible_stable_flow`: **Theorem 4, Part 1** (`main.tex:695-698`) with the repaired
  sharp aggregate flow bound `||f| - |g|| < k` (for `1 ≤ k`), `|c'(a) - c(a)| ≤ k - 1`,
  `c'^j = c^j`, `||f^j| - |g^j|| < 1`, and at most `k * I.arcs.card` rounding iterations.
- `smf_near_feasible_stable_flow_agg_tight`: **Theorem 4, Part 2** (`main.tex:700, 720-722`) via
  modified Algorithm 3 giving `||f^j| - |g^j|| < 2` and `||f| - |g|| < 1`, with the same
  capacity bounds and at most `k * I.arcs.card` rounding iterations.
- `smf_nonvacuity`: joint intended-domain non-vacuity witness for Theorem 4.
-/

public section

namespace Papers.arxiv_2502_02503

open Finset

/-! ## Undirected Trails, Cycles, `s`–`t` Paths, and Claim 2 (`claim:smf-cyc`) -/

/-- A real number `x` is integral when `x = n` for some `n : ℤ`. -/
def IsIntReal (x : ℝ) : Prop :=
  ∃ n : ℤ, x = n

/-- Source vertex of a signed arc `(a, dir)`: `a.1` if traversed forward (`true`), `a.2` if
traversed backward (`false`). -/
def signedArcSrc {V : Type*} {k : ℕ} {I : SMFInstance V k} (e : I.arcs × Bool) : V :=
  if e.2 then e.1.1.1 else e.1.1.2

/-- Target vertex of a signed arc `(a, dir)`: `a.2` if traversed forward (`true`), `a.1` if
traversed backward (`false`). -/
def signedArcDst {V : Type*} {k : ℕ} {I : SMFInstance V k} (e : I.arcs × Bool) : V :=
  if e.2 then e.1.1.2 else e.1.1.1

/-- Reverse the traversal direction of a signed arc. -/
def signedArcFlip {V : Type*} {k : ℕ} {I : SMFInstance V k} (e : I.arcs × Bool) :
    I.arcs × Bool :=
  (e.1, !e.2)

/-- An oriented arc-simple undirected trail `X` in `I` (`main.tex:645`): a nonempty list of signed
arcs `(a, dir)` whose consecutive endpoints match and whose underlying directed arcs are pairwise
distinct. -/
@[ext]
structure UndirWalk {V : Type*} {k : ℕ} (I : SMFInstance V k) where
  /-- Nonempty sequence of signed arcs `(a, dir)`. -/
  steps : List (I.arcs × Bool)
  /-- Nonempty trail. -/
  nonempty : steps ≠ []
  /-- Consecutive signed arcs meet at a shared vertex. -/
  chain : ∀ (i : ℕ) (hi : i + 1 < steps.length),
    signedArcDst (steps[i]'(Nat.lt_of_succ_lt hi)) = signedArcSrc (steps[i + 1]'hi)
  /-- Underlying directed arcs are pairwise distinct. -/
  nodupArcs : (steps.map Prod.fst).Nodup

namespace UndirWalk

variable {V : Type*} {k : ℕ} {I : SMFInstance V k}

/-- Starting vertex of an undirected trail. -/
def startVert (W : UndirWalk I) : V :=
  signedArcSrc (W.steps[0]'(List.length_pos_of_ne_nil W.nonempty))

/-- Ending vertex of an undirected trail. -/
def endVert (W : UndirWalk I) : V :=
  signedArcDst (W.steps[W.steps.length - 1]'(Nat.sub_lt
    (List.length_pos_of_ne_nil W.nonempty) Nat.zero_lt_one))

/-- An undirected trail is a cycle when its start and end vertices coincide. -/
def IsCycle (W : UndirWalk I) : Prop :=
  W.startVert = W.endVert

/-- An undirected trail is an `s^j`–`t^j` path when it starts at `s^j` and ends at `t^j`. -/
def IsSTPath (W : UndirWalk I) (j : Fin k) : Prop :=
  W.startVert = I.src j ∧ W.endVert = I.dst j

/-- Signed augmentation delta on arc `a` along `W` with step size `δ`: `+δ` on forward arcs,
`-δ` on backward arcs, `0` on arcs not in `W`. -/
noncomputable def delta (W : UndirWalk I) (δ : ℝ) (a : I.arcs) : ℝ := by
  classical
  exact (W.steps.map fun e => if e.1 = a then (if e.2 then δ else -δ) else 0).sum

/-- Augment a single-commodity flow `g` by `+δ` on forward arcs and `-δ` on backward arcs of `W`
(`main.tex:674-684`). -/
noncomputable def augment (g : I.arcs → ℝ) (W : UndirWalk I) (δ : ℝ) (a : I.arcs) : ℝ :=
  g a + W.delta δ a

/-- Reverse the orientation of an undirected trail. -/
def rev (W : UndirWalk I) : UndirWalk I where
  steps := (W.steps.map signedArcFlip).reverse
  nonempty := by simp [W.nonempty]
  chain := by
    intro i hi
    have hlen : ((W.steps.map signedArcFlip).reverse).length = W.steps.length := by simp
    have hi' : i + 1 < W.steps.length := hlen ▸ hi
    have hget (m : ℕ) (hm : m < ((W.steps.map signedArcFlip).reverse).length) :
        ((W.steps.map signedArcFlip).reverse)[m]'hm =
          signedArcFlip (W.steps[W.steps.length - 1 - m]'(by omega)) := by
      rw [List.getElem_reverse, List.getElem_map]
      simp
    rw [hget i (Nat.lt_of_succ_lt hi), hget (i + 1) hi]
    have hidx : W.steps.length - 1 - (i + 1) + 1 = W.steps.length - 1 - i := by omega
    have hch := W.chain (W.steps.length - 1 - (i + 1)) (by omega)
    have hflip_dst (e : I.arcs × Bool) : signedArcDst (signedArcFlip e) = signedArcSrc e := by
      rcases e with ⟨a, b⟩; cases b <;> rfl
    have hflip_src (e : I.arcs × Bool) : signedArcSrc (signedArcFlip e) = signedArcDst e := by
      rcases e with ⟨a, b⟩; cases b <;> rfl
    rw [hflip_dst, hflip_src]
    simpa [hidx] using hch.symm
  nodupArcs := by
    have hmap : ((W.steps.map signedArcFlip).reverse).map Prod.fst =
        (W.steps.map Prod.fst).reverse := by
      rw [List.map_reverse, List.map_map]
      congr 1
    rw [hmap, List.nodup_reverse]
    exact W.nodupArcs

theorem rev_startVert (W : UndirWalk I) : W.rev.startVert = W.endVert := by
  have hpos : 0 < W.steps.length := List.length_pos_of_ne_nil W.nonempty
  have hlen : W.rev.steps.length = W.steps.length := by simp [rev]
  simp only [startVert, endVert, rev]
  rw [List.getElem_reverse, List.getElem_map]
  have h0 : W.steps.length - 1 - 0 = W.steps.length - 1 := Nat.sub_zero _
  simp only [List.length_map, h0]
  cases h : (W.steps[W.steps.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).2 <;>
    simp [signedArcSrc, signedArcDst, signedArcFlip, h]

theorem rev_endVert (W : UndirWalk I) : W.rev.endVert = W.startVert := by
  have hpos : 0 < W.steps.length := List.length_pos_of_ne_nil W.nonempty
  simp only [startVert, endVert, rev]
  rw [List.getElem_reverse, List.getElem_map]
  simp only [List.length_map, List.length_reverse, Nat.sub_self]
  cases h : (W.steps[0]'hpos).2 <;> simp [signedArcSrc, signedArcDst, signedArcFlip, h]

theorem mem_rev_iff (W : UndirWalk I) (e : I.arcs × Bool) :
    e ∈ W.rev.steps ↔ signedArcFlip e ∈ W.steps := by
  simp only [rev, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hff : signedArcFlip (signedArcFlip x) = x := by
      rcases x with ⟨a, b⟩; cases b <;> rfl
    rwa [hff]
  · intro h
    refine ⟨signedArcFlip e, h, ?_⟩
    rcases e with ⟨a, b⟩; cases b <;> rfl

/-- Exact evaluation of `delta W δ a` when `a` appears in `W.steps` (or does not). -/
theorem delta_eq_of_mem (W : UndirWalk I) (δ : ℝ) {e : I.arcs × Bool} (he : e ∈ W.steps) :
    W.delta δ e.1 = if e.2 then δ else -δ := by
  classical
  have hnodup := W.nodupArcs
  rw [delta]
  generalize hl : W.steps = l at he hnodup
  clear hl
  induction l with
  | nil => cases he
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 he with rfl | hmem
    · have hzero : (xs.map fun y => if y.1 = e.1 then (if y.2 then δ else -δ) else 0).sum = 0 := by
        refine List.sum_eq_zero fun r hr => ?_
        rcases List.mem_map.1 hr with ⟨y, hy, rfl⟩
        have hne : y.1 ≠ e.1 := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem hy)
        simp [hne]
      simp [hzero]
    · have hne : x.1 ≠ e.1 := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem hmem)
      simp [hne, ih hmem hnodup.2]

theorem delta_eq_zero_of_not_mem (W : UndirWalk I) (δ : ℝ) {a : I.arcs}
    (hnot : a ∉ W.steps.map Prod.fst) : W.delta δ a = 0 := by
  classical
  rw [delta]
  refine List.sum_eq_zero fun r hr => ?_
  rcases List.mem_map.1 hr with ⟨e, he, rfl⟩
  have hne : e.1 ≠ a := fun heq => hnot (heq ▸ List.mem_map_of_mem he)
  simp [hne]

/-- **Telescoping net-flow identity**: augmenting along `W` by `δ` changes `outFlow - inFlow` at
vertex `v` by `(if W.startVert = v then δ else 0) - (if W.endVert = v then δ else 0)`. -/
theorem outFlow_sub_inFlow_delta [DecidableEq V] (W : UndirWalk I) (δ : ℝ) (v : V) :
    I.outFlow (W.delta δ) v - I.inFlow (W.delta δ) v =
      (if W.startVert = v then δ else 0) - (if W.endVert = v then δ else 0) := by
  classical
  have hstep_contrib (e : I.arcs × Bool) :
      (∑ a : I.arcs,
        ((if a.1.1 = v then (if e.1 = a then (if e.2 then δ else -δ) else 0) else 0) -
         (if a.1.2 = v then (if e.1 = a then (if e.2 then δ else -δ) else 0) else 0))) =
      (if signedArcSrc e = v then δ else 0) - (if signedArcDst e = v then δ else 0) := by
    rw [Finset.sum_eq_single e.1]
    · rcases e with ⟨a, b⟩
      cases b
      · simp [signedArcSrc, signedArcDst]; split_ifs <;> ring
      · simp [signedArcSrc, signedArcDst]
    · intro a _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ e.1) h
  have hswap : ∀ l : List (I.arcs × Bool),
      (∑ a : I.arcs,
        ((if a.1.1 = v then (l.map fun e => if e.1 = a then (if e.2 then δ else -δ) else 0).sum
          else 0) -
         (if a.1.2 = v then (l.map fun e => if e.1 = a then (if e.2 then δ else -δ) else 0).sum
          else 0))) =
      (l.map fun e => (if signedArcSrc e = v then δ else 0) -
        (if signedArcDst e = v then δ else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons e es ih =>
      rw [List.map_cons, List.sum_cons, ← ih, ← hstep_contrib e, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [List.map_cons, List.sum_cons]
      split_ifs <;> ring
  have htele : ∀ l : List (I.arcs × Bool), (hne : l ≠ []) →
      (∀ (i : ℕ) (hi : i + 1 < l.length),
        signedArcDst (l[i]'(Nat.lt_of_succ_lt hi)) = signedArcSrc (l[i + 1]'hi)) →
      (l.map fun e => (if signedArcSrc e = v then δ else 0) -
        (if signedArcDst e = v then δ else 0)).sum =
      (if signedArcSrc (l[0]'(List.length_pos_of_ne_nil hne)) = v then δ else 0) -
      (if signedArcDst (l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
        Nat.zero_lt_one)) = v then δ else 0) := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons e es ih =>
      intro _ hch
      cases es with
      | nil => simp
      | cons e' es' =>
        have hch' : ∀ (i : ℕ) (hi : i + 1 < (e' :: es').length),
            signedArcDst ((e' :: es')[i]'(Nat.lt_of_succ_lt hi)) =
              signedArcSrc ((e' :: es')[i + 1]'hi) :=
          fun i hi => hch (i + 1) (Nat.succ_lt_succ hi)
        have hrec := ih (List.cons_ne_nil e' es') hch'
        have hlink : signedArcDst e = signedArcSrc e' := hch 0 (by simp)
        rw [List.map_cons, List.sum_cons, hrec]
        have h0 : (e :: e' :: es')[0]'(by simp) = e := rfl
        have h0' : (e' :: es')[0]'(by simp) = e' := rfl
        have hlast : (e :: e' :: es')[(e :: e' :: es').length - 1]'(by simp) =
            (e' :: es')[(e' :: es').length - 1]'(by simp) := rfl
        rw [h0, h0', hlast, hlink]
        ring
  have hdelta (a : I.arcs) : W.delta δ a =
      (W.steps.map fun e => if e.1 = a then (if e.2 then δ else -δ) else 0).sum := by
    unfold delta
    congr 1
    exact List.map_congr_left fun e _ => by split_ifs <;> rfl
  rw [SMFInstance.outFlow_eq, SMFInstance.inFlow_eq, ← Finset.sum_sub_distrib]
  simp_rw [hdelta]
  rw [hswap W.steps, htele W.steps W.nonempty W.chain]
  rfl

theorem outFlow_augment (g : I.arcs → ℝ) (W : UndirWalk I) (δ : ℝ) (v : V) :
    I.outFlow (W.augment g δ) v = I.outFlow g v + I.outFlow (W.delta δ) v := by
  classical
  simp only [SMFInstance.outFlow_eq, augment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

theorem inFlow_augment (g : I.arcs → ℝ) (W : UndirWalk I) (δ : ℝ) (v : V) :
    I.inFlow (W.augment g δ) v = I.inFlow g v + I.inFlow (W.delta δ) v := by
  classical
  simp only [SMFInstance.inFlow_eq, augment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

private theorem rev_verts_nodup (W : UndirWalk I)
    (hVnodup : ((W.steps.map signedArcSrc) ++ [W.endVert]).Nodup) :
    ((W.rev.steps.map signedArcSrc) ++ [W.rev.endVert]).Nodup := by
  have hverts_eq : (W.rev.steps.map signedArcSrc) ++ [W.rev.endVert] =
      ((W.steps.map signedArcSrc) ++ [W.endVert]).reverse := by
    refine List.ext_getElem (by simp [UndirWalk.rev]) fun i hi1 hi2 => ?_
    have hlen : W.rev.steps.length = W.steps.length := by simp [UndirWalk.rev]
    have hmapLen : (W.rev.steps.map signedArcSrc).length = W.steps.length := by simp [hlen]
    by_cases hil : i < W.steps.length
    · rw [List.getElem_append_left (by omega), List.getElem_map, List.getElem_reverse]
      have hidx_rev : ((W.steps.map signedArcSrc) ++ [W.endVert]).length - 1 - i =
          W.steps.length - i := by simp
      simp only [hidx_rev]
      by_cases hi0 : i = 0
      · subst hi0
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_map, List.getElem_singleton]
        exact W.rev_startVert
      · rw [List.getElem_append_left (by simp; omega), List.getElem_map]
        have hstep : W.rev.steps[i]'(by omega) =
            signedArcFlip (W.steps[W.steps.length - 1 - i]'(by omega)) := by
          simp only [UndirWalk.rev, List.getElem_reverse, List.getElem_map, List.length_map]
        rw [hstep]
        have hfs (e : I.arcs × Bool) : signedArcSrc (signedArcFlip e) = signedArcDst e := by
          rcases e with ⟨a, b⟩; cases b <;> rfl
        rw [hfs]
        have hch := W.chain (W.steps.length - 1 - i) (by omega)
        have hsub : W.steps.length - 1 - i + 1 = W.steps.length - i := by omega
        simpa [hsub] using hch
    · have hieq : i = W.steps.length := by simp [hlen] at hi1; omega
      subst hieq
      rw [List.getElem_append_right (by omega), List.getElem_reverse]
      have h0 : ((W.steps.map signedArcSrc) ++ [W.endVert]).length - 1 - W.steps.length = 0 := by
        simp
      simp only [hmapLen, Nat.sub_self, List.getElem_singleton, h0]
      rw [List.getElem_append_left (by simp [List.length_pos_of_ne_nil W.nonempty]),
        List.getElem_map]
      exact W.rev_endVert
  rw [hverts_eq, List.nodup_reverse]
  exact hVnodup

end UndirWalk

/-! ### Proof of Claim 2 (`claim:smf-cyc`, `main.tex:597-605`) -/

private theorem exists_other_frac_arc {V : Type*} {k : ℕ} (I : SMFInstance V k) (j : Fin k)
    (g : I.arcs → ℝ) (hkirch : ∀ v, v ≠ I.src j → v ≠ I.dst j → I.outFlow g v = I.inFlow g v)
    (hnoloop : ∀ a : I.arcs, ¬ IsIntReal (g a) → a.1.1 ≠ a.1.2)
    {v : V} (hvs : v ≠ I.src j) (hvt : v ≠ I.dst j)
    {a₀ : I.arcs} (hinc : a₀.1.1 = v ∨ a₀.1.2 = v) (hfrac : ¬ IsIntReal (g a₀)) :
    ∃ b : I.arcs, b ≠ a₀ ∧ (b.1.1 = v ∨ b.1.2 = v) ∧ ¬ IsIntReal (g b) := by
  classical
  by_contra hall
  push Not at hall
  have hint_other : ∀ b : I.arcs, b ≠ a₀ → (b.1.1 = v ∨ b.1.2 = v) →
      ∃ n : ℤ, g b = n := fun b hne hb => hall b hne hb
  let c : I.arcs → ℤ := fun b =>
    if h : b ≠ a₀ ∧ (b.1.1 = v ∨ b.1.2 = v) then (hint_other b h.1 h.2).choose else 0
  have hc_eq (b : I.arcs) (hne : b ≠ a₀) (hb : b.1.1 = v ∨ b.1.2 = v) : g b = (c b : ℝ) := by
    have hcond : b ≠ a₀ ∧ (b.1.1 = v ∨ b.1.2 = v) := ⟨hne, hb⟩
    have hcval : c b = (hint_other b hne hb).choose := by
      dsimp only [c]; split_ifs; rfl
    rw [hcval]
    exact (hint_other b hne hb).choose_spec
  let S : ℤ := ∑ b ∈ Finset.univ.erase a₀,
    ((if b.1.1 = v then c b else 0) - (if b.1.2 = v then c b else 0))
  have hdiff : I.outFlow g v - I.inFlow g v =
      ((if a₀.1.1 = v then g a₀ else 0) - (if a₀.1.2 = v then g a₀ else 0)) + (S : ℝ) := by
    rw [SMFInstance.outFlow_eq, SMFInstance.inFlow_eq, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
    congr 1
    simp only [S, Int.cast_sum, Int.cast_sub]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : b ≠ a₀ := (Finset.mem_erase.1 hb).1
    by_cases h1 : b.1.1 = v <;> by_cases h2 : b.1.2 = v
    · simp [h1, h2, hc_eq b hne (Or.inl h1)]
    · simp [h1, h2, hc_eq b hne (Or.inl h1)]
    · simp [h1, h2, hc_eq b hne (Or.inr h2)]
    · simp [h1, h2]
  have h0 : I.outFlow g v - I.inFlow g v = 0 := sub_eq_zero.2 (hkirch v hvs hvt)
  have hne_end : a₀.1.1 ≠ a₀.1.2 := hnoloop a₀ hfrac
  rcases hinc with h1 | h2
  · have h2' : a₀.1.2 ≠ v := fun h => hne_end (h1.trans h.symm)
    simp only [h1, h2', ↓reduceIte, sub_zero] at hdiff
    exact hfrac ⟨-S, by push_cast; linarith⟩
  · have h1' : a₀.1.1 ≠ v := fun h => hne_end (h.trans h2.symm)
    simp only [h1', h2, ↓reduceIte, zero_sub] at hdiff
    exact hfrac ⟨S, by linarith⟩

/-- **Claim 2 (`claim:smf-cyc`, `main.tex:597-605`)**:
If a flow `g` for commodity `j` (satisfying Kirchhoff's law outside `{s^j, t^j}`) has at least
one fractional arc, then there exists an arc-simple undirected cycle or `s^j`–`t^j` path whose
every arc is fractional in `g`. -/
theorem smf_exists_fractional_cycle_or_path {V : Type*} {k : ℕ} (I : SMFInstance V k)
    (j : Fin k) (g : I.arcs → ℝ)
    (hkirch : ∀ v, v ≠ I.src j → v ≠ I.dst j → I.outFlow g v = I.inFlow g v)
    (hfrac : ∃ a : I.arcs, ¬ IsIntReal (g a)) :
    ∃ W : UndirWalk I,
      (∀ e ∈ W.steps, ¬ IsIntReal (g e.1)) ∧ (W.IsCycle ∨ W.IsSTPath j) := by
  classical
  -- First handle any fractional self-loop as a 1-arc cycle.
  by_cases hloop : ∃ a : I.arcs, ¬ IsIntReal (g a) ∧ a.1.1 = a.1.2
  · obtain ⟨a, hfa, hself⟩ := hloop
    refine ⟨⟨[(a, true)], List.cons_ne_nil _ _, fun i hi => by simp at hi, by simp⟩,
      fun e he => by simpa [List.mem_singleton.1 he] using hfa, Or.inl ?_⟩
    simp [UndirWalk.IsCycle, UndirWalk.startVert, UndirWalk.endVert, signedArcSrc, signedArcDst,
      hself]
  push Not at hloop
  -- Vertex-simple induction on slack `m ≥ I.arcs.card - W.steps.length`.
  have hmain : ∀ (m : ℕ) (W : UndirWalk I),
      I.arcs.card - W.steps.length ≤ m →
      (∀ e ∈ W.steps, ¬ IsIntReal (g e.1)) →
      ((W.steps.map signedArcSrc) ++ [W.endVert]).Nodup →
      ∃ W' : UndirWalk I,
        (∀ e ∈ W'.steps, ¬ IsIntReal (g e.1)) ∧ (W'.IsCycle ∨ W'.IsSTPath j) := by
    intro m
    induction m with
    | zero =>
      intro W hm hWfrac hVnodup
      have hlen_le : W.steps.length ≤ I.arcs.card := by
        have h1 : (W.steps.map Prod.fst).toFinset.card ≤ (Finset.univ : Finset I.arcs).card :=
          Finset.card_le_card (Finset.subset_univ _)
        rw [List.toFinset_card_of_nodup W.nodupArcs, List.length_map, Finset.card_univ,
          Fintype.card_coe] at h1
        exact h1
      have hfull : ∀ a : I.arcs, a ∈ W.steps.map Prod.fst := by
        have hcard : (W.steps.map Prod.fst).toFinset.card = (Finset.univ : Finset I.arcs).card := by
          rw [List.toFinset_card_of_nodup W.nodupArcs, List.length_map, Finset.card_univ,
            Fintype.card_coe]
          omega
        have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
        intro a
        have : a ∈ (W.steps.map Prod.fst).toFinset := heq.symm ▸ Finset.mem_univ a
        exact List.mem_toFinset.1 this
      -- Helper: if an endpoint `w ∉ {s^j, t^j}`, a second fractional arc incident to `w` must
      -- already be in `W.steps` (contradicting vertex-simplicity!).
      have hend_st (U : UndirWalk I) (hUfrac : ∀ e ∈ U.steps, ¬ IsIntReal (g e.1))
          (hUnodup : ((U.steps.map signedArcSrc) ++ [U.endVert]).Nodup)
          (hUfull : ∀ a : I.arcs, a ∈ U.steps.map Prod.fst) :
          U.endVert = I.src j ∨ U.endVert = I.dst j := by
        by_contra hnot; push Not at hnot
        have hpos : 0 < U.steps.length := List.length_pos_of_ne_nil U.nonempty
        let eLast := U.steps[U.steps.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)
        have heLast_mem : eLast ∈ U.steps := List.getElem_mem _
        have hinc : eLast.1.1.1 = U.endVert ∨ eLast.1.1.2 = U.endVert := by
          cases hb : eLast.2 <;> simp [UndirWalk.endVert, signedArcDst, eLast, hb]
        obtain ⟨b, hbne, hbinc, hbfrac⟩ :=
          exists_other_frac_arc I j g hkirch hloop hnot.1 hnot.2 hinc (hUfrac eLast heLast_mem)
        obtain ⟨e, heU, rfl⟩ := List.mem_map.1 (hUfull b)
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem heU
        have hidx_lt : idx < U.steps.length - 1 := by
          refine lt_of_le_of_ne (by omega) fun heq => hbne ?_
          exact congrArg Prod.fst (by simp [eLast, heq])
        have hv_mem : U.endVert ∈ U.steps.map signedArcSrc := by
          rcases hbinc with h1 | h2
          · cases hb : (U.steps[idx]'hidx).2
            · have hch := U.chain idx (by omega)
              have hsrc : signedArcSrc (U.steps[idx + 1]'(by omega)) = U.endVert := by
                rw [← hch, signedArcDst, hb]; simpa using h1
              rw [← hsrc]
              exact List.mem_map_of_mem (List.getElem_mem _)
            · have hsrc : signedArcSrc (U.steps[idx]'hidx) = U.endVert := by
                simp [signedArcSrc, hb, h1]
              rw [← hsrc]
              exact List.mem_map_of_mem (List.getElem_mem _)
          · cases hb : (U.steps[idx]'hidx).2
            · have hsrc : signedArcSrc (U.steps[idx]'hidx) = U.endVert := by
                simp [signedArcSrc, hb, h2]
              rw [← hsrc]
              exact List.mem_map_of_mem (List.getElem_mem _)
            · have hch := U.chain idx (by omega)
              have hsrc : signedArcSrc (U.steps[idx + 1]'(by omega)) = U.endVert := by
                rw [← hch, signedArcDst, hb]; simpa using h2
              rw [← hsrc]
              exact List.mem_map_of_mem (List.getElem_mem _)
        have hdisj := (List.nodup_append.1 hUnodup).2.2 U.endVert hv_mem U.endVert
          (List.mem_singleton_self _)
        exact hdisj rfl
      have hVrev : ((W.rev.steps.map signedArcSrc) ++ [W.rev.endVert]).Nodup :=
        W.rev_verts_nodup hVnodup
      have hEnd := hend_st W hWfrac hVnodup hfull
      have hStart : W.startVert = I.src j ∨ W.startVert = I.dst j := by
        rw [← W.rev_endVert]
        refine hend_st W.rev (fun e he => hWfrac (signedArcFlip e) ((W.mem_rev_iff e).1 he))
          hVrev fun a => ?_
        have hmap : W.rev.steps.map Prod.fst = (W.steps.map Prod.fst).reverse := by
          simp only [UndirWalk.rev, List.map_reverse, List.map_map]; congr 1
        rw [hmap, List.mem_reverse]
        exact hfull a
      have hne_se : W.startVert ≠ W.endVert := by
        have hmem : W.startVert ∈ W.steps.map signedArcSrc :=
          List.mem_map_of_mem (List.getElem_mem (List.length_pos_of_ne_nil W.nonempty))
        exact (List.nodup_append.1 hVnodup).2.2 W.startVert hmem W.endVert
          (List.mem_singleton_self _)
      rcases hStart with hs | hs <;> rcases hEnd with he | he
      · exact absurd (hs.trans he.symm) hne_se
      · exact ⟨W, hWfrac, Or.inr ⟨hs, he⟩⟩
      · exact ⟨W.rev, fun e he' => hWfrac (signedArcFlip e) ((W.mem_rev_iff e).1 he'),
          Or.inr ⟨W.rev_startVert.trans he, W.rev_endVert.trans hs⟩⟩
      · exact absurd (hs.trans he.symm) hne_se
    | succ m ih =>
      intro W hm hWfrac hVnodup
      -- Helper: extend from the end vertex of `U` when `U.endVert ∉ {s^j, t^j}`.
      have hextend (U : UndirWalk I) (hUlen : U.steps.length = W.steps.length)
          (hUfrac : ∀ e ∈ U.steps, ¬ IsIntReal (g e.1))
          (hUnodup : ((U.steps.map signedArcSrc) ++ [U.endVert]).Nodup)
          (hnot : U.endVert ≠ I.src j ∧ U.endVert ≠ I.dst j) :
          ∃ W' : UndirWalk I,
            (∀ e ∈ W'.steps, ¬ IsIntReal (g e.1)) ∧ (W'.IsCycle ∨ W'.IsSTPath j) := by
        have hpos : 0 < U.steps.length := List.length_pos_of_ne_nil U.nonempty
        let eLast := U.steps[U.steps.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)
        have heLast_mem : eLast ∈ U.steps := List.getElem_mem _
        have hinc : eLast.1.1.1 = U.endVert ∨ eLast.1.1.2 = U.endVert := by
          cases hb : eLast.2 <;> simp [UndirWalk.endVert, signedArcDst, eLast, hb]
        obtain ⟨b, hbne, hbinc, hbfrac⟩ :=
          exists_other_frac_arc I j g hkirch hloop hnot.1 hnot.2 hinc (hUfrac eLast heLast_mem)
        -- `b` cannot already appear in `U.steps` because `U.endVert` is not visited earlier.
        have hb_not_in : b ∉ U.steps.map Prod.fst := by
          intro hmem
          obtain ⟨e, heU, rfl⟩ := List.mem_map.1 hmem
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem heU
          have hidx_lt : idx < U.steps.length - 1 :=
            lt_of_le_of_ne (by omega) fun heq => hbne (congrArg Prod.fst (by simp [eLast, heq]))
          have hv_mem : U.endVert ∈ U.steps.map signedArcSrc := by
            rcases hbinc with h1 | h2
            · cases hb : (U.steps[idx]'hidx).2
              · have hch := U.chain idx (by omega)
                have hsrc : signedArcSrc (U.steps[idx + 1]'(by omega)) = U.endVert := by
                  rw [← hch, signedArcDst, hb]; simpa using h1
                rw [← hsrc]; exact List.mem_map_of_mem (List.getElem_mem _)
              · have hsrc : signedArcSrc (U.steps[idx]'hidx) = U.endVert := by
                  simp [signedArcSrc, hb, h1]
                rw [← hsrc]; exact List.mem_map_of_mem (List.getElem_mem _)
            · cases hb : (U.steps[idx]'hidx).2
              · have hsrc : signedArcSrc (U.steps[idx]'hidx) = U.endVert := by
                  simp [signedArcSrc, hb, h2]
                rw [← hsrc]; exact List.mem_map_of_mem (List.getElem_mem _)
              · have hch := U.chain idx (by omega)
                have hsrc : signedArcSrc (U.steps[idx + 1]'(by omega)) = U.endVert := by
                  rw [← hch, signedArcDst, hb]; simpa using h2
                rw [← hsrc]; exact List.mem_map_of_mem (List.getElem_mem _)
          exact (List.nodup_append.1 hUnodup).2.2 U.endVert hv_mem U.endVert
            (List.mem_singleton_self _) rfl
        let dir : Bool := decide (b.1.1 = U.endVert)
        let eNew : I.arcs × Bool := (b, dir)
        have heNew_src : signedArcSrc eNew = U.endVert := by
          by_cases h1 : b.1.1 = U.endVert
          · simp [eNew, dir, signedArcSrc, h1]
          · have h2 : b.1.2 = U.endVert := hbinc.resolve_left h1
            simp [eNew, dir, signedArcSrc, h1, h2]
        have heNew_ne : signedArcDst eNew ≠ U.endVert := by
          have hnl := hloop b hbfrac
          by_cases h1 : b.1.1 = U.endVert
          · simp only [eNew, dir, h1, decide_true, signedArcDst, ↓reduceIte]
            intro h2; exact hnl (h1.trans h2.symm)
          · have h2 : b.1.2 = U.endVert := hbinc.resolve_left h1
            simp [eNew, dir, h1, signedArcDst]
        -- Case A: `signedArcDst eNew` already occurs in `U.steps.map signedArcSrc` → cycle!
        by_cases hhit : signedArcDst eNew ∈ U.steps.map signedArcSrc
        · obtain ⟨e₀, he₀U, he₀v⟩ := List.mem_map.1 hhit
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he₀U
          let cycSteps := U.steps.drop idx ++ [eNew]
          have hcyc_ne : cycSteps ≠ [] := by simp [cycSteps]
          have hcyc_len : cycSteps.length = U.steps.length - idx + 1 := by simp [cycSteps]
          have hcyc_chain : ∀ (i : ℕ) (hi : i + 1 < cycSteps.length),
              signedArcDst (cycSteps[i]'(Nat.lt_of_succ_lt hi)) =
                signedArcSrc (cycSteps[i + 1]'hi) := by
            intro i hi
            by_cases hil : i + 1 < U.steps.length - idx
            · have hi1 : i < (U.steps.drop idx).length := by simp; omega
              have hi2 : i + 1 < (U.steps.drop idx).length := by simp; omega
              simp only [cycSteps, List.getElem_append_left hi1, List.getElem_append_left hi2,
                List.getElem_drop]
              have hch := U.chain (idx + i) (by omega)
              simpa [Nat.add_assoc] using hch
            · have hieq : i = U.steps.length - idx - 1 := by omega
              have hi1 : i < (U.steps.drop idx).length := by simp; omega
              simp only [cycSteps, List.getElem_append_left hi1,
                List.getElem_append_right (show (U.steps.drop idx).length ≤ i + 1 by simp; omega),
                List.getElem_drop, List.length_drop]
              have h0 : i + 1 - (U.steps.length - idx) = 0 := by omega
              simp only [h0, List.getElem_singleton]
              have hlast : idx + i = U.steps.length - 1 := by omega
              simpa [hlast, UndirWalk.endVert] using heNew_src.symm
          have hcyc_nodup : (cycSteps.map Prod.fst).Nodup := by
            simp only [cycSteps, List.map_append, List.map_singleton, List.nodup_append,
              List.nodup_singleton, true_and]
            refine ⟨?_, fun a ha _ hEq => ?_⟩
            · have hsub : List.Sublist ((U.steps.drop idx).map Prod.fst) (U.steps.map Prod.fst) :=
                List.Sublist.map _ (List.drop_sublist idx U.steps)
              exact hsub.nodup U.nodupArcs
            · rw [List.mem_singleton.1 hEq]
              intro heq; subst heq
              exact hb_not_in ((List.Sublist.map Prod.fst
                (List.drop_sublist idx U.steps)).subset ha)
          let Wcyc : UndirWalk I := ⟨cycSteps, hcyc_ne, hcyc_chain, hcyc_nodup⟩
          refine ⟨Wcyc, fun e he => ?_, Or.inl ?_⟩
          · simp only [Wcyc, cycSteps, List.mem_append, List.mem_singleton] at he
            rcases he with h1 | rfl
            · exact hUfrac e (List.mem_of_mem_drop h1)
            · exact hbfrac
          · simp only [UndirWalk.IsCycle, UndirWalk.startVert, UndirWalk.endVert, Wcyc]
            have h0 : 0 < (U.steps.drop idx).length := by simp; omega
            have hlast : (U.steps.drop idx).length ≤ cycSteps.length - 1 := by
              simp [cycSteps]
            simp only [cycSteps, List.getElem_append_left h0, List.getElem_append_right hlast,
              List.getElem_drop, Nat.add_zero]
            simp only [List.getElem_singleton]
            exact he₀v
        -- Case B: `signedArcDst eNew` is a brand-new vertex → extend and apply IH!
        · let extSteps := U.steps ++ [eNew]
          have hext_chain : ∀ (i : ℕ) (hi : i + 1 < extSteps.length),
              signedArcDst (extSteps[i]'(Nat.lt_of_succ_lt hi)) =
                signedArcSrc (extSteps[i + 1]'hi) := by
            intro i hi
            by_cases hil : i + 1 < U.steps.length
            · simp only [extSteps, List.getElem_append_left (Nat.lt_of_succ_lt hil),
                List.getElem_append_left hil]
              exact U.chain i hil
            · have hieq : i = U.steps.length - 1 := by simp [extSteps] at hi; omega
              simp only [extSteps, List.getElem_append_left (show i < U.steps.length by omega),
                List.getElem_append_right (show U.steps.length ≤ i + 1 by omega)]
              have h0 : i + 1 - U.steps.length = 0 := by omega
              simp only [h0, List.getElem_singleton]
              simpa [hieq, UndirWalk.endVert] using heNew_src.symm
          have hext_nodup : (extSteps.map Prod.fst).Nodup := by
            simp only [extSteps, List.map_append, List.map_singleton, List.nodup_append,
              List.nodup_singleton, true_and]
            refine ⟨U.nodupArcs, fun a ha _ hEq => ?_⟩
            rw [List.mem_singleton.1 hEq]
            intro heq; subst heq
            exact hb_not_in ha
          let Wext : UndirWalk I := ⟨extSteps, by simp [extSteps], hext_chain, hext_nodup⟩
          have hWext_end : Wext.endVert = signedArcDst eNew := by
            simp only [UndirWalk.endVert, Wext, extSteps, List.length_append, List.length_singleton,
              Nat.add_sub_cancel]
            rw [List.getElem_append_right le_rfl]
            simp
          have hWext_verts : ((Wext.steps.map signedArcSrc) ++ [Wext.endVert]).Nodup := by
            have heq : (Wext.steps.map signedArcSrc) ++ [Wext.endVert] =
                ((U.steps.map signedArcSrc) ++ [U.endVert]) ++ [signedArcDst eNew] := by
              simp [Wext, extSteps, hWext_end, heNew_src, List.append_assoc]
            rw [heq, List.nodup_append]
            refine ⟨hUnodup, List.nodup_singleton _, fun v hv _ hEq => ?_⟩
            rw [List.mem_singleton.1 hEq]
            intro heqv
            subst heqv
            simp only [List.mem_append, List.mem_singleton] at hv
            rcases hv with h1 | h2
            · exact hhit h1
            · exact heNew_ne h2
          have hslack : I.arcs.card - Wext.steps.length ≤ m := by
            have hlen : Wext.steps.length = W.steps.length + 1 := by simp [Wext, extSteps, hUlen]
            omega
          refine ih Wext hslack (fun e he => ?_) hWext_verts
          simp only [Wext, extSteps, List.mem_append, List.mem_singleton] at he
          rcases he with h1 | rfl
          · exact hUfrac e h1
          · exact hbfrac
      -- Dispatch on endpoints of `W`.
      by_cases hEnd : W.endVert = I.src j ∨ W.endVert = I.dst j
      · by_cases hStart : W.startVert = I.src j ∨ W.startVert = I.dst j
        · have hne_se : W.startVert ≠ W.endVert :=
            (List.nodup_append.1 hVnodup).2.2 W.startVert
              (List.mem_map_of_mem (List.getElem_mem (List.length_pos_of_ne_nil W.nonempty)))
              W.endVert (List.mem_singleton_self _)
          rcases hStart with hs | hs <;> rcases hEnd with he | he
          · exact absurd (hs.trans he.symm) hne_se
          · exact ⟨W, hWfrac, Or.inr ⟨hs, he⟩⟩
          · exact ⟨W.rev, fun e he' => hWfrac (signedArcFlip e) ((W.mem_rev_iff e).1 he'),
              Or.inr ⟨W.rev_startVert.trans he, W.rev_endVert.trans hs⟩⟩
          · exact absurd (hs.trans he.symm) hne_se
        · push Not at hStart
          exact hextend W.rev (by simp [UndirWalk.rev])
            (fun e he' => hWfrac (signedArcFlip e) ((W.mem_rev_iff e).1 he'))
            (W.rev_verts_nodup hVnodup) (by rwa [W.rev_endVert])
      · push Not at hEnd
        exact hextend W rfl hWfrac hVnodup hEnd
  -- Kick off from any fractional arc `a₀`.
  obtain ⟨a₀, ha₀⟩ := hfrac
  let W₀ : UndirWalk I :=
    ⟨[(a₀, true)], List.cons_ne_nil _ _, fun i hi => by simp at hi, by simp⟩
  refine hmain I.arcs.card W₀ (Nat.sub_le _ _)
    (fun e he => by simpa [W₀, List.mem_singleton.1 he] using ha₀) ?_
  have hne : a₀.1.1 ≠ a₀.1.2 := hloop a₀ ha₀
  simp [W₀, UndirWalk.endVert, signedArcSrc, signedArcDst, hne]

/-! ## Lemma 4 (`lemma:smf-1`, `main.tex:610-642`) -/

namespace SMFInstance

variable {V : Type*} {k : ℕ}

/-- Modified commodity capacity `c'^j(a)` from **Lemma 4** (`lemma:smf-1`, `main.tex:615-619`). -/
noncomputable def roundedCapComm (I : SMFInstance V k) (f g : Fin k → I.arcs → ℝ)
    (j : Fin k) (a : V × V) : ℕ := by
  classical
  exact if ha : a ∈ I.arcs then
    if f j ⟨a, ha⟩ = I.capComm j a then Nat.floor (g j ⟨a, ha⟩)
    else max (Nat.floor (g j ⟨a, ha⟩)) (I.capComm j a)
  else I.capComm j a

/-- Modified aggregate capacity `c'(a)` from **Lemma 4** (`lemma:smf-1`, `main.tex:620-624`). -/
noncomputable def roundedCap (I : SMFInstance V k) (f g : Fin k → I.arcs → ℝ) (a : V × V) : ℕ := by
  classical
  exact if ha : a ∈ I.arcs then
    if ∑ j : Fin k, f j ⟨a, ha⟩ = I.cap a then ∑ j : Fin k, Nat.floor (g j ⟨a, ha⟩)
    else max (∑ j : Fin k, Nat.floor (g j ⟨a, ha⟩)) (I.cap a)
  else I.cap a

/-- **Lemma 4 (`lemma:smf-1`, `main.tex:610-642`)**:
Let `f` be a fractional stable multicommodity flow, and let `g` be an integral flow (satisfying
`0 ≤ g^j(a) ∈ ℕ` and Kirchhoff's law) such that `f^j(a) = 0 → g^j(a) = 0`. Then `g` is a feasible
and stable integral multicommodity flow with respect to `c' = I.roundedCap f g` and
`c'^j = I.roundedCapComm f g`. -/
theorem rounding_stable (I : SMFInstance V k) {f g : Fin k → I.arcs → ℝ}
    (hf : I.IsMulticommodityFlow f) (hfstab : I.IsStable f)
    (hg_int : ∀ j a, ∃ n : ℕ, g j a = n)
    (hg_kirch : ∀ j v, v ≠ I.src j → v ≠ I.dst j → I.outFlow (g j) v = I.inFlow (g j) v)
    (hg_zero : ∀ j a, f j a = 0 → g j a = 0) :
    let c' := I.roundedCap f g
    let cComm' := I.roundedCapComm f g
    (I.withCap c' cComm').IsIntegralMulticommodityFlow g ∧ (I.withCap c' cComm').IsStable g := by
  classical
  intro c' cComm'
  have ⟨hf_flows, _⟩ := (I.isMulticommodityFlow_iff f).1 hf
  rw [I.isStable_iff] at hfstab
  have hfloor (j : Fin k) (a : I.arcs) : (Nat.floor (g j a) : ℝ) = g j a := by
    obtain ⟨n, hn⟩ := hg_int j a
    rw [hn, Nat.floor_natCast]
  have hg_nonneg (j : Fin k) (a : I.arcs) : 0 ≤ g j a := by
    obtain ⟨n, hn⟩ := hg_int j a; rw [hn]; exact Nat.cast_nonneg n
  have hfeas : (I.withCap c' cComm').IsIntegralMulticommodityFlow g := by
    refine (SMFInstance.isIntegralMulticommodityFlow_iff (I.withCap c' cComm') g).2
      ⟨(SMFInstance.isMulticommodityFlow_iff (I.withCap c' cComm') g).2
        ⟨fun j => (SMFInstance.isFlow_iff (I.withCap c' cComm') j (g j)).2
          ⟨fun (a : I.arcs) => ⟨hg_nonneg j a, ?_⟩, fun v hvs hvt => ?_⟩,
          fun (a : I.arcs) => ?_⟩, hg_int⟩
    · change g j a ≤ (cComm' j a.1 : ℝ)
      dsimp only [cComm', roundedCapComm]
      split_ifs with ha
      · rw [hfloor j ⟨a.1, ha⟩]
      · calc
          g j a = (Nat.floor (g j a) : ℝ) := (hfloor j a).symm
          _ ≤ ((max (Nat.floor (g j ⟨a.1, ha⟩)) (I.capComm j a.1) : ℕ) : ℝ) := by
            exact_mod_cast le_max_left (Nat.floor (g j a)) (I.capComm j a.1)
      · exact absurd a.2 ha
    · rw [SMFInstance.outFlow_eq (I.withCap c' cComm') (g j) v,
        SMFInstance.inFlow_eq (I.withCap c' cComm') (g j) v]
      have h := hg_kirch j v hvs hvt
      rwa [I.outFlow_eq, I.inFlow_eq] at h
    · change ∑ j : Fin k, g j a ≤ (c' a.1 : ℝ)
      dsimp only [c', roundedCap]
      split_ifs with ha
      · rw [Nat.cast_sum]
        exact le_of_eq (Finset.sum_congr rfl fun j _ => (hfloor j ⟨a.1, ha⟩).symm)
      · have hsum_eq : ∑ j : Fin k, g j a = ((∑ j : Fin k, Nat.floor (g j a) : ℕ) : ℝ) := by
          rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun j _ => (hfloor j a).symm
        rw [hsum_eq]; exact_mod_cast le_max_left _ (I.cap a.1)
      · exact absurd a.2 ha
  refine ⟨hfeas, (SMFInstance.isStable_iff _ _).2 fun j W hblk => ?_⟩
  obtain ⟨hcapW, hstartW, hendW, haggW⟩ := (SMFInstance.isBlockingWalk_iff _ _ _ _).1 hblk
  let W₀ : DirectedWalk I := ⟨W.arcsList, W.nonempty, W.chain⟩
  have hf_pos_of_g (r : Fin k) (b : I.arcs) (hgb : 0 < g r b) : 0 < f r b :=
    lt_of_le_of_ne (((I.isFlow_iff r (f r)).1 (hf_flows r)).1 b).1 fun h0 => by
      linarith [hg_zero r b h0.symm]
  refine hfstab j W₀ ((I.isBlockingWalk_iff f j W₀).2 ⟨fun a ha => ?_, ?_, ?_, fun a ha hsat => ?_⟩)
  · have hlt : g j a < (cComm' j a.1 : ℝ) := hcapW a ha
    have hlt_orig : f j a < I.capComm j a.1 := by
      refine lt_of_le_of_ne (((I.isFlow_iff j (f j)).1 (hf_flows j)).1 a).2 fun heq => ?_
      dsimp only [cComm', roundedCapComm] at hlt
      split_ifs at hlt with hmem
      · rw [hfloor j a] at hlt; linarith
      · exact absurd a.2 hmem
    exact hlt_orig
  · rcases hstartW with hs | ⟨b, hb1, hgb, hgt⟩
    · exact Or.inl hs
    · exact Or.inr ⟨b, hb1, hf_pos_of_g j b hgb, hgt⟩
  · rcases hendW with ht | ⟨b, hb2, hgb, hgt⟩
    · exact Or.inl ht
    · exact Or.inr ⟨b, hb2, hf_pos_of_g j b hgb, hgt⟩
  · have hsat_g : ∑ r : Fin k, g r a = (c' a.1 : ℝ) := by
      dsimp only [c', roundedCap]
      split_ifs with hmem
      · rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun r _ => (hfloor r a).symm
      · exact absurd a.2 hmem
    obtain ⟨j', hne, hgj', hgt⟩ := haggW a ha hsat_g
    exact ⟨j', hne, hf_pos_of_g j' a hgj', hgt⟩

end SMFInstance

/-! ## Algorithm 3 Single-Commodity Rounding Engine and Theorem 4 -/

/-- One single-commodity rounding loop (`main.tex:660-688`) parameterized by a target flow size
`target : ℝ` with `|I.flowSize (f₀) j - target| < 1` and a tie-breaking flag `leInc : Bool`
(`true`: increase when `|g| ≤ target`, as in literal Algorithm 3; `false`: increase when
`|g| < target`, as in modified Algorithm 3). Terminates in at most `I.arcs.card` steps. -/
private theorem smf_round_single_commodity {V : Type*} {k : ℕ} (I : SMFInstance V k)
    (j : Fin k) (f₀ : I.arcs → ℝ)
    (hf₀_flow : I.IsFlow j f₀)
    (hf₀_inSrc : ∀ a : I.arcs, a.1.2 = I.src j → f₀ a = 0)
    (target : ℝ) (htarget : |I.flowSize f₀ j - target| < 1) (leInc : Bool) :
    ∃ (g : I.arcs → ℝ) (steps : ℕ),
      steps ≤ I.arcs.card ∧
      (∀ a, ∃ n : ℕ, g a = n) ∧
      (∀ v, v ≠ I.src j → v ≠ I.dst j → I.outFlow g v = I.inFlow g v) ∧
      (∀ a, f₀ a = 0 → g a = 0) ∧
      (∀ a, IsIntReal (f₀ a) → g a = f₀ a) ∧
      (∀ a, ¬ IsIntReal (f₀ a) → (⌊f₀ a⌋ : ℝ) ≤ g a ∧ g a ≤ (⌊f₀ a⌋ : ℝ) + 1) ∧
      |I.flowSize g j - target| < 1 := by
  classical
  have hloop : ∀ (m : ℕ) (g : I.arcs → ℝ),
      (Finset.univ.filter fun a : I.arcs => ¬ IsIntReal (g a)).card ≤ m →
      (∀ v, v ≠ I.src j → v ≠ I.dst j → I.outFlow g v = I.inFlow g v) →
      (∀ a, 0 ≤ g a) →
      (∀ a, f₀ a = 0 → g a = 0) →
      (∀ a, IsIntReal (f₀ a) → g a = f₀ a) →
      (∀ a, ¬ IsIntReal (f₀ a) → (⌊f₀ a⌋ : ℝ) ≤ g a ∧ g a ≤ (⌊f₀ a⌋ : ℝ) + 1) →
      |I.flowSize g j - target| < 1 →
      ∃ (gEnd : I.arcs → ℝ) (steps : ℕ),
        steps ≤ m ∧
        (∀ a, IsIntReal (gEnd a)) ∧
        (∀ v, v ≠ I.src j → v ≠ I.dst j → I.outFlow gEnd v = I.inFlow gEnd v) ∧
        (∀ a, 0 ≤ gEnd a) ∧
        (∀ a, f₀ a = 0 → gEnd a = 0) ∧
        (∀ a, IsIntReal (f₀ a) → gEnd a = f₀ a) ∧
        (∀ a, ¬ IsIntReal (f₀ a) → (⌊f₀ a⌋ : ℝ) ≤ gEnd a ∧ gEnd a ≤ (⌊f₀ a⌋ : ℝ) + 1) ∧
        |I.flowSize gEnd j - target| < 1 := by
    intro m
    induction m with
    | zero =>
      intro g hm hkirch hnn hz0 hint hbox hsz
      have hall : ∀ a : I.arcs, IsIntReal (g a) := by
        intro a
        by_contra hnot
        have hpos : 0 < (Finset.univ.filter fun a : I.arcs => ¬ IsIntReal (g a)).card :=
          Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, hnot⟩⟩
        omega
      exact ⟨g, 0, le_rfl, hall, hkirch, hnn, hz0, hint, hbox, hsz⟩
    | succ m ih =>
      intro g hm hkirch hnn hz0 hint hbox hsz
      by_cases hall : ∀ a : I.arcs, IsIntReal (g a)
      · exact ⟨g, 0, Nat.zero_le _, hall, hkirch, hnn, hz0, hint, hbox, hsz⟩
      · push Not at hall
        obtain ⟨W, hWfrac, hWkind⟩ := smf_exists_fractional_cycle_or_path I j g hkirch hall
        -- Define `d₁, d₂ ∈ (0, 1)` for each step `e ∈ W.steps` and their minima `ε₁, ε₂ ∈ (0, 1)`.
        let d₁ (e : I.arcs × Bool) : ℝ :=
          if e.2 then (⌊g e.1⌋ : ℝ) + 1 - g e.1 else g e.1 - (⌊g e.1⌋ : ℝ)
        let d₂ (e : I.arcs × Bool) : ℝ :=
          if e.2 then g e.1 - (⌊g e.1⌋ : ℝ) else (⌊g e.1⌋ : ℝ) + 1 - g e.1
        have hd_bounds (e : I.arcs × Bool) (he : e ∈ W.steps) :
            (0 < d₁ e ∧ d₁ e < 1) ∧ (0 < d₂ e ∧ d₂ e < 1) := by
          have hfr : ¬ IsIntReal (g e.1) := hWfrac e he
          have hlt1 : (⌊g e.1⌋ : ℝ) < g e.1 :=
            lt_of_le_of_ne (Int.floor_le (g e.1)) fun h => hfr ⟨⌊g e.1⌋, h.symm⟩
          have hlt2 : g e.1 < (⌊g e.1⌋ : ℝ) + 1 := Int.lt_floor_add_one (g e.1)
          cases hb : e.2 <;> simp only [d₁, d₂, hb, Bool.false_eq_true, ↓reduceIte] <;>
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        have hSne : W.steps.toFinset.Nonempty := by
          obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil W.steps W.nonempty
          exact ⟨e, List.mem_toFinset.2 he⟩
        let ε₁ : ℝ := W.steps.toFinset.inf' hSne d₁
        let ε₂ : ℝ := W.steps.toFinset.inf' hSne d₂
        have hε₁_pos : 0 < ε₁ :=
          (Finset.lt_inf'_iff hSne).2 fun e he => (hd_bounds e (List.mem_toFinset.1 he)).1.1
        have hε₁_lt1 : ε₁ < 1 := by
          obtain ⟨e, he⟩ := hSne
          exact (Finset.inf'_le d₁ he).trans_lt (hd_bounds e (List.mem_toFinset.1 he)).1.2
        have hε₂_pos : 0 < ε₂ :=
          (Finset.lt_inf'_iff hSne).2 fun e he => (hd_bounds e (List.mem_toFinset.1 he)).2.1
        have hε₂_lt1 : ε₂ < 1 := by
          obtain ⟨e, he⟩ := hSne
          exact (Finset.inf'_le d₂ he).trans_lt (hd_bounds e (List.mem_toFinset.1 he)).2.2
        -- Choose augmentation `δ ∈ {ε₁, -ε₂}` according to Algorithm 3 (`main.tex:672-685`).
        let useInc : Bool :=
          if W.IsCycle then decide (ε₁ < ε₂)
          else if leInc then decide (I.flowSize g j ≤ target)
          else decide (I.flowSize g j < target)
        let δ : ℝ := if useInc then ε₁ else -ε₂
        let g' : I.arcs → ℝ := W.augment g δ
        -- Every arc `a` in `W.steps` stays inside `[⌊g a⌋, ⌊g a⌋ + 1]`, and at least one becomes
        -- integral.
        have hfloor_same (a : I.arcs) (hfr : ¬ IsIntReal (g a)) : ⌊g a⌋ = ⌊f₀ a⌋ := by
          have hf₀_fr : ¬ IsIntReal (f₀ a) := fun hi => hfr (hint a hi ▸ hi)
          have hb := hbox a hf₀_fr
          have hgt : (⌊f₀ a⌋ : ℝ) < g a :=
            lt_of_le_of_ne hb.1 fun h => hfr ⟨⌊f₀ a⌋, h.symm⟩
          have hlt : g a < (⌊f₀ a⌋ : ℝ) + 1 :=
            lt_of_le_of_ne hb.2 fun h => hfr ⟨⌊f₀ a⌋ + 1, by push_cast; exact h⟩
          exact Int.floor_eq_iff.2 ⟨hgt.le, hlt⟩
        have hg'_box_step (e : I.arcs × Bool) (he : e ∈ W.steps) :
            (⌊g e.1⌋ : ℝ) ≤ g' e.1 ∧ g' e.1 ≤ (⌊g e.1⌋ : ℝ) + 1 := by
          have hdel := W.delta_eq_of_mem δ he
          have hle1 : ε₁ ≤ d₁ e := Finset.inf'_le d₁ (List.mem_toFinset.2 he)
          have hle2 : ε₂ ≤ d₂ e := Finset.inf'_le d₂ (List.mem_toFinset.2 he)
          have hfl1 := Int.floor_le (g e.1)
          have hfl2 := (Int.lt_floor_add_one (g e.1)).le
          change (⌊g e.1⌋ : ℝ) ≤ g e.1 + W.delta δ e.1 ∧
            g e.1 + W.delta δ e.1 ≤ (⌊g e.1⌋ : ℝ) + 1
          rw [hdel]
          cases hu : useInc <;> cases hb : e.2 <;>
            simp only [δ, d₁, d₂, hu, hb, Bool.false_eq_true, ↓reduceIte] at hle1 hle2 ⊢ <;>
            constructor <;> linarith
        have hhit_int : ∃ a ∈ W.steps.map Prod.fst, IsIntReal (g' a) := by
          cases hu : useInc
          · obtain ⟨e, heF, heMin⟩ := Finset.exists_mem_eq_inf' hSne d₂
            have heW : e ∈ W.steps := List.mem_toFinset.1 heF
            refine ⟨e.1, List.mem_map_of_mem heW, ?_⟩
            have hdel := W.delta_eq_of_mem δ heW
            have hεeq : ε₂ = d₂ e := heMin
            change IsIntReal (g e.1 + W.delta δ e.1)
            rw [hdel]
            cases hb : e.2
            · refine ⟨⌊g e.1⌋ + 1, ?_⟩
              simp only [δ, d₂, hu, hb, Bool.false_eq_true, ↓reduceIte] at hεeq ⊢
              push_cast; linarith
            · refine ⟨⌊g e.1⌋, ?_⟩
              simp only [δ, d₂, hu, hb, Bool.false_eq_true, ↓reduceIte] at hεeq ⊢
              linarith
          · obtain ⟨e, heF, heMin⟩ := Finset.exists_mem_eq_inf' hSne d₁
            have heW : e ∈ W.steps := List.mem_toFinset.1 heF
            refine ⟨e.1, List.mem_map_of_mem heW, ?_⟩
            have hdel := W.delta_eq_of_mem δ heW
            have hεeq : ε₁ = d₁ e := heMin
            change IsIntReal (g e.1 + W.delta δ e.1)
            rw [hdel]
            cases hb : e.2
            · refine ⟨⌊g e.1⌋, ?_⟩
              simp only [δ, d₁, hu, hb, Bool.false_eq_true, ↓reduceIte] at hεeq ⊢
              linarith
            · refine ⟨⌊g e.1⌋ + 1, ?_⟩
              simp only [δ, d₁, hu, hb, ↓reduceIte] at hεeq ⊢
              push_cast; linarith
        -- Strictly fewer fractional arcs in `g'`.
        have hfrac_ssub : (Finset.univ.filter fun a : I.arcs => ¬ IsIntReal (g' a)) ⊂
            (Finset.univ.filter fun a : I.arcs => ¬ IsIntReal (g a)) := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun heq => ?_⟩
          · have hng' : ¬ IsIntReal (g' a) := (Finset.mem_filter.1 ha).2
            refine Finset.mem_filter.2 ⟨Finset.mem_univ a, fun hgint => hng' ?_⟩
            have hnotW : a ∉ W.steps.map Prod.fst := by
              intro hmem
              obtain ⟨e, heW, rfl⟩ := List.mem_map.1 hmem
              exact hWfrac e heW hgint
            have hsame : g' a = g a := by
              simp [g', UndirWalk.augment, W.delta_eq_zero_of_not_mem δ hnotW]
            rwa [hsame]
          · obtain ⟨a, haW, haInt⟩ := hhit_int
            obtain ⟨e, heW, rfl⟩ := List.mem_map.1 haW
            have hmem : e.1 ∈ Finset.univ.filter (fun a : I.arcs => ¬ IsIntReal (g a)) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ e.1, hWfrac e heW⟩
            rw [← heq] at hmem
            exact (Finset.mem_filter.1 hmem).2 haInt
        have hm' : (Finset.univ.filter fun a : I.arcs => ¬ IsIntReal (g' a)).card ≤ m := by
          have := Finset.card_lt_card hfrac_ssub; omega
        -- Verify preserved invariants on `g'`.
        have hkirch' : ∀ v, v ≠ I.src j → v ≠ I.dst j → I.outFlow g' v = I.inFlow g' v := by
          intro v hvs hvt
          have h1 := W.outFlow_augment g δ v
          have h2 := W.inFlow_augment g δ v
          have h3 := W.outFlow_sub_inFlow_delta δ v
          have hkv := hkirch v hvs hvt
          rcases hWkind with hcyc | ⟨hs, ht⟩
          · rw [hcyc, sub_self] at h3; linarith
          · rw [hs, ht, ite_eq_right_iff.2 (fun h => absurd h.symm hvs),
              ite_eq_right_iff.2 (fun h => absurd h.symm hvt), sub_self] at h3
            linarith
        have hnn' : ∀ a, 0 ≤ g' a := by
          intro a
          by_cases hmem : a ∈ W.steps.map Prod.fst
          · obtain ⟨e, heW, rfl⟩ := List.mem_map.1 hmem
            have hfl : (0 : ℝ) ≤ (⌊g e.1⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.2 (hnn e.1)
            linarith [(hg'_box_step e heW).1]
          · simp [g', UndirWalk.augment, W.delta_eq_zero_of_not_mem δ hmem, hnn a]
        have hz0' : ∀ a, f₀ a = 0 → g' a = 0 := by
          intro a ha0
          have hnotW : a ∉ W.steps.map Prod.fst := by
            intro hmem
            obtain ⟨e, heW, rfl⟩ := List.mem_map.1 hmem
            exact hWfrac e heW ⟨0, by simp [hz0 e.1 ha0]⟩
          simp [g', UndirWalk.augment, W.delta_eq_zero_of_not_mem δ hnotW, hz0 a ha0]
        have hint' : ∀ a, IsIntReal (f₀ a) → g' a = f₀ a := by
          intro a hai
          have hnotW : a ∉ W.steps.map Prod.fst := by
            intro hmem
            obtain ⟨e, heW, rfl⟩ := List.mem_map.1 hmem
            exact hWfrac e heW (hint e.1 hai ▸ hai)
          simp [g', UndirWalk.augment, W.delta_eq_zero_of_not_mem δ hnotW, hint a hai]
        have hbox' : ∀ a, ¬ IsIntReal (f₀ a) → (⌊f₀ a⌋ : ℝ) ≤ g' a ∧ g' a ≤ (⌊f₀ a⌋ : ℝ) + 1 := by
          intro a hfr
          by_cases hmem : a ∈ W.steps.map Prod.fst
          · obtain ⟨e, heW, rfl⟩ := List.mem_map.1 hmem
            have hfl := hfloor_same e.1 (hWfrac e heW)
            simpa [hfl] using hg'_box_step e heW
          · simpa [g', UndirWalk.augment, W.delta_eq_zero_of_not_mem δ hmem] using hbox a hfr
        -- Flow-size update: `inFlow (W.delta δ) (I.src j) = 0` because every arc entering `I.src j`
        -- has `f₀ a = 0`, so `g a = 0` (integral), hence is not in `W`.
        have hinSrc_delta : I.inFlow (W.delta δ) (I.src j) = 0 := by
          rw [SMFInstance.inFlow_eq]
          refine Finset.sum_eq_zero fun a _ => ?_
          split_ifs with ha
          · have hnotW : a ∉ W.steps.map Prod.fst := by
              intro hmem
              obtain ⟨e, heW, rfl⟩ := List.mem_map.1 hmem
              exact hWfrac e heW ⟨0, by simp [hz0 e.1 (hf₀_inSrc e.1 ha)]⟩
            exact W.delta_eq_zero_of_not_mem δ hnotW
          · rfl
        have hsz' : |I.flowSize g' j - target| < 1 := by
          have hout_delta : I.outFlow (W.delta δ) (I.src j) =
              (if W.startVert = I.src j then δ else 0) -
                (if W.endVert = I.src j then δ else 0) := by
            have h := W.outFlow_sub_inFlow_delta δ (I.src j)
            linarith
          have hfsz : I.flowSize g' j = I.flowSize g j + I.outFlow (W.delta δ) (I.src j) := by
            simp only [SMFInstance.flowSize_eq]; exact W.outFlow_augment g δ (I.src j)
          rcases hWkind with hcyc | ⟨hs, ht⟩
          · rw [hcyc, sub_self] at hout_delta
            rw [hfsz, hout_delta, add_zero]
            exact hsz
          · have hnotCyc : ¬ W.IsCycle := fun h => I.src_ne_dst j (hs.symm.trans (h.trans ht))
            rw [hs, ht, ite_eq_left_iff.2 (fun h => absurd rfl h),
              ite_eq_right_iff.2 (fun h => absurd h.symm (I.src_ne_dst j)), sub_zero] at hout_delta
            rw [hfsz, hout_delta]
            rw [abs_lt] at hsz ⊢
            cases hli : leInc
            · by_cases hlt : I.flowSize g j < target
              · have hδ : δ = ε₁ := by simp [δ, useInc, hnotCyc, hli, hlt]
                rw [hδ]; constructor <;> linarith
              · have hδ : δ = -ε₂ := by simp [δ, useInc, hnotCyc, hli, hlt]
                rw [hδ]; constructor <;> linarith
            · by_cases hle : I.flowSize g j ≤ target
              · have hδ : δ = ε₁ := by simp [δ, useInc, hnotCyc, hli, hle]
                rw [hδ]; constructor <;> linarith
              · have hδ : δ = -ε₂ := by simp [δ, useInc, hnotCyc, hli, hle]
                rw [hδ]; constructor <;> linarith
        obtain ⟨gEnd, steps, hsteps, hgEnd_int, hgEnd_k, hgEnd_nn, hgEnd_z, hgEnd_i, hgEnd_b,
          hgEnd_sz⟩ := ih g' hm' hkirch' hnn' hz0' hint' hbox' hsz'
        exact ⟨gEnd, steps + 1, by omega, hgEnd_int, hgEnd_k, hgEnd_nn, hgEnd_z, hgEnd_i, hgEnd_b,
          hgEnd_sz⟩
  have hm0 : (Finset.univ.filter fun a : I.arcs => ¬ IsIntReal (f₀ a)).card ≤ I.arcs.card := by
    have := Finset.card_le_card
      (Finset.filter_subset (fun a : I.arcs => ¬ IsIntReal (f₀ a)) (Finset.univ : Finset I.arcs))
    simpa [Fintype.card_coe] using this
  have ⟨hf₀_bnds, hf₀_kirch⟩ := (I.isFlow_iff j f₀).1 hf₀_flow
  obtain ⟨g, steps, hsteps, hg_int, hg_k, hg_nn, hg_z, hg_i, hg_b, hg_sz⟩ :=
    hloop I.arcs.card f₀ hm0 hf₀_kirch (fun a => (hf₀_bnds a).1) (fun _ h => h) (fun _ _ => rfl)
      (fun a _ => ⟨Int.floor_le (f₀ a), (Int.lt_floor_add_one (f₀ a)).le⟩) htarget
  refine ⟨g, steps, hsteps, fun a => ?_, hg_k, hg_z, hg_i, hg_b, hg_sz⟩
  obtain ⟨n, hn⟩ := hg_int a
  have hn0 : 0 ≤ n := by
    have : (0 : ℝ) ≤ (n : ℝ) := hn ▸ hg_nn a
    exact_mod_cast this
  exact ⟨n.toNat, by rw [hn]; exact_mod_cast (Int.toNat_of_nonneg hn0).symm⟩

/-- Shared capacity-bound deduction for both variants of Theorem 4 (`main.tex:706-710`):
if every `g^j(a)` is integral and stays within `[⌊f^j(a)⌋, ⌈f^j(a)⌉]` (fixing integral values),
then `c'^j = c^j` and `|c'(a) - c(a)| ≤ k - 1` for `1 ≤ k`. -/
private theorem smf_rounded_cap_bounds {V : Type*} {k : ℕ} (hk : 1 ≤ k) (I : SMFInstance V k)
    {f g : Fin k → I.arcs → ℝ} (hf : I.IsMulticommodityFlow f)
    (hg_int : ∀ j a, ∃ n : ℕ, g j a = n)
    (hg_fixed : ∀ j a, IsIntReal (f j a) → g j a = f j a)
    (hg_box : ∀ j a, ¬ IsIntReal (f j a) → (⌊f j a⌋ : ℝ) ≤ g j a ∧ g j a ≤ (⌊f j a⌋ : ℝ) + 1) :
    (∀ j a, I.roundedCapComm f g j a = I.capComm j a) ∧
    (∀ a, |(I.roundedCap f g a : ℤ) - (I.cap a : ℤ)| ≤ (k : ℤ) - 1) := by
  classical
  have ⟨hf_flows, hf_agg⟩ := (I.isMulticommodityFlow_iff f).1 hf
  have hfloor (j : Fin k) (a : I.arcs) : (Nat.floor (g j a) : ℝ) = g j a := by
    obtain ⟨n, hn⟩ := hg_int j a; rw [hn, Nat.floor_natCast]
  have hdiff_lt1 (j : Fin k) (a : I.arcs) : |g j a - f j a| < 1 := by
    by_cases hi : IsIntReal (f j a)
    · rw [hg_fixed j a hi, sub_self, abs_zero]; exact zero_lt_one
    · have hb := hg_box j a hi
      have h1 : (⌊f j a⌋ : ℝ) < f j a :=
        lt_of_le_of_ne (Int.floor_le _) fun h => hi ⟨⌊f j a⌋, h.symm⟩
      have h2 : f j a < (⌊f j a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      rw [abs_lt]; constructor <;> linarith
  have hgle_cap (j : Fin k) (a : I.arcs) : Nat.floor (g j a) ≤ I.capComm j a.1 := by
    have hfc := (((I.isFlow_iff j (f j)).1 (hf_flows j)).1 a).2
    by_cases hi : IsIntReal (f j a)
    · have hle : (Nat.floor (g j a) : ℝ) ≤ (I.capComm j a.1 : ℝ) := by
        rw [hfloor j a, hg_fixed j a hi]; exact hfc
      exact_mod_cast hle
    · have hle : (Nat.floor (g j a) : ℝ) < (I.capComm j a.1 : ℝ) + 1 := by
        have hlt := (abs_lt.1 (hdiff_lt1 j a)).2
        rw [hfloor j a]; linarith
      have hltN : Nat.floor (g j a) < I.capComm j a.1 + 1 := by
        have : (Nat.floor (g j a) : ℝ) < ((I.capComm j a.1 + 1 : ℕ) : ℝ) := by
          simpa [Nat.cast_add] using hle
        exact_mod_cast this
      omega
  refine ⟨fun j a => ?_, fun a => ?_⟩
  · dsimp only [SMFInstance.roundedCapComm]
    split_ifs with ha hsat
    · have hEq : (Nat.floor (g j ⟨a, ha⟩) : ℝ) = (I.capComm j a : ℝ) := by
        rw [hfloor j ⟨a, ha⟩, hg_fixed j ⟨a, ha⟩ ⟨(I.capComm j a : ℤ), by simpa using hsat⟩, hsat]
      exact_mod_cast hEq
    · exact max_eq_right (hgle_cap j ⟨a, ha⟩)
    · rfl
  · dsimp only [SMFInstance.roundedCap]
    split_ifs with ha hsat
    · set S : ℕ := ∑ j : Fin k, Nat.floor (g j ⟨a, ha⟩)
      have hSreal : (S : ℝ) = ∑ j : Fin k, g j ⟨a, ha⟩ := by
        simp only [S, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ => hfloor j ⟨a, ha⟩
      have hsum_diff : |(S : ℝ) - (I.cap a : ℝ)| < (k : ℝ) := by
        rw [hSreal, ← hsat, ← Finset.sum_sub_distrib]
        calc
          |∑ j : Fin k, (g j ⟨a, ha⟩ - f j ⟨a, ha⟩)|
              ≤ ∑ j : Fin k, |g j ⟨a, ha⟩ - f j ⟨a, ha⟩| := Finset.abs_sum_le_sum_abs _ _
          _ < ∑ _j : Fin k, (1 : ℝ) := by
              have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
                ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              exact Finset.sum_lt_sum_of_nonempty hne fun j _ => hdiff_lt1 j ⟨a, ha⟩
          _ = (k : ℝ) := by simp
      have hltZ : |(S : ℤ) - (I.cap a : ℤ)| < (k : ℤ) := by
        have : (|(S : ℤ) - (I.cap a : ℤ)| : ℝ) < ((k : ℤ) : ℝ) := by
          simpa [Int.cast_abs] using hsum_diff
        exact_mod_cast this
      omega
    · set S : ℕ := ∑ j : Fin k, Nat.floor (g j ⟨a, ha⟩)
      have hSreal : (S : ℝ) = ∑ j : Fin k, g j ⟨a, ha⟩ := by
        simp only [S, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ => hfloor j ⟨a, ha⟩
      have hupper : (S : ℝ) < (I.cap a : ℝ) + (k : ℝ) := by
        have hsum_lt : ∑ j : Fin k, (g j ⟨a, ha⟩ - f j ⟨a, ha⟩) < (k : ℝ) := by
          have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          calc
            ∑ j : Fin k, (g j ⟨a, ha⟩ - f j ⟨a, ha⟩)
                < ∑ _j : Fin k, (1 : ℝ) :=
                  Finset.sum_lt_sum_of_nonempty hne fun j _ => (abs_lt.1 (hdiff_lt1 j ⟨a, ha⟩)).2
            _ = (k : ℝ) := by simp
        rw [Finset.sum_sub_distrib] at hsum_lt
        have hfc := hf_agg ⟨a, ha⟩
        linarith
      have hltN : S < I.cap a + k := by
        have : (S : ℝ) < ((I.cap a + k : ℕ) : ℝ) := by simpa [Nat.cast_add] using hupper
        exact_mod_cast this
      have hle_max : max S (I.cap a) ≤ I.cap a + (k - 1) := max_le (by omega) (by omega)
      have hge_max : I.cap a ≤ max S (I.cap a) := le_max_right S (I.cap a)
      rw [abs_le]
      constructor <;> omega
    · rw [sub_self, abs_zero]; omega

/-- **Theorem 4, Part 1 (`main.tex:695-698`, with Case-1 repaired sharp aggregate bound `< k`)**:
For any `SMFInstance V k` (`1 ≤ k`), Algorithm 3 starts from a fractional stable multicommodity
flow `f` and runs in at most `k * I.arcs.card` rounding iterations to produce an integral
multicommodity flow `g` and modified capacities `c'` (`c'^j = c^j`) such that:
1. `g` is feasible and stable with respect to `(c', c^j)`,
2. `|c'(a) - c(a)| ≤ k - 1` for every arc `a`,
3. `||f^j| - |g^j|| < 1` for every commodity `j : Fin k`, and
4. `||f| - |g|| < k` (sharp; see `smf_agg_flow_size_lt_k_sub_one_counterexample` refuting the
   paper's literal `< k - 1` bound). -/
theorem smf_near_feasible_stable_flow {V : Type*} {k : ℕ} [Finite V] (hk : 1 ≤ k)
    (I : SMFInstance V k) :
    ∃ (f g : Fin k → I.arcs → ℝ) (c' : V × V → ℕ) (steps : ℕ),
      I.IsMulticommodityFlow f ∧ I.IsStable f ∧
      steps ≤ k * I.arcs.card ∧
      (I.withCap c' I.capComm).IsIntegralMulticommodityFlow g ∧
      (I.withCap c' I.capComm).IsStable g ∧
      (∀ a, |(c' a : ℤ) - (I.cap a : ℤ)| ≤ (k : ℤ) - 1) ∧
      (∀ j, |I.flowSize (f j) j - I.flowSize (g j) j| < 1) ∧
      |I.aggFlowSize f - I.aggFlowSize g| < (k : ℝ) := by
  classical
  obtain ⟨f, hflow, hstab, hzIn, _⟩ := smf_exists_fractional_stable_flow I
  have hflow_j := ((I.isMulticommodityFlow_iff f).1 hflow).1
  have hround : ∀ j : Fin k, ∃ (gj : I.arcs → ℝ) (st : ℕ),
      st ≤ I.arcs.card ∧
      (∀ a, ∃ n : ℕ, gj a = n) ∧
      (∀ v, v ≠ I.src j → v ≠ I.dst j → I.outFlow gj v = I.inFlow gj v) ∧
      (∀ a, f j a = 0 → gj a = 0) ∧
      (∀ a, IsIntReal (f j a) → gj a = f j a) ∧
      (∀ a, ¬ IsIntReal (f j a) → (⌊f j a⌋ : ℝ) ≤ gj a ∧ gj a ≤ (⌊f j a⌋ : ℝ) + 1) ∧
      |I.flowSize gj j - I.flowSize (f j) j| < 1 :=
    fun j => smf_round_single_commodity I j (f j) (hflow_j j) (hzIn j) (I.flowSize (f j) j)
      (by simp) true
  let g : Fin k → I.arcs → ℝ := fun j => (hround j).choose
  let st : Fin k → ℕ := fun j => (hround j).choose_spec.choose
  have hspec (j : Fin k) := (hround j).choose_spec.choose_spec
  let c' := I.roundedCap f g
  have hcaps := smf_rounded_cap_bounds hk I hflow
    (fun j => (hspec j).2.1) (fun j => (hspec j).2.2.2.2.1) (fun j => (hspec j).2.2.2.2.2.1)
  have hcComm_eq : I.roundedCapComm f g = I.capComm := by
    ext j a; exact hcaps.1 j a
  have hlem4 := I.rounding_stable hflow hstab
    (fun j => (hspec j).2.1) (fun j => (hspec j).2.2.1) (fun j => (hspec j).2.2.2.1)
  rw [hcComm_eq] at hlem4
  refine ⟨f, g, c', ∑ j : Fin k, st j, hflow, hstab, ?_, hlem4.1, hlem4.2, hcaps.2,
    fun j => ?_, ?_⟩
  · calc
      ∑ j : Fin k, st j ≤ ∑ _j : Fin k, I.arcs.card := Finset.sum_le_sum fun j _ => (hspec j).1
      _ = k * I.arcs.card := by simp
  · rw [abs_sub_comm]; exact (hspec j).2.2.2.2.2.2
  · simp only [SMFInstance.aggFlowSize_eq, ← Finset.sum_sub_distrib]
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    calc
      |∑ j : Fin k, (I.flowSize (f j) j - I.flowSize (g j) j)|
          ≤ ∑ j : Fin k, |I.flowSize (f j) j - I.flowSize (g j) j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _j : Fin k, (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hne fun j _ => by
              rw [abs_sub_comm]; exact (hspec j).2.2.2.2.2.2
      _ = (k : ℝ) := by simp

/-- **Theorem 4, Part 2 (`main.tex:700, 720-722`, Modified Algorithm 3)**:
Tracking the running aggregate flow discrepancy across commodities `j = 0, ..., k - 1` yields an
integral multicommodity flow `g` and modified capacities `c'` (`c'^j = c^j`) in at most
`k * I.arcs.card` rounding iterations with `|c'(a) - c(a)| ≤ k - 1`, `||f^j| - |g^j|| < 2` for
all `j`, and `||f| - |g|| < 1`. -/
theorem smf_near_feasible_stable_flow_agg_tight {V : Type*} {k : ℕ} [Finite V] (hk : 1 ≤ k)
    (I : SMFInstance V k) :
    ∃ (f g : Fin k → I.arcs → ℝ) (c' : V × V → ℕ) (steps : ℕ),
      I.IsMulticommodityFlow f ∧ I.IsStable f ∧
      steps ≤ k * I.arcs.card ∧
      (I.withCap c' I.capComm).IsIntegralMulticommodityFlow g ∧
      (I.withCap c' I.capComm).IsStable g ∧
      (∀ a, |(c' a : ℤ) - (I.cap a : ℤ)| ≤ (k : ℤ) - 1) ∧
      (∀ j, |I.flowSize (f j) j - I.flowSize (g j) j| < 2) ∧
      |I.aggFlowSize f - I.aggFlowSize g| < 1 := by
  classical
  obtain ⟨f, hflow, hstab, hzIn, _⟩ := smf_exists_fractional_stable_flow I
  have hflow_j := ((I.isMulticommodityFlow_iff f).1 hflow).1
  -- Round commodities `0, ..., m - 1` sequentially, maintaining `|∑_{i < m} (|g^i| - |f^i|)| < 1`.
  have hprefix : ∀ (m : ℕ), m ≤ k →
      ∃ (g : Fin k → I.arcs → ℝ) (steps : ℕ),
        steps ≤ m * I.arcs.card ∧
        (∀ j : Fin k, j.val < m →
          (∀ a, ∃ n : ℕ, g j a = n) ∧
          (∀ v, v ≠ I.src j → v ≠ I.dst j → I.outFlow (g j) v = I.inFlow (g j) v) ∧
          (∀ a, f j a = 0 → g j a = 0) ∧
          (∀ a, IsIntReal (f j a) → g j a = f j a) ∧
          (∀ a, ¬ IsIntReal (f j a) → (⌊f j a⌋ : ℝ) ≤ g j a ∧ g j a ≤ (⌊f j a⌋ : ℝ) + 1) ∧
          |I.flowSize (f j) j - I.flowSize (g j) j| < 2) ∧
        |∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m),
          (I.flowSize (g j) j - I.flowSize (f j) j)| < 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨f, 0, by simp, fun j hj => by omega, ?_⟩
      have hempty : (Finset.univ.filter fun j : Fin k => j.val < 0) = ∅ := by ext j; simp
      rw [hempty, Finset.sum_empty, abs_zero]
      exact zero_lt_one
    | succ m ih =>
      intro hm
      obtain ⟨g, steps, hsteps, hg_prev, hDlt⟩ := ih (Nat.le_of_succ_le hm)
      let jm : Fin k := ⟨m, hm⟩
      let Sm : Finset (Fin k) := Finset.univ.filter fun j => j.val < m
      let D : ℝ := ∑ j ∈ Sm, (I.flowSize (g j) j - I.flowSize (f j) j)
      have hD : |D| < 1 := hDlt
      let target : ℝ := I.flowSize (f jm) jm - D
      have htarget : |I.flowSize (f jm) jm - target| < 1 := by
        have : I.flowSize (f jm) jm - target = D := by dsimp [target]; ring
        rwa [this]
      obtain ⟨gjm, stj, hstj, hgi, hgk, hgz, hgfx, hgbx, hgsz⟩ :=
        smf_round_single_commodity I jm (f jm) (hflow_j jm) (hzIn jm) target htarget false
      let g' : Fin k → I.arcs → ℝ := fun j => if j = jm then gjm else g j
      have hnew_diff : D + (I.flowSize gjm jm - I.flowSize (f jm) jm) =
          I.flowSize gjm jm - target := by dsimp [target]; ring
      have hjm_not : jm ∉ Sm := by simp [Sm, jm]
      have hSm1 : (Finset.univ.filter fun j : Fin k => j.val < m + 1) = insert jm Sm := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Sm, jm,
          Fin.ext_iff]
        omega
      refine ⟨g', steps + stj, by nlinarith, fun j hj => ?_, ?_⟩
      · by_cases heq : j = jm
        · subst heq
          refine ⟨by simpa [g'] using hgi, by simpa [g'] using hgk, by simpa [g'] using hgz,
            by simpa [g'] using hgfx, by simpa [g'] using hgbx, ?_⟩
          have h2 : |I.flowSize (f jm) jm - I.flowSize gjm jm| < 2 := by
            rw [abs_lt] at hD hgsz ⊢
            dsimp only [target] at hgsz
            constructor <;> linarith
          simpa [g'] using h2
        · have hlt : j.val < m := by
            have hne : j.val ≠ m := fun h => heq (Fin.ext h)
            omega
          simpa [g', heq] using hg_prev j hlt
      · rw [hSm1, Finset.sum_insert hjm_not]
        have hsum_Sm : ∑ j ∈ Sm, (I.flowSize (g' j) j - I.flowSize (f j) j) = D := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ jm := fun h => hjm_not (h ▸ hj)
          simp [g', hne]
        rw [hsum_Sm, show g' jm = gjm by simp [g'], add_comm, hnew_diff]
        exact hgsz
  obtain ⟨g, steps, hsteps, hg_all, hD⟩ := hprefix k le_rfl
  have hg_all' (j : Fin k) := hg_all j j.isLt
  let c' := I.roundedCap f g
  have hcaps := smf_rounded_cap_bounds hk I hflow
    (fun j => (hg_all' j).1) (fun j => (hg_all' j).2.2.2.1) (fun j => (hg_all' j).2.2.2.2.1)
  have hcComm_eq : I.roundedCapComm f g = I.capComm := by ext j a; exact hcaps.1 j a
  have hlem4 := I.rounding_stable hflow hstab
    (fun j => (hg_all' j).1) (fun j => (hg_all' j).2.1) (fun j => (hg_all' j).2.2.1)
  rw [hcComm_eq] at hlem4
  refine ⟨f, g, c', steps, hflow, hstab, hsteps, hlem4.1, hlem4.2, hcaps.2,
    fun j => (hg_all' j).2.2.2.2.2, ?_⟩
  have hfilt : (Finset.univ.filter fun j : Fin k => j.val < k) = Finset.univ := by
    ext j; simp
  rw [hfilt] at hD
  rw [abs_sub_comm]
  simpa [SMFInstance.aggFlowSize_eq, Finset.sum_sub_distrib] using hD

/-! ## Case-1 Discrepancy Witness (`main.tex:698`) and Non-Vacuity -/

/-- **Case-1 source discrepancy witness (`main.tex:698`)**:
On a 3-vertex, 2-arc, `k = 2` SMF instance (`0 → 1 → 2`, all capacities `1`, `1 ≻_{(0,1)} 0`,
`0 ≻_{(1,2)} 1`), the flow `f^0 ≡ 1/2, f^1 ≡ 1/2` (`|f| = 1`) is a fractional stable
multicommodity flow. Literal Algorithm 3 (`main.tex:683`, taking the `|g^j| ≤ |f^j|` branch for
each `j = 0, 1` along the unique `0`–`2` path) rounds both commodities upward to `g^0 ≡ 1, g^1 ≡ 1`
(`|g| = 2`), giving `||f| - |g|| = 1`, which refutes the paper's literal claim
`||f| - |g|| < k - 1 = 1` (repaired to `< k` in `smf_near_feasible_stable_flow`). -/
theorem smf_agg_flow_size_lt_k_sub_one_counterexample :
    ∃ (I : SMFInstance (Fin 3) 2) (f g : Fin 2 → I.arcs → ℝ),
      I.IsMulticommodityFlow f ∧ I.IsStable f ∧
      (∀ j, (∀ a : I.arcs, g j a = f j a + 1 / 2) ∧
        I.flowSize (f j) j = 1 / 2 ∧ I.flowSize (g j) j = 1) ∧
      (I.withCap (I.roundedCap f g) I.capComm).IsIntegralMulticommodityFlow g ∧
      (I.withCap (I.roundedCap f g) I.capComm).IsStable g ∧
      ¬ (|I.aggFlowSize f - I.aggFlowSize g| < ((2 : ℕ) : ℝ) - 1) := by
  classical
  let a1 : Fin 3 × Fin 3 := (0, 1)
  let a2 : Fin 3 × Fin 3 := (1, 2)
  let trPref (α : Type) : WeakPref α :=
    { ge := fun _ _ => True
      refl := fun _ => trivial
      trans := fun _ _ => trivial
      total := fun _ _ => Or.inl trivial }
  let pref01 : WeakPref (Fin 2) :=
    { ge := fun x y => y.val ≤ x.val
      refl := fun _ => le_rfl
      trans := fun h1 h2 => le_trans h2 h1
      total := fun _ _ => le_total _ _ }
  let pref12 : WeakPref (Fin 2) :=
    { ge := fun x y => x.val ≤ y.val
      refl := fun _ => le_rfl
      trans := fun h1 h2 => le_trans h1 h2
      total := fun _ _ => le_total _ _ }
  let I : SMFInstance (Fin 3) 2 :=
    { arcs := {a1, a2}
      src := fun _ => 0
      dst := fun _ => 2
      src_ne_dst := fun _ => by decide
      cap := fun _ => 1
      capComm := fun _ _ => 1
      vertPref := fun _ _ => trPref (Fin 3 × Fin 3)
      arcPref := fun a => if a = a1 then pref01 else pref12 }
  let e1 : I.arcs := ⟨a1, by simp [I]⟩
  let e2 : I.arcs := ⟨a2, by simp [I]⟩
  have huniv : (Finset.univ : Finset I.arcs) = {e1, e2} := by
    ext ⟨a, ha⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (by simpa [I] using ha : a = a1 ∨ a = a2) with rfl | rfl <;> simp [e1, e2]
  have he12 : e1 ≠ e2 := by decide
  let f : Fin 2 → I.arcs → ℝ := fun _ _ => 1 / 2
  let g : Fin 2 → I.arcs → ℝ := fun _ _ => 1
  have hflow_f : I.IsMulticommodityFlow f := by
    rw [I.isMulticommodityFlow_iff]
    refine ⟨fun j => (I.isFlow_iff j (f j)).2
      ⟨fun a => by dsimp [f, I]; constructor <;> norm_num, fun v hvs hvt => ?_⟩,
      fun a => by simp [f, I]⟩
    have hv1 : v = 1 := by fin_cases v <;> simp [I] at hvs hvt ⊢
    subst hv1
    simp only [SMFInstance.outFlow_eq, SMFInstance.inFlow_eq, huniv, Finset.sum_pair he12]
    have h1 : e1.1.1 ≠ 1 := by decide
    have h2 : e2.1.1 = 1 := by decide
    have h3 : e1.1.2 = 1 := by decide
    have h4 : e2.1.2 ≠ 1 := by decide
    simp [h1, h2, h3, h4, f]
  have hstab_f : I.IsStable f := by
    rw [I.isStable_iff]
    intro j W hblk
    obtain ⟨_, hstart, hend, hagg⟩ := (I.isBlockingWalk_iff f j W).1 hblk
    -- Since all vertex preferences are trivial (`¬ trPref.gt _ _`), `W` must start at `0` and
    -- end at `2`, hence must traverse BOTH `e1` and `e2`.
    have hst0 : W.startVert = 0 := by
      rcases hstart with h | ⟨_, _, _, hgt⟩
      · exact h
      · exact False.elim ((((trPref (Fin 3 × Fin 3)).gt_iff _ _).1 hgt).2 trivial)
    have hen2 : W.endVert = 2 := by
      rcases hend with h | ⟨_, _, _, hgt⟩
      · exact h
      · exact False.elim ((((trPref (Fin 3 × Fin 3)).gt_iff _ _).1 hgt).2 trivial)
    have hmem_e1 : e1 ∈ W.arcsList := by
      have hf1 : W.firstArc = e1 := by
        have h1 : W.firstArc ∈ ({e1, e2} : Finset I.arcs) := huniv ▸ Finset.mem_univ _
        rcases Finset.mem_insert.1 h1 with h | h
        · exact h
        · have heq := Finset.mem_singleton.1 h
          have : W.startVert = 1 := by rw [W.startVert_eq, heq]
          exact absurd (hst0.symm.trans this) (by decide)
      rw [← hf1]; exact W.firstArc_mem
    have hmem_e2 : e2 ∈ W.arcsList := by
      have hl2 : W.lastArc = e2 := by
        have h1 : W.lastArc ∈ ({e1, e2} : Finset I.arcs) := huniv ▸ Finset.mem_univ _
        rcases Finset.mem_insert.1 h1 with h | h
        · have : W.endVert = 1 := by rw [W.endVert_eq, h]
          exact absurd (hen2.symm.trans this) (by decide)
        · exact Finset.mem_singleton.1 h
      rw [← hl2]; exact W.lastArc_mem
    -- Both `e1` and `e2` are aggregate-saturated (`1/2 + 1/2 = 1`), yet `j` cannot be strictly
    -- preferred on both `e1` (`1 ≻ 0`) and `e2` (`0 ≻ 1`)!
    have hsat1 : ∑ r : Fin 2, f r e1 = I.cap e1.1 := by simp [f, I]
    have hsat2 : ∑ r : Fin 2, f r e2 = I.cap e2.1 := by simp [f, I]
    fin_cases j
    · obtain ⟨j', _, _, hgt⟩ := hagg e1 hmem_e1 hsat1
      rw [WeakPref.gt_iff] at hgt
      fin_cases j' <;> simp [I, e1, pref01] at hgt
    · obtain ⟨j', _, _, hgt⟩ := hagg e2 hmem_e2 hsat2
      rw [WeakPref.gt_iff] at hgt
      have hne : a2 ≠ a1 := by decide
      fin_cases j' <;> simp [I, e2, hne, pref12] at hgt
  have hkirch_g (j : Fin 2) (v : Fin 3) (hvs : v ≠ I.src j) (hvt : v ≠ I.dst j) :
      I.outFlow (g j) v = I.inFlow (g j) v := by
    have hv1 : v = 1 := by fin_cases v <;> simp [I] at hvs hvt ⊢
    subst hv1
    simp only [SMFInstance.outFlow_eq, SMFInstance.inFlow_eq, huniv, Finset.sum_pair he12]
    have h1 : e1.1.1 ≠ 1 := by decide
    have h2 : e2.1.1 = 1 := by decide
    have h3 : e1.1.2 = 1 := by decide
    have h4 : e2.1.2 ≠ 1 := by decide
    simp [h1, h2, h3, h4, g]
  have hcComm : I.roundedCapComm f g = I.capComm := by
    ext j a
    dsimp only [SMFInstance.roundedCapComm]
    split_ifs with ha hsat
    · dsimp [f, I] at hsat; norm_num at hsat
    · dsimp [g, I]; norm_num
    · rfl
  have hlem4 := I.rounding_stable hflow_f hstab_f
    (fun _ _ => ⟨1, by simp [g]⟩) hkirch_g (fun _ _ h => by dsimp [f] at h; norm_num at h)
  rw [hcComm] at hlem4
  have hfsz (u : I.arcs → ℝ) (j : Fin 2) : I.flowSize u j = u e1 := by
    simp only [SMFInstance.flowSize_eq, SMFInstance.outFlow_eq, huniv, Finset.sum_pair he12, I]
    have h1 : e1.1.1 = 0 := by decide
    have h2 : e2.1.1 ≠ 0 := by decide
    simp [h1, h2]
  refine ⟨I, f, g, hflow_f, hstab_f,
    fun j => ⟨fun _ => by dsimp [f, g]; norm_num, by rw [hfsz], by rw [hfsz]⟩,
    hlem4.1, hlem4.2, ?_⟩
  have hagg_f : I.aggFlowSize f = 1 := by
    simp only [SMFInstance.aggFlowSize_eq, Fin.sum_univ_two, hfsz, f]; norm_num
  have hagg_g : I.aggFlowSize g = 2 := by
    simp only [SMFInstance.aggFlowSize_eq, Fin.sum_univ_two, hfsz, g]; norm_num
  rw [hagg_f, hagg_g]
  norm_num

/-- Concrete intended-domain non-vacuity witness for **Theorem 4** (both Parts 1 and 2) on a
non-degenerate 3-vertex, 2-arc, 2-commodity SMF instance. -/
theorem smf_nonvacuity :
    ∃ (I : SMFInstance (Fin 3) 2),
      I.arcs.card = 2 ∧
      (∃ (f g : Fin 2 → I.arcs → ℝ) (c' : Fin 3 × Fin 3 → ℕ) (steps : ℕ),
        I.IsMulticommodityFlow f ∧ I.IsStable f ∧ steps ≤ 4 ∧
        (I.withCap c' I.capComm).IsIntegralMulticommodityFlow g ∧
        (I.withCap c' I.capComm).IsStable g ∧
        (∀ a, |(c' a : ℤ) - (I.cap a : ℤ)| ≤ 1) ∧
        (∀ j, |I.flowSize (f j) j - I.flowSize (g j) j| < 1) ∧
        |I.aggFlowSize f - I.aggFlowSize g| < 2) ∧
      (∃ (f g : Fin 2 → I.arcs → ℝ) (c' : Fin 3 × Fin 3 → ℕ) (steps : ℕ),
        I.IsMulticommodityFlow f ∧ I.IsStable f ∧ steps ≤ 4 ∧
        (I.withCap c' I.capComm).IsIntegralMulticommodityFlow g ∧
        (I.withCap c' I.capComm).IsStable g ∧
        (∀ a, |(c' a : ℤ) - (I.cap a : ℤ)| ≤ 1) ∧
        (∀ j, |I.flowSize (f j) j - I.flowSize (g j) j| < 2) ∧
        |I.aggFlowSize f - I.aggFlowSize g| < 1) := by
  let a1 : Fin 3 × Fin 3 := (0, 1)
  let a2 : Fin 3 × Fin 3 := (1, 2)
  let trPref (α : Type) : WeakPref α :=
    { ge := fun _ _ => True
      refl := fun _ => trivial
      trans := fun _ _ => trivial
      total := fun _ _ => Or.inl trivial }
  let I₀ : SMFInstance (Fin 3) 2 :=
    { arcs := {a1, a2}
      src := fun _ => 0
      dst := fun _ => 2
      src_ne_dst := fun _ => by decide
      cap := fun _ => 1
      capComm := fun _ _ => 1
      vertPref := fun _ _ => trPref (Fin 3 × Fin 3)
      arcPref := fun _ => trPref (Fin 2) }
  have hcard : I₀.arcs.card = 2 := by decide
  refine ⟨I₀, hcard, ?_, ?_⟩
  · simpa [hcard] using smf_near_feasible_stable_flow (by omega) I₀
  · simpa [hcard] using smf_near_feasible_stable_flow_agg_tight (by omega) I₀

end Papers.arxiv_2502_02503
