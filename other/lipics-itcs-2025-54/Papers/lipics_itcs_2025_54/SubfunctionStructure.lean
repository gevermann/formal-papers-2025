module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.Subfunctions
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Subfunction Structure of oaBPs for `gammaPrime` (Lemmas 13–14)

This module formalizes the structural characterizations of once-appearance branching programs
(`IsOnceAppearance`) computing the four conditioned subfunctions of `gammaPrime n`:

* **Lemma 13** (`lemma13_orAndStructure`, `lemma13_restrictX_false`): any oaBP subdiagram
  computing `⋁ i ∈ S, (y_i ∧ z_i)` whose reachable query variables lie in `{y_i, z_i | i ∈ S}`
  decomposes into a linear chain of `S.card` two-node blocks `{y_i, z_i}` in strictly decreasing
  topological index order.
* **Lemma 14(2)** (`lemma14_clause2_counterexample`, `lemma14_clause2_repaired`): exhibits a
  concrete `n = 2` oaBP computing `gammaPrime 2` whose `x = 1^2` restriction contains a reachable
  `y`-node computing constant `true`, and proves the sharp repaired characterization needed
  downstream: every reachable node in `restrictBP B (fixX n true)` computes either constant `true`
  or `⋁_{j ∈ remZ v} z_j`, and every `z = 0^n`-reachable node (including every `z`-node) computes
  `⋁_{j ∈ remZ v} z_j`.
* **Lemma 14(3)** (`lemma14_clause3`): any oaBP computing `⋁ i, (x_i ∨ y_i)` over `{x_i, y_i}`
  visits all `2n` variables in strictly decreasing topological index order along its `0`-path,
  with all `1`-edges evaluating to constant `true`.
* **Lemma 14(4)** (`lemma14_clause4`): under `z = 0^n`, no `true`-evaluating node is reachable.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Circuits

public section

/-! ### Reachability and essential-variable utilities for oaBPs -/

section OaBPReach

theorem query_eq_of_queriesAt {ι α : Type*} {n : ℕ} {P : BranchingProgram.Nodes ι α n}
    {u : Fin n} {i j : ι} (hi : QueriesAt P u i) (hj : QueriesAt P u j) : i = j := by
  obtain ⟨ni, hqi⟩ := hi
  obtain ⟨nj, hqj⟩ := hj
  rw [hqi] at hqj
  cases hqj
  rfl

theorem mem_subVars_of_essentialAt {m n : ℕ}
    {P : BranchingProgram.Nodes (Fin m) Bool n} {v : Fin n} {i : Fin m}
    (hess : EssentialAt (fun w => P.eval w v) i) : i ∈ SubVars P v := by
  by_contra hnot
  obtain ⟨x, y, hdiff, hne⟩ := hess
  apply hne
  exact eval_eq_of_eq_on_subVars P v (fun j hj => hdiff j (fun hji => hnot (hji ▸ hj)))

/-- Two inputs that agree on all variables queried at nodes with index `> k` have identical paths
and reachability behavior at all nodes with index `≥ k` when starting from any node `s`. -/
theorem reachesOn_iff_of_eq_gt {ι α : Type*} {n : ℕ} {P : BranchingProgram.Nodes ι α n}
    {x y : ι → α} (k : ℕ)
    (heq : ∀ u : Fin n, ∀ i : ι, k < u.1 → QueriesAt P u i → x i = y i)
    (s v : Fin n) (hv : k ≤ v.1) :
    ReachesOn P x s v ↔ ReachesOn P y s v := by
  suffices h : ∀ {a b : ι → α},
      (∀ u : Fin n, ∀ i : ι, k < u.1 → QueriesAt P u i → a i = b i) →
      ∀ {s v : Fin n}, k ≤ v.1 → ReachesOn P a s v → ReachesOn P b s v from
    ⟨h heq hv, h (fun u i hu hq => (heq u i hu hq).symm) hv⟩
  intro a b hab s v hkv hr
  refine reachesOn_of_eq_on_sub hr fun u i hqu _ hvlt => ?_
  exact hab u i (Nat.lt_of_le_of_lt hkv hvlt) hqu

/-- A sink node can only reach itself. -/
theorem reachable_eq_of_sink {ι α : Type*} {n : ℕ} {P : BranchingProgram.Nodes ι α n}
    {s t : Fin n} {b : Bool} (hs : nodesStepLt P s = .sink b) (hr : Reachable P s t) :
    s = t := by
  induction hr with
  | refl => rfl
  | step _ _ hst ih =>
    subst ih
    rw [hs] at hst
    cases hst

/-- If an oaBP `P` has `EssentialAt P.eval i` and `QueriesAt P.nodes u i`, then `u` is visited by
some execution path from `P.start` and `P.nodes.eval` at `u` is non-constant. -/
theorem essentialAt_reaches_and_nonconst {m : ℕ} (P : BranchingProgram (Fin m) Bool)
    (hoa : IsOnceAppearance P) {u : Fin P.size} {i : Fin m}
    (hqu : QueriesAt P.nodes u i) (hess : EssentialAt P.eval i) :
    (∃ w, ReachesOn P.nodes w P.start u) ∧
      (¬ ∃ b : Bool, ∀ w, P.nodes.eval w u = b) := by
  obtain ⟨x, y, hdiff, hne⟩ := hess
  have hvisit : ReachesOn P.nodes x P.start u ∨ ReachesOn P.nodes y P.start u := by
    by_contra hno
    rw [not_or] at hno
    apply hne
    suffices hs : ∀ {a b : BitString m} (s : Fin P.size),
        (∀ j, j ≠ i → a j = b j) → ¬ ReachesOn P.nodes a s u → ¬ ReachesOn P.nodes b s u →
        P.nodes.eval a s = P.nodes.eval b s from
      hs P.start hdiff hno.1 hno.2
    intro a b s hdag hna hnb
    induction hs_k : s.1 using Nat.strong_induction_on generalizing s with
    | ind k ih =>
      subst hs_k
      rw [eval_eq_nodesStepLt P.nodes a s, eval_eq_nodesStepLt P.nodes b s]
      cases hstep : nodesStepLt P.nodes s with
      | sink bv => rfl
      | branch j next =>
        have hsne : s ≠ u := by
          intro hsu
          subst hsu
          exact hna (ReachesOn.refl s)
        have hjne : j ≠ i := by
          intro hji
          subst hji
          exact hsne (hoa s u j ⟨next, hstep⟩ hqu)
        have hja : a j = b j := hdag j hjne
        have hna' : ¬ ReachesOn P.nodes a ((next (a j)).castLE (Nat.le_of_lt s.isLt)) u :=
          fun hr => hna (ReachesOn.step hstep hr)
        have hnb' : ¬ ReachesOn P.nodes b ((next (b j)).castLE (Nat.le_of_lt s.isLt)) u :=
          fun hr => hnb (ReachesOn.step hstep hr)
        simp only [hja] at hna' ⊢
        exact ih _ (next (b j)).isLt _ hna' hnb' rfl
  have heq_gt : ∀ w : Fin P.size, ∀ j : Fin m, u.1 < w.1 → QueriesAt P.nodes w j →
      x j = y j := by
    intro w j hw hqw
    apply hdiff j
    rintro rfl
    have : w = u := hoa w u j hqw hqu
    omega
  have hriff := reachesOn_iff_of_eq_gt u.1 heq_gt P.start u le_rfl
  have hboth : ReachesOn P.nodes x P.start u ∧ ReachesOn P.nodes y P.start u := by
    rcases hvisit with hx | hy
    · exact ⟨hx, hriff.mp hx⟩
    · exact ⟨hriff.mpr hy, hy⟩
  refine ⟨⟨x, hboth.1⟩, ?_⟩
  rintro ⟨b, hb⟩
  apply hne
  change P.nodes.eval x P.start = P.nodes.eval y P.start
  rw [reachesOn_eval hboth.1, reachesOn_eval hboth.2, hb x, hb y]

/-- In an oaBP where every query node queries an essential variable, any node computing a
constant `b` must literally be a `.sink b`. -/
theorem sink_of_const_eval {m : ℕ} (P : BranchingProgram (Fin m) Bool)
    (hoa : IsOnceAppearance P) (hess : ∀ u : Fin P.size, ∀ i : Fin m,
      QueriesAt P.nodes u i → EssentialAt P.eval i)
    {v : Fin P.size} {b : Bool} (hconst : ∀ w, P.nodes.eval w v = b) :
    nodesStepLt P.nodes v = .sink b := by
  cases hstep : nodesStepLt P.nodes v with
  | sink b' =>
    have hb : b' = b := by
      have hv := hconst (fun _ => false)
      rw [eval_eq_nodesStepLt, hstep] at hv
      exact hv
    subst hb
    rfl
  | branch i next =>
    exfalso
    have he := hess v i ⟨next, hstep⟩
    exact (essentialAt_reaches_and_nonconst P hoa ⟨next, hstep⟩ he).2 ⟨b, hconst⟩

/-- Non-computable lookup of the unique node in an oaBP querying variable `i`. -/
@[expose] noncomputable def nodeOf {ι α : Type*} (P : BranchingProgram ι α)
    (huniq : ∀ i : ι, ∃ u : Fin P.size, QueriesAt P.nodes u i) (i : ι) : Fin P.size :=
  (huniq i).choose

theorem queriesAt_nodeOf {ι α : Type*} (P : BranchingProgram ι α)
    (huniq : ∀ i : ι, ∃ u : Fin P.size, QueriesAt P.nodes u i) (i : ι) :
    QueriesAt P.nodes (nodeOf P huniq i) i :=
  (huniq i).choose_spec

theorem nodeOf_eq_of_queriesAt {ι α : Type*} (P : BranchingProgram ι α) (hoa : IsOnceAppearance P)
    (huniq : ∀ i : ι, ∃ u : Fin P.size, QueriesAt P.nodes u i) {u : Fin P.size} {i : ι}
    (hq : QueriesAt P.nodes u i) : nodeOf P huniq i = u :=
  hoa _ _ i (queriesAt_nodeOf P huniq i) hq

theorem nodeOf_injective {ι α : Type*} (P : BranchingProgram ι α)
    (huniq : ∀ i : ι, ∃ u : Fin P.size, QueriesAt P.nodes u i) :
    Function.Injective (nodeOf P huniq) := by
  intro i j hij
  have hi := queriesAt_nodeOf P huniq i
  rw [hij] at hi
  exact query_eq_of_queriesAt hi (queriesAt_nodeOf P huniq j)

end OaBPReach

/-! ### Lemma 13: Structure of oaBPs for `⋁_{i ∈ S} (y_i ∧ z_i)` -/

section Lemma13

variable {n : ℕ}

/-- Variables `(y_i, z_i)` associated with `S : Finset (Fin n)` inside `Fin (3 * n)`. -/
@[expose] def pairsOf (n : ℕ) (S : Finset (Fin n)) (v : Fin (3 * n)) : Prop :=
  ∃ i ∈ S, v = yIdx i ∨ v = zIdx i

/-- A single `2`-node `(y_i, z_i)` block in an oaBP computing `⋁_{i ∈ S} (y_i ∧ z_i)`. When
`tail? = some nxt`, both `a = 0` and `b = 0` go directly to `nxt`; when `tail? = none` (last block),
both `a = 0` and `b = 0` evaluate to constant `false`. -/
@[expose] def IsYZBlock (P : BranchingProgram (Fin (3 * n)) Bool)
    (i : Fin n) (a b : Fin P.size) (tail? : Option (Fin P.size)) : Prop :=
  b.1 < a.1 ∧
    ((QueriesAt P.nodes a (yIdx i) ∧ QueriesAt P.nodes b (zIdx i)) ∨
     (QueriesAt P.nodes a (zIdx i) ∧ QueriesAt P.nodes b (yIdx i))) ∧
    (∃ varA nextA, nodesStepLt P.nodes a = .branch varA nextA ∧
      (nextA true).castLE (Nat.le_of_lt a.isLt) = b ∧
      match tail? with
      | some nxt => nxt.1 < b.1 ∧ (nextA false).castLE (Nat.le_of_lt a.isLt) = nxt
      | none => ∀ w, P.nodes.eval w ((nextA false).castLE (Nat.le_of_lt a.isLt)) = false) ∧
    (∃ varB nextB, nodesStepLt P.nodes b = .branch varB nextB ∧
      (∀ w, P.nodes.eval w ((nextB true).castLE (Nat.le_of_lt b.isLt)) = true) ∧
      match tail? with
      | some nxt => (nextB false).castLE (Nat.le_of_lt b.isLt) = nxt
      | none => ∀ w, P.nodes.eval w ((nextB false).castLE (Nat.le_of_lt b.isLt)) = false)

private theorem pair_essential {P : BranchingProgram (Fin (3 * n)) Bool}
    {v : Fin P.size} {S : Finset (Fin n)}
    (heval : ∀ w, P.nodes.eval w v = decide (∃ i ∈ S, w (yIdx i) = true ∧ w (zIdx i) = true))
    {i : Fin n} (hi : i ∈ S) :
    EssentialAt (fun w => P.nodes.eval w v) (yIdx i) ∧
      EssentialAt (fun w => P.nodes.eval w v) (zIdx i) := by
  let wy0 : BitString (3 * n) := packXYZ' zerosVec zerosVec (unitVec i)
  let wy1 : BitString (3 * n) := Function.update wy0 (yIdx i) true
  have hwy0 : P.nodes.eval wy0 v = false := by
    rw [heval]
    refine decide_eq_false fun ⟨j, _, hyj, _⟩ => Bool.false_ne_true ?_
    simp [wy0] at hyj
  have hwy1 : P.nodes.eval wy1 v = true := by
    rw [heval]
    refine decide_eq_true ⟨i, hi, ?_, ?_⟩
    · simp [wy1]
    · simp [wy1, wy0, Function.update_of_ne (yIdx_ne_zIdx i i).symm]
  let wz0 : BitString (3 * n) := packXYZ' zerosVec (unitVec i) zerosVec
  let wz1 : BitString (3 * n) := Function.update wz0 (zIdx i) true
  have hwz0 : P.nodes.eval wz0 v = false := by
    rw [heval]
    refine decide_eq_false fun ⟨j, _, _, hzj⟩ => Bool.false_ne_true ?_
    simp [wz0] at hzj
  have hwz1 : P.nodes.eval wz1 v = true := by
    rw [heval]
    refine decide_eq_true ⟨i, hi, ?_, ?_⟩
    · simp [wz1, wz0, Function.update_of_ne (yIdx_ne_zIdx i i)]
    · simp [wz1]
  refine ⟨⟨wy0, wy1, fun k hk => (Function.update_of_ne hk (v := true) wy0).symm, by
    dsimp only; rw [hwy0, hwy1]; decide⟩,
    ⟨wz0, wz1, fun k hk => (Function.update_of_ne hk (v := true) wz0).symm, by
      dsimp only; rw [hwz0, hwz1]; decide⟩⟩

theorem reachesOn_cases {ι α : Type*} {n : ℕ} {P : BranchingProgram.Nodes ι α n}
    {x : ι → α} {a b : Fin n} (h : ReachesOn P x a b) :
    a = b ∨ ∃ i next, nodesStepLt P a = .branch i next ∧
      ReachesOn P x ((next (x i)).castLE (Nat.le_of_lt a.isLt)) b := by
  cases h with
  | refl => exact .inl rfl
  | step hst hnext => exact .inr ⟨_, _, hst, hnext⟩

theorem reachesOn_transfer_no_query_between {ι α : Type*} {n : ℕ}
    {P : BranchingProgram.Nodes ι α n} {x y : ι → α} {v s t : Fin n}
    (hno : ∀ u : Fin n, Reachable P v u → t.1 < u.1 → u.1 ≤ s.1 → ¬ ∃ var, QueriesAt P u var)
    (hrs : Reachable P v s) (hr : ReachesOn P x s t) :
    ReachesOn P y s t := by
  cases hr with
  | refl => exact ReachesOn.refl _
  | @step _ _ var nu hqu hnext =>
    exfalso
    have hlt : t.1 < s.1 := (reachesOn_le hnext).trans_lt (nu (x var)).isLt
    exact hno s hrs hlt le_rfl ⟨var, nu, hqu⟩

/-- Every reachable query node in `rerootBP P v` computing `⋁_{i ∈ S} (y_i ∧ z_i)` is visited by
the adversary assignment `x_adv` setting the earlier node of each pair to `true` and the later
node to `false`. -/
private theorem reachesOn_xAdv_of_orAnd {P : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance P) {v : Fin P.size} {S : Finset (Fin n)}
    (heval : ∀ w, P.nodes.eval w v = decide (∃ i ∈ S, w (yIdx i) = true ∧ w (zIdx i) = true)) :
    let uy : ∀ i ∈ S, Fin P.size := fun _i hi =>
      (mem_subVars.mp (mem_subVars_of_essentialAt (pair_essential heval hi).1)).choose
    let uz : ∀ i ∈ S, Fin P.size := fun _i hi =>
      (mem_subVars.mp (mem_subVars_of_essentialAt (pair_essential heval hi).2)).choose
    ∃ x_adv : BitString (3 * n),
      P.nodes.eval x_adv v = false ∧
      (∀ i (hi : i ∈ S),
        ReachesOn P.nodes x_adv v (uy i hi) ∧ ReachesOn P.nodes x_adv v (uz i hi)) ∧
      (∀ i (hi : i ∈ S),
        x_adv (yIdx i) = decide ((uz i hi).1 < (uy i hi).1) ∧
        x_adv (zIdx i) = decide ((uy i hi).1 < (uz i hi).1)) := by
  classical
  let uy : ∀ i ∈ S, Fin P.size := fun i hi =>
    (mem_subVars.mp (mem_subVars_of_essentialAt (pair_essential heval hi).1)).choose
  let uz : ∀ i ∈ S, Fin P.size := fun i hi =>
    (mem_subVars.mp (mem_subVars_of_essentialAt (pair_essential heval hi).2)).choose
  have huy_spec : ∀ i (hi : i ∈ S),
      Reachable P.nodes v (uy i hi) ∧ QueriesAt P.nodes (uy i hi) (yIdx i) := fun i hi =>
    (mem_subVars.mp (mem_subVars_of_essentialAt (pair_essential heval hi).1)).choose_spec
  have huz_spec : ∀ i (hi : i ∈ S),
      Reachable P.nodes v (uz i hi) ∧ QueriesAt P.nodes (uz i hi) (zIdx i) := fun i hi =>
    (mem_subVars.mp (mem_subVars_of_essentialAt (pair_essential heval hi).2)).choose_spec
  let x_adv : BitString (3 * n) := fun var =>
    decide (∃ i : Fin n, ∃ hi : i ∈ S,
      (var = yIdx i ∧ (uz i hi).1 < (uy i hi).1) ∨
      (var = zIdx i ∧ (uy i hi).1 < (uz i hi).1))
  have hx_val : ∀ i (hi : i ∈ S),
      x_adv (yIdx i) = decide ((uz i hi).1 < (uy i hi).1) ∧
      x_adv (zIdx i) = decide ((uy i hi).1 < (uz i hi).1) := by
    intro i hi
    constructor
    · by_cases hlt : (uz i hi).1 < (uy i hi).1
      · rw [decide_eq_true hlt]
        exact decide_eq_true ⟨i, hi, .inl ⟨rfl, hlt⟩⟩
      · rw [decide_eq_false hlt]
        refine decide_eq_false ?_
        rintro ⟨j, _, ⟨hy, hjlt⟩ | ⟨hz, _⟩⟩
        · have := yIdx_inj.mp hy; subst this; exact hlt hjlt
        · exact yIdx_ne_zIdx i j hz
    · by_cases hlt : (uy i hi).1 < (uz i hi).1
      · rw [decide_eq_true hlt]
        exact decide_eq_true ⟨i, hi, .inr ⟨rfl, hlt⟩⟩
      · rw [decide_eq_false hlt]
        refine decide_eq_false ?_
        rintro ⟨j, _, ⟨hy, _⟩ | ⟨hz, hjlt⟩⟩
        · exact (yIdx_ne_zIdx j i).symm hy
        · have := zIdx_inj.mp hz; subst this; exact hlt hjlt
  have hev0 : P.nodes.eval x_adv v = false := by
    rw [heval]
    refine decide_eq_false fun ⟨i, hi, hy, hz⟩ => ?_
    have ⟨hy', hz'⟩ := hx_val i hi
    rw [hy'] at hy
    rw [hz'] at hz
    have h1 : (uz i hi).1 < (uy i hi).1 := by simpa using hy
    have h2 : (uy i hi).1 < (uz i hi).1 := by simpa using hz
    omega
  have hvisit_pair : ∀ (u1 u2 : Fin P.size) (v1 v2 : Fin (3 * n)),
      QueriesAt P.nodes u1 v1 → QueriesAt P.nodes u2 v2 → v1 ≠ v2 →
      x_adv v1 = decide (u2.1 < u1.1) → x_adv v2 = decide (u1.1 < u2.1) →
      (∀ w, w v1 = true → w v2 = true → (∀ var, var ≠ v1 → var ≠ v2 → w var = x_adv var) →
        P.nodes.eval w v = true) →
      (∀ w, (w v1 = false ∨ w v2 = false) → (∀ var, var ≠ v1 → var ≠ v2 → w var = x_adv var) →
        P.nodes.eval w v = false) →
      ReachesOn P.nodes x_adv v u1 := by
    intro u1 u2 v1 v2 hq1 hq2 hne12 hv1 hv2 htrue hfalse
    by_contra hnot
    by_cases hlt : u1.1 < u2.1
    · have ht2 : x_adv v2 = true := by rw [hv2]; exact decide_eq_true hlt
      let x' := Function.update x_adv v1 true
      have hne_eval : P.nodes.eval x' v = P.nodes.eval x_adv v := by
        suffices hs : ∀ (s : Fin P.size), ¬ ReachesOn P.nodes x_adv s u1 →
            P.nodes.eval x' s = P.nodes.eval x_adv s from hs v hnot
        intro s hs_no
        induction hk : s.1 using Nat.strong_induction_on generalizing s with
        | ind k ih =>
          subst hk
          rw [eval_eq_nodesStepLt P.nodes x' s, eval_eq_nodesStepLt P.nodes x_adv s]
          cases hst : nodesStepLt P.nodes s with
          | sink _ => rfl
          | branch j next =>
            have hsne : s ≠ u1 := fun h => by subst h; exact hs_no (ReachesOn.refl s)
            have hjne : j ≠ v1 := by rintro rfl; exact hsne (hoa s u1 j ⟨next, hst⟩ hq1)
            have hxj : x' j = x_adv j := Function.update_of_ne hjne (v := true) x_adv
            have hno' :
                ¬ ReachesOn P.nodes x_adv ((next (x_adv j)).castLE (Nat.le_of_lt s.isLt)) u1 :=
              fun hr => hs_no (ReachesOn.step hst hr)
            simp only [hxj]
            exact ih _ (next (x_adv j)).isLt _ hno' rfl
      have h1 : P.nodes.eval x' v = true :=
        htrue x' (by simp [x']) (by simp [x', Function.update_of_ne hne12.symm, ht2])
          fun var hvar1 _ => Function.update_of_ne hvar1 (v := true) x_adv
      rw [h1, hev0] at hne_eval
      cases hne_eval
    · have hne_u : u1 ≠ u2 := by
        intro heq; subst heq; exact hne12 (query_eq_of_queriesAt hq1 hq2)
      have hgt : u2.1 < u1.1 :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne_u (Fin.ext h.symm))
      have ht1 : x_adv v1 = true := by rw [hv1]; exact decide_eq_true hgt
      let x1 := Function.update x_adv v2 true
      let x0 := Function.update x1 v1 false
      have hx1_no : ¬ ReachesOn P.nodes x1 v u1 := by
        rw [reachesOn_iff_of_eq_gt u1.1 (fun w j hw hqw => ?_) v u1 le_rfl]
        · exact hnot
        · have hjne : j ≠ v2 := by
            rintro rfl
            have : w = u2 := hoa w u2 j hqw hq2
            omega
          exact Function.update_of_ne hjne (v := true) x_adv
      have heq01 : P.nodes.eval x0 v = P.nodes.eval x1 v := by
        suffices hs : ∀ (s : Fin P.size), ¬ ReachesOn P.nodes x1 s u1 →
            P.nodes.eval x0 s = P.nodes.eval x1 s from hs v hx1_no
        intro s hs_no
        induction hk : s.1 using Nat.strong_induction_on generalizing s with
        | ind k ih =>
          subst hk
          rw [eval_eq_nodesStepLt P.nodes x0 s, eval_eq_nodesStepLt P.nodes x1 s]
          cases hst : nodesStepLt P.nodes s with
          | sink _ => rfl
          | branch j next =>
            have hsne : s ≠ u1 := fun h => by subst h; exact hs_no (ReachesOn.refl s)
            have hjne : j ≠ v1 := by rintro rfl; exact hsne (hoa s u1 j ⟨next, hst⟩ hq1)
            have hx0j : x0 j = x1 j := Function.update_of_ne hjne (v := false) x1
            have hno' : ¬ ReachesOn P.nodes x1 ((next (x1 j)).castLE (Nat.le_of_lt s.isLt)) u1 :=
              fun hr => hs_no (ReachesOn.step hst hr)
            simp only [hx0j]
            exact ih _ (next (x1 j)).isLt _ hno' rfl
      have h1 : P.nodes.eval x1 v = true :=
        htrue x1 (by simp [x1, Function.update_of_ne hne12, ht1]) (by simp [x1])
          fun var _ hvar2 => Function.update_of_ne hvar2 (v := true) x_adv
      have h0 : P.nodes.eval x0 v = false :=
        hfalse x0 (Or.inl (by simp [x0])) fun var hvar1 hvar2 => by
          simp [x0, x1, Function.update_of_ne hvar1, Function.update_of_ne hvar2]
      rw [h0, h1] at heq01
      cases heq01
  refine ⟨x_adv, hev0, ?_, hx_val⟩
  intro i hi
  have hno_both : ∀ j ∈ S, ¬ (x_adv (yIdx j) = true ∧ x_adv (zIdx j) = true) := by
    intro j hj ⟨hy, hz⟩
    have ⟨hy', hz'⟩ := hx_val j hj
    rw [hy'] at hy
    rw [hz'] at hz
    have h1 : (uz j hj).1 < (uy j hj).1 := by simpa using hy
    have h2 : (uy j hj).1 < (uz j hj).1 := by simpa using hz
    omega
  constructor
  · refine hvisit_pair (uy i hi) (uz i hi) (yIdx i) (zIdx i)
      (huy_spec i hi).2 (huz_spec i hi).2 (yIdx_ne_zIdx i i)
      (hx_val i hi).1 (hx_val i hi).2 ?_ ?_
    · intro w hw1 hw2 _
      rw [heval]
      exact decide_eq_true ⟨i, hi, hw1, hw2⟩
    · intro w hwf hrest
      rw [heval]
      refine decide_eq_false fun ⟨j, hj, hyj, hzj⟩ => ?_
      by_cases hji : j = i
      · subst hji; simp_all
      · have hne1 : yIdx j ≠ yIdx i := fun h => hji (yIdx_inj.mp h)
        have hne2 : yIdx j ≠ zIdx i := yIdx_ne_zIdx j i
        have hne3 : zIdx j ≠ yIdx i := (yIdx_ne_zIdx i j).symm
        have hne4 : zIdx j ≠ zIdx i := fun h => hji (zIdx_inj.mp h)
        rw [hrest _ hne1 hne2] at hyj
        rw [hrest _ hne3 hne4] at hzj
        exact hno_both j hj ⟨hyj, hzj⟩
  · refine hvisit_pair (uz i hi) (uy i hi) (zIdx i) (yIdx i)
      (huz_spec i hi).2 (huy_spec i hi).2 (yIdx_ne_zIdx i i).symm
      (hx_val i hi).2 (hx_val i hi).1 ?_ ?_
    · intro w hw1 hw2 _
      rw [heval]
      exact decide_eq_true ⟨i, hi, hw2, hw1⟩
    · intro w hwf hrest
      rw [heval]
      refine decide_eq_false fun ⟨j, hj, hyj, hzj⟩ => ?_
      by_cases hji : j = i
      · subst hji; simp_all
      · have hne1 : yIdx j ≠ zIdx i := yIdx_ne_zIdx j i
        have hne2 : yIdx j ≠ yIdx i := fun h => hji (yIdx_inj.mp h)
        have hne3 : zIdx j ≠ zIdx i := fun h => hji (zIdx_inj.mp h)
        have hne4 : zIdx j ≠ yIdx i := (yIdx_ne_zIdx i j).symm
        rw [hrest _ hne1 hne2] at hyj
        rw [hrest _ hne3 hne4] at hzj
        exact hno_both j hj ⟨hyj, hzj⟩

/-- **Lemma 13** (general `S : Finset (Fin n)`): every oaBP subdiagram `rerootBP P v` whose
`SubVars` lie in `{y_i, z_i | i ∈ S}` and which computes `⋁_{i ∈ S} (y_i ∧ z_i)` decomposes into
a linear chain of `S.card` two-node blocks `{y_i, z_i}`. -/
theorem lemma13_orAndStructure (P : BranchingProgram (Fin (3 * n)) Bool) (hoa : IsOnceAppearance P)
    :
    ∀ (k : ℕ) (S : Finset (Fin n)) (_hk : S.card = k) (v : Fin P.size),
      (∀ var ∈ SubVars P.nodes v, pairsOf n S var) →
      (∀ w, P.nodes.eval w v = decide (∃ i ∈ S, w (yIdx i) = true ∧ w (zIdx i) = true)) →
      ∃ blocks : List (Fin n × Fin P.size × Fin P.size),
        (blocks.map Prod.fst).Nodup ∧
        (∀ i, i ∈ blocks.map Prod.fst ↔ i ∈ S) ∧
        match blocks with
        | [] => ∀ w, P.nodes.eval w v = false
        | (_, a0, _) :: _ =>
          a0 = v ∧
          (∀ idx (hidx : idx < blocks.length),
            let cur := blocks[idx]
            let tail? := if h2 : idx + 1 < blocks.length then some blocks[idx + 1].2.1 else none
            IsYZBlock P cur.1 cur.2.1 cur.2.2 tail?) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hk v hsub heval
    by_cases hS : S = ∅
    · subst hS
      refine ⟨[], List.nodup_nil, fun i => by simp, fun w => by simp [heval]⟩
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      obtain ⟨x_adv, _, hreach_adv, hx_adv⟩ := reachesOn_xAdv_of_orAnd hoa heval
      let A : Finset (Fin P.size) := (queryNodes P.nodes).filter fun u => Reachable P.nodes v u
      have hv_nonconst : ¬ ∃ b : Bool, ∀ w, P.nodes.eval w v = b := by
        rintro ⟨b, hb⟩
        obtain ⟨i0, hi0⟩ := hSne
        obtain ⟨w0, w1, _, hne⟩ := (pair_essential heval hi0).1
        apply hne
        change P.nodes.eval w0 v = P.nodes.eval w1 v
        rw [hb w0, hb w1]
      have hv_mem : v ∈ A := by
        refine Finset.mem_filter.mpr ⟨(mem_queryNodes_iff P.nodes).mpr ?_, Reachable.refl⟩
        cases hst : nodesStepLt P.nodes v with
        | sink b =>
          exfalso
          apply hv_nonconst
          exact ⟨b, fun w => by rw [eval_eq_nodesStepLt, hst]⟩
        | branch var _ => exact ⟨var, _, hst⟩
      have hA_card : 2 ≤ A.card := by
        obtain ⟨i0, hi0⟩ := hSne
        have hy_mem : (mem_subVars.mp (mem_subVars_of_essentialAt
            (pair_essential heval hi0).1)).choose ∈ A := by
          have hs := (mem_subVars.mp (mem_subVars_of_essentialAt
            (pair_essential heval hi0).1)).choose_spec
          exact Finset.mem_filter.mpr ⟨(mem_queryNodes_iff P.nodes).mpr ⟨_, hs.2⟩, hs.1⟩
        have hz_mem : (mem_subVars.mp (mem_subVars_of_essentialAt
            (pair_essential heval hi0).2)).choose ∈ A := by
          have hs := (mem_subVars.mp (mem_subVars_of_essentialAt
            (pair_essential heval hi0).2)).choose_spec
          exact Finset.mem_filter.mpr ⟨(mem_queryNodes_iff P.nodes).mpr ⟨_, hs.2⟩, hs.1⟩
        have hne_yz : (mem_subVars.mp (mem_subVars_of_essentialAt
            (pair_essential heval hi0).1)).choose ≠
            (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi0).2)).choose := by
          intro heq
          have hq1 := (mem_subVars.mp (mem_subVars_of_essentialAt
            (pair_essential heval hi0).1)).choose_spec.2
          have hq2 := (mem_subVars.mp (mem_subVars_of_essentialAt
            (pair_essential heval hi0).2)).choose_spec.2
          rw [heq] at hq1
          exact yIdx_ne_zIdx i0 i0 (query_eq_of_queriesAt hq1 hq2)
        have hsub2 : ({(mem_subVars.mp (mem_subVars_of_essentialAt
            (pair_essential heval hi0).1)).choose,
            (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi0).2)).choose} : Finset _) ⊆ A := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 := Finset.card_le_card hsub2
        rw [Finset.card_pair hne_yz] at h2
        exact h2
      have hAne : A.Nonempty := ⟨v, hv_mem⟩
      let a1 := A.max' hAne
      have ha1_eq_v : a1 = v := by
        apply le_antisymm
        · exact reachable_le (Finset.mem_filter.mp (Finset.max'_mem A hAne)).2
        · exact Finset.le_max' A v hv_mem
      have hA_er_ne : (A.erase a1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.max'_mem A hAne)]
        omega
      let b1 := (A.erase a1).max' hA_er_ne
      have hb1_mem : b1 ∈ A := Finset.mem_of_mem_erase (Finset.max'_mem _ hA_er_ne)
      have hb1_lt_a1 : b1.1 < a1.1 := by
        have hne : b1 ≠ a1 := (Finset.mem_erase.mp (Finset.max'_mem _ hA_er_ne)).1
        have hle : b1 ≤ a1 := Finset.le_max' A b1 hb1_mem
        exact Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
      have hA_reach_adv : ∀ u ∈ A, ReachesOn P.nodes x_adv v u := by
        intro u hu
        have hru := (Finset.mem_filter.mp hu).2
        obtain ⟨var, hqu⟩ := (mem_queryNodes_iff P.nodes).mp (Finset.mem_filter.mp hu).1
        have hvar_sub : var ∈ SubVars P.nodes v := mem_subVars.mpr ⟨u, hru, hqu⟩
        obtain ⟨i, hi, hpair⟩ := hsub var hvar_sub
        rcases hpair with rfl | rfl
        · have hu_eq : u = (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi).1)).choose := by
            exact hoa u _ (yIdx i) hqu (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi).1)).choose_spec.2
          rw [hu_eq]
          exact (hreach_adv i hi).1
        · have hu_eq : u = (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi).2)).choose := by
            exact hoa u _ (zIdx i) hqu (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi).2)).choose_spec.2
          rw [hu_eq]
          exact (hreach_adv i hi).2
      have hno_between : ∀ u : Fin P.size, Reachable P.nodes v u → u.1 < a1.1 →
          ReachesOn P.nodes x_adv u b1 → u = b1 := by
        intro u hru hult hreb
        by_cases hqu : u ∈ queryNodes P.nodes
        · have huA : u ∈ A := Finset.mem_filter.mpr ⟨hqu, hru⟩
          have hne : u ≠ a1 := fun h => by subst h; exact Nat.lt_irrefl _ hult
          have hle1 : u ≤ b1 := Finset.le_max' (A.erase a1) u (Finset.mem_erase.mpr ⟨hne, huA⟩)
          have hle2 : b1.1 ≤ u.1 := reachesOn_le hreb
          exact Fin.ext (le_antisymm hle1 hle2)
        · cases hreb with
          | refl _ => rfl
          | step hu _ =>
            exfalso
            exact hqu ((mem_queryNodes_iff P.nodes).mpr ⟨_, _, hu⟩)
      have ha1_q : ∃ varA nextA, nodesStepLt P.nodes a1 = .branch varA nextA := by
        cases hst : nodesStepLt P.nodes a1 with
        | branch var next => exact ⟨var, next, rfl⟩
        | sink b =>
          exfalso
          have hst' : nodesStepLt P.nodes v = .sink b := ha1_eq_v ▸ hst
          exact hv_nonconst ⟨b, fun w => by rw [eval_eq_nodesStepLt, hst']⟩
      obtain ⟨varA, nextA, ha1_step⟩ := ha1_q
      have hvarA_pair : pairsOf n S varA :=
        hsub varA (mem_subVars.mpr ⟨a1, ha1_eq_v ▸ Reachable.refl, nextA, ha1_step⟩)
      obtain ⟨i1, hi1, hvarA_eq⟩ := hvarA_pair
      have hx_adv_varA : x_adv varA = true := by
        rcases hvarA_eq with rfl | rfl
        · have ha1_is_uy : a1 = (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi1).1)).choose := by
            exact hoa a1 _ (yIdx i1) ⟨nextA, ha1_step⟩
              (mem_subVars.mp
                (mem_subVars_of_essentialAt (pair_essential heval hi1).1)).choose_spec.2
          have huzA : (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi1).2)).choose ∈ A := by
            have hs := (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi1).2)).choose_spec
            exact Finset.mem_filter.mpr ⟨(mem_queryNodes_iff P.nodes).mpr ⟨_, hs.2⟩, hs.1⟩
          have huz_ne : (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi1).2)).choose ≠ a1 := by
            intro h
            have hq1 : QueriesAt P.nodes a1 (yIdx i1) := ⟨nextA, ha1_step⟩
            have hq2 := (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi1).2)).choose_spec.2
            rw [h] at hq2
            exact yIdx_ne_zIdx i1 i1 (query_eq_of_queriesAt hq1 hq2)
          have hle := Finset.le_max' A _ huzA
          have hlt : (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi1).2)).choose.1 < a1.1 :=
            Nat.lt_of_le_of_ne hle (fun h => huz_ne (Fin.ext h))
          rw [ha1_is_uy] at hlt
          rw [(hx_adv i1 hi1).1]
          exact decide_eq_true hlt
        · have ha1_is_uz : a1 = (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi1).2)).choose := by
            exact hoa a1 _ (zIdx i1) ⟨nextA, ha1_step⟩
              (mem_subVars.mp
                (mem_subVars_of_essentialAt (pair_essential heval hi1).2)).choose_spec.2
          have huyA : (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi1).1)).choose ∈ A := by
            have hs := (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi1).1)).choose_spec
            exact Finset.mem_filter.mpr ⟨(mem_queryNodes_iff P.nodes).mpr ⟨_, hs.2⟩, hs.1⟩
          have huy_ne : (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi1).1)).choose ≠ a1 := by
            intro h
            have hq1 : QueriesAt P.nodes a1 (zIdx i1) := ⟨nextA, ha1_step⟩
            have hq2 := (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi1).1)).choose_spec.2
            rw [h] at hq2
            exact (yIdx_ne_zIdx i1 i1).symm (query_eq_of_queriesAt hq1 hq2)
          have hle := Finset.le_max' A _ huyA
          have hlt : (mem_subVars.mp (mem_subVars_of_essentialAt
              (pair_essential heval hi1).1)).choose.1 < a1.1 :=
            Nat.lt_of_le_of_ne hle (fun h => huy_ne (Fin.ext h))
          rw [ha1_is_uz] at hlt
          rw [(hx_adv i1 hi1).2]
          exact decide_eq_true hlt
      have hnextA_true : (nextA true).castLE (Nat.le_of_lt a1.isLt) = b1 := by
        have hrb := hA_reach_adv b1 hb1_mem
        have hrb' : ReachesOn P.nodes x_adv a1 b1 := ha1_eq_v ▸ hrb
        rcases reachesOn_cases hrb' with h_eq | ⟨i_st, next_st, hst, hrest⟩
        · exact absurd hb1_lt_a1 (by rw [h_eq]; exact Nat.lt_irrefl _)
        · rw [ha1_step] at hst
          cases hst
          rw [hx_adv_varA] at hrest
          have hr_c : Reachable P.nodes v ((nextA true).castLE (Nat.le_of_lt a1.isLt)) := by
            rw [← ha1_eq_v]
            exact Reachable.step true Reachable.refl ha1_step
          exact hno_between _ hr_c (nextA true).isLt hrest
      obtain ⟨varB, nextB, hb1_step⟩ :=
        (mem_queryNodes_iff P.nodes).mp (Finset.mem_filter.mp hb1_mem).1
      have hvarB_pair : pairsOf n S varB :=
        hsub varB (mem_subVars.mpr ⟨b1, (Finset.mem_filter.mp hb1_mem).2, nextB, hb1_step⟩)
      obtain ⟨j1, hj1, hvarB_eq⟩ := hvarB_pair
      have hj1_eq_i1 : j1 = i1 := by
        by_contra hji
        let varP := if varB = yIdx j1 then zIdx j1 else yIdx j1
        have hvarP_neA : varP ≠ varA := by
          rcases hvarB_eq with h | h <;> rcases hvarA_eq with hA | hA
          · simp only [varP, h, ite_true, hA]
            exact (yIdx_ne_zIdx i1 j1).symm
          · simp only [varP, h, ite_true, hA]
            exact fun eq => hji (zIdx_inj.mp eq)
          · simp only [varP, h, (yIdx_ne_zIdx j1 j1).symm, ite_false, hA]
            exact fun eq => hji (yIdx_inj.mp eq)
          · simp only [varP, h, (yIdx_ne_zIdx j1 j1).symm, ite_false, hA]
            exact yIdx_ne_zIdx j1 i1
        have hvarB_neA : varB ≠ varA := by
          intro h; subst h
          exact absurd (hoa b1 a1 varB ⟨nextB, hb1_step⟩ ⟨nextA, ha1_step⟩) (Fin.ne_of_lt hb1_lt_a1)
        let w0 : BitString (3 * n) := fun x => decide (x = varP)
        let w1 : BitString (3 * n) := Function.update w0 varB true
        have hw0_varA : w0 varA = false := by simp [w0, hvarP_neA.symm]
        have hw0_eval : P.nodes.eval w0 v = false := by
          rw [heval]
          refine decide_eq_false fun ⟨r, _, hyr, hzr⟩ => ?_
          have h1 : yIdx r = varP := by simpa [w0] using hyr
          have h2 : zIdx r = varP := by simpa [w0] using hzr
          exact yIdx_ne_zIdx r r (h1.trans h2.symm)
        have hw1_eval : P.nodes.eval w1 v = true := by
          rw [heval]
          refine decide_eq_true ⟨j1, hj1, ?_, ?_⟩
          · rcases hvarB_eq with h | h
            · simp [w1, h]
            · simp [w1, w0, varP, h, (yIdx_ne_zIdx j1 j1).symm,
                Function.update_of_ne (yIdx_ne_zIdx j1 j1)]
          · rcases hvarB_eq with h | h
            · simp [w1, w0, varP, h, Function.update_of_ne (yIdx_ne_zIdx j1 j1).symm]
            · simp [w1, h]
        have hw1_varA : w1 varA = false := by
          simp [w1, Function.update_of_ne hvarB_neA.symm, hw0_varA]
        let c0 := (nextA false).castLE (Nat.le_of_lt a1.isLt)
        have hc0_w0 : P.nodes.eval w0 c0 = false := by
          have h := hw0_eval
          rw [← ha1_eq_v, eval_eq_nodesStepLt, ha1_step] at h
          simpa [c0, hw0_varA] using h
        have hc0_w1 : P.nodes.eval w1 c0 = true := by
          have h := hw1_eval
          rw [← ha1_eq_v, eval_eq_nodesStepLt, ha1_step] at h
          simpa [c0, hw1_varA] using h
        have hre_w0_b1 : ReachesOn P.nodes w0 c0 b1 := by
          by_contra hno
          have hsame : P.nodes.eval w1 c0 = P.nodes.eval w0 c0 := by
            suffices hs : ∀ (s : Fin P.size), ¬ ReachesOn P.nodes w0 s b1 →
                P.nodes.eval w1 s = P.nodes.eval w0 s from hs c0 hno
            intro s hs_no
            induction hk' : s.1 using Nat.strong_induction_on generalizing s with
            | ind k' ih' =>
              subst hk'
              rw [eval_eq_nodesStepLt P.nodes w1 s, eval_eq_nodesStepLt P.nodes w0 s]
              cases hst : nodesStepLt P.nodes s with
              | sink _ => rfl
              | branch var next =>
                have hsne : s ≠ b1 := fun h => by subst h; exact hs_no (ReachesOn.refl b1)
                have hjne : var ≠ varB := fun h => by
                  subst h; exact hsne (hoa s b1 var ⟨next, hst⟩ ⟨nextB, hb1_step⟩)
                have hwj : w1 var = w0 var := Function.update_of_ne hjne (v := true) w0
                have hno' :
                    ¬ ReachesOn P.nodes w0 ((next (w0 var)).castLE (Nat.le_of_lt s.isLt)) b1 :=
                  fun hr => hs_no (ReachesOn.step hst hr)
                simp only [hwj]
                exact ih' _ (next (w0 var)).isLt _ hno' rfl
          rw [hc0_w1, hc0_w0] at hsame
          cases hsame
        have hre_adv_b1 : ReachesOn P.nodes x_adv c0 b1 := by
          have hc_le : Reachable P.nodes v c0 := by
            rw [← ha1_eq_v]; exact Reachable.step false Reachable.refl ha1_step
          refine reachesOn_transfer_no_query_between ?_ hc_le hre_w0_b1
          intro u hru hltb hle_c0 hqu
          have huA : u ∈ A := Finset.mem_filter.mpr ⟨(mem_queryNodes_iff P.nodes).mpr hqu, hru⟩
          have hlt_a1 : u.1 < a1.1 := hle_c0.trans_lt (nextA false).isLt
          have hune : u ≠ a1 := fun h => hlt_a1.ne (congrArg Fin.val h)
          have hleb : u ≤ b1 := Finset.le_max' (A.erase a1) u (Finset.mem_erase.mpr ⟨hune, huA⟩)
          omega
        have hr_c0 : Reachable P.nodes v c0 := by
          rw [← ha1_eq_v]; exact Reachable.step false Reachable.refl ha1_step
        have hc0_eq_b1 : c0 = b1 := hno_between c0 hr_c0 (nextA false).isLt hre_adv_b1
        have hvarA_ess : EssentialAt (fun w => P.nodes.eval w v) varA := by
          rcases hvarA_eq with rfl | rfl
          · exact (pair_essential heval hi1).1
          · exact (pair_essential heval hi1).2
        obtain ⟨x0, x1, hxdiff, hxne⟩ := hvarA_ess
        apply hxne
        have heval_b1 : ∀ w, P.nodes.eval w v = P.nodes.eval w b1 := by
          intro w
          rw [← ha1_eq_v, eval_eq_nodesStepLt, ha1_step]
          dsimp only
          cases hwA : w varA
          · change P.nodes.eval w c0 = P.nodes.eval w b1
            rw [hc0_eq_b1]
          · change P.nodes.eval w ((nextA true).castLE (Nat.le_of_lt a1.isLt)) = P.nodes.eval w b1
            rw [hnextA_true]
        change P.nodes.eval x0 v = P.nodes.eval x1 v
        rw [heval_b1 x0, heval_b1 x1]
        refine eval_eq_of_eq_on_subVars P.nodes b1 fun var hvar => ?_
        apply hxdiff
        rintro rfl
        obtain ⟨w, hwr, hqw⟩ := mem_subVars.mp hvar
        have : w = a1 := hoa w a1 var hqw ⟨nextA, ha1_step⟩
        have hle := reachable_le hwr
        omega
      rcases hj1_eq_i1 with rfl
      have hpair_at : (QueriesAt P.nodes a1 (yIdx j1) ∧ QueriesAt P.nodes b1 (zIdx j1)) ∨
          (QueriesAt P.nodes a1 (zIdx j1) ∧ QueriesAt P.nodes b1 (yIdx j1)) := by
        rcases hvarA_eq with hA | hA <;> rcases hvarB_eq with hB | hB
        · exfalso
          exact absurd (hoa b1 a1 (yIdx j1)
            (by rw [← hB]; exact ⟨nextB, hb1_step⟩) (by rw [← hA]; exact ⟨nextA, ha1_step⟩))
            (Fin.ne_of_lt hb1_lt_a1)
        · exact .inl ⟨by rw [← hA]; exact ⟨nextA, ha1_step⟩, by rw [← hB]; exact ⟨nextB, hb1_step⟩⟩
        · exact .inr ⟨by rw [← hA]; exact ⟨nextA, ha1_step⟩, by rw [← hB]; exact ⟨nextB, hb1_step⟩⟩
        · exfalso
          exact absurd (hoa b1 a1 (zIdx j1)
            (by rw [← hB]; exact ⟨nextB, hb1_step⟩) (by rw [← hA]; exact ⟨nextA, ha1_step⟩))
            (Fin.ne_of_lt hb1_lt_a1)
      have hvarAB_ne : varA ≠ varB := by
        intro h; subst h
        exact absurd (hoa a1 b1 varA ⟨nextA, ha1_step⟩ ⟨nextB, hb1_step⟩)
          (Fin.ne_of_lt hb1_lt_a1).symm
      let cB1 := (nextB true).castLE (Nat.le_of_lt b1.isLt)
      let cB0 := (nextB false).castLE (Nat.le_of_lt b1.isLt)
      let cA0 := (nextA false).castLE (Nat.le_of_lt a1.isLt)
      have hcB1_eval : ∀ w, P.nodes.eval w cB1 = true := by
        intro w
        let w' := Function.update (Function.update w varA true) varB true
        have hagree : ∀ var ∈ SubVars P.nodes cB1, w var = w' var := by
          intro var hvar
          obtain ⟨u, hur, hqu⟩ := mem_subVars.mp hvar
          have hult : u.1 < b1.1 := Nat.lt_of_le_of_lt (reachable_le hur) (nextB true).isLt
          have hneA : var ≠ varA := by
            rintro rfl
            have : u = a1 := hoa u a1 var hqu ⟨nextA, ha1_step⟩
            omega
          have hneB : var ≠ varB := by
            rintro rfl
            have : u = b1 := hoa u b1 var hqu ⟨nextB, hb1_step⟩
            omega
          simp [w', Function.update_of_ne hneB, Function.update_of_ne hneA]
        have heq_sub : P.nodes.eval w cB1 = P.nodes.eval w' cB1 :=
          eval_eq_of_eq_on_subVars P.nodes cB1 hagree
        have hstep_w' : P.nodes.eval w' v = P.nodes.eval w' cB1 := by
          rw [← ha1_eq_v, eval_eq_nodesStepLt, ha1_step]
          have ha_t : w' varA = true := by simp [w', Function.update_of_ne hvarAB_ne]
          simp only [ha_t]
          change P.nodes.eval w' ((nextA true).castLE (Nat.le_of_lt a1.isLt)) = P.nodes.eval w' cB1
          rw [hnextA_true, eval_eq_nodesStepLt, hb1_step]
          simp [w', cB1]
        rw [heq_sub, ← hstep_w', heval]
        refine decide_eq_true ⟨j1, hi1, ?_⟩
        rcases hpair_at with ⟨hqa, hqb⟩ | ⟨hqa, hqb⟩
        · have hy : varA = yIdx j1 := query_eq_of_queriesAt ⟨nextA, ha1_step⟩ hqa
          have hz : varB = zIdx j1 := query_eq_of_queriesAt ⟨nextB, hb1_step⟩ hqb
          rw [← hy, ← hz]
          exact ⟨by simp [w', Function.update_of_ne hvarAB_ne], by simp [w']⟩
        · have hz : varA = zIdx j1 := query_eq_of_queriesAt ⟨nextA, ha1_step⟩ hqa
          have hy : varB = yIdx j1 := query_eq_of_queriesAt ⟨nextB, hb1_step⟩ hqb
          rw [← hy, ← hz]
          exact ⟨by simp [w'], by simp [w', Function.update_of_ne hvarAB_ne]⟩
      have hcA0_ne_b1 : cA0 ≠ b1 := by
        intro h
        let w0 : BitString (3 * n) := fun x => decide (x = varB)
        have hw0_eval : P.nodes.eval w0 v = false := by
          rw [heval]
          refine decide_eq_false fun ⟨r, _, hyr, hzr⟩ => ?_
          have h1 : yIdx r = varB := by simpa [w0] using hyr
          have h2 : zIdx r = varB := by simpa [w0] using hzr
          exact yIdx_ne_zIdx r r (h1.trans h2.symm)
        have hw0_step : P.nodes.eval w0 v = true := by
          rw [← ha1_eq_v, eval_eq_nodesStepLt, ha1_step]
          have hwf : w0 varA = false := by simp [w0, hvarAB_ne]
          simp only [hwf]
          change P.nodes.eval w0 cA0 = true
          rw [h, eval_eq_nodesStepLt, hb1_step]
          have hwt : w0 varB = true := by simp [w0]
          simp only [hwt]
          exact hcB1_eval w0
        rw [hw0_eval] at hw0_step
        cases hw0_step
      have hpair_eq : ∀ var, var = varA ∨ var = varB ↔ var = yIdx j1 ∨ var = zIdx j1 := by
        intro var
        rcases hpair_at with ⟨hqa, hqb⟩ | ⟨hqa, hqb⟩
        · have hy : varA = yIdx j1 := query_eq_of_queriesAt ⟨nextA, ha1_step⟩ hqa
          have hz : varB = zIdx j1 := query_eq_of_queriesAt ⟨nextB, hb1_step⟩ hqb
          rw [hy, hz]
        · have hz : varA = zIdx j1 := query_eq_of_queriesAt ⟨nextA, ha1_step⟩ hqa
          have hy : varB = yIdx j1 := query_eq_of_queriesAt ⟨nextB, hb1_step⟩ hqb
          rw [hy, hz]; exact or_comm
      have hcB0_sub : ∀ var ∈ SubVars P.nodes cB0, pairsOf n (S.erase j1) var := by
        intro var hvar
        have hr_va1 : Reachable P.nodes v b1 := by
          have hr1 : Reachable P.nodes a1 b1 := by
            rw [← hnextA_true]
            exact Reachable.step true Reachable.refl ha1_step
          rwa [ha1_eq_v] at hr1
        have hr_cb0 : Reachable P.nodes v cB0 :=
          reachable_trans hr_va1 (Reachable.step false Reachable.refl hb1_step)
        have hvar_v : var ∈ SubVars P.nodes v := subVars_mono hr_cb0 hvar
        obtain ⟨j, hjS, hjp⟩ := hsub var hvar_v
        refine ⟨j, Finset.mem_erase.mpr ⟨?_, hjS⟩, hjp⟩
        rintro rfl
        obtain ⟨u, hur, hqu⟩ := mem_subVars.mp hvar
        have hult : u.1 < b1.1 := Nat.lt_of_le_of_lt (reachable_le hur) (nextB false).isLt
        have hAorB : var = varA ∨ var = varB := (hpair_eq var).mpr hjp
        rcases hAorB with rfl | rfl
        · have : u = a1 := hoa u a1 var hqu ⟨nextA, ha1_step⟩; omega
        · have : u = b1 := hoa u b1 var hqu ⟨nextB, hb1_step⟩; omega
      have hcB0_eval : ∀ w,
          P.nodes.eval w cB0 = decide (∃ j ∈ S.erase j1, w (yIdx j) = true ∧
            w (zIdx j) = true) := by
        intro w
        let w' := Function.update (Function.update w varA true) varB false
        have hagree : ∀ var ∈ SubVars P.nodes cB0, w var = w' var := by
          intro var hvar
          obtain ⟨j, hj, hjp⟩ := hcB0_sub var hvar
          have hjne : j ≠ j1 := (Finset.mem_erase.mp hj).1
          have hneA : var ≠ varA := by
            intro h
            have h1 : var = yIdx j1 ∨ var = zIdx j1 := (hpair_eq var).mp (Or.inl h)
            rcases hjp with rfl | rfl <;> rcases h1 with h2 | h2
            · exact hjne (yIdx_inj.mp h2)
            · exact yIdx_ne_zIdx j j1 h2
            · exact (yIdx_ne_zIdx j1 j).symm h2
            · exact hjne (zIdx_inj.mp h2)
          have hneB : var ≠ varB := by
            intro h
            have h1 : var = yIdx j1 ∨ var = zIdx j1 := (hpair_eq var).mp (Or.inr h)
            rcases hjp with rfl | rfl <;> rcases h1 with h2 | h2
            · exact hjne (yIdx_inj.mp h2)
            · exact yIdx_ne_zIdx j j1 h2
            · exact (yIdx_ne_zIdx j1 j).symm h2
            · exact hjne (zIdx_inj.mp h2)
          simp [w', Function.update_of_ne hneB, Function.update_of_ne hneA]
        have heq_sub : P.nodes.eval w cB0 = P.nodes.eval w' cB0 :=
          eval_eq_of_eq_on_subVars P.nodes cB0 hagree
        have hstep_w' : P.nodes.eval w' v = P.nodes.eval w' cB0 := by
          rw [← ha1_eq_v, eval_eq_nodesStepLt, ha1_step]
          have ha_t : w' varA = true := by simp [w', Function.update_of_ne hvarAB_ne]
          simp only [ha_t]
          change P.nodes.eval w' ((nextA true).castLE (Nat.le_of_lt a1.isLt)) = P.nodes.eval w' cB0
          rw [hnextA_true, eval_eq_nodesStepLt, hb1_step]
          simp [w', cB0]
        rw [heq_sub, ← hstep_w', heval]
        congr 1
        apply propext
        constructor
        · rintro ⟨j, hjS, hy, hz⟩
          by_cases hji : j = j1
          · subst hji
            have hwfB : w' varB = false := by simp [w']
            rcases hpair_at with ⟨_, hqb⟩ | ⟨_, hqb⟩
            · have : varB = zIdx j := query_eq_of_queriesAt ⟨nextB, hb1_step⟩ hqb
              rw [this] at hwfB; simp [hwfB] at hz
            · have : varB = yIdx j := query_eq_of_queriesAt ⟨nextB, hb1_step⟩ hqb
              rw [this] at hwfB; simp [hwfB] at hy
          · have hne1 : yIdx j ≠ varA := fun h => by
              rcases (hpair_eq _).mp (Or.inl h) with h2 | h2
              · exact hji (yIdx_inj.mp h2)
              · exact yIdx_ne_zIdx j j1 h2
            have hne2 : yIdx j ≠ varB := fun h => by
              rcases (hpair_eq _).mp (Or.inr h) with h2 | h2
              · exact hji (yIdx_inj.mp h2)
              · exact yIdx_ne_zIdx j j1 h2
            have hne3 : zIdx j ≠ varA := fun h => by
              rcases (hpair_eq _).mp (Or.inl h) with h2 | h2
              · exact (yIdx_ne_zIdx j1 j).symm h2
              · exact hji (zIdx_inj.mp h2)
            have hne4 : zIdx j ≠ varB := fun h => by
              rcases (hpair_eq _).mp (Or.inr h) with h2 | h2
              · exact (yIdx_ne_zIdx j1 j).symm h2
              · exact hji (zIdx_inj.mp h2)
            have hy' : w (yIdx j) = true := by
              simpa [w', Function.update_of_ne hne2, Function.update_of_ne hne1] using hy
            have hz' : w (zIdx j) = true := by
              simpa [w', Function.update_of_ne hne4, Function.update_of_ne hne3] using hz
            exact ⟨j, Finset.mem_erase.mpr ⟨hji, hjS⟩, hy', hz'⟩
        · rintro ⟨j, hjEr, hy, hz⟩
          have hji : j ≠ j1 := (Finset.mem_erase.mp hjEr).1
          have hne1 : yIdx j ≠ varA := fun h => by
            rcases (hpair_eq _).mp (Or.inl h) with h2 | h2
            · exact hji (yIdx_inj.mp h2)
            · exact yIdx_ne_zIdx j j1 h2
          have hne2 : yIdx j ≠ varB := fun h => by
            rcases (hpair_eq _).mp (Or.inr h) with h2 | h2
            · exact hji (yIdx_inj.mp h2)
            · exact yIdx_ne_zIdx j j1 h2
          have hne3 : zIdx j ≠ varA := fun h => by
            rcases (hpair_eq _).mp (Or.inl h) with h2 | h2
            · exact (yIdx_ne_zIdx j1 j).symm h2
            · exact hji (zIdx_inj.mp h2)
          have hne4 : zIdx j ≠ varB := fun h => by
            rcases (hpair_eq _).mp (Or.inr h) with h2 | h2
            · exact (yIdx_ne_zIdx j1 j).symm h2
            · exact hji (zIdx_inj.mp h2)
          exact ⟨j, (Finset.mem_erase.mp hjEr).2,
            by simpa [w', Function.update_of_ne hne2, Function.update_of_ne hne1] using hy,
            by simpa [w', Function.update_of_ne hne4, Function.update_of_ne hne3] using hz⟩
      by_cases hSer : S.erase j1 = ∅
      · have hcB0_false : ∀ w, P.nodes.eval w cB0 = false := by
          intro w
          simp [hcB0_eval w, hSer]
        have hcA0_false : ∀ w, P.nodes.eval w cA0 = false := by
          have hcA0_noB : varB ∉ SubVars P.nodes cA0 := by
            intro hb_sub
            obtain ⟨u, hur, hqu⟩ := mem_subVars.mp hb_sub
            have hu_eq : u = b1 := hoa u b1 varB hqu ⟨nextB, hb1_step⟩
            subst hu_eq
            have hle : b1.1 ≤ cA0.1 := reachable_le hur
            have hlt : cA0.1 < a1.1 := (nextA false).isLt
            cases hst : nodesStepLt P.nodes cA0 with
            | sink _ =>
              exact hcA0_ne_b1 (reachable_eq_of_sink hst hur)
            | branch var_c next_c =>
              have hr_c : Reachable P.nodes v cA0 := by
                rw [← ha1_eq_v]; exact Reachable.step false Reachable.refl ha1_step
              have hcA := Finset.mem_filter.mpr ⟨(mem_queryNodes_iff P.nodes).mpr ⟨_, _, hst⟩, hr_c⟩
              have hc_ne : cA0 ≠ a1 := fun h => hlt.ne (congrArg Fin.val h)
              have hleb := Finset.le_max' (A.erase a1) cA0 (Finset.mem_erase.mpr ⟨hc_ne, hcA⟩)
              exact hcA0_ne_b1 (Fin.ext (le_antisymm hleb hle))
          intro w
          let w' := Function.update w varA false
          have hagree : ∀ var ∈ SubVars P.nodes cA0, w var = w' var := by
            intro var hvar
            have hneA : var ≠ varA := by
              rintro rfl
              obtain ⟨u, hur, hqu⟩ := mem_subVars.mp hvar
              have : u = a1 := hoa u a1 var hqu ⟨nextA, ha1_step⟩
              have hle := reachable_le hur
              have hlt := (nextA false).isLt
              change cA0.1 < a1.1 at hlt
              omega
            exact (Function.update_of_ne hneA (v := false) w).symm
          have heq_sub : P.nodes.eval w cA0 = P.nodes.eval w' cA0 :=
            eval_eq_of_eq_on_subVars P.nodes cA0 hagree
          have hstep_w' : P.nodes.eval w' v = P.nodes.eval w' cA0 := by
            rw [← ha1_eq_v, eval_eq_nodesStepLt, ha1_step]
            simp [w', cA0]
          rw [heq_sub, ← hstep_w', heval]
          refine decide_eq_false fun ⟨j, hjS, hy, hz⟩ => ?_
          have hjj1 : j = j1 := by
            by_contra hne
            have hjmem : j ∈ S.erase j1 := Finset.mem_erase.mpr ⟨hne, hjS⟩
            rw [hSer] at hjmem
            exact Finset.notMem_empty j hjmem
          subst hjj1
          have hwfA : w' varA = false := by simp [w']
          rcases hpair_at with ⟨hqa, _⟩ | ⟨hqa, _⟩
          · have : varA = yIdx j := query_eq_of_queriesAt ⟨nextA, ha1_step⟩ hqa
            rw [this] at hwfA; simp [hwfA] at hy
          · have : varA = zIdx j := query_eq_of_queriesAt ⟨nextA, ha1_step⟩ hqa
            rw [this] at hwfA; simp [hwfA] at hz
        refine ⟨[(j1, a1, b1)], List.nodup_singleton j1, fun i => ?_, ha1_eq_v, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.mem_singleton]
          constructor
          · rintro rfl; exact hi1
          · intro hiS
            by_contra hne
            have : i ∈ S.erase j1 := Finset.mem_erase.mpr ⟨hne, hiS⟩
            rw [hSer] at this
            exact Finset.notMem_empty i this
        · intro idx hidx
          have hidx0 : idx = 0 := Nat.lt_one_iff.mp hidx
          subst hidx0
          refine ⟨hb1_lt_a1, hpair_at,
            ⟨varA, nextA, ha1_step, hnextA_true, hcA0_false⟩,
            ⟨varB, nextB, hb1_step, hcB1_eval, hcB0_false⟩⟩
      · have hSne' : (S.erase j1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hSer
        have hlt_k : (S.erase j1).card < k := by
          rw [← hk]
          exact Finset.card_erase_lt_of_mem hi1
        have hcA0_lt_b1 : cA0.1 < b1.1 := by
          by_contra hge
          have hle : b1.1 ≤ cA0.1 := Nat.le_of_not_lt hge
          have hlt : cA0.1 < a1.1 := (nextA false).isLt
          have hr_cA0 : Reachable P.nodes v cA0 := by
            rw [← ha1_eq_v]; exact Reachable.step false Reachable.refl ha1_step
          have hcA0_notA : cA0 ∉ A := by
            intro hcA
            have hc_ne : cA0 ≠ a1 := fun h => hlt.ne (congrArg Fin.val h)
            have hleb := Finset.le_max' (A.erase a1) cA0 (Finset.mem_erase.mpr ⟨hc_ne, hcA⟩)
            exact hcA0_ne_b1 (Fin.ext (le_antisymm hleb hle))
          cases hst : nodesStepLt P.nodes cA0 with
          | branch var next =>
            exact hcA0_notA (Finset.mem_filter.mpr
              ⟨(mem_queryNodes_iff P.nodes).mpr ⟨var, next, hst⟩, hr_cA0⟩)
          | sink bv =>
            obtain ⟨j0, hj0⟩ := hSne'
            have hjne : j0 ≠ j1 := (Finset.mem_erase.mp hj0).1
            have hjS : j0 ∈ S := (Finset.mem_erase.mp hj0).2
            let w0 : BitString (3 * n) := fun _ => false
            let w1 : BitString (3 * n) := fun x => decide (x = yIdx j0 ∨ x = zIdx j0)
            have hw1_varA : w1 varA = false := by
              rcases hvarA_eq with rfl | rfl
              · simp [w1, hjne.symm, yIdx_ne_zIdx j1 j0]
              · simp [w1, hjne.symm, (yIdx_ne_zIdx j0 j1).symm]
            have hw0_eval : P.nodes.eval w0 cA0 = false := by
              have h := heval w0
              rw [← ha1_eq_v, eval_eq_nodesStepLt, ha1_step] at h
              simpa [w0, cA0] using h
            have hw1_eval : P.nodes.eval w1 cA0 = true := by
              have h := heval w1
              rw [← ha1_eq_v, eval_eq_nodesStepLt, ha1_step] at h
              simp only [hw1_varA] at h
              rw [h]
              exact decide_eq_true ⟨j0, hjS, by simp [w1], by simp [w1]⟩
            have hconst0 : P.nodes.eval w0 cA0 = bv := by rw [eval_eq_nodesStepLt, hst]
            have hconst1 : P.nodes.eval w1 cA0 = bv := by rw [eval_eq_nodesStepLt, hst]
            rw [hw0_eval] at hconst0
            rw [hw1_eval] at hconst1
            rw [← hconst0] at hconst1
            cases hconst1
        have hcA0_sub : ∀ var ∈ SubVars P.nodes cA0, pairsOf n (S.erase j1) var := by
          intro var hvar
          have hr_cA0 : Reachable P.nodes v cA0 := by
            rw [← ha1_eq_v]; exact Reachable.step false Reachable.refl ha1_step
          have hvar_v : var ∈ SubVars P.nodes v := subVars_mono hr_cA0 hvar
          obtain ⟨j, hjS, hjp⟩ := hsub var hvar_v
          refine ⟨j, Finset.mem_erase.mpr ⟨?_, hjS⟩, hjp⟩
          rintro rfl
          obtain ⟨u, hur, hqu⟩ := mem_subVars.mp hvar
          have hult : u.1 < b1.1 := Nat.lt_of_le_of_lt (reachable_le hur) hcA0_lt_b1
          rcases (hpair_eq var).mpr hjp with rfl | rfl
          · have : u = a1 := hoa u a1 var hqu ⟨nextA, ha1_step⟩; omega
          · have : u = b1 := hoa u b1 var hqu ⟨nextB, hb1_step⟩; omega
        have hcA0_eval : ∀ w,
            P.nodes.eval w cA0 = decide (∃ j ∈ S.erase j1, w (yIdx j) = true ∧
              w (zIdx j) = true) := by
          intro w
          let w' := Function.update w varA false
          have hagree : ∀ var ∈ SubVars P.nodes cA0, w var = w' var := by
            intro var hvar
            have hneA : var ≠ varA := by
              rintro rfl
              obtain ⟨u, hur, hqu⟩ := mem_subVars.mp hvar
              have : u = a1 := hoa u a1 var hqu ⟨nextA, ha1_step⟩
              have hle := reachable_le hur
              omega
            exact (Function.update_of_ne hneA (v := false) w).symm
          have heq_sub : P.nodes.eval w cA0 = P.nodes.eval w' cA0 :=
            eval_eq_of_eq_on_subVars P.nodes cA0 hagree
          have hstep_w' : P.nodes.eval w' v = P.nodes.eval w' cA0 := by
            rw [← ha1_eq_v, eval_eq_nodesStepLt, ha1_step]
            simp [w', cA0]
          rw [heq_sub, ← hstep_w', heval]
          congr 1
          apply propext
          constructor
          · rintro ⟨j, hjS, hy, hz⟩
            by_cases hji : j = j1
            · subst hji
              have hwfA : w' varA = false := by simp [w']
              rcases hpair_at with ⟨hqa, _⟩ | ⟨hqa, _⟩
              · have : varA = yIdx j := query_eq_of_queriesAt ⟨nextA, ha1_step⟩ hqa
                rw [this] at hwfA; simp [hwfA] at hy
              · have : varA = zIdx j := query_eq_of_queriesAt ⟨nextA, ha1_step⟩ hqa
                rw [this] at hwfA; simp [hwfA] at hz
            · have hne1 : yIdx j ≠ varA := fun h => by
                rcases (hpair_eq _).mp (Or.inl h) with h2 | h2
                · exact hji (yIdx_inj.mp h2)
                · exact yIdx_ne_zIdx j j1 h2
              have hne2 : zIdx j ≠ varA := fun h => by
                rcases (hpair_eq _).mp (Or.inl h) with h2 | h2
                · exact (yIdx_ne_zIdx j1 j).symm h2
                · exact hji (zIdx_inj.mp h2)
              have hy' : w (yIdx j) = true := by
                simpa [w', Function.update_of_ne hne1] using hy
              have hz' : w (zIdx j) = true := by
                simpa [w', Function.update_of_ne hne2] using hz
              exact ⟨j, Finset.mem_erase.mpr ⟨hji, hjS⟩, hy', hz'⟩
          · rintro ⟨j, hjEr, hy, hz⟩
            have hji : j ≠ j1 := (Finset.mem_erase.mp hjEr).1
            have hne1 : yIdx j ≠ varA := fun h => by
              rcases (hpair_eq _).mp (Or.inl h) with h2 | h2
              · exact hji (yIdx_inj.mp h2)
              · exact yIdx_ne_zIdx j j1 h2
            have hne2 : zIdx j ≠ varA := fun h => by
              rcases (hpair_eq _).mp (Or.inl h) with h2 | h2
              · exact (yIdx_ne_zIdx j1 j).symm h2
              · exact hji (zIdx_inj.mp h2)
            exact ⟨j, (Finset.mem_erase.mp hjEr).2,
              by simpa [w', Function.update_of_ne hne1] using hy,
              by simpa [w', Function.update_of_ne hne2] using hz⟩
        have hcA0_eq_cB0 : cA0 = cB0 := by
          obtain ⟨j0, hj0⟩ := hSne'
          have hr_va1 : Reachable P.nodes v b1 := by
            have hr1 : Reachable P.nodes a1 b1 := by
              rw [← hnextA_true]
              exact Reachable.step true Reachable.refl ha1_step
            rwa [ha1_eq_v] at hr1
          have hsubB : A \ {a1, b1} = (queryNodes P.nodes).filter fun u =>
              Reachable P.nodes cB0 u := by
            ext u; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton, A]; constructor
            · rintro ⟨⟨huq, hur⟩, hne⟩
              refine ⟨huq, ?_⟩
              obtain ⟨var, hqu⟩ := (mem_queryNodes_iff P.nodes).mp huq
              have hvar_v : var ∈ SubVars P.nodes v := mem_subVars.mpr ⟨u, hur, hqu⟩
              obtain ⟨j, hjS, hjp⟩ := hsub var hvar_v
              have hjne : j ≠ j1 := by
                rintro rfl
                rcases (hpair_eq var).mpr hjp with rfl | rfl
                · exact hne (Or.inl (hoa u a1 var hqu ⟨nextA, ha1_step⟩))
                · exact hne (Or.inr (hoa u b1 var hqu ⟨nextB, hb1_step⟩))
              have hjEr : j ∈ S.erase j1 := Finset.mem_erase.mpr ⟨hjne, hjS⟩
              have hess : EssentialAt (fun w => P.nodes.eval w cB0) var := by
                rcases hjp with rfl | rfl
                · exact (pair_essential hcB0_eval hjEr).1
                · exact (pair_essential hcB0_eval hjEr).2
              obtain ⟨u', hu'r, hu'q⟩ := mem_subVars.mp (mem_subVars_of_essentialAt hess)
              rwa [hoa u u' var hqu hu'q]
            · rintro ⟨huq, hur⟩
              refine ⟨⟨huq, reachable_trans hr_va1
                (reachable_trans (Reachable.step false Reachable.refl hb1_step) hur)⟩, ?_⟩
              have hle := reachable_le hur
              have hlt : cB0.1 < b1.1 := (nextB false).isLt
              rintro (rfl | rfl) <;> omega
          have hsubA : A \ {a1, b1} = (queryNodes P.nodes).filter fun u =>
              Reachable P.nodes cA0 u := by
            ext u; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton, A]; constructor
            · rintro ⟨⟨huq, hur⟩, hne⟩
              refine ⟨huq, ?_⟩
              obtain ⟨var, hqu⟩ := (mem_queryNodes_iff P.nodes).mp huq
              have hvar_v : var ∈ SubVars P.nodes v := mem_subVars.mpr ⟨u, hur, hqu⟩
              obtain ⟨j, hjS, hjp⟩ := hsub var hvar_v
              have hjne : j ≠ j1 := by
                rintro rfl
                rcases (hpair_eq var).mpr hjp with rfl | rfl
                · exact hne (Or.inl (hoa u a1 var hqu ⟨nextA, ha1_step⟩))
                · exact hne (Or.inr (hoa u b1 var hqu ⟨nextB, hb1_step⟩))
              have hjEr : j ∈ S.erase j1 := Finset.mem_erase.mpr ⟨hjne, hjS⟩
              have hess : EssentialAt (fun w => P.nodes.eval w cA0) var := by
                rcases hjp with rfl | rfl
                · exact (pair_essential hcA0_eval hjEr).1
                · exact (pair_essential hcA0_eval hjEr).2
              obtain ⟨u', hu'r, hu'q⟩ := mem_subVars.mp (mem_subVars_of_essentialAt hess)
              rwa [hoa u u' var hqu hu'q]
            · rintro ⟨huq, hur⟩
              have hr_vcA0 : Reachable P.nodes v cA0 := by
                rw [← ha1_eq_v]; exact Reachable.step false Reachable.refl ha1_step
              refine ⟨⟨huq, reachable_trans hr_vcA0 hur⟩, ?_⟩
              have hle := reachable_le hur
              rintro (rfl | rfl) <;> omega
          have hcB0_q : cB0 ∈ (queryNodes P.nodes).filter fun u => Reachable P.nodes cB0 u := by
            refine Finset.mem_filter.mpr ⟨(mem_queryNodes_iff P.nodes).mpr ?_, Reachable.refl⟩
            cases hst : nodesStepLt P.nodes cB0 with
            | branch var next => exact ⟨var, next, hst⟩
            | sink bv =>
              exfalso
              obtain ⟨w0, w1, _, hne⟩ := (pair_essential hcB0_eval hj0).1
              apply hne
              change P.nodes.eval w0 cB0 = P.nodes.eval w1 cB0
              rw [eval_eq_nodesStepLt, hst, eval_eq_nodesStepLt, hst]
          have hcA0_q : cA0 ∈ (queryNodes P.nodes).filter fun u => Reachable P.nodes cA0 u := by
            refine Finset.mem_filter.mpr ⟨(mem_queryNodes_iff P.nodes).mpr ?_, Reachable.refl⟩
            cases hst : nodesStepLt P.nodes cA0 with
            | branch var next => exact ⟨var, next, hst⟩
            | sink bv =>
              exfalso
              obtain ⟨w0, w1, _, hne⟩ := (pair_essential hcA0_eval hj0).1
              apply hne
              change P.nodes.eval w0 cA0 = P.nodes.eval w1 cA0
              rw [eval_eq_nodesStepLt, hst, eval_eq_nodesStepLt, hst]
          have hcA0_in_B : cA0 ∈ (queryNodes P.nodes).filter fun u => Reachable P.nodes cB0 u := by
            rw [← hsubB, hsubA]; exact hcA0_q
          have hcB0_in_A : cB0 ∈ (queryNodes P.nodes).filter fun u => Reachable P.nodes cA0 u := by
            rw [← hsubA, hsubB]; exact hcB0_q
          exact Fin.ext (le_antisymm
            (reachable_le (Finset.mem_filter.mp hcA0_in_B).2)
            (reachable_le (Finset.mem_filter.mp hcB0_in_A).2))
        obtain ⟨blocks', hnodup', hmem', hspec'⟩ :=
          ih (S.erase j1).card hlt_k (S.erase j1) rfl cB0 hcB0_sub hcB0_eval
        cases blocks' with
        | nil =>
          exfalso
          obtain ⟨j0, hj0⟩ := hSne'
          have : j0 ∈ ([] : List (Fin n × Fin P.size × Fin P.size)).map Prod.fst :=
            (hmem' j0).mpr hj0
          simp at this
        | cons hd tl =>
          obtain ⟨ha0', hblocks'⟩ := hspec'
          refine ⟨(j1, a1, b1) :: hd :: tl, ?_, fun i => ?_, ha1_eq_v, ?_⟩
          · refine List.nodup_cons.mpr ⟨?_, hnodup'⟩
            intro hi_in
            exact (Finset.mem_erase.mp ((hmem' j1).mp hi_in)).1 rfl
          · simp only [List.map_cons, List.mem_cons]
            constructor
            · rintro (rfl | hi)
              · exact hj1
              · exact (Finset.mem_erase.mp ((hmem' i).mp (by simpa using hi))).2
            · intro hiS
              by_cases hij1 : i = j1
              · exact .inl hij1
              · exact .inr (by simpa using (hmem' i).mpr (Finset.mem_erase.mpr ⟨hij1, hiS⟩))
          · intro idx hidx
            cases idx with
            | zero =>
              dsimp only
              refine ⟨hb1_lt_a1, hpair_at,
                ⟨varA, nextA, ha1_step, hnextA_true,
                  ⟨by change hd.2.1.1 < b1.1; rw [ha0']; exact (nextB false).isLt,
                    hcA0_eq_cB0.trans ha0'.symm⟩⟩,
                ⟨varB, nextB, hb1_step, hcB1_eval, ha0'.symm⟩⟩
            | succ idx' =>
              have hidx'' : idx' < (hd :: tl).length := Nat.succ_lt_succ_iff.mp hidx
              have hb := hblocks' idx' hidx''
              dsimp only at hb ⊢
              simpa [Nat.succ_eq_add_one] using hb

/-- Specialization of **Lemma 13** to `B0 = restrictBP B (fixX n false)`. -/
theorem lemma13_restrictX_false {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) :
    let B0 := restrictBP B (fixX n false)
    ∃ blocks : List (Fin n × Fin B.size × Fin B.size),
      (blocks.map Prod.fst).Nodup ∧
      (∀ i : Fin n, i ∈ blocks.map Prod.fst) ∧
      blocks.length = n ∧
      match blocks with
      | [] => ∀ w, B0.eval w = false
      | (_, a0, _) :: _ =>
        a0 = B0.start ∧
        (∀ idx (hidx : idx < blocks.length),
          let cur := blocks[idx]
          let tail? := if h2 : idx + 1 < blocks.length then some blocks[idx + 1].2.1 else none
          IsYZBlock B0 cur.1 cur.2.1 cur.2.2 tail?) := by
  intro B0
  have hoa0 : IsOnceAppearance B0 := isOnceAppearance_restrictBP B (fixX n false) hoa
  have hsub : ∀ var ∈ SubVars B0.nodes B0.start, pairsOf n Finset.univ var := by
    intro var hvar
    obtain ⟨u, _, hqu⟩ := mem_subVars.mp hvar
    have hfix := (queriesAt_restrictNodes (fixX n false) B.nodes u var hqu).2
    rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp at hfix
    · exact ⟨i, Finset.mem_univ i, .inl rfl⟩
    · exact ⟨i, Finset.mem_univ i, .inr rfl⟩
  have heval : ∀ w,
      B0.nodes.eval w B0.start =
        decide (∃ i ∈ (Finset.univ : Finset (Fin n)), w (yIdx i) = true ∧ w (zIdx i) = true) := by
    intro w
    change B0.eval w = _
    rw [eval_restrictX B false w]
    have hg := gammaPrime_clause1 (unpackY' w) (unpackZ' w)
    have hz : (fun _ : Fin n => false) = zerosVec := rfl
    rw [hz, hf _ _ hg]
    simp only [Finset.mem_univ, true_and]
    exact decide_eq_decide.mpr Iff.rfl
  obtain ⟨blocks, hnodup, hmem, hspec⟩ :=
    lemma13_orAndStructure B0 hoa0 n Finset.univ (Finset.card_fin n) B0.start hsub heval
  have hlen : blocks.length = n := by
    have hset : (blocks.map Prod.fst).toFinset = Finset.univ := by
      ext i; simp [hmem i]
    have hc : (blocks.map Prod.fst).toFinset.card = n := by rw [hset]; simp
    rw [List.toFinset_card_of_nodup hnodup, List.length_map] at hc
    exact hc
  refine ⟨blocks, hnodup, fun i => (hmem i).mpr (Finset.mem_univ i), hlen, ?_⟩
  cases blocks with
  | nil => exact fun w => hspec w
  | cons _ _ => exact hspec

end Lemma13

end

end Papers.lipics_itcs_2025_54
