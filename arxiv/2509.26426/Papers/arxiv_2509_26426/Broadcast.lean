module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Bringolf, Anne-Laure Ehresmann,
   Hovhannes A. Harutyunyan, "A Linear-Time 1.5-Approximation for Broadcasting in k-Cycle
   Graphs", arXiv:2509.26426, https://arxiv.org/abs/2509.26426. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Classical Telephone Broadcasting on Simple Graphs

Formalizes the classical telephone broadcasting model, broadcast schemes, and vertex/graph
broadcast time (`Definition 1`) from Bringolf, Ehresmann,
and Harutyunyan, *A Linear-Time 1.5-Approximation for Broadcasting in k-Cycle Graphs*
(`arXiv:2509.26426`, Section 1).

## Main definitions

* `Papers.arxiv_2509_26426.informedAt`: the set of informed vertices after `r` rounds.
* `Papers.arxiv_2509_26426.MultiBroadcastScheme`: a valid `t`-round parallel telephone broadcast
  scheme from an initial originator set `V₀` in a simple graph `G`.
* `Papers.arxiv_2509_26426.BroadcastScheme`: a single-originator broadcast scheme (`V₀ = {v}`).
* `Papers.arxiv_2509_26426.RelaxedMultiBroadcastScheme`: variant allowing multiple senders to
  call the same uninformed receiver in one round (proved equivalent in duration).
* `Papers.arxiv_2509_26426.broadcastTime`: minimum broadcast time `b(v, G)`.
* `Papers.arxiv_2509_26426.graphBroadcastTime`: graph broadcast time `b(G) = max_{v} b(v, G)`.

## Main results

* `Papers.arxiv_2509_26426.MultiBroadcastScheme.ofRelaxed`: pruning duplicate receivers yields
  a matching broadcast scheme of identical duration and informed-vertex trajectory.
* `Papers.arxiv_2509_26426.BroadcastScheme.ofBirth`: parent/birth-time builder for schemes.
* `Papers.arxiv_2509_26426.exists_broadcastScheme_of_connected`: every finite connected graph
  admits a broadcast scheme from any originator.
* `Papers.arxiv_2509_26426.broadcastTime_congr`: graph-isomorphism invariance of `b(v, G)`.
* `Papers.arxiv_2509_26426.dist_le_of_mem_informedAt`: shortest-path distance lower bound.
* `Papers.arxiv_2509_26426.ncard_informedAt_le_two_pow`: exponential growth bound `|V_r| ≤ 2^r`.
-/

public section

namespace Papers.arxiv_2509_26426

/-- The set of informed vertices after `r` time units starting from the initial informed set
`V₀` under a `t`-round call schedule `calls : Fin t → V → Option V`. Round `j : Fin t`
corresponds to time unit `j + 1`, where `calls j u = some w` means sender `u` calls receiver `w`.
For `r ≥ t` the informed set remains constant. -/
def informedAt {V : Type*} {t : ℕ} (V₀ : Set V) (calls : Fin t → V → Option V) : ℕ → Set V
  | 0 => V₀
  | r + 1 =>
      if h : r < t then
        informedAt V₀ calls r ∪ {w | ∃ u, calls ⟨r, h⟩ u = some w}
      else
        informedAt V₀ calls r

@[simp]
theorem informedAt_zero {V : Type*} {t : ℕ} (V₀ : Set V) (calls : Fin t → V → Option V) :
    informedAt V₀ calls 0 = V₀ := by
  rw [informedAt]

/-- Step equation for `informedAt` within the schedule horizon `r < t`. -/
theorem informedAt_succ_of_lt {V : Type*} {t : ℕ} (V₀ : Set V) (calls : Fin t → V → Option V)
    {r : ℕ} (hr : r < t) :
    informedAt V₀ calls (r + 1) =
      informedAt V₀ calls r ∪ {w | ∃ u, calls ⟨r, hr⟩ u = some w} := by
  rw [informedAt, dite_eq_left_of_eq_true (eq_true hr)]

/-- Step equation for `informedAt` past the schedule horizon `t ≤ r`. -/
theorem informedAt_succ_of_ge {V : Type*} {t : ℕ} (V₀ : Set V) (calls : Fin t → V → Option V)
    {r : ℕ} (hr : t ≤ r) :
    informedAt V₀ calls (r + 1) = informedAt V₀ calls r := by
  rw [informedAt, dite_eq_right_of_eq_false (eq_false (Nat.not_lt.mpr hr))]

/-- Informed vertex sets grow monotonically with time. -/
theorem informedAt_mono {V : Type*} {t : ℕ} (V₀ : Set V) (calls : Fin t → V → Option V)
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    informedAt V₀ calls r₁ ⊆ informedAt V₀ calls r₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step m _ ih =>
    by_cases hm : m < t
    · rw [informedAt_succ_of_lt V₀ calls hm]
      exact ih.trans Set.subset_union_left
    · rw [informedAt_succ_of_ge V₀ calls (Nat.not_lt.mp hm)]
      exact ih

/-- Every initial originator belongs to `informedAt` at every round. -/
theorem subset_informedAt {V : Type*} {t : ℕ} (V₀ : Set V) (calls : Fin t → V → Option V)
    (r : ℕ) : V₀ ⊆ informedAt V₀ calls r :=
  informedAt_mono V₀ calls (Nat.zero_le r)

/-- A valid `t`-round classical telephone broadcast scheme on an undirected simple graph `G`
starting from the initial originator set `V₀`. In each round `r : Fin t` (time unit `r + 1`),
every informed vertex calls at most one uninformed neighbor, calls are pairwise vertex-disjoint
on receivers (forming a matching), and every vertex is informed by time `t`. -/
@[ext]
structure MultiBroadcastScheme {V : Type*} (G : SimpleGraph V) (V₀ : Set V) (t : ℕ) where
  /-- `calls r u = some w` indicates that sender `u` calls receiver `w` in time unit `r + 1`. -/
  calls : Fin t → V → Option V
  /-- Every call occurs along an edge of `G`. -/
  adj : ∀ (r : Fin t) (u w : V), calls r u = some w → G.Adj u w
  /-- Only vertices already informed before time unit `r + 1` may place a call in round `r`. -/
  sender_informed : ∀ (r : Fin t) (u w : V), calls r u = some w →
    u ∈ informedAt V₀ calls r.val
  /-- Only vertices uninformed before time unit `r + 1` may receive a call in round `r`. -/
  receiver_uninformed : ∀ (r : Fin t) (u w : V), calls r u = some w →
    w ∉ informedAt V₀ calls r.val
  /-- Distinct senders do not call the same receiver in the same time unit. -/
  receiver_unique : ∀ (r : Fin t) (u₁ u₂ w : V),
    calls r u₁ = some w → calls r u₂ = some w → u₁ = u₂
  /-- All vertices of `G` are informed after `t` time units. -/
  complete : ∀ x : V, x ∈ informedAt V₀ calls t

/-- A classical single-originator telephone broadcast scheme on `G` from originator `v`
completing in `t` time units (`Section 1`, `arXiv:2509.26426`). -/
public abbrev BroadcastScheme {V : Type*} (G : SimpleGraph V) (v : V) (t : ℕ) :=
  MultiBroadcastScheme G {v} t

/-- Relaxed telephone broadcast scheme permitting multiple informed senders to call the same
uninformed receiver in the same round. Proved equivalent in duration to `MultiBroadcastScheme`
by `MultiBroadcastScheme.ofRelaxed`. -/
@[ext]
structure RelaxedMultiBroadcastScheme {V : Type*} (G : SimpleGraph V) (V₀ : Set V) (t : ℕ) where
  /-- `calls r u = some w` indicates that sender `u` calls receiver `w` in time unit `r + 1`. -/
  calls : Fin t → V → Option V
  /-- Every call occurs along an edge of `G`. -/
  adj : ∀ (r : Fin t) (u w : V), calls r u = some w → G.Adj u w
  /-- Only vertices already informed before time unit `r + 1` may place a call in round `r`. -/
  sender_informed : ∀ (r : Fin t) (u w : V), calls r u = some w →
    u ∈ informedAt V₀ calls r.val
  /-- Only vertices uninformed before time unit `r + 1` may receive a call in round `r`. -/
  receiver_uninformed : ∀ (r : Fin t) (u w : V), calls r u = some w →
    w ∉ informedAt V₀ calls r.val
  /-- All vertices of `G` are informed after `t` time units. -/
  complete : ∀ x : V, x ∈ informedAt V₀ calls t

/-- Any relaxed broadcast scheme (without receiver uniqueness) prunes to a matching
`MultiBroadcastScheme` with the exact same duration `t` and identical informed-vertex sets at
every round. -/
noncomputable def MultiBroadcastScheme.ofRelaxed {V : Type*} {G : SimpleGraph V} {V₀ : Set V}
    {t : ℕ} (S : RelaxedMultiBroadcastScheme G V₀ t) : MultiBroadcastScheme G V₀ t := by
  classical
  let calls' : Fin t → V → Option V := fun r u ↦
    match h : S.calls r u with
    | none => none
    | some w =>
      if u = (⟨u, h⟩ : ∃ u', S.calls r u' = some w).choose then some w else none
  have hcalls'_eq : ∀ r w, (∃ u, calls' r u = some w) ↔ (∃ u, S.calls r u = some w) := by
    intro r w
    constructor
    · rintro ⟨u, hu⟩
      simp only [calls'] at hu
      split at hu
      · cases hu
      · split at hu
        · rename_i w' hw' _
          simp only [Option.some.injEq] at hu
          exact ⟨u, hu ▸ hw'⟩
        · cases hu
    · intro h
      refine ⟨h.choose, ?_⟩
      simp only [calls']
      have hspec : S.calls r h.choose = some w := h.choose_spec
      split
      · rename_i hnone
        rw [hspec] at hnone
        cases hnone
      · rename_i w' hw'
        have hww' : w' = w := Option.some.inj (hw'.symm.trans hspec)
        subst hww'
        simp only [ite_true]
  have hinf : ∀ r, informedAt V₀ calls' r = informedAt V₀ S.calls r := by
    intro r
    induction r with
    | zero => rfl
    | succ k ih =>
      by_cases hk : k < t
      · rw [informedAt_succ_of_lt V₀ calls' hk, informedAt_succ_of_lt V₀ S.calls hk, ih]
        congr 1
        ext w
        exact hcalls'_eq ⟨k, hk⟩ w
      · rw [informedAt_succ_of_ge V₀ calls' (Nat.not_lt.mp hk),
          informedAt_succ_of_ge V₀ S.calls (Nat.not_lt.mp hk), ih]
  have hsub : ∀ r u w, calls' r u = some w → S.calls r u = some w := by
    intro r u w hu
    simp only [calls'] at hu
    split at hu
    · cases hu
    · split at hu
      · rename_i w' hw' _
        simp only [Option.some.injEq] at hu
        exact hu ▸ hw'
      · cases hu
  refine
    { calls := calls'
      adj := fun r u w hu ↦ S.adj r u w (hsub r u w hu)
      sender_informed := fun r u w hu ↦ by
        rw [hinf]; exact S.sender_informed r u w (hsub r u w hu)
      receiver_uninformed := fun r u w hu ↦ by
        rw [hinf]; exact S.receiver_uninformed r u w (hsub r u w hu)
      receiver_unique := fun r u₁ u₂ w h₁ h₂ ↦ by
        have hp : ∀ u (hu : calls' r u = some w),
            u = (⟨u, hsub r u w hu⟩ : ∃ u', S.calls r u' = some w).choose := by
          intro u hu
          simp only [calls'] at hu
          split at hu
          · cases hu
          · split at hu
            · rename_i w' hw' hEq
              have hww' : w' = w := Option.some.inj hu
              subst hww'
              exact hEq
            · cases hu
        have h₁' := hp u₁ h₁
        have h₂' := hp u₂ h₂
        exact h₁'.trans h₂'.symm
      complete := fun x ↦ by rw [hinf]; exact S.complete x }

/-- Helper: construct a `BroadcastScheme G v t` from an explicit infection-time function
`birth : V → ℕ` and parent map `parent : V → Option V` whose `(parent, birth)` pairs are
injective on non-originators. -/
noncomputable def BroadcastScheme.ofBirth {V : Type*} {G : SimpleGraph V} {v : V} {t : ℕ}
    (birth : V → ℕ) (parent : V → Option V)
    (hbirth_v : birth v = 0)
    (hbirth_le : ∀ x, birth x ≤ t)
    (hparent_spec : ∀ x, x ≠ v →
      ∃ u, parent x = some u ∧ G.Adj u x ∧ birth u < birth x)
    (hsender_inj : ∀ x₁ x₂ u,
      parent x₁ = some u → parent x₂ = some u → birth x₁ = birth x₂ → x₁ = x₂) :
    BroadcastScheme G v t := by
  classical
  let calls : Fin t → V → Option V := fun r u ↦
    if h : ∃ x, parent x = some u ∧ birth x = r.val + 1 then some h.choose else none
  have hcalls_iff : ∀ (r : Fin t) (u x : V),
      calls r u = some x ↔ parent x = some u ∧ birth x = r.val + 1 := by
    intro r u x
    simp only [calls]
    constructor
    · intro h
      split at h
      · rename_i hex
        have hx : hex.choose = x := Option.some.inj h
        exact hx ▸ hex.choose_spec
      · cases h
    · intro hx
      have hex : ∃ y, parent y = some u ∧ birth y = r.val + 1 := ⟨x, hx⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      congr 1
      exact hsender_inj hex.choose x u hex.choose_spec.1 hx.1
        (hex.choose_spec.2.trans hx.2.symm)
  have hbirth_pos : ∀ x, x ≠ v → 0 < birth x := by
    intro x hxv
    obtain ⟨u, _, _, hlt⟩ := hparent_spec x hxv
    omega
  have hinf : ∀ r, r ≤ t → informedAt {v} calls r = {x | birth x ≤ r} := by
    intro r hr
    induction r with
    | zero =>
      ext x
      simp only [informedAt_zero, Set.mem_singleton_iff, Set.mem_ofPred_eq, Nat.le_zero]
      constructor
      · rintro rfl; exact hbirth_v
      · intro hx
        by_contra hxv
        have := hbirth_pos x hxv
        omega
    | succ k ih =>
      have hk : k < t := Nat.lt_of_succ_le hr
      rw [informedAt_succ_of_lt {v} calls hk, ih (Nat.le_of_lt hk)]
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (hle | ⟨u, hu⟩)
        · omega
        · rw [hcalls_iff] at hu
          have hbx := hu.2
          dsimp only at hbx
          omega
      · intro hx
        by_cases hle : birth x ≤ k
        · exact Or.inl hle
        · right
          have heq : birth x = k + 1 := by omega
          have hxv : x ≠ v := by
            intro h
            rw [h, hbirth_v] at heq
            omega
          obtain ⟨u, hpu, _, _⟩ := hparent_spec x hxv
          exact ⟨u, (hcalls_iff ⟨k, hk⟩ u x).mpr ⟨hpu, heq⟩⟩
  refine
    { calls := calls
      adj := fun r u x h ↦ by
        rw [hcalls_iff] at h
        have hxv : x ≠ v := by
          intro hx; rw [hx, hbirth_v] at h; omega
        obtain ⟨u', hpu', hadj, _⟩ := hparent_spec x hxv
        have huu' : u' = u := Option.some.inj (hpu'.symm.trans h.1)
        exact huu' ▸ hadj
      sender_informed := fun r u x h ↦ by
        rw [hcalls_iff] at h
        rw [hinf r.val (Nat.le_of_lt r.isLt)]
        have hxv : x ≠ v := by
          intro hx; rw [hx, hbirth_v] at h; omega
        obtain ⟨u', hpu', _, hlt⟩ := hparent_spec x hxv
        have huu' : u' = u := Option.some.inj (hpu'.symm.trans h.1)
        rw [← huu']
        change birth u' ≤ r.val
        omega
      receiver_uninformed := fun r u x h ↦ by
        rw [hcalls_iff] at h
        rw [hinf r.val (Nat.le_of_lt r.isLt)]
        change ¬birth x ≤ r.val
        omega
      receiver_unique := fun r u₁ u₂ x h₁ h₂ ↦ by
        rw [hcalls_iff] at h₁ h₂
        exact Option.some.inj (h₁.1.symm.trans h₂.1)
      complete := fun x ↦ by
        rw [hinf t le_rfl]
        exact hbirth_le x }

/-- Transport a broadcast scheme along a graph isomorphism `e : G ≃g H`. -/
def BroadcastScheme.mapIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {t : ℕ}
    (e : G ≃g H) (S : BroadcastScheme G v t) : BroadcastScheme H (e v) t := by
  let calls' : Fin t → W → Option W := fun r u ↦ (S.calls r (e.symm u)).map e
  have hinf : ∀ r, informedAt {e v} calls' r = e '' informedAt {v} S.calls r := by
    intro r
    induction r with
    | zero =>
      simp only [informedAt_zero, Set.image_singleton]
    | succ k ih =>
      by_cases hk : k < t
      · rw [informedAt_succ_of_lt {e v} calls' hk, informedAt_succ_of_lt {v} S.calls hk, ih,
          Set.image_union]
        congr 1
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_image, calls', Option.map_eq_some_iff]
        constructor
        · rintro ⟨u, x, hx, rfl⟩
          exact ⟨x, ⟨e.symm u, hx⟩, rfl⟩
        · rintro ⟨x, ⟨u, hu⟩, rfl⟩
          exact ⟨e u, x, by rwa [e.symm_apply_apply], rfl⟩
      · rw [informedAt_succ_of_ge {e v} calls' (Nat.not_lt.mp hk),
          informedAt_succ_of_ge {v} S.calls (Nat.not_lt.mp hk), ih]
  refine
    { calls := calls'
      adj := fun r u w h ↦ by
        simp only [calls', Option.map_eq_some_iff] at h
        obtain ⟨x, hx, rfl⟩ := h
        have hadj := e.map_rel_iff.mpr (S.adj r (e.symm u) x hx)
        rwa [e.apply_symm_apply] at hadj
      sender_informed := fun r u w h ↦ by
        simp only [calls', Option.map_eq_some_iff] at h
        obtain ⟨x, hx, rfl⟩ := h
        rw [hinf]
        exact ⟨e.symm u, S.sender_informed r (e.symm u) x hx, e.apply_symm_apply u⟩
      receiver_uninformed := fun r u w h ↦ by
        simp only [calls', Option.map_eq_some_iff] at h
        obtain ⟨x, hx, rfl⟩ := h
        rw [hinf]
        rintro ⟨y, hy, hyx⟩
        have heq : y = x := e.injective hyx
        exact S.receiver_uninformed r (e.symm u) x hx (heq ▸ hy)
      receiver_unique := fun r u₁ u₂ w h₁ h₂ ↦ by
        simp only [calls', Option.map_eq_some_iff] at h₁ h₂
        obtain ⟨x₁, hx₁, rfl⟩ := h₁
        obtain ⟨x₂, hx₂, heq⟩ := h₂
        have hx : x₁ = x₂ := e.injective heq.symm
        subst hx
        have hsymm := S.receiver_unique r (e.symm u₁) (e.symm u₂) x₁ hx₁ hx₂
        exact e.symm.injective hsymm
      complete := fun y ↦ by
        rw [hinf]
        exact ⟨e.symm y, S.complete (e.symm y), e.apply_symm_apply y⟩ }

/-- Call-level action of `BroadcastScheme.mapIso`. -/
theorem BroadcastScheme.mapIso_calls {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {t : ℕ} (e : G ≃g H) (S : BroadcastScheme G v t) (r : Fin t) (u : W) :
    (S.mapIso e).calls r u = (S.calls r (e.symm u)).map e := by
  rfl

/-- Informed-set image under `BroadcastScheme.mapIso`. -/
theorem BroadcastScheme.mapIso_informedAt {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {t : ℕ} (e : G ≃g H) (S : BroadcastScheme G v t) (r : ℕ) :
    informedAt {e v} (S.mapIso e).calls r = e '' informedAt {v} S.calls r := by
  induction r with
  | zero => simp only [informedAt_zero, Set.image_singleton]
  | succ k ih =>
    by_cases hk : k < t
    · rw [informedAt_succ_of_lt {e v} _ hk, informedAt_succ_of_lt {v} S.calls hk, ih,
        Set.image_union]
      congr 1
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_image, BroadcastScheme.mapIso_calls,
        Option.map_eq_some_iff]
      constructor
      · rintro ⟨u, x, hx, rfl⟩
        exact ⟨x, ⟨e.symm u, hx⟩, rfl⟩
      · rintro ⟨x, ⟨u, hu⟩, rfl⟩
        exact ⟨e u, x, by rwa [e.symm_apply_apply], rfl⟩
    · rw [informedAt_succ_of_ge {e v} _ (Nat.not_lt.mp hk),
        informedAt_succ_of_ge {v} S.calls (Nat.not_lt.mp hk), ih]

/-- Any connected finite graph admits a broadcast scheme from any originator `v`, taking at most
`|V| - 1` rounds (informing one new vertex per round along a cut edge). -/
theorem exists_broadcastScheme_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    ∃ t ≤ Fintype.card V - 1, Nonempty (BroadcastScheme G v t) := by
  classical
  -- Induct on the number of uninformed vertices from a nonempty initial set `V₀`.
  suffices hgen : ∀ (n : ℕ) (V₀ : Finset V), V₀.Nonempty → Fintype.card V - V₀.card = n →
      ∃ t ≤ n, Nonempty (MultiBroadcastScheme G (V₀ : Set V) t) by
    have hcard : ({v} : Finset V).card = 1 := Finset.card_singleton v
    obtain ⟨t, ht, ⟨S⟩⟩ := hgen (Fintype.card V - 1) {v} (Finset.singleton_nonempty v) (by omega)
    exact ⟨t, ht, ⟨by simpa only [Finset.coe_singleton] using S⟩⟩
  intro n
  induction n with
  | zero =>
    intro V₀ _ hcard
    have hall : V₀ = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hle : V₀.card ≤ Fintype.card V := Finset.card_le_univ V₀
      omega
    refine ⟨0, le_rfl, ⟨{
      calls := fun r ↦ Fin.elim0 r
      adj := fun r ↦ Fin.elim0 r
      sender_informed := fun r ↦ Fin.elim0 r
      receiver_uninformed := fun r ↦ Fin.elim0 r
      receiver_unique := fun r ↦ Fin.elim0 r
      complete := fun x ↦ by
        rw [informedAt_zero, hall]
        simp only [Finset.coe_univ, Set.mem_univ] }⟩⟩
  | succ m ih =>
    intro V₀ hne hcard
    have hex_out : ∃ y : V, y ∉ V₀ := by
      by_contra hall
      push Not at hall
      have hV₀ : V₀ = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [hV₀, Finset.card_univ] at hcard
      omega
    obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨y, hy⟩ := hex_out
    have hcut : ∃ u w : V, u ∈ V₀ ∧ w ∉ V₀ ∧ G.Adj u w := by
      obtain ⟨p⟩ := hG v₀ y
      clear hG hcard ih
      induction p with
      | nil => exact absurd hv₀ hy
      | @cons a b c hab p' ihp =>
        by_cases hb : b ∈ V₀
        · exact ihp hb hy
        · exact ⟨a, b, hv₀, hb, hab⟩
    obtain ⟨u, w, hu, hw, hadj⟩ := hcut
    let V₁ : Finset V := insert w V₀
    have hV₁_card : V₁.card = V₀.card + 1 := Finset.card_insert_of_notMem hw
    have hV₁_rem : Fintype.card V - V₁.card = m := by omega
    obtain ⟨t, ht, ⟨S⟩⟩ := ih V₁ (Finset.insert_nonempty w V₀) hV₁_rem
    let calls' : Fin (t + 1) → V → Option V := fun r x ↦
      Fin.cases (if x = u then some w else none) (fun r' ↦ S.calls r' x) r
    have hcalls'_zero : ∀ x, calls' ⟨0, Nat.zero_lt_succ t⟩ x = if x = u then some w else none :=
      fun _ ↦ rfl
    have hinf_one : informedAt (V₀ : Set V) calls' 1 = (V₁ : Set V) := by
      rw [informedAt_succ_of_lt (V₀ : Set V) calls' (Nat.zero_lt_succ t), informedAt_zero]
      ext z
      simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, V₁, Finset.mem_insert,
        hcalls'_zero]
      constructor
      · rintro (hz | ⟨x, hx⟩)
        · exact Or.inr hz
        · split at hx
          · exact Or.inl (Option.some.inj hx).symm
          · cases hx
      · rintro (rfl | hz)
        · exact Or.inr ⟨u, by simp only [ite_true]⟩
        · exact Or.inl hz
    have hinf_shift : ∀ r,
        informedAt (V₀ : Set V) calls' (r + 1) = informedAt (V₁ : Set V) S.calls r := by
      intro r
      induction r with
      | zero => exact hinf_one
      | succ k ihk =>
        by_cases hk : k < t
        · have hk' : k + 1 < t + 1 := Nat.succ_lt_succ hk
          rw [informedAt_succ_of_lt (V₀ : Set V) calls' hk',
            informedAt_succ_of_lt (V₁ : Set V) S.calls hk, ihk]
          congr 1
        · have hk' : t + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.not_lt.mp hk)
          rw [informedAt_succ_of_ge (V₀ : Set V) calls' hk',
            informedAt_succ_of_ge (V₁ : Set V) S.calls (Nat.not_lt.mp hk), ihk]
    refine ⟨t + 1, Nat.succ_le_succ ht, ⟨{
      calls := calls'
      adj := fun r x z h ↦ by
        refine Fin.cases ?_ ?_ r h
        · intro h0
          simp only [calls', Fin.cases_zero] at h0
          split at h0
          · rename_i hxu
            subst hxu
            exact Option.some.inj h0 ▸ hadj
          · cases h0
        · intro r' hr'
          exact S.adj r' x z hr'
      sender_informed := fun r x z h ↦ by
        refine Fin.cases ?_ ?_ r h
        · intro h0
          simp only [calls', Fin.cases_zero] at h0
          split at h0
          · rename_i hxu
            subst hxu
            simpa only [Fin.val_zero, informedAt_zero, Finset.mem_coe] using hu
          · cases h0
        · intro r' hr'
          simpa only [Fin.val_succ, hinf_shift] using S.sender_informed r' x z hr'
      receiver_uninformed := fun r x z h ↦ by
        refine Fin.cases ?_ ?_ r h
        · intro h0
          simp only [calls', Fin.cases_zero] at h0
          split at h0
          · have hzw : w = z := Option.some.inj h0
            subst hzw
            simpa only [Fin.val_zero, informedAt_zero, Finset.mem_coe] using hw
          · cases h0
        · intro r' hr'
          simpa only [Fin.val_succ, hinf_shift] using S.receiver_uninformed r' x z hr'
      receiver_unique := fun r x₁ x₂ z h₁ h₂ ↦ by
        refine Fin.cases ?_ ?_ r h₁ h₂
        · intro ha hb
          simp only [calls', Fin.cases_zero] at ha hb
          split at ha
          · split at hb
            · rename_i h1 h2; exact h1.trans h2.symm
            · cases hb
          · cases ha
        · intro r' ha hb
          exact S.receiver_unique r' x₁ x₂ z ha hb
      complete := fun x ↦ by
        rw [hinf_shift]
        exact S.complete x }⟩⟩

/-- **Definition 1** (`\label{broadcast-time-definition}`, `arXiv:2509.26426`):
the broadcast time `b(v, G)` of a vertex `v` in a graph `G` is the minimum number of time units
required to broadcast in `G` with originator `v`. -/
noncomputable def broadcastTime {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  sInf {t : ℕ | Nonempty (BroadcastScheme G v t)}

/-- **Definition 1** (`\label{broadcast-time-definition}`, `arXiv:2509.26426`):
the broadcast time `b(G)` of a finite graph `G` is `max_{v ∈ V(G)} b(v, G)`. -/
noncomputable def graphBroadcastTime {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (broadcastTime G)

/-- Any valid `t`-round broadcast scheme from `v` gives an upper bound `b(v, G) ≤ t`. -/
theorem broadcastTime_le_of_scheme {V : Type*} {G : SimpleGraph V} {v : V} {t : ℕ}
    (S : BroadcastScheme G v t) : broadcastTime G v ≤ t :=
  Nat.sInf_le ⟨S⟩

/-- Every finite connected graph admits an optimal broadcast scheme achieving `b(v, G)`. -/
theorem exists_broadcastScheme_broadcastTime {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) : Nonempty (BroadcastScheme G v (broadcastTime G v)) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨t, _, ht⟩ := exists_broadcastScheme_of_connected hG v
  exact Nat.sInf_mem (s := {t : ℕ | Nonempty (BroadcastScheme G v t)}) ⟨t, ht⟩

/-- Characterization of lower bounds on `broadcastTime G v` for finite connected graphs. -/
theorem le_broadcastTime_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) (n : ℕ) :
    n ≤ broadcastTime G v ↔ ∀ t, Nonempty (BroadcastScheme G v t) → n ≤ t := by
  constructor
  · intro h t ⟨S⟩
    exact h.trans (broadcastTime_le_of_scheme S)
  · intro h
    exact h (broadcastTime G v) (exists_broadcastScheme_broadcastTime hG v)

/-- Broadcast time is invariant under graph isomorphisms. -/
theorem broadcastTime_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : broadcastTime G v = broadcastTime H (e v) := by
  unfold broadcastTime
  congr 1
  ext t
  constructor
  · rintro ⟨S⟩; exact ⟨S.mapIso e⟩
  · rintro ⟨S⟩
    have h := S.mapIso e.symm
    rw [e.symm_apply_apply] at h
    exact ⟨h⟩

/-- Every vertex broadcast time is bounded above by the graph broadcast time. -/
theorem broadcastTime_le_graphBroadcastTime {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    broadcastTime G v ≤ graphBroadcastTime G :=
  Finset.le_sup (f := broadcastTime G) (Finset.mem_univ v)

/-- On any nonempty finite graph, `graphBroadcastTime G` is attained by some originator vertex. -/
theorem exists_eq_graphBroadcastTime {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, broadcastTime G v = graphBroadcastTime G := by
  obtain ⟨v, _, hv⟩ :=
    Finset.exists_mem_eq_sup (s := Finset.univ) Finset.univ_nonempty (broadcastTime G)
  exact ⟨v, hv.symm⟩

/-- Every vertex informed by round `r` is reachable from `v` at graph distance at most `r`. -/
private theorem reachable_and_dist_le_of_mem_informedAt {V : Type*} {G : SimpleGraph V} {v : V}
    {t : ℕ} (S : BroadcastScheme G v t) :
    ∀ {r : ℕ} {x : V}, x ∈ informedAt {v} S.calls r → G.Reachable v x ∧ G.dist v x ≤ r := by
  intro r
  induction r with
  | zero =>
    intro x hx
    simp only [informedAt_zero, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨SimpleGraph.Reachable.refl _, by simp only [SimpleGraph.dist_self, le_refl]⟩
  | succ k ih =>
    intro x hx
    by_cases hk : k < t
    · rw [informedAt_succ_of_lt {v} S.calls hk] at hx
      rcases hx with hx | ⟨u, hu⟩
      · obtain ⟨hreach, hd⟩ := ih hx
        exact ⟨hreach, hd.trans (Nat.le_succ k)⟩
      · obtain ⟨hreach, hdu⟩ := ih (S.sender_informed ⟨k, hk⟩ u x hu)
        have hadj : G.Adj u x := S.adj ⟨k, hk⟩ u x hu
        have htri : G.dist v x ≤ G.dist v u + G.dist u x :=
          hreach.dist_triangle_left x
        have hdux : G.dist u x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        exact ⟨hreach.trans hadj.reachable, by omega⟩
    · rw [informedAt_succ_of_ge {v} S.calls (Nat.not_lt.mp hk)] at hx
      obtain ⟨hreach, hd⟩ := ih hx
      exact ⟨hreach, hd.trans (Nat.le_succ k)⟩

/-- Every vertex informed by round `r` lies at graph distance at most `r` from the originator. -/
theorem dist_le_of_mem_informedAt {V : Type*} {G : SimpleGraph V} {v : V} {t : ℕ}
    (S : BroadcastScheme G v t) {r : ℕ} {x : V} (hx : x ∈ informedAt {v} S.calls r) :
    G.dist v x ≤ r :=
  (reachable_and_dist_le_of_mem_informedAt S hx).2

/-- The shortest-path distance from `v` to any vertex `x` lower-bounds `b(v, G)` on finite
connected graphs. -/
theorem dist_le_broadcastTime {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (v x : V) : G.dist v x ≤ broadcastTime G v := by
  obtain ⟨S⟩ := exists_broadcastScheme_broadcastTime hG v
  exact dist_le_of_mem_informedAt S (S.complete x)

/-- At each round, the number of informed vertices at most doubles, so `|V_r| ≤ 2 ^ r`. -/
theorem ncard_informedAt_le_two_pow {V : Type*} [Finite V] {G : SimpleGraph V} {v : V} {t : ℕ}
    (S : BroadcastScheme G v t) (r : ℕ) :
    (informedAt {v} S.calls r).ncard ≤ 2 ^ r := by
  classical
  induction r with
  | zero =>
    simp only [informedAt_zero, Set.ncard_singleton, pow_zero, le_refl]
  | succ k ih =>
    by_cases hk : k < t
    · rw [informedAt_succ_of_lt {v} S.calls hk]
      have hnew_sub : {w | ∃ u, S.calls ⟨k, hk⟩ u = some w} ⊆
          (fun u ↦ (S.calls ⟨k, hk⟩ u).getD v) '' informedAt {v} S.calls k := by
        rintro w ⟨u, hu⟩
        refine ⟨u, S.sender_informed ⟨k, hk⟩ u w hu, ?_⟩
        simp only [hu, Option.getD_some]
      have hnew_card : ({w | ∃ u, S.calls ⟨k, hk⟩ u = some w}).ncard ≤
          (informedAt {v} S.calls k).ncard := by
        calc ({w | ∃ u, S.calls ⟨k, hk⟩ u = some w}).ncard
            ≤ ((fun u ↦ (S.calls ⟨k, hk⟩ u).getD v) '' informedAt {v} S.calls k).ncard :=
              Set.ncard_le_ncard hnew_sub (Set.toFinite _)
          _ ≤ (informedAt {v} S.calls k).ncard :=
              Set.ncard_image_le (Set.toFinite _)
      calc (informedAt {v} S.calls k ∪ {w | ∃ u, S.calls ⟨k, hk⟩ u = some w}).ncard
          ≤ (informedAt {v} S.calls k).ncard +
              ({w | ∃ u, S.calls ⟨k, hk⟩ u = some w}).ncard :=
            Set.ncard_union_le _ _
        _ ≤ (informedAt {v} S.calls k).ncard + (informedAt {v} S.calls k).ncard :=
            Nat.add_le_add_left hnew_card _
        _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih ih
        _ = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    · rw [informedAt_succ_of_ge {v} S.calls (Nat.not_lt.mp hk)]
      exact ih.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))

end Papers.arxiv_2509_26426

end
