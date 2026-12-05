module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18584.VertexRanking

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation

/-!
# Boundary Profiles for Vertex-Ranking Dynamic Programming

This module develops the exact boundary-profile algebra for deciding `treedepth G ≤ k` via
bottom-up dynamic programming on a bounded-depth DFS forest (used in `FPT.lean` to prove the FPT
half of Theorem 1, `thm:fpt`, `main.tex:365-373`).

On an induced subgraph `G[U]` with boundary `S : Fin s ↪ V` (`Set.range S ⊆ U`), a `RankingProfile`
tracks:
* the color `col : Fin s → Fin k` of each boundary vertex,
* pairwise reachability `reach r i j` inside `G[U]` using vertices of color `≤ r`,
* internal-witness reachability `hasInt r i` (whether `S i` reaches some vertex `z ∈ U \ range S`
  of color `r` via vertices of color `≤ r`).

We prove exact soundness and completeness for the three DP operations:
* `realizes_base_iff` (leaf / boundary-only subgraph `U = Set.range S`),
* `realizes_forget_iff` (dropping the last boundary vertex `S (Fin.last s)` into the interior),
* `realizes_join_iff` (gluing two subgraphs `U₁, U₂` meeting only on `Set.range S` with no cross
  edges between `U₁ \ range S` and `U₂ \ range S`).

## Main definitions

* `Papers.arxiv_2510_18584.BoundedWalk`, `Papers.arxiv_2510_18584.IsVertexRankingOn`
* `Papers.arxiv_2510_18584.RankingProfile`, `Papers.arxiv_2510_18584.RankingProfile.Realizes`
* `Papers.arxiv_2510_18584.IsBaseProfile`, `Papers.arxiv_2510_18584.IsForgetProfile`,
  `Papers.arxiv_2510_18584.IsJoinProfile`

## Main results

* `Papers.arxiv_2510_18584.realizes_base_iff`
* `Papers.arxiv_2510_18584.realizes_forget_iff`
* `Papers.arxiv_2510_18584.realizes_join_iff`

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph

/-! ### Bounded walks and vertex rankings on vertex subsets -/

/-- `u` and `v` are connected by a walk in `G` staying inside `U` and visiting only vertices of
color at most `r`. -/
def BoundedWalk {V : Type*} (G : SimpleGraph V) (U : Set V) {k : ℕ} (c : V → Fin k)
    (r : Fin k) (u v : V) : Prop :=
  ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ U ∧ c x ≤ r

theorem boundedWalk_iff {V : Type*} {G : SimpleGraph V} {U : Set V} {k : ℕ} {c : V → Fin k}
    {r : Fin k} {u v : V} :
    BoundedWalk G U c r u v ↔ ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ U ∧ c x ≤ r := by rfl

theorem boundedWalk_refl {V : Type*} {G : SimpleGraph V} {U : Set V} {k : ℕ} {c : V → Fin k}
    {r : Fin k} {u : V} (hu : u ∈ U) (hcu : c u ≤ r) : BoundedWalk G U c r u u :=
  ⟨.nil, fun x hx => by rw [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ ⟨hu, hcu⟩⟩

theorem boundedWalk_symm {V : Type*} {G : SimpleGraph V} {U : Set V} {k : ℕ} {c : V → Fin k}
    {r : Fin k} {u v : V} (h : BoundedWalk G U c r u v) : BoundedWalk G U c r v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun x hx => hp x (by simpa using hx)⟩

theorem boundedWalk_trans {V : Type*} {G : SimpleGraph V} {U : Set V} {k : ℕ} {c : V → Fin k}
    {r : Fin k} {u v w : V} (h1 : BoundedWalk G U c r u v) (h2 : BoundedWalk G U c r v w) :
    BoundedWalk G U c r u w := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  refine ⟨p.append q, fun x hx => ?_⟩
  induction p with
  | nil => exact hq x hx
  | @cons a b _ hadj p' ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hp x (by simp)
    · exact ih (fun z hz => hp z (by simp [hz])) q hq hx'

theorem boundedWalk_mono_subset {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Set V} (hsub : U₁ ⊆ U₂)
    {k : ℕ} {c : V → Fin k} {r : Fin k} {u v : V} (h : BoundedWalk G U₁ c r u v) :
    BoundedWalk G U₂ c r u v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun x hx => ⟨hsub (hp x hx).1, (hp x hx).2⟩⟩

theorem boundedWalk_congr_color {V : Type*} {G : SimpleGraph V} {U : Set V} {k : ℕ}
    {c₁ c₂ : V → Fin k} (heq : ∀ x ∈ U, c₁ x = c₂ x) {r : Fin k} {u v : V} :
    BoundedWalk G U c₁ r u v ↔ BoundedWalk G U c₂ r u v := by
  constructor <;> rintro ⟨p, hp⟩ <;> refine ⟨p, fun x hx => ?_⟩
  · have h := hp x hx; exact ⟨h.1, heq x h.1 ▸ h.2⟩
  · have h := hp x hx; exact ⟨h.1, (heq x h.1).symm ▸ h.2⟩

/-- Vertex ranking condition on an induced subset `U ⊆ V`: no two distinct vertices in `U` of the
same color `r` are connected by a `BoundedWalk` in `U` of color at most `r`. -/
def IsVertexRankingOn {V : Type*} (G : SimpleGraph V) (U : Set V) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ U → v ∈ U → u ≠ v → c u = c v → ¬ BoundedWalk G U c (c u) u v

theorem isVertexRankingOn_iff {V : Type*} {G : SimpleGraph V} {U : Set V} {k : ℕ}
    {c : V → Fin k} :
    IsVertexRankingOn G U c ↔
      ∀ ⦃u v : V⦄, u ∈ U → v ∈ U → u ≠ v → c u = c v → ¬ BoundedWalk G U c (c u) u v := by rfl

theorem isVertexRankingOn_univ_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {c : V → Fin k} :
    IsVertexRankingOn G Set.univ c ↔ IsVertexRanking G c := by
  rw [isVertexRankingOn_iff, isVertexRanking_iff]
  constructor
  · intro h u v p huv hceq
    by_contra hno
    push Not at hno
    exact h trivial trivial huv hceq ⟨p, fun x hx => ⟨trivial, hno x hx⟩⟩
  · intro h u v _ _ huv hceq ⟨p, hp⟩
    obtain ⟨w, hw, hlt⟩ := h p huv hceq
    exact not_lt_of_ge (hp w hw).2 hlt

theorem isVertexRankingOn_congr_color {V : Type*} {G : SimpleGraph V} {U : Set V} {k : ℕ}
    {c₁ c₂ : V → Fin k} (heq : ∀ x ∈ U, c₁ x = c₂ x) :
    IsVertexRankingOn G U c₁ ↔ IsVertexRankingOn G U c₂ := by
  simp only [isVertexRankingOn_iff]
  constructor <;> intro h u v hu hv huv hceq hbw
  · have hceq' : c₁ u = c₁ v := by rw [heq u hu, heq v hv]; exact hceq
    have hbw' : BoundedWalk G U c₁ (c₁ u) u v := by
      rw [heq u hu]
      exact (boundedWalk_congr_color heq).mpr hbw
    exact h hu hv huv hceq' hbw'
  · have hceq' : c₂ u = c₂ v := by rw [← heq u hu, ← heq v hv]; exact hceq
    have hbw' : BoundedWalk G U c₂ (c₂ u) u v := by
      rw [← heq u hu]
      exact (boundedWalk_congr_color heq).mp hbw
    exact h hu hv huv hceq' hbw'

theorem isVertexRankingOn_subset {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Set V} (hsub : U₁ ⊆ U₂)
    {k : ℕ} {c : V → Fin k} (h : IsVertexRankingOn G U₂ c) : IsVertexRankingOn G U₁ c :=
  fun _ _ hu hv huv hceq hbw => h (hsub hu) (hsub hv) huv hceq (boundedWalk_mono_subset hsub hbw)

/-! ### Boundary profiles -/

/-- A dynamic-programming profile on a boundary of size `s` with `k` ranking colors. -/
@[ext]
structure RankingProfile (k s : ℕ) where
  /-- Color assigned to each boundary vertex. -/
  col : Fin s → Fin k
  /-- `reach r i j = true` iff boundary vertices `i` and `j` are connected inside the subgraph via
  vertices of color `≤ r`. -/
  reach : Fin k → Fin s → Fin s → Bool
  /-- `hasInt r i = true` iff boundary vertex `i` reaches some internal vertex of color `r` via
  vertices of color `≤ r`. -/
  hasInt : Fin k → Fin s → Bool
  deriving DecidableEq

/-- A profile `p` is realized by a valid vertex ranking `c` on `(G, U, S)`. -/
def RankingProfile.RealizesBy {V : Type*} (G : SimpleGraph V) (U : Set V) {k s : ℕ}
    (S : Fin s ↪ V) (p : RankingProfile k s) (c : V → Fin k) : Prop :=
  IsVertexRankingOn G U c ∧
  (∀ i : Fin s, c (S i) = p.col i) ∧
  (∀ (r : Fin k) (i j : Fin s), p.reach r i j = true ↔ BoundedWalk G U c r (S i) (S j)) ∧
  (∀ (r : Fin k) (i : Fin s), p.hasInt r i = true ↔
    ∃ z ∈ U, z ∉ Set.range S ∧ c z = r ∧ BoundedWalk G U c r (S i) z)

/-- A profile `p` is achievable on `(G, U, S)`. -/
def RankingProfile.Realizes {V : Type*} (G : SimpleGraph V) (U : Set V) {k s : ℕ}
    (S : Fin s ↪ V) (p : RankingProfile k s) : Prop :=
  ∃ c : V → Fin k, p.RealizesBy G U S c

theorem RankingProfile.realizes_iff {V : Type*} {G : SimpleGraph V} {U : Set V} {k s : ℕ}
    {S : Fin s ↪ V} {p : RankingProfile k s} :
    p.Realizes G U S ↔ ∃ c : V → Fin k, p.RealizesBy G U S c := by rfl

theorem RankingProfile.realizesBy_iff {V : Type*} {G : SimpleGraph V} {U : Set V} {k s : ℕ}
    {S : Fin s ↪ V} {p : RankingProfile k s} {c : V → Fin k} :
    p.RealizesBy G U S c ↔
      IsVertexRankingOn G U c ∧
      (∀ i : Fin s, c (S i) = p.col i) ∧
      (∀ (r : Fin k) (i j : Fin s), p.reach r i j = true ↔ BoundedWalk G U c r (S i) (S j)) ∧
      (∀ (r : Fin k) (i : Fin s), p.hasInt r i = true ↔
        ∃ z ∈ U, z ∉ Set.range S ∧ c z = r ∧ BoundedWalk G U c r (S i) z) := by rfl

/-! ### Reflexive-transitive closure of a Boolean relation on `Fin s` -/

/-- Exact transitive closure of a Boolean relation `rel` on `Fin s` (using `Relation.TransGen`
combined with `rel` — note we only want reflexive on vertices where `rel i i = true`). -/
def boolClosure {s : ℕ} (rel : Fin s → Fin s → Bool) (i j : Fin s) : Prop :=
  Relation.TransGen (fun a b => rel a b = true) i j

theorem boolClosure_iff {s : ℕ} {rel : Fin s → Fin s → Bool} {i j : Fin s} :
    boolClosure rel i j ↔ Relation.TransGen (fun a b => rel a b = true) i j := by rfl

theorem boolClosure_of_rel {s : ℕ} {rel : Fin s → Fin s → Bool} {i j : Fin s}
    (h : rel i j = true) : boolClosure rel i j :=
  Relation.TransGen.single h

theorem boolClosure_trans {s : ℕ} {rel : Fin s → Fin s → Bool} {i j l : Fin s}
    (h1 : boolClosure rel i j) (h2 : boolClosure rel j l) : boolClosure rel i l :=
  Relation.TransGen.trans h1 h2

theorem boolClosure_symm {s : ℕ} {rel : Fin s → Fin s → Bool}
    (hsym : ∀ a b, rel a b = true → rel b a = true) {i j : Fin s}
    (h : boolClosure rel i j) : boolClosure rel j i := by
  induction h with
  | single hab => exact Relation.TransGen.single (hsym _ _ hab)
  | tail _ hbc ih => exact Relation.TransGen.trans (Relation.TransGen.single (hsym _ _ hbc)) ih

/-! ### Base profile characterization (`U = Set.range S`) -/

/-- Specification of a valid base profile on the boundary-only subgraph `U = Set.range S`. -/
def IsBaseProfile {V : Type*} (G : SimpleGraph V) {k s : ℕ} (S : Fin s ↪ V)
    (p : RankingProfile k s) : Prop :=
  (∀ (r : Fin k) (i j : Fin s), p.reach r i j = true ↔
    Relation.TransGen (fun a b =>
      p.col a ≤ r ∧ p.col b ≤ r ∧ (a = b ∨ G.Adj (S a) (S b))) i j) ∧
  (∀ (r : Fin k) (i : Fin s), p.hasInt r i = false) ∧
  (∀ (r : Fin k) (i j : Fin s), i ≠ j → p.col i = r → p.col j = r → p.reach r i j = false)

theorem isBaseProfile_iff {V : Type*} {G : SimpleGraph V} {k s : ℕ} {S : Fin s ↪ V}
    {p : RankingProfile k s} :
    IsBaseProfile G S p ↔
      (∀ (r : Fin k) (i j : Fin s), p.reach r i j = true ↔
        Relation.TransGen (fun a b =>
          p.col a ≤ r ∧ p.col b ≤ r ∧ (a = b ∨ G.Adj (S a) (S b))) i j) ∧
      (∀ (r : Fin k) (i : Fin s), p.hasInt r i = false) ∧
      (∀ (r : Fin k) (i j : Fin s), i ≠ j → p.col i = r → p.col j = r → p.reach r i j = false) := by
  rfl

/-- **Base DP soundness and completeness**: on `U = Set.range S`, a profile is realizable if and
only if it satisfies `IsBaseProfile`. -/
theorem realizes_base_iff {V : Type*} (G : SimpleGraph V) {k s : ℕ} (hk : 0 < k)
    (S : Fin s ↪ V) (p : RankingProfile k s) :
    p.Realizes G (Set.range S) S ↔ IsBaseProfile G S p := by
  classical
  have hstep_walk : ∀ (c : V → Fin k) (hc : ∀ i, c (S i) = p.col i) (r : Fin k) (i j : Fin s),
      BoundedWalk G (Set.range S) c r (S i) (S j) ↔
        Relation.TransGen (fun a b =>
          p.col a ≤ r ∧ p.col b ≤ r ∧ (a = b ∨ G.Adj (S a) (S b))) i j := by
    intro c hc r i j
    let rel : Fin s → Fin s → Prop := fun a b =>
      p.col a ≤ r ∧ p.col b ≤ r ∧ (a = b ∨ G.Adj (S a) (S b))
    constructor
    · rintro ⟨w, hw⟩
      have hgen : ∀ {u v : V} (q : G.Walk u v), (∀ x ∈ q.support, x ∈ Set.range S ∧ c x ≤ r) →
          ∀ a b : Fin s, S a = u → S b = v → Relation.TransGen rel a b := by
        intro u v q
        induction q with
        | nil =>
          intro hq a b ha hb
          have hab : a = b := S.injective (ha.trans hb.symm)
          subst hab
          have h1 := (hq (S a) (by rw [ha]; exact Walk.start_mem_support _)).2
          rw [hc a] at h1
          exact Relation.TransGen.single ⟨h1, h1, Or.inl rfl⟩
        | @cons u v w hadj q ih =>
          intro hq a b ha hb
          have hv_mem := hq v (by simp)
          obtain ⟨m, hm⟩ := hv_mem.1
          have h1 := (hq u (by simp)).2
          have h2 := hv_mem.2
          rw [← ha, hc a] at h1
          rw [← hm, hc m] at h2
          have hstep : rel a m := ⟨h1, h2, Or.inr (ha.symm ▸ hm.symm ▸ hadj)⟩
          have htail : Relation.TransGen rel m b :=
            ih (fun x hx => hq x (by simp [hx])) m b hm hb
          exact Relation.TransGen.head hstep htail
      exact hgen w hw i j rfl rfl
    · intro hcl
      induction hcl with
      | single hab =>
        rcases hab with ⟨ha, hb, rfl | hadj⟩
        · exact boundedWalk_refl ⟨_, rfl⟩ (by rw [hc]; exact ha)
        · refine ⟨hadj.toWalk, fun x hx => ?_⟩
          simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨⟨_, rfl⟩, by rw [hc]; exact ha⟩
          · exact ⟨⟨_, rfl⟩, by rw [hc]; exact hb⟩
      | tail _ hbc ih =>
        rcases hbc with ⟨hb, hc', rfl | hadj⟩
        · exact ih
        · refine boundedWalk_trans ih ⟨hadj.toWalk, fun x hx => ?_⟩
          simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨⟨_, rfl⟩, by rw [hc]; exact hb⟩
          · exact ⟨⟨_, rfl⟩, by rw [hc]; exact hc'⟩
  constructor
  · rintro ⟨c, hvr, hcol, hreach, hhas⟩
    refine ⟨?_, ?_, ?_⟩
    · intro r i j
      rw [hreach r i j, hstep_walk c hcol r i j]
    · intro r i
      cases hb : p.hasInt r i
      · rfl
      · obtain ⟨z, hzU, hznot, -, -⟩ := (hhas r i).mp hb
        exact False.elim (hznot hzU)
    · intro r i j hij hi hj
      cases hb : p.reach r i j
      · rfl
      · have hbw := (hreach r i j).mp hb
        have hne : S i ≠ S j := fun h => hij (S.injective h)
        have hceq : c (S i) = c (S j) := by rw [hcol i, hcol j, hi, hj]
        have hbw' : BoundedWalk G (Set.range S) c (c (S i)) (S i) (S j) := by
          rw [hcol i, hi]; exact hbw
        exact False.elim (hvr ⟨i, rfl⟩ ⟨j, rfl⟩ hne hceq hbw')
  · rintro ⟨hreach, hhas, hvalid⟩
    let c : V → Fin k := fun v =>
      if h : ∃ i : Fin s, S i = v then p.col h.choose else ⟨0, hk⟩
    have hcol : ∀ i : Fin s, c (S i) = p.col i := fun i => by
      have hex : ∃ j : Fin s, S j = S i := ⟨i, rfl⟩
      dsimp [c]
      simp only [hex, ↓reduceDIte]
      exact congrArg p.col (S.injective hex.choose_spec)
    refine ⟨c, ?_, hcol, ?_, ?_⟩
    · rw [isVertexRankingOn_iff]
      rintro u v ⟨i, rfl⟩ ⟨j, rfl⟩ huv hceq hbw
      have hij : i ≠ j := fun h => huv (congrArg S h)
      rw [hcol i, hcol j] at hceq
      rw [hcol i] at hbw
      have htr : p.reach (p.col i) i j = true :=
        (hreach (p.col i) i j).mpr ((hstep_walk c hcol (p.col i) i j).mp hbw)
      have hfl := hvalid (p.col i) i j hij rfl hceq.symm
      rw [htr] at hfl; cases hfl
    · intro r i j
      rw [hreach r i j, ← hstep_walk c hcol r i j]
    · intro r i
      rw [hhas r i]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro z hzU hznot; exact False.elim (hznot hzU)

/-! ### Forget profile characterization -/

/-- Specification of forgetting boundary vertex `Fin.last s` from a child profile `pChild` (on
boundary size `s + 1`) to obtain parent profile `pPar` (on boundary size `s`). -/
def IsForgetProfile {k s : ℕ} (pChild : RankingProfile k (s + 1)) (pPar : RankingProfile k s) :
    Prop :=
  (∀ i : Fin s, pPar.col i = pChild.col i.castSucc) ∧
  (∀ (r : Fin k) (i j : Fin s), pPar.reach r i j = pChild.reach r i.castSucc j.castSucc) ∧
  (∀ (r : Fin k) (i : Fin s),
    pPar.hasInt r i =
      (pChild.hasInt r i.castSucc ||
        (decide (pChild.col (Fin.last s) = r) && pChild.reach r i.castSucc (Fin.last s))))

theorem isForgetProfile_iff {k s : ℕ} {pChild : RankingProfile k (s + 1)}
    {pPar : RankingProfile k s} :
    IsForgetProfile pChild pPar ↔
      (∀ i : Fin s, pPar.col i = pChild.col i.castSucc) ∧
      (∀ (r : Fin k) (i j : Fin s), pPar.reach r i j = pChild.reach r i.castSucc j.castSucc) ∧
      (∀ (r : Fin k) (i : Fin s),
        pPar.hasInt r i =
          (pChild.hasInt r i.castSucc ||
            (decide (pChild.col (Fin.last s) = r) && pChild.reach r i.castSucc (Fin.last s)))) := by
  rfl

/-- **Forget DP soundness and completeness**: shrinking boundary `S' : Fin (s + 1) ↪ V` to its
prefix `S := S' ∘ Fin.castSucc` on the same vertex set `U` transforms achievable profiles by
`IsForgetProfile`. -/
theorem realizes_forget_iff {V : Type*} (G : SimpleGraph V) (U : Set V) {k s : ℕ}
    (S' : Fin (s + 1) ↪ V) (hlast : S' (Fin.last s) ∈ U) (pPar : RankingProfile k s) :
    pPar.Realizes G U (Fin.castSuccEmb.trans S') ↔
      ∃ pChild : RankingProfile k (s + 1),
        pChild.Realizes G U S' ∧ IsForgetProfile pChild pPar := by
  classical
  let S : Fin s ↪ V := Fin.castSuccEmb.trans S'
  have hrange_split : ∀ z : V, (z ∉ Set.range S) ↔ (z ∉ Set.range S' ∨ z = S' (Fin.last s)) := by
    intro z
    constructor
    · intro hz
      by_cases h' : z ∈ Set.range S'
      · obtain ⟨j, rfl⟩ := h'
        by_cases hj : j = Fin.last s
        · exact Or.inr (hj ▸ rfl)
        · have hjlt : j.1 < s := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h =>
            hj (Fin.ext h))
          exact False.elim (hz ⟨⟨j.1, hjlt⟩, congrArg S' (Fin.ext rfl)⟩)
      · exact Or.inl h'
    · rintro (h' | rfl)
      · exact fun ⟨i, hi⟩ => h' ⟨i.castSucc, hi⟩
      · rintro ⟨i, hi⟩
        have := S'.injective hi
        exact Fin.castSucc_ne_last i this
  constructor
  · rintro ⟨c, hvr, hcol, hreach, hhas⟩
    let pChild : RankingProfile k (s + 1) :=
      { col := fun i => c (S' i)
        reach := fun r i j =>
          @decide (BoundedWalk G U c r (S' i) (S' j)) (Classical.propDecidable _)
        hasInt := fun r i => @decide
          (∃ z ∈ U, z ∉ Set.range S' ∧ c z = r ∧ BoundedWalk G U c r (S' i) z)
          (Classical.propDecidable _) }
    have hchild_real : pChild.Realizes G U S' := by
      refine ⟨c, hvr, fun _ => rfl, fun r i j => ?_, fun r i => ?_⟩
      · simp [pChild]
      · simp [pChild]
    refine ⟨pChild, hchild_real, ?_, ?_, ?_⟩
    · intro i; exact (hcol i).symm
    · intro r i j
      apply Bool.eq_iff_iff.mpr
      rw [hreach r i j]
      simp [pChild]
    · intro r i
      apply Bool.eq_iff_iff.mpr
      rw [hhas r i]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, pChild]
      constructor
      · rintro ⟨z, hzU, hznot, hcz, hbw⟩
        rcases (hrange_split z).mp hznot with hz' | rfl
        · exact Or.inl ⟨z, hzU, hz', hcz, hbw⟩
        · exact Or.inr ⟨hcz, hbw⟩
      · rintro (⟨z, hzU, hz', hcz, hbw⟩ | ⟨hcz, hbw⟩)
        · exact ⟨z, hzU, (hrange_split z).mpr (Or.inl hz'), hcz, hbw⟩
        · exact ⟨S' (Fin.last s), hlast, (hrange_split _).mpr (Or.inr rfl), hcz, hbw⟩
  · rintro ⟨pChild, ⟨c, hvr, hcol', hreach', hhas'⟩, hfc, hfr, hfh⟩
    refine ⟨c, hvr, ?_, ?_, ?_⟩
    · intro i; rw [hfc i]; exact hcol' i.castSucc
    · intro r i j; rw [hfr r i j]; exact hreach' r i.castSucc j.castSucc
    · intro r i
      rw [hfh r i, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        hhas' r i.castSucc, hreach' r i.castSucc (Fin.last s), ← hcol' (Fin.last s)]
      constructor
      · rintro (⟨z, hzU, hz', hcz, hbw⟩ | ⟨hcz, hbw⟩)
        · exact ⟨z, hzU, (hrange_split z).mpr (Or.inl hz'), hcz, hbw⟩
        · exact ⟨S' (Fin.last s), hlast, (hrange_split _).mpr (Or.inr rfl), hcz, hbw⟩
      · rintro ⟨z, hzU, hznot, hcz, hbw⟩
        rcases (hrange_split z).mp hznot with hz' | rfl
        · exact Or.inl ⟨z, hzU, hz', hcz, hbw⟩
        · exact Or.inr ⟨hcz, hbw⟩

/-! ### Join profile characterization (`U₁ ∩ U₂ = Set.range S`, no cross edges) -/

/-- Specification of merging two boundary profiles `p₁, p₂` on a common separator `S` into `pOut`.
-/
def IsJoinProfile {k s : ℕ} (p₁ p₂ pOut : RankingProfile k s) : Prop :=
  (∀ i : Fin s, p₁.col i = p₂.col i ∧ pOut.col i = p₁.col i) ∧
  (∀ (r : Fin k) (i j : Fin s),
    pOut.reach r i j = true ↔
      boolClosure (fun a b => p₁.reach r a b || p₂.reach r a b) i j) ∧
  (∀ (r : Fin k) (i : Fin s),
    pOut.hasInt r i = true ↔
      ∃ j : Fin s, pOut.reach r i j = true ∧
        (p₁.hasInt r j = true ∨ p₂.hasInt r j = true)) ∧
  (∀ (r : Fin k) (i j : Fin s), pOut.reach r i j = true →
    (i ≠ j → p₁.col i = r → p₁.col j ≠ r) ∧
    (p₁.col i = r → p₁.hasInt r j = false) ∧
    (p₁.col i = r → p₂.hasInt r j = false) ∧
    (p₁.hasInt r i = true → p₂.hasInt r j = false) ∧
    (p₁.hasInt r i = true → p₁.hasInt r j = true → p₁.reach r i j = true) ∧
    (p₂.hasInt r i = true → p₂.hasInt r j = true → p₂.reach r i j = true))

theorem isJoinProfile_iff {k s : ℕ} {p₁ p₂ pOut : RankingProfile k s} :
    IsJoinProfile p₁ p₂ pOut ↔
      (∀ i : Fin s, p₁.col i = p₂.col i ∧ pOut.col i = p₁.col i) ∧
      (∀ (r : Fin k) (i j : Fin s),
        pOut.reach r i j = true ↔
          boolClosure (fun a b => p₁.reach r a b || p₂.reach r a b) i j) ∧
      (∀ (r : Fin k) (i : Fin s),
        pOut.hasInt r i = true ↔
          ∃ j : Fin s, pOut.reach r i j = true ∧
            (p₁.hasInt r j = true ∨ p₂.hasInt r j = true)) ∧
      (∀ (r : Fin k) (i j : Fin s), pOut.reach r i j = true →
        (i ≠ j → p₁.col i = r → p₁.col j ≠ r) ∧
        (p₁.col i = r → p₁.hasInt r j = false) ∧
        (p₁.col i = r → p₂.hasInt r j = false) ∧
        (p₁.hasInt r i = true → p₂.hasInt r j = false) ∧
        (p₁.hasInt r i = true → p₁.hasInt r j = true → p₁.reach r i j = true) ∧
        (p₂.hasInt r i = true → p₂.hasInt r j = true → p₂.reach r i j = true)) := by rfl

/-- Given a walk `q : G.Walk u y` starting at `u ∈ Side \ range S` that visits at least one vertex
of `Set.range S`, split `q` at its first entry `S m ∈ Set.range S` into `q1 : G.Walk u (S m)`
staying entirely in `Side` and `q2 : G.Walk (S m) y`. -/
private theorem split_first_boundary_side {V : Type*} {G : SimpleGraph V}
    {Side Other : Set V} {k s : ℕ} {S : Fin s ↪ V}
    (hSSide : Set.range S ⊆ Side)
    (hnc : ∀ x y, x ∈ Side → x ∉ Set.range S → y ∈ Other → y ∉ Set.range S → ¬ G.Adj x y)
    {c : V → Fin k} {r : Fin k} {u y : V} (q : G.Walk u y)
    (huSide : u ∈ Side) (huS : u ∉ Set.range S)
    (hq : ∀ x ∈ q.support, x ∈ Side ∪ Other ∧ c x ≤ r)
    (hhit : ∃ x ∈ q.support, x ∈ Set.range S) :
    ∃ (m : Fin s) (q1 : G.Walk u (S m)) (q2 : G.Walk (S m) y),
      q1.length + q2.length = q.length ∧
      (∀ x ∈ q1.support, x ∈ Side ∧ c x ≤ r) ∧
      (∀ x ∈ q2.support, x ∈ Side ∪ Other ∧ c x ≤ r) := by
  induction q with
  | nil =>
    obtain ⟨x, hx, hxS⟩ := hhit
    rw [Walk.support_nil, List.mem_singleton] at hx
    exact False.elim (huS (hx ▸ hxS))
  | @cons u w _ hadj_uw q'' ihq =>
    by_cases hwS : w ∈ Set.range S
    · obtain ⟨m, hm⟩ := hwS
      subst hm
      refine ⟨m, hadj_uw.toWalk, q'', by simp; omega, ?_, fun x hx => hq x (by simp [hx])⟩
      intro x hx
      simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨huSide, (hq x (by simp)).2⟩
      · exact ⟨hSSide ⟨m, rfl⟩, (hq (S m) (by simp)).2⟩
    · have hwSide : w ∈ Side := by
        rcases (hq w (by simp)).1 with h1 | h2
        · exact h1
        · exact False.elim (hnc u w huSide huS h2 hwS hadj_uw)
      have hhit'' : ∃ x ∈ q''.support, x ∈ Set.range S := by
        obtain ⟨x, hx, hxS⟩ := hhit
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact False.elim (huS hxS)
        · exact ⟨x, hx', hxS⟩
      obtain ⟨m, q1, q2, hlen_eq, hq1, hq2⟩ :=
        ihq hwSide hwS (fun x hx => hq x (by simp [hx])) hhit''
      refine ⟨m, .cons hadj_uw q1, q2, by simp; omega, ?_, hq2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨huSide, (hq x (by simp)).2⟩
      · exact hq1 x hx'

/-- A walk starting in `Side` that never enters `Set.range S` stays entirely inside `Side`. -/
private theorem walk_stay_side_no_boundary {V : Type*} {G : SimpleGraph V}
    {Side Other : Set V} {s : ℕ} {S : Fin s ↪ V}
    (hnc : ∀ x y, x ∈ Side → x ∉ Set.range S → y ∈ Other → y ∉ Set.range S → ¬ G.Adj x y)
    {u y : V} (q : G.Walk u y) (huSide : u ∈ Side)
    (hq_union : ∀ x ∈ q.support, x ∈ Side ∪ Other)
    (hq_out : ∀ x ∈ q.support, x ∉ Set.range S) :
    ∀ x ∈ q.support, x ∈ Side := by
  induction q with
  | nil =>
    intro x hx
    rw [Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ huSide
  | @cons u w _ hadj_uw q'' ihq =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact huSide
    · have hwSide : w ∈ Side := by
        rcases hq_union w (by simp) with h1 | h2
        · exact h1
        · exact False.elim (hnc u w huSide (hq_out u (by simp)) h2 (hq_out w (by simp)) hadj_uw)
      exact ihq hwSide (fun z hz => hq_union z (by simp [hz]))
        (fun z hz => hq_out z (by simp [hz])) x hx'

/-- Decomposition of a walk in `U₁ ∪ U₂` (with no edges between `U₁ \ range S` and `U₂ \ range S`):
if both endpoints lie in `range S`, they are connected by `boolClosure` of `U₁`/`U₂` bounded walks.
-/
private theorem boundedWalk_union_boundary_iff {V : Type*} {G : SimpleGraph V}
    {U₁ U₂ : Set V} {k s : ℕ} {S : Fin s ↪ V}
    (hS₁ : Set.range S ⊆ U₁) (hS₂ : Set.range S ⊆ U₂)
    (hno_cross : ∀ u v, u ∈ U₁ → u ∉ Set.range S → v ∈ U₂ → v ∉ Set.range S → ¬ G.Adj u v)
    {c : V → Fin k} {r : Fin k} {i j : Fin s}
    (r₁ r₂ : Fin s → Fin s → Bool)
    (hr₁ : ∀ a b, r₁ a b = true ↔ BoundedWalk G U₁ c r (S a) (S b))
    (hr₂ : ∀ a b, r₂ a b = true ↔ BoundedWalk G U₂ c r (S a) (S b)) :
    BoundedWalk G (U₁ ∪ U₂) c r (S i) (S j) ↔
      boolClosure (fun a b => r₁ a b || r₂ a b) i j := by
  have hnc2 : ∀ x y, x ∈ U₂ → x ∉ Set.range S → y ∈ U₁ → y ∉ Set.range S → ¬ G.Adj x y :=
    fun x y hx1 hx2 hy1 hy2 hadj' => hno_cross y x hy1 hy2 hx1 hx2 hadj'.symm
  constructor
  · rintro ⟨w, hw⟩
    suffices hgen : ∀ (len : ℕ) {a b : Fin s} (q : G.Walk (S a) (S b)),
        q.length = len → (∀ x ∈ q.support, x ∈ U₁ ∪ U₂ ∧ c x ≤ r) →
        boolClosure (fun x y => r₁ x y || r₂ x y) a b by
      exact hgen w.length w rfl hw
    intro len
    induction len using Nat.strong_induction_on with
    | ind len ih =>
      intro a b q hlen hq
      generalize hu : S a = u at q hlen hq
      generalize hv : S b = v0 at q hlen hq
      cases q with
      | nil =>
        have hab : a = b := S.injective (hu.trans hv.symm)
        subst hab
        have h1 : r₁ a a = true :=
          (hr₁ a a).mpr (boundedWalk_refl (hS₁ ⟨a, rfl⟩) (hq (S a) (by rw [hu]; simp)).2)
        exact boolClosure_of_rel (by simp [h1])
      | @cons _ v _ hadj q' =>
        subst hu hv
        by_cases hvS : v ∈ Set.range S
        · obtain ⟨m, hm⟩ := hvS
          subst hm
          have hbw1 : BoundedWalk G U₁ c r (S a) (S m) := by
            refine ⟨hadj.toWalk, fun x hx => ?_⟩
            simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact ⟨hS₁ ⟨a, rfl⟩, (hq (S a) (by simp)).2⟩
            · exact ⟨hS₁ ⟨m, rfl⟩, (hq (S m) (by simp)).2⟩
          have hr1_am : r₁ a m = true := (hr₁ a m).mpr hbw1
          have hlen' : q'.length < len := by simp only [Walk.length_cons] at hlen; omega
          have hq' : ∀ x ∈ q'.support, x ∈ U₁ ∪ U₂ ∧ c x ≤ r := fun x hx => hq x (by simp [hx])
          exact boolClosure_trans (boolClosure_of_rel (by simp [hr1_am]))
            (ih q'.length hlen' q' rfl hq')
        · have hhit : ∃ x ∈ q'.support, x ∈ Set.range S :=
            ⟨S b, Walk.end_mem_support q', ⟨b, rfl⟩⟩
          rcases (hq v (by simp)).1 with hv1 | hv2
          · obtain ⟨m, q1, q2, hlen_sum, hq1, hq2⟩ := split_first_boundary_side hS₁ hno_cross q'
              hv1 hvS (fun x hx => hq x (by simp [hx])) hhit
            have hr1_am : r₁ a m = true := by
              refine (hr₁ a m).mpr ⟨.cons hadj q1, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨hS₁ ⟨a, rfl⟩, (hq (S a) (by simp)).2⟩
              · exact hq1 x hx'
            have hq2_lt : q2.length < len := by simp only [Walk.length_cons] at hlen; omega
            exact boolClosure_trans (boolClosure_of_rel (by simp [hr1_am]))
              (ih q2.length hq2_lt q2 rfl hq2)
          · obtain ⟨m, q1, q2, hlen_sum, hq1, hq2⟩ := split_first_boundary_side hS₂ hnc2 q'
              hv2 hvS (fun x hx => ⟨(hq x (by simp [hx])).1.symm, (hq x (by simp [hx])).2⟩) hhit
            have hr2_am : r₂ a m = true := by
              refine (hr₂ a m).mpr ⟨.cons hadj q1, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨hS₂ ⟨a, rfl⟩, (hq (S a) (by simp)).2⟩
              · exact hq1 x hx'
            have hq2_lt : q2.length < len := by simp only [Walk.length_cons] at hlen; omega
            exact boolClosure_trans (boolClosure_of_rel (by simp [hr2_am]))
              (ih q2.length hq2_lt q2 rfl fun x hx => ⟨(hq2 x hx).1.symm, (hq2 x hx).2⟩)
  · intro hcl
    induction hcl with
    | single hab =>
      rcases Bool.or_eq_true_iff.mp hab with h1 | h2
      · exact boundedWalk_mono_subset Set.subset_union_left ((hr₁ _ _).mp h1)
      · exact boundedWalk_mono_subset Set.subset_union_right ((hr₂ _ _).mp h2)
    | tail _ hbc ih =>
      rcases Bool.or_eq_true_iff.mp hbc with h1 | h2
      · exact boundedWalk_trans ih
          (boundedWalk_mono_subset Set.subset_union_left ((hr₁ _ _).mp h1))
      · exact boundedWalk_trans ih
          (boundedWalk_mono_subset Set.subset_union_right ((hr₂ _ _).mp h2))

/-- **Join DP soundness and completeness**: combining two vertex sets `U₁, U₂` whose intersection is
the separator `Set.range S` with no edges between `U₁ \ range S` and `U₂ \ range S` transforms
achievable profiles by `IsJoinProfile`. -/
theorem realizes_join_iff {V : Type*} (G : SimpleGraph V) (U₁ U₂ : Set V) {k s : ℕ}
    (S : Fin s ↪ V) (hS₁ : Set.range S ⊆ U₁) (hS₂ : Set.range S ⊆ U₂)
    (hinter : U₁ ∩ U₂ = Set.range S)
    (hno_cross : ∀ u v, u ∈ U₁ → u ∉ Set.range S → v ∈ U₂ → v ∉ Set.range S → ¬ G.Adj u v)
    (pOut : RankingProfile k s) :
    pOut.Realizes G (U₁ ∪ U₂) S ↔
      ∃ (p₁ p₂ : RankingProfile k s),
        p₁.Realizes G U₁ S ∧ p₂.Realizes G U₂ S ∧ IsJoinProfile p₁ p₂ pOut := by
  classical
  have hnc2 : ∀ x y, x ∈ U₂ → x ∉ Set.range S → y ∈ U₁ → y ∉ Set.range S → ¬ G.Adj x y :=
    fun x y hx1 hx2 hy1 hy2 hadj' => hno_cross y x hy1 hy2 hx1 hx2 hadj'.symm
  -- Helper: from any bounded walk in `U₁ ∪ U₂` from `S i` to `z ∉ range S`, extract a boundary
  -- vertex `S m` with bounded walk `(S i) → (S m)` in `U₁ ∪ U₂` and `(S m) → z` in `U₁` or `U₂`.
  have hsplit_to_int : ∀ {c : V → Fin k} {r : Fin k} {i : Fin s} {z : V},
      z ∈ U₁ ∪ U₂ → z ∉ Set.range S → BoundedWalk G (U₁ ∪ U₂) c r (S i) z →
      ∃ m : Fin s, BoundedWalk G (U₁ ∪ U₂) c r (S i) (S m) ∧
        ((z ∈ U₁ ∧ BoundedWalk G U₁ c r (S m) z) ∨ (z ∈ U₂ ∧ BoundedWalk G U₂ c r (S m) z)) := by
    intro c r i z hzU hzS ⟨w, hw⟩
    have hw_rev : ∀ x ∈ w.reverse.support, x ∈ U₁ ∪ U₂ ∧ c x ≤ r := fun x hx =>
      hw x (by simpa [Walk.support_reverse] using hx)
    have hhit : ∃ x ∈ w.reverse.support, x ∈ Set.range S :=
      ⟨S i, Walk.end_mem_support w.reverse, ⟨i, rfl⟩⟩
    rcases hzU with hz1 | hz2
    · obtain ⟨m, q1, q2, _, hq1, hq2⟩ :=
        split_first_boundary_side hS₁ hno_cross w.reverse hz1 hzS hw_rev hhit
      refine ⟨m, ⟨q2.reverse, fun x hx => hq2 x (by simpa [Walk.support_reverse] using hx)⟩,
        Or.inl ⟨hz1, ⟨q1.reverse, fun x hx => hq1 x (by simpa [Walk.support_reverse] using hx)⟩⟩⟩
    · obtain ⟨m, q1, q2, _, hq1, hq2⟩ :=
        split_first_boundary_side hS₂ hnc2 w.reverse hz2 hzS
          (fun x hx => ⟨(hw_rev x hx).1.symm, (hw_rev x hx).2⟩) hhit
      refine ⟨m, ⟨q2.reverse, fun x hx =>
          ⟨(hq2 x (by simpa [Walk.support_reverse] using hx)).1.symm,
            (hq2 x (by simpa [Walk.support_reverse] using hx)).2⟩⟩,
        Or.inr ⟨hz2, ⟨q1.reverse, fun x hx => hq1 x (by simpa [Walk.support_reverse] using hx)⟩⟩⟩
  constructor
  · rintro ⟨c, hvr, hcol, hreach, hhas⟩
    let p₁ : RankingProfile k s :=
      { col := fun i => c (S i)
        reach := fun r i j => @decide (BoundedWalk G U₁ c r (S i) (S j)) (Classical.propDecidable _)
        hasInt := fun r i => @decide
          (∃ z ∈ U₁, z ∉ Set.range S ∧ c z = r ∧ BoundedWalk G U₁ c r (S i) z)
          (Classical.propDecidable _) }
    let p₂ : RankingProfile k s :=
      { col := fun i => c (S i)
        reach := fun r i j => @decide (BoundedWalk G U₂ c r (S i) (S j)) (Classical.propDecidable _)
        hasInt := fun r i => @decide
          (∃ z ∈ U₂, z ∉ Set.range S ∧ c z = r ∧ BoundedWalk G U₂ c r (S i) z)
          (Classical.propDecidable _) }
    have hp₁ : p₁.Realizes G U₁ S := by
      refine ⟨c, ?_, fun _ => rfl, fun _ _ _ => by simp [p₁], fun _ _ => by simp [p₁]⟩
      intro u v hu hv hne hceq ⟨w, hw⟩
      exact hvr (Or.inl hu) (Or.inl hv) hne hceq ⟨w, fun x hx => ⟨Or.inl (hw x hx).1, (hw x hx).2⟩⟩
    have hp₂ : p₂.Realizes G U₂ S := by
      refine ⟨c, ?_, fun _ => rfl, fun _ _ _ => by simp [p₂], fun _ _ => by simp [p₂]⟩
      intro u v hu hv hne hceq ⟨w, hw⟩
      exact hvr (Or.inr hu) (Or.inr hv) hne hceq ⟨w, fun x hx => ⟨Or.inr (hw x hx).1, (hw x hx).2⟩⟩
    refine ⟨p₁, p₂, hp₁, hp₂, ?_, ?_, ?_, ?_⟩
    · intro i; exact ⟨rfl, (hcol i).symm⟩
    · intro r i j
      rw [hreach r i j]
      exact boundedWalk_union_boundary_iff hS₁ hS₂ hno_cross (p₁.reach r) (p₂.reach r)
        (fun a b => by simp [p₁]) (fun a b => by simp [p₂])
    · intro r i
      rw [hhas r i]
      constructor
      · rintro ⟨z, hzU, hzS, hcz, hbw⟩
        obtain ⟨m, hbw_im, ⟨hz1, hbw_mz⟩ | ⟨hz2, hbw_mz⟩⟩ := hsplit_to_int hzU hzS hbw
        · refine ⟨m, (hreach r i m).mpr hbw_im, Or.inl ?_⟩
          simp only [p₁, decide_eq_true_eq]
          exact ⟨z, hz1, hzS, hcz, hbw_mz⟩
        · refine ⟨m, (hreach r i m).mpr hbw_im, Or.inr ?_⟩
          simp only [p₂, decide_eq_true_eq]
          exact ⟨z, hz2, hzS, hcz, hbw_mz⟩
      · rintro ⟨m, hrm, h1 | h2⟩
        · simp only [p₁, decide_eq_true_eq] at h1
          obtain ⟨z, hz1, hzS, hcz, hbw_mz⟩ := h1
          exact ⟨z, Or.inl hz1, hzS, hcz,
            boundedWalk_trans ((hreach r i m).mp hrm)
              (boundedWalk_mono_subset Set.subset_union_left hbw_mz)⟩
        · simp only [p₂, decide_eq_true_eq] at h2
          obtain ⟨z, hz2, hzS, hcz, hbw_mz⟩ := h2
          exact ⟨z, Or.inr hz2, hzS, hcz,
            boundedWalk_trans ((hreach r i m).mp hrm)
              (boundedWalk_mono_subset Set.subset_union_right hbw_mz)⟩
    · intro r i j hrij
      have hbw_ij : BoundedWalk G (U₁ ∪ U₂) c r (S i) (S j) := (hreach r i j).mp hrij
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hij hci hcj
        obtain ⟨w, hw⟩ := hbw_ij
        have hne : S i ≠ S j := fun h => hij (S.injective h)
        exact hvr (Or.inl (hS₁ ⟨i, rfl⟩)) (Or.inl (hS₁ ⟨j, rfl⟩)) hne (hci.trans hcj.symm)
          ⟨w, fun x hx => ⟨(hw x hx).1, by rw [show c (S i) = r from hci]; exact (hw x hx).2⟩⟩
      · intro hci
        by_contra h
        have htrue : p₁.hasInt r j = true := by cases h' : p₁.hasInt r j <;> simp_all
        simp only [p₁, decide_eq_true_eq] at htrue
        obtain ⟨z, hz1, hzS, hcz, hbw_jz⟩ := htrue
        have hne : S i ≠ z := fun heq => hzS ⟨i, heq⟩
        obtain ⟨w, hw⟩ := boundedWalk_trans hbw_ij
          (boundedWalk_mono_subset Set.subset_union_left hbw_jz)
        exact hvr (Or.inl (hS₁ ⟨i, rfl⟩)) (Or.inl hz1) hne (hci.trans hcz.symm)
          ⟨w, fun x hx => ⟨(hw x hx).1, by rw [show c (S i) = r from hci]; exact (hw x hx).2⟩⟩
      · intro hci
        by_contra h
        have htrue : p₂.hasInt r j = true := by cases h' : p₂.hasInt r j <;> simp_all
        simp only [p₂, decide_eq_true_eq] at htrue
        obtain ⟨z, hz2, hzS, hcz, hbw_jz⟩ := htrue
        have hne : S i ≠ z := fun heq => hzS ⟨i, heq⟩
        obtain ⟨w, hw⟩ := boundedWalk_trans hbw_ij
          (boundedWalk_mono_subset Set.subset_union_right hbw_jz)
        exact hvr (Or.inl (hS₁ ⟨i, rfl⟩)) (Or.inr hz2) hne (hci.trans hcz.symm)
          ⟨w, fun x hx => ⟨(hw x hx).1, by rw [show c (S i) = r from hci]; exact (hw x hx).2⟩⟩
      · intro hhi
        by_contra h
        have htrue : p₂.hasInt r j = true := by cases h' : p₂.hasInt r j <;> simp_all
        simp only [p₁, p₂, decide_eq_true_eq] at hhi htrue
        obtain ⟨z₁, hz1, hz1S, hcz1, hbw1⟩ := hhi
        obtain ⟨z₂, hz2, hz2S, hcz2, hbw2⟩ := htrue
        have hne : z₁ ≠ z₂ := fun heq => by
          have : z₁ ∈ U₁ ∩ U₂ := ⟨hz1, heq ▸ hz2⟩
          rw [hinter] at this; exact hz1S this
        obtain ⟨w, hw⟩ := boundedWalk_trans
          (boundedWalk_trans (boundedWalk_mono_subset Set.subset_union_left (boundedWalk_symm hbw1))
            hbw_ij)
          (boundedWalk_mono_subset Set.subset_union_right hbw2)
        exact hvr (Or.inl hz1) (Or.inr hz2) hne (hcz1.trans hcz2.symm)
          ⟨w, fun x hx => ⟨(hw x hx).1, by rw [hcz1]; exact (hw x hx).2⟩⟩
      · intro hhi hhj
        simp only [p₁, decide_eq_true_eq] at hhi hhj ⊢
        obtain ⟨z₁, hz1, _, hcz1, hbw1⟩ := hhi
        obtain ⟨z₂, hz2, _, hcz2, hbw2⟩ := hhj
        have hzeq : z₁ = z₂ := by
          by_contra hne
          obtain ⟨w, hw⟩ := boundedWalk_trans
            (boundedWalk_trans (boundedWalk_mono_subset Set.subset_union_left
              (boundedWalk_symm hbw1)) hbw_ij)
            (boundedWalk_mono_subset Set.subset_union_left hbw2)
          exact hvr (Or.inl hz1) (Or.inl hz2) hne (hcz1.trans hcz2.symm)
            ⟨w, fun x hx => ⟨(hw x hx).1, by rw [hcz1]; exact (hw x hx).2⟩⟩
        subst hzeq
        exact boundedWalk_trans hbw1 (boundedWalk_symm hbw2)
      · intro hhi hhj
        simp only [p₂, decide_eq_true_eq] at hhi hhj ⊢
        obtain ⟨z₁, hz1, _, hcz1, hbw1⟩ := hhi
        obtain ⟨z₂, hz2, _, hcz2, hbw2⟩ := hhj
        have hzeq : z₁ = z₂ := by
          by_contra hne
          obtain ⟨w, hw⟩ := boundedWalk_trans
            (boundedWalk_trans (boundedWalk_mono_subset Set.subset_union_right
              (boundedWalk_symm hbw1)) hbw_ij)
            (boundedWalk_mono_subset Set.subset_union_right hbw2)
          exact hvr (Or.inr hz1) (Or.inr hz2) hne (hcz1.trans hcz2.symm)
            ⟨w, fun x hx => ⟨(hw x hx).1, by rw [hcz1]; exact (hw x hx).2⟩⟩
        subst hzeq
        exact boundedWalk_trans hbw1 (boundedWalk_symm hbw2)
  · rintro ⟨p₁, p₂, ⟨c₁, hvr₁, hcol₁, hreach₁, hhas₁⟩, ⟨c₂, hvr₂, hcol₂, hreach₂, hhas₂⟩,
      hjcol, hjreach, hjhas, hjconf⟩
    let c : V → Fin k := fun x => if x ∈ U₁ then c₁ x else c₂ x
    have hc₁ : ∀ x ∈ U₁, c x = c₁ x := fun x hx => by simp [c, hx]
    have hc₂ : ∀ x ∈ U₂, c x = c₂ x := by
      intro x hx2
      by_cases hx1 : x ∈ U₁
      · have hxS : x ∈ Set.range S := by rw [← hinter]; exact ⟨hx1, hx2⟩
        obtain ⟨i, rfl⟩ := hxS
        rw [hc₁ _ hx1, hcol₁ i, (hjcol i).1, ← hcol₂ i]
      · simp [c, hx1]
    have hbw_eq₁ : ∀ {r x y}, BoundedWalk G U₁ c r x y ↔ BoundedWalk G U₁ c₁ r x y := by
      intro r x y; constructor <;> rintro ⟨w, hw⟩ <;> refine ⟨w, fun z hz => ?_⟩
      · exact ⟨(hw z hz).1, by rw [← hc₁ z (hw z hz).1]; exact (hw z hz).2⟩
      · exact ⟨(hw z hz).1, by rw [hc₁ z (hw z hz).1]; exact (hw z hz).2⟩
    have hbw_eq₂ : ∀ {r x y}, BoundedWalk G U₂ c r x y ↔ BoundedWalk G U₂ c₂ r x y := by
      intro r x y; constructor <;> rintro ⟨w, hw⟩ <;> refine ⟨w, fun z hz => ?_⟩
      · exact ⟨(hw z hz).1, by rw [← hc₂ z (hw z hz).1]; exact (hw z hz).2⟩
      · exact ⟨(hw z hz).1, by rw [hc₂ z (hw z hz).1]; exact (hw z hz).2⟩
    have hreach_out : ∀ r i j,
        pOut.reach r i j = true ↔ BoundedWalk G (U₁ ∪ U₂) c r (S i) (S j) := by
      intro r i j
      rw [hjreach r i j]
      exact (boundedWalk_union_boundary_iff hS₁ hS₂ hno_cross (p₁.reach r) (p₂.reach r)
        (fun a b => (hreach₁ r a b).trans hbw_eq₁.symm)
        (fun a b => (hreach₂ r a b).trans hbw_eq₂.symm)).symm
    have hhas_out : ∀ r i,
        pOut.hasInt r i = true ↔
          ∃ z ∈ U₁ ∪ U₂, z ∉ Set.range S ∧ c z = r ∧ BoundedWalk G (U₁ ∪ U₂) c r (S i) z := by
      intro r i
      rw [hjhas r i]
      constructor
      · rintro ⟨j, hrij, h1 | h2⟩
        · obtain ⟨z, hz1, hzS, hcz, hbw⟩ := (hhas₁ r j).mp h1
          exact ⟨z, Or.inl hz1, hzS, by rw [hc₁ z hz1]; exact hcz,
            boundedWalk_trans ((hreach_out r i j).mp hrij)
              (boundedWalk_mono_subset Set.subset_union_left (hbw_eq₁.mpr hbw))⟩
        · obtain ⟨z, hz2, hzS, hcz, hbw⟩ := (hhas₂ r j).mp h2
          exact ⟨z, Or.inr hz2, hzS, by rw [hc₂ z hz2]; exact hcz,
            boundedWalk_trans ((hreach_out r i j).mp hrij)
              (boundedWalk_mono_subset Set.subset_union_right (hbw_eq₂.mpr hbw))⟩
      · rintro ⟨z, hzU, hzS, hcz, hbw⟩
        obtain ⟨m, hbw_im, ⟨hz1, hbw_mz⟩ | ⟨hz2, hbw_mz⟩⟩ := hsplit_to_int hzU hzS hbw
        · refine ⟨m, (hreach_out r i m).mpr hbw_im, Or.inl ?_⟩
          exact (hhas₁ r m).mpr ⟨z, hz1, hzS, by rw [← hc₁ z hz1]; exact hcz, hbw_eq₁.mp hbw_mz⟩
        · refine ⟨m, (hreach_out r i m).mpr hbw_im, Or.inr ?_⟩
          exact (hhas₂ r m).mpr ⟨z, hz2, hzS, by rw [← hc₂ z hz2]; exact hcz, hbw_eq₂.mp hbw_mz⟩
    refine ⟨c, ?_, ?_, hreach_out, hhas_out⟩
    · -- Prove `IsVertexRankingOn G (U₁ ∪ U₂) c`
      intro u v hu hv hne hceq ⟨w, hw⟩
      set r := c u
      have hcv : c v = r := hceq.symm
      have hw_r : ∀ x ∈ w.support, x ∈ U₁ ∪ U₂ ∧ c x ≤ r := hw
      by_cases hhit : ∃ x ∈ w.support, x ∈ Set.range S
      · have hside_end : ∀ {a b : V} (q : G.Walk a b),
            a ∈ U₁ ∪ U₂ → (∀ x ∈ q.support, x ∈ U₁ ∪ U₂ ∧ c x ≤ r) →
            (∃ x ∈ q.support, x ∈ Set.range S) →
            ∃ m : Fin s, BoundedWalk G (U₁ ∪ U₂) c r a (S m) ∧
              (a = S m ∨ (a ∉ Set.range S ∧
                ((a ∈ U₁ ∧ BoundedWalk G U₁ c r (S m) a) ∨
                  (a ∈ U₂ ∧ BoundedWalk G U₂ c r (S m) a)))) := by
          intro a b q haU hq hqhit
          by_cases haS : a ∈ Set.range S
          · obtain ⟨m, rfl⟩ := haS
            exact ⟨m, boundedWalk_refl haU (hq (S m) (by simp)).2, Or.inl rfl⟩
          · rcases haU with ha1 | ha2
            · obtain ⟨m, q1, _, _, hq1, _⟩ :=
                split_first_boundary_side hS₁ hno_cross q ha1 haS hq hqhit
              have hbw1 : BoundedWalk G U₁ c r a (S m) := ⟨q1, hq1⟩
              exact ⟨m, boundedWalk_mono_subset Set.subset_union_left hbw1,
                Or.inr ⟨haS, Or.inl ⟨ha1, boundedWalk_symm hbw1⟩⟩⟩
            · obtain ⟨m, q1, _, _, hq1, _⟩ :=
                split_first_boundary_side hS₂ hnc2 q ha2 haS
                  (fun x hx => ⟨(hq x hx).1.symm, (hq x hx).2⟩) hqhit
              have hbw2 : BoundedWalk G U₂ c r a (S m) := ⟨q1, hq1⟩
              exact ⟨m, boundedWalk_mono_subset Set.subset_union_right hbw2,
                Or.inr ⟨haS, Or.inr ⟨ha2, boundedWalk_symm hbw2⟩⟩⟩
        obtain ⟨i, hbw_ui, hi_case⟩ := hside_end w hu hw_r hhit
        have hhit_rev : ∃ x ∈ w.reverse.support, x ∈ Set.range S := by
          obtain ⟨x, hx, hxS⟩ := hhit
          exact ⟨x, by simpa [Walk.support_reverse] using hx, hxS⟩
        obtain ⟨j, hbw_vj, hj_case⟩ := hside_end w.reverse hv
          (fun x hx => hw_r x (by simpa [Walk.support_reverse] using hx)) hhit_rev
        have hbw_ij : BoundedWalk G (U₁ ∪ U₂) c r (S i) (S j) :=
          boundedWalk_trans (boundedWalk_symm hbw_ui) (boundedWalk_trans ⟨w, hw_r⟩ hbw_vj)
        have hrij : pOut.reach r i j = true := (hreach_out r i j).mpr hbw_ij
        have hrji : pOut.reach r j i = true := (hreach_out r j i).mpr (boundedWalk_symm hbw_ij)
        have hconf_ij := hjconf r i j hrij
        have hconf_ji := hjconf r j i hrji
        rcases hi_case with rfl | ⟨huS, ⟨hu1, hbw1_iu⟩ | ⟨hu2, hbw2_iu⟩⟩
        · have hci : p₁.col i = r := by rw [← hcol₁ i, ← hc₁ _ (hS₁ ⟨i, rfl⟩)]
          rcases hj_case with rfl | ⟨hvS, ⟨hv1, hbw1_jv⟩ | ⟨hv2, hbw2_jv⟩⟩
          · have hij : i ≠ j := fun h => hne (congrArg S h)
            have hcj : p₁.col j = r := by rw [← hcol₁ j, ← hc₁ _ (hS₁ ⟨j, rfl⟩)]; exact hcv
            exact hconf_ij.1 hij hci hcj
          · have hhj1 : p₁.hasInt r j = true := (hhas₁ r j).mpr
              ⟨v, hv1, hvS, by rw [← hc₁ v hv1]; exact hcv, hbw_eq₁.mp hbw1_jv⟩
            rw [hconf_ij.2.1 hci] at hhj1; cases hhj1
          · have hhj2 : p₂.hasInt r j = true := (hhas₂ r j).mpr
              ⟨v, hv2, hvS, by rw [← hc₂ v hv2]; exact hcv, hbw_eq₂.mp hbw2_jv⟩
            rw [hconf_ij.2.2.1 hci] at hhj2; cases hhj2
        · have hhi1 : p₁.hasInt r i = true := (hhas₁ r i).mpr
            ⟨u, hu1, huS, by rw [← hc₁ u hu1], hbw_eq₁.mp hbw1_iu⟩
          rcases hj_case with rfl | ⟨hvS, ⟨hv1, hbw1_jv⟩ | ⟨hv2, hbw2_jv⟩⟩
          · have hcj : p₁.col j = r := by rw [← hcol₁ j, ← hc₁ _ (hS₁ ⟨j, rfl⟩)]; exact hcv
            rw [hconf_ji.2.1 hcj] at hhi1; cases hhi1
          · have hhj1 : p₁.hasInt r j = true := (hhas₁ r j).mpr
              ⟨v, hv1, hvS, by rw [← hc₁ v hv1]; exact hcv, hbw_eq₁.mp hbw1_jv⟩
            have hbw1_ij : BoundedWalk G U₁ c₁ r (S i) (S j) :=
              (hreach₁ r i j).mp (hconf_ij.2.2.2.2.1 hhi1 hhj1)
            obtain ⟨q, hq⟩ := boundedWalk_trans
              (boundedWalk_trans (boundedWalk_symm (hbw_eq₁.mp hbw1_iu)) hbw1_ij)
              (hbw_eq₁.mp hbw1_jv)
            have hcu1 : c₁ u = r := by rw [← hc₁ u hu1]
            have hcv1 : c₁ v = r := by rw [← hc₁ v hv1]; exact hcv
            exact hvr₁ hu1 hv1 hne (hcu1.trans hcv1.symm)
              ⟨q, fun x hx => ⟨(hq x hx).1, by rw [hcu1]; exact (hq x hx).2⟩⟩
          · have hhj2 : p₂.hasInt r j = true := (hhas₂ r j).mpr
              ⟨v, hv2, hvS, by rw [← hc₂ v hv2]; exact hcv, hbw_eq₂.mp hbw2_jv⟩
            rw [hconf_ij.2.2.2.1 hhi1] at hhj2; cases hhj2
        · have hhi2 : p₂.hasInt r i = true := (hhas₂ r i).mpr
            ⟨u, hu2, huS, by rw [← hc₂ u hu2], hbw_eq₂.mp hbw2_iu⟩
          rcases hj_case with rfl | ⟨hvS, ⟨hv1, hbw1_jv⟩ | ⟨hv2, hbw2_jv⟩⟩
          · have hcj : p₁.col j = r := by rw [← hcol₁ j, ← hc₁ _ (hS₁ ⟨j, rfl⟩)]; exact hcv
            rw [hconf_ji.2.2.1 hcj] at hhi2; cases hhi2
          · have hhj1 : p₁.hasInt r j = true := (hhas₁ r j).mpr
              ⟨v, hv1, hvS, by rw [← hc₁ v hv1]; exact hcv, hbw_eq₁.mp hbw1_jv⟩
            rw [hconf_ji.2.2.2.1 hhj1] at hhi2; cases hhi2
          · have hhj2 : p₂.hasInt r j = true := (hhas₂ r j).mpr
              ⟨v, hv2, hvS, by rw [← hc₂ v hv2]; exact hcv, hbw_eq₂.mp hbw2_jv⟩
            have hbw2_ij : BoundedWalk G U₂ c₂ r (S i) (S j) :=
              (hreach₂ r i j).mp (hconf_ij.2.2.2.2.2 hhi2 hhj2)
            obtain ⟨q, hq⟩ := boundedWalk_trans
              (boundedWalk_trans (boundedWalk_symm (hbw_eq₂.mp hbw2_iu)) hbw2_ij)
              (hbw_eq₂.mp hbw2_jv)
            have hcu2 : c₂ u = r := by rw [← hc₂ u hu2]
            have hcv2 : c₂ v = r := by rw [← hc₂ v hv2]; exact hcv
            exact hvr₂ hu2 hv2 hne (hcu2.trans hcv2.symm)
              ⟨q, fun x hx => ⟨(hq x hx).1, by rw [hcu2]; exact (hq x hx).2⟩⟩
      · push Not at hhit
        rcases hu with hu1 | hu2
        · have hall1 : ∀ x ∈ w.support, x ∈ U₁ :=
            walk_stay_side_no_boundary hno_cross w hu1 (fun x hx => (hw x hx).1) hhit
          have hv1 : v ∈ U₁ := hall1 v (Walk.end_mem_support w)
          exact hvr₁ hu1 hv1 hne (by rw [← hc₁ u hu1, ← hc₁ v hv1]; exact hceq)
            ⟨w, fun x hx => ⟨hall1 x hx, by
              rw [← hc₁ x (hall1 x hx), ← hc₁ u hu1]; exact (hw x hx).2⟩⟩
        · have hall2 : ∀ x ∈ w.support, x ∈ U₂ :=
            walk_stay_side_no_boundary hnc2 w hu2 (fun x hx => (hw x hx).1.symm) hhit
          have hv2 : v ∈ U₂ := hall2 v (Walk.end_mem_support w)
          exact hvr₂ hu2 hv2 hne (by rw [← hc₂ u hu2, ← hc₂ v hv2]; exact hceq)
            ⟨w, fun x hx => ⟨hall2 x hx, by
              rw [← hc₂ x (hall2 x hx), ← hc₂ u hu2]; exact (hw x hx).2⟩⟩
    · intro i
      rw [(hjcol i).2, ← hcol₁ i, hc₁ _ (hS₁ ⟨i, rfl⟩)]

end Papers.arxiv_2510_18584
