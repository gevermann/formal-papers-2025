module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Baguley, Andreas Göbel, Nicolas
   Klodt, George Skretas, John Sylvester, Viktor Zamaraev, "Temporal Exploration of Random
   Spanning Tree Models", arXiv:2508.03361 (v1), https://arxiv.org/abs/2508.03361. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03361.Basic
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real

/-!
# Closeness, Temporal Depth-First Search, and Next-Vertex Distributions

Closeness relations, canonical static Depth-First Search (DFS) orderings, the temporal DFS
algorithm, next-vertex distributions $\nu_{v, D, \mu}$, good vertices, and temporal DFS balls
for Baguley, Göbel, Klodt, Skretas, Sylvester, and Zamaraev, *Temporal Exploration of Random
Spanning Tree Models* (`arXiv:2508.03361v1`), proven under standard Lean axioms.

## Main declarations

- `IsClose`, `IsFar`, `closeSet`, `farSet`, `closeFinset`, `farFinset`: $(t, p)$-closeness and
  $(t, p)$-farness with symmetry (`isClose_symm`, `isFar_symm`) and monotonicity.
- `dfsSeq`, `dfsOrder`, `dfsRank`, `dfsNext`: canonical static DFS vertex ordering
  $\sigma_{v, F}$, next-vertex map $\rho(v, D, F)$, connected-prefix adjacency
  (`dfsRank_connected_pred`, `dfsNext_adj_of_connected`), and prefix stability
  (`dfsNext_eq_of_subset`, `lem:next-vertex`).
- `temporalDFS`: the temporal DFS algorithm (`alg:ordered-flooding`), monotonicity, cardinality
  growth, reachability containment (`temporalDFS_subset_reachableSet`), and measurability
  (`measurable_temporalDFS`).
- `nextVertProb`, `IsGoodVertex`, `goodVertices`: next-vertex distribution $\nu_{v, D, \mu}$,
  monotonicity (`nextVertProb_mono`, `isGoodVertex_mono`, `obs:nu-monotone`), and the half-mass
  bound (`sum_nextVertProb_good_ge_half`, `lem:good-heavy`).
- `dfsBall`: the temporal DFS $(t, p)$-ball $B_t^p(v)$ and containment in the $(t, p)$-close
  set (`dfsBall_subset_closeSet`, `obs:OFball-close`).

## Source correspondence

- Section 3 intro (`arXiv:2508.03361v1`, `main.tex` L413–422): `definition:close_vertices`,
  symmetry of closeness, far vertices.
- Section 3.1 (`arXiv:2508.03361v1`, `main.tex` L456–485): static DFS order $\sigma_{v, F}$,
  $\rho(v, D, F)$, `alg:ordered-flooding`, `rem:temporal-search`.
- Section 3.2 (`arXiv:2508.03361v1`, `main.tex` L497–544): `lem:next-vertex`,
  $\nu_{v, D, \mu}$, `obs:nu-monotone`, `lem:good-heavy`, temporal DFS $(t, p)$-ball
  $B_t^p(v)$, `obs:OFball-close`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03361

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Papers.arxiv_2508_03361

/-! ### Closeness and farness between vertices -/

section Closeness

variable {V : Type*}

/-- Under an i.i.d. snapshot distribution `μ`, the probability that `u` reaches `w` within `t`
snapshots equals the probability that `w` reaches `u` within `t` snapshots. -/
theorem rstMeasure_reachableIn_comm (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (t : ℕ) (u w : V) :
    (rstMeasure μ).real {G | ReachableIn G t u w} =
      (rstMeasure μ).real {G | ReachableIn G t w u} := by
  let e : TemporalGraph V ≃ᵐ TemporalGraph V :=
    ⟨⟨fun G ↦ reversePrefix G t, fun G ↦ reversePrefix G t,
      fun G ↦ reversePrefix_reversePrefix G t, fun G ↦ reversePrefix_reversePrefix G t⟩,
      measurable_reversePrefix t, measurable_reversePrefix t⟩
  have hmap : (rstMeasure μ).map e = rstMeasure μ := rstMeasure_map_reversePrefix μ t
  have hpre : e ⁻¹' {G | ReachableIn G t u w} = {G | ReachableIn G t w u} := by
    ext G; exact reachableIn_reversePrefix_iff G t u w
  have hmeas :
      rstMeasure μ {G | ReachableIn G t u w} = rstMeasure μ {G | ReachableIn G t w u} := by
    conv_lhs => rw [← hmap]
    rw [MeasurableEquiv.map_apply, hpre]
  simp only [measureReal_def, hmeas]

/-- Vertex `w` is `(t, p)`-close to `u` under snapshot distribution `μ` if `u` reaches `w` within
the first `t` snapshots with probability at least `p`. -/
def IsClose (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (u w : V) : Prop :=
  p ≤ (rstMeasure μ).real {G | ReachableIn G t u w}

theorem isClose_def (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (u w : V) :
    IsClose μ t p u w = (p ≤ (rstMeasure μ).real {G | ReachableIn G t u w}) := by rw [IsClose]

@[simp]
theorem isClose_iff (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (u w : V) :
    IsClose μ t p u w ↔ p ≤ (rstMeasure μ).real {G | ReachableIn G t u w} := Iff.rfl

/-- Every vertex is `(t, p)`-close to itself whenever `p ≤ 1`. -/
theorem isClose_refl (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (t : ℕ) {p : ℝ}
    (hp : p ≤ 1) (u : V) : IsClose μ t p u u := by
  have huniv : {G : TemporalGraph V | ReachableIn G t u u} = Set.univ := by ext G; simp
  rw [isClose_iff, huniv]; simpa [measureReal_def] using hp

/-- Symmetry of `(t, p)`-closeness under an i.i.d. snapshot distribution `μ`. -/
theorem isClose_symm {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ] {t : ℕ} {p : ℝ}
    {u w : V} (h : IsClose μ t p u w) : IsClose μ t p w u := by
  rw [isClose_iff, rstMeasure_reachableIn_comm]; exact h

/-- Monotonicity of `(t, p)`-closeness with respect to the time horizon `t`. -/
theorem isClose_mono_time {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ] {t₁ t₂ : ℕ}
    {p : ℝ} {u w : V} (ht : t₁ ≤ t₂) (h : IsClose μ t₁ p u w) : IsClose μ t₂ p u w := by
  rw [isClose_iff] at h ⊢; exact h.trans (measureReal_mono fun _ hG ↦ hG.mono ht)

/-- Antitonicity of `(t, p)`-closeness with respect to the probability threshold `p`. -/
theorem isClose_anti_prob {μ : Measure (SimpleGraph V)} {t : ℕ} {p₁ p₂ : ℝ} {u w : V}
    (hp : p₂ ≤ p₁) (h : IsClose μ t p₁ u w) : IsClose μ t p₂ u w :=
  hp.trans h

/-- Vertex `w` is `(t, p)`-far from `u` if it is not `(t, p)`-close to `u`. -/
def IsFar (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (u w : V) : Prop :=
  ¬ IsClose μ t p u w

theorem isFar_def (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (u w : V) :
    IsFar μ t p u w = ¬ IsClose μ t p u w := by rw [IsFar]

@[simp]
theorem isFar_iff (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (u w : V) :
    IsFar μ t p u w ↔ (rstMeasure μ).real {G | ReachableIn G t u w} < p := by
  rw [isFar_def, isClose_iff, not_le]

/-- Symmetry of `(t, p)`-farness under an i.i.d. snapshot distribution `μ`. -/
theorem isFar_symm {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ] {t : ℕ} {p : ℝ}
    {u w : V} (h : IsFar μ t p u w) : IsFar μ t p w u :=
  fun hc ↦ h (isClose_symm hc)

/-- Antitonicity of `(t, p)`-farness with respect to the time horizon `t`. -/
theorem isFar_anti_time {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ] {t₁ t₂ : ℕ}
    {p : ℝ} {u w : V} (ht : t₁ ≤ t₂) (h : IsFar μ t₂ p u w) : IsFar μ t₁ p u w :=
  fun hc ↦ h (isClose_mono_time ht hc)

/-- The set of vertices that are `(t, p)`-close to `u`. -/
def closeSet (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (u : V) : Set V :=
  {w | IsClose μ t p u w}

theorem closeSet_def (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (u : V) :
    closeSet μ t p u = {w | IsClose μ t p u w} := by rw [closeSet]

theorem mem_closeSet_iff (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (u w : V) :
    w ∈ closeSet μ t p u ↔ IsClose μ t p u w := Iff.rfl

/-- The set of vertices that are `(t, p)`-far from `u`. -/
def farSet (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (u : V) : Set V :=
  {w | IsFar μ t p u w}

theorem farSet_def (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (u : V) :
    farSet μ t p u = {w | IsFar μ t p u w} := by rw [farSet]

theorem mem_farSet_iff (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (u w : V) :
    w ∈ farSet μ t p u ↔ IsFar μ t p u w := Iff.rfl

/-- The finite set of vertices that are `(t, p)`-close to `u`. -/
noncomputable def closeFinset [Fintype V] (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ)
    (u : V) : Finset V := by
  classical exact Finset.univ.filter (fun w ↦ IsClose μ t p u w)

theorem mem_closeFinset_iff [Fintype V] (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ)
    (u w : V) : w ∈ closeFinset μ t p u ↔ IsClose μ t p u w := by
  classical simp [closeFinset]

/-- The finite set of vertices that are `(t, p)`-far from `u`. -/
noncomputable def farFinset [Fintype V] (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ)
    (u : V) : Finset V := by
  classical exact Finset.univ.filter (fun w ↦ IsFar μ t p u w)

theorem mem_farFinset_iff [Fintype V] (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ)
    (u w : V) : w ∈ farFinset μ t p u ↔ IsFar μ t p u w := by
  classical simp [farFinset]

end Closeness

/-! ### Canonical static DFS ordering and next-vertex selection -/

section StaticDFS

variable {V : Type*}

private lemma exists_adj_across_list {F : SimpleGraph V} {L : List V} {a z : V}
    (p : F.Walk a z) (ha : a ∈ L) (hz : z ∉ L) : ∃ x ∈ L, ∃ y ∉ L, F.Adj x y := by
  induction p with
  | nil => exact absurd ha hz
  | @cons u v _ huv _ ih =>
    by_cases hv : v ∈ L
    · exact ih hv hz
    · exact ⟨u, ha, v, hv, huv⟩

private def IsFirstSearchRev (F : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | w :: a :: rest => (∃ u ∈ a :: rest, F.Adj u w) ∧ IsFirstSearchRev F (a :: rest)

private lemma isFirstSearchRev_reverse_pred {F : SimpleGraph V} {L : List V}
    (hL : IsFirstSearchRev F L) :
    ∀ k (hk : k < L.reverse.length), 0 < k →
      ∃ (j : ℕ) (hj : j < k), F.Adj (L.reverse[j]'(lt_trans hj hk)) (L.reverse[k]'hk) := by
  induction L with
  | nil => intro k hk; simp at hk
  | cons w tail ih =>
    cases tail with
    | nil => intro k hk _; simp at hk; omega
    | cons a rest =>
      rcases hL with ⟨⟨u, hu, hadj⟩, htail⟩
      intro k hk hk0
      have hrev : (w :: a :: rest).reverse = (a :: rest).reverse ++ [w] := List.reverse_cons
      by_cases hlt : k < (a :: rest).reverse.length
      · rcases ih htail k hlt hk0 with ⟨j, hj, hju⟩
        refine ⟨j, hj, ?_⟩
        simpa only [hrev, List.getElem_append_left (lt_trans hj hlt),
          List.getElem_append_left hlt] using hju
      · have hk_lt : k < (a :: rest).reverse.length + 1 := by
          rw [hrev, List.length_append, List.length_singleton] at hk; exact hk
        have hk_eq : k = (a :: rest).reverse.length := by omega
        rcases List.getElem_of_mem (List.mem_reverse.mpr hu) with ⟨j, hj_len, hj_eq⟩
        refine ⟨j, by omega, ?_⟩
        simpa only [hrev, hk_eq, List.getElem_append_left hj_len, hj_eq,
          List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton] using hadj

variable [Fintype V] [LinearOrder V]

private noncomputable def dfsRevStep (F : SimpleGraph V) (L : List V) : List V := by
  classical
  exact match h : L.find? (fun u ↦
      decide (Finset.univ.filter (fun w ↦ w ∉ L ∧ F.Adj u w)).Nonempty) with
  | some u =>
    have hsat := List.find?_some
      (p := fun u ↦ decide (Finset.univ.filter (fun w ↦ w ∉ L ∧ F.Adj u w)).Nonempty) h
    (Finset.univ.filter (fun w ↦ w ∉ L ∧ F.Adj u w)).min' (of_decide_eq_true hsat) :: L
  | none =>
    if hne : (Finset.univ.filter (fun w ↦ w ∉ L)).Nonempty then
      (Finset.univ.filter (fun w ↦ w ∉ L)).min' hne :: L
    else L

private lemma dfsRevStep_spec (F : SimpleGraph V) {L : List V} (hlt : L.length < Fintype.card V) :
    ∃ w, w ∉ L ∧ dfsRevStep F L = w :: L ∧ (F.Connected → L ≠ [] → ∃ u ∈ L, F.Adj u w) := by
  classical
  have hex : ∃ z : V, z ∉ L := by
    by_contra hall; push Not at hall
    have huniv : L.toFinset = Finset.univ := by ext x; simp [hall x]
    have hle : Fintype.card V ≤ L.length := by
      calc Fintype.card V = Finset.univ.card := Finset.card_univ.symm
        _ = L.toFinset.card := by rw [huniv]
        _ ≤ L.length := List.toFinset_card_le L
    omega
  rcases hex with ⟨z, hz⟩
  have hunvis : (Finset.univ.filter (fun w ↦ w ∉ L)).Nonempty :=
    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
  unfold dfsRevStep
  split
  · rename_i u hfind
    have hu := of_decide_eq_true (List.find?_some
      (p := fun u ↦ decide (Finset.univ.filter (fun w ↦ w ∉ L ∧ F.Adj u w)).Nonempty) hfind)
    have hprops := (Finset.mem_filter.mp (Finset.min'_mem _ hu)).2
    exact ⟨_, hprops.1, rfl, fun _ _ ↦ ⟨u, List.mem_of_find?_eq_some hfind, hprops.2⟩⟩
  · rename_i hnone
    simp only [hunvis, ↓reduceDIte]
    refine ⟨_, (Finset.mem_filter.mp (Finset.min'_mem _ hunvis)).2, rfl, fun hF hne ↦ ?_⟩
    rcases List.exists_mem_of_ne_nil L hne with ⟨a, ha⟩
    rcases hF a z with ⟨p⟩
    rcases exists_adj_across_list p ha hz with ⟨x, hxL, y, hyL, hxy⟩
    have hx_ne : (Finset.univ.filter (fun w ↦ w ∉ L ∧ F.Adj x w)).Nonempty :=
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyL, hxy⟩⟩
    exact absurd (decide_eq_true hx_ne) (List.find?_eq_none.mp hnone x hxL)

private noncomputable def dfsRevGo (F : SimpleGraph V) : ℕ → List V → List V
  | 0, L => L
  | k + 1, L => dfsRevGo F k (dfsRevStep F L)

private lemma dfsRevGo_invariants (F : SimpleGraph V) (k : ℕ) :
    ∀ {L : List V}, L.Nodup → L ≠ [] → L.length + k ≤ Fintype.card V →
      (dfsRevGo F k L).length = L.length + k ∧
      (dfsRevGo F k L).Nodup ∧
      (dfsRevGo F k L).getLast? = L.getLast? ∧
      (F.Connected → IsFirstSearchRev F L → IsFirstSearchRev F (dfsRevGo F k L)) := by
  induction k with
  | zero => intro L hnd _ _; exact ⟨by simp [dfsRevGo], hnd, rfl, fun _ hfs ↦ hfs⟩
  | succ k ih =>
    intro L hnd hne hle
    rcases dfsRevStep_spec F (by omega : L.length < Fintype.card V) with ⟨w, hw, hstep, hconn⟩
    have hle' : (w :: L).length + k ≤ Fintype.card V := by simp only [List.length_cons]; omega
    rcases ih (List.nodup_cons.mpr ⟨hw, hnd⟩) (List.cons_ne_nil w L) hle' with
      ⟨hlen, hnd_go, hlast_go, hfs_go⟩
    have hlast_step : (w :: L).getLast? = L.getLast? := by
      cases L with | nil => exact absurd rfl hne | cons _ _ => rfl
    refine ⟨by simp only [dfsRevGo, hstep, hlen, List.length_cons]; omega,
      by simpa [dfsRevGo, hstep] using hnd_go,
      by simp only [dfsRevGo, hstep, hlast_go, hlast_step],
      fun hF hfs ↦ ?_⟩
    have hfs' : IsFirstSearchRev F (w :: L) := by
      cases L with | nil => exact absurd rfl hne | cons _ _ => exact ⟨hconn hF hne, hfs⟩
    simpa [dfsRevGo, hstep] using hfs_go hF hfs'

private lemma dfsRevGo_start (F : SimpleGraph V) (v : V) :
    (dfsRevGo F (Fintype.card V - 1) [v]).length = Fintype.card V ∧
    (dfsRevGo F (Fintype.card V - 1) [v]).Nodup ∧
    (dfsRevGo F (Fintype.card V - 1) [v]).getLast? = some v ∧
    (F.Connected → IsFirstSearchRev F (dfsRevGo F (Fintype.card V - 1) [v])) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have h := dfsRevGo_invariants F (Fintype.card V - 1) (L := [v])
    (List.nodup_singleton v) (List.cons_ne_nil v []) (by simp; omega)
  exact ⟨by simpa [Nat.add_sub_cancel' hpos] using h.1, h.2.1, h.2.2.1,
    fun hF ↦ h.2.2.2 hF trivial⟩

/-- Canonical static DFS vertex list of `F` starting from `v`. -/
noncomputable def dfsSeq (F : SimpleGraph V) (v : V) : List V :=
  (dfsRevGo F (Fintype.card V - 1) [v]).reverse

theorem dfsSeq_length (F : SimpleGraph V) (v : V) : (dfsSeq F v).length = Fintype.card V := by
  simp only [dfsSeq, List.length_reverse, (dfsRevGo_start F v).1]

theorem dfsSeq_nodup (F : SimpleGraph V) (v : V) : (dfsSeq F v).Nodup :=
  List.nodup_reverse.mpr (dfsRevGo_start F v).2.1

theorem mem_dfsSeq (F : SimpleGraph V) (v w : V) : w ∈ dfsSeq F v := by
  have hcard : (dfsSeq F v).toFinset.card = Fintype.card V := by
    rw [List.toFinset_card_of_nodup (dfsSeq_nodup F v), dfsSeq_length F v]
  exact List.mem_toFinset.mp ((Finset.eq_univ_of_card _ hcard) ▸ Finset.mem_univ w)

private lemma dfsSeq_getElem_zero (F : SimpleGraph V) (v : V) (h0 : 0 < (dfsSeq F v).length) :
    (dfsSeq F v)[0]'h0 = v := by
  have hh : (dfsSeq F v).head? = some v := by
    rw [dfsSeq, List.head?_reverse, (dfsRevGo_start F v).2.2.1]
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at hh
  exact Option.some.inj hh

/-- Canonical static DFS vertex ordering $\sigma_{v, F}$ on a finite graph `F` starting at `v`,
represented as a bijection `V ≃ Fin (Fintype.card V)`. -/
noncomputable def dfsOrder (F : SimpleGraph V) (v : V) : V ≃ Fin (Fintype.card V) where
  toFun w := ⟨(dfsSeq F v).idxOf w, by
    rw [← dfsSeq_length F v]; exact List.idxOf_lt_length_of_mem (mem_dfsSeq F v w)⟩
  invFun i := (dfsSeq F v)[i.1]'(by rw [dfsSeq_length F v]; exact i.2)
  left_inv w := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_dfsSeq F v w))
  right_inv i := by
    ext; exact (dfsSeq_nodup F v).idxOf_getElem i.1 (by rw [dfsSeq_length F v]; exact i.2)

/-- Position (0-indexed rank) of vertex `w` in the static DFS order $\sigma_{v, F}$. -/
noncomputable def dfsRank (F : SimpleGraph V) (v w : V) : ℕ :=
  (dfsOrder F v w).1

theorem dfsRank_def (F : SimpleGraph V) (v w : V) : dfsRank F v w = (dfsOrder F v w).1 := by
  rw [dfsRank]

private lemma dfsRank_eq_idxOf (F : SimpleGraph V) (v w : V) :
    dfsRank F v w = (dfsSeq F v).idxOf w := by rw [dfsRank, dfsOrder]; rfl

theorem dfsRank_lt_card (F : SimpleGraph V) (v w : V) : dfsRank F v w < Fintype.card V :=
  (dfsOrder F v w).2

theorem dfsRank_injective (F : SimpleGraph V) (v : V) : Function.Injective (dfsRank F v) :=
  fun _ _ h ↦ (dfsOrder F v).injective (Fin.ext h)

@[simp]
theorem dfsRank_self (F : SimpleGraph V) (v : V) : dfsRank F v v = 0 := by
  have h0 : 0 < (dfsSeq F v).length := by
    rw [dfsSeq_length]; exact Fintype.card_pos_iff.mpr ⟨v⟩
  have h := (dfsSeq_nodup F v).idxOf_getElem 0 h0
  rw [dfsSeq_getElem_zero F v h0] at h
  rwa [dfsRank_eq_idxOf]

@[simp]
theorem dfsRank_eq_zero_iff (F : SimpleGraph V) (v w : V) : dfsRank F v w = 0 ↔ w = v :=
  ⟨fun h ↦ dfsRank_injective F v (h.trans (dfsRank_self F v).symm), fun h ↦ h ▸ dfsRank_self F v⟩

/-- Connected-prefix property of `dfsRank`: in a connected graph `F`, every vertex `w ≠ v` has
an `F`-neighbor appearing strictly earlier in $\sigma_{v, F}$. -/
theorem dfsRank_connected_pred {F : SimpleGraph V} (hF : F.Connected) {v w : V} (hw : w ≠ v) :
    ∃ u : V, dfsRank F v u < dfsRank F v w ∧ F.Adj u w := by
  have hk0 : 0 < dfsRank F v w :=
    Nat.pos_of_ne_zero (fun h ↦ hw ((dfsRank_eq_zero_iff F v w).mp h))
  have hk_len : dfsRank F v w < (dfsSeq F v).length := by
    rw [dfsSeq_length]; exact dfsRank_lt_card F v w
  rcases isFirstSearchRev_reverse_pred ((dfsRevGo_start F v).2.2.2 hF)
    (dfsRank F v w) hk_len hk0 with ⟨j, hj, hadj⟩
  refine ⟨(dfsSeq F v)[j]'(lt_trans hj hk_len), ?_, ?_⟩
  · rw [dfsRank_eq_idxOf, (dfsSeq_nodup F v).idxOf_getElem j (lt_trans hj hk_len)]; exact hj
  · have hwk : (dfsSeq F v)[dfsRank F v w]'hk_len = w := (dfsOrder F v).left_inv w
    change F.Adj ((dfsSeq F v)[j]'(lt_trans hj hk_len))
      ((dfsSeq F v)[dfsRank F v w]'hk_len) at hadj
    rwa [hwk] at hadj

/-- The next vertex $\rho(v, D, F)$ chosen by temporal DFS: the first vertex in the static DFS
order $\sigma_{v, F}$ that does not belong to `D` (returning `v` when `D = Finset.univ`). -/
noncomputable def dfsNext (v : V) (D : Finset V) (F : SimpleGraph V) : V :=
  ((dfsSeq F v).find? (fun w ↦ decide (w ∉ D))).getD v

theorem dfsNext_def (v : V) (D : Finset V) (F : SimpleGraph V) :
    dfsNext v D F = ((dfsSeq F v).find? (fun w ↦ decide (w ∉ D))).getD v := by rw [dfsNext]

@[simp]
theorem dfsNext_univ (v : V) (F : SimpleGraph V) : dfsNext v Finset.univ F = v := by
  have hnone : (dfsSeq F v).find? (fun w ↦ decide (w ∉ (Finset.univ : Finset V))) = none := by
    rw [List.find?_eq_none]; intro x _; simp
  rw [dfsNext, hnone]; rfl

private lemma dfsNext_find?_eq_some (v : V) {D : Finset V} (hD : D ≠ Finset.univ)
    (F : SimpleGraph V) :
    (dfsSeq F v).find? (fun w ↦ decide (w ∉ D)) = some (dfsNext v D F) := by
  have hex : ∃ z : V, z ∉ D := by
    by_contra hall; push Not at hall; exact hD (Finset.eq_univ_of_forall hall)
  rcases hex with ⟨z, hz⟩
  cases h : (dfsSeq F v).find? (fun w ↦ decide (w ∉ D)) with
  | none => exact absurd (decide_eq_true hz) (List.find?_eq_none.mp h z (mem_dfsSeq F v z))
  | some u => have hu : dfsNext v D F = u := by rw [dfsNext, h]; rfl
              rw [hu]

/-- Whenever `D ≠ Finset.univ`, `dfsNext v D F` lies outside `D`. -/
theorem dfsNext_notMem (v : V) {D : Finset V} (hD : D ≠ Finset.univ) (F : SimpleGraph V) :
    dfsNext v D F ∉ D :=
  of_decide_eq_true (List.find?_some (p := fun w ↦ decide (w ∉ D)) (dfsNext_find?_eq_some v hD F))

/-- Every vertex appearing strictly before `dfsNext v D F` in $\sigma_{v, F}$ belongs to `D`. -/
theorem dfsNext_spec (v : V) (D : Finset V) (F : SimpleGraph V) {u : V}
    (h : dfsRank F v u < dfsRank F v (dfsNext v D F)) : u ∈ D := by
  by_cases hD : D = Finset.univ
  · rw [hD]; exact Finset.mem_univ u
  · rcases List.find?_eq_some_iff_append.mp (dfsNext_find?_eq_some v hD F) with
      ⟨_, l₁, l₂, hseq, hpre⟩
    have hlen_lt : l₁.length < (dfsSeq F v).length := by
      rw [hseq, List.length_append, List.length_cons]; omega
    have hidx_next : dfsRank F v (dfsNext v D F) = l₁.length := by
      have hidx := (dfsSeq_nodup F v).idxOf_getElem l₁.length hlen_lt
      have hget : (dfsSeq F v)[l₁.length]'hlen_lt = dfsNext v D F := by simp [hseq]
      rw [hget] at hidx; rwa [dfsRank_eq_idxOf]
    have hu_lt : (dfsSeq F v).idxOf u < l₁.length := by
      rw [← dfsRank_eq_idxOf, ← hidx_next]; exact h
    have hu_len : (dfsSeq F v).idxOf u < (dfsSeq F v).length :=
      List.idxOf_lt_length_of_mem (mem_dfsSeq F v u)
    have hget_eq : (dfsSeq F v)[(dfsSeq F v).idxOf u]'hu_len =
        l₁[(dfsSeq F v).idxOf u]'hu_lt := by
      generalize (dfsSeq F v).idxOf u = m at hu_len hu_lt ⊢
      simp only [hseq, List.getElem_append_left hu_lt]
    have hu_mem_l₁ : u ∈ l₁ := by
      rw [← List.getElem_idxOf hu_len, hget_eq]; exact List.getElem_mem hu_lt
    simpa using hpre u hu_mem_l₁

/-- Uniqueness characterization of `dfsNext`: if `u ∉ D` and every vertex preceding `u` in
$\sigma_{v, F}$ belongs to `D`, then `dfsNext v D F = u`. -/
theorem dfsNext_eq_of_spec {v u : V} {D : Finset V} {F : SimpleGraph V} (hu : u ∉ D)
    (hpre : ∀ x : V, dfsRank F v x < dfsRank F v u → x ∈ D) : dfsNext v D F = u := by
  have hD : D ≠ Finset.univ := fun h ↦ hu (h ▸ Finset.mem_univ u)
  have hnot := dfsNext_notMem v hD F
  rcases lt_trichotomy (dfsRank F v (dfsNext v D F)) (dfsRank F v u) with hlt | heq | hgt
  · exact absurd (hpre _ hlt) hnot
  · exact dfsRank_injective F v heq
  · exact absurd (dfsNext_spec v D F hgt) hu

/-- If `F` is connected, `v ∈ D`, and `D ≠ Finset.univ`, then `dfsNext v D F` is adjacent in `F`
to some vertex already in `D`. -/
theorem dfsNext_adj_of_connected {v : V} {D : Finset V} {F : SimpleGraph V} (hF : F.Connected)
    (hv : v ∈ D) (hD : D ≠ Finset.univ) : ∃ u ∈ D, F.Adj u (dfsNext v D F) := by
  have hnot : dfsNext v D F ∉ D := dfsNext_notMem v hD F
  have hne : dfsNext v D F ≠ v := fun h ↦ hnot (by rwa [h])
  rcases dfsRank_connected_pred hF hne with ⟨u, hlt, hadj⟩
  exact ⟨u, dfsNext_spec v D F hlt, hadj⟩

/-- Prefix stability of `dfsNext`: if `D₁ ⊆ D₂` and `dfsNext v D₁ F ∉ D₂`, then
`dfsNext v D₁ F = dfsNext v D₂ F`. -/
theorem dfsNext_eq_of_subset {v : V} {D₁ D₂ : Finset V} {F : SimpleGraph V} (hsub : D₁ ⊆ D₂)
    (hnot : dfsNext v D₁ F ∉ D₂) : dfsNext v D₁ F = dfsNext v D₂ F :=
  (dfsNext_eq_of_spec hnot fun _ hlt ↦ hsub (dfsNext_spec v D₁ F hlt)).symm

/-- If two sets `D₁, D₂` yield distinct next vertices on the same snapshot `F`, then at least
one next vertex already belongs to the opposite set. -/
theorem dfsNext_mem_or_mem_of_ne {v : V} {D₁ D₂ : Finset V} {F : SimpleGraph V}
    (hne : dfsNext v D₁ F ≠ dfsNext v D₂ F) :
    dfsNext v D₁ F ∈ D₂ ∨ dfsNext v D₂ F ∈ D₁ := by
  rcases lt_trichotomy (dfsRank F v (dfsNext v D₁ F)) (dfsRank F v (dfsNext v D₂ F)) with
    hlt | heq | hgt
  · exact Or.inl (dfsNext_spec v D₂ F hlt)
  · exact absurd (dfsRank_injective F v heq) hne
  · exact Or.inr (dfsNext_spec v D₁ F hgt)

end StaticDFS

/-! ### The temporal DFS algorithm and measurability -/

section TemporalDFSAlgorithm

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The set of vertices visited by the temporal DFS algorithm on `G` starting from `v` after `t`
snapshots. -/
noncomputable def temporalDFS (G : TemporalGraph V) (v : V) : ℕ → Finset V
  | 0 => {v}
  | t + 1 => insert (dfsNext v (temporalDFS G v t) (G t)) (temporalDFS G v t)

@[simp]
theorem temporalDFS_zero (G : TemporalGraph V) (v : V) : temporalDFS G v 0 = {v} := by
  rw [temporalDFS]

@[simp]
theorem temporalDFS_succ (G : TemporalGraph V) (v : V) (t : ℕ) :
    temporalDFS G v (t + 1) =
      insert (dfsNext v (temporalDFS G v t) (G t)) (temporalDFS G v t) := by rw [temporalDFS]

/-- Monotonicity of `temporalDFS` in time. -/
theorem temporalDFS_mono (G : TemporalGraph V) (v : V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    temporalDFS G v t₁ ⊆ temporalDFS G v t₂ := by
  induction ht with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (Finset.subset_insert _ _)

@[simp]
theorem mem_temporalDFS_self (G : TemporalGraph V) (v : V) (t : ℕ) : v ∈ temporalDFS G v t :=
  temporalDFS_mono G v (Nat.zero_le t) (by simp)

/-- Exact cardinality of the set of vertices discovered by temporal DFS after `t` snapshots. -/
theorem card_temporalDFS_eq_min (G : TemporalGraph V) (v : V) (t : ℕ) :
    (temporalDFS G v t).card = min (Fintype.card V) (t + 1) := by
  induction t with
  | zero =>
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    simp only [temporalDFS_zero, Finset.card_singleton]; exact (min_eq_right hpos).symm
  | succ t ih =>
    rw [temporalDFS_succ]
    by_cases hfull : temporalDFS G v t = Finset.univ
    · rw [hfull, Finset.insert_eq_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [hfull, Finset.card_univ] at ih
      have := min_le_right (Fintype.card V) (t + 1)
      exact (min_eq_left (by omega : Fintype.card V ≤ t + 1 + 1)).symm
    · rw [Finset.card_insert_of_notMem (dfsNext_notMem v hfull (G t)), ih]
      have hlt : (temporalDFS G v t).card < Fintype.card V :=
        lt_of_le_of_ne (Finset.card_le_univ _) (fun h ↦ hfull (Finset.eq_univ_of_card _ h))
      omega

/-- While `t + 1 ≤ |V|`, temporal DFS discovers exactly `t + 1` vertices in `t` steps. -/
theorem card_temporalDFS_of_le (G : TemporalGraph V) (v : V) {t : ℕ}
    (ht : t + 1 ≤ Fintype.card V) : (temporalDFS G v t).card = t + 1 := by
  rw [card_temporalDFS_eq_min, min_eq_right ht]

/-- `temporalDFS G v t` depends only on the first `t` snapshots `G 0, ..., G (t - 1)`. -/
theorem temporalDFS_congr {G₁ G₂ : TemporalGraph V} (v : V) {t : ℕ}
    (h : ∀ s < t, G₁ s = G₂ s) : temporalDFS G₁ v t = temporalDFS G₂ v t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [temporalDFS_succ]
    rw [ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs)), h t (Nat.lt_succ_self t)]

/-- Every vertex discovered by temporal DFS within `t` connected snapshots is chronologically
reachable from `v` within `t` snapshots. -/
theorem temporalDFS_subset_reachableSet {G : TemporalGraph V} (v : V) {t : ℕ}
    (hG : ∀ s < t, (G s).Connected) :
    (temporalDFS G v t : Set V) ⊆ reachableSet G t {v} := by
  induction t with
  | zero => simp only [temporalDFS_zero, Finset.coe_singleton, reachableSet_zero, Set.Subset.rfl]
  | succ t ih =>
    have iht := ih (fun s hs ↦ hG s (Nat.lt_succ_of_lt hs))
    intro x hx
    rw [Finset.mem_coe, temporalDFS_succ, Finset.mem_insert] at hx
    rw [mem_reachableSet_succ_iff]
    rcases hx with rfl | hx_prev
    · by_cases hfull : temporalDFS G v t = Finset.univ
      · left; rw [hfull, dfsNext_univ]
        exact iht (Finset.mem_coe.mpr (mem_temporalDFS_self G v t))
      · right
        rcases dfsNext_adj_of_connected (hG t (Nat.lt_succ_self t))
          (mem_temporalDFS_self G v t) hfull with ⟨u, hu, hadj⟩
        exact ⟨u, iht (Finset.mem_coe.mpr hu), hadj⟩
    · exact Or.inl (iht (Finset.mem_coe.mpr hx_prev))

theorem mem_temporalDFS_reachableIn {G : TemporalGraph V} {v w : V} {t : ℕ}
    (hG : ∀ s < t, (G s).Connected) (hw : w ∈ temporalDFS G v t) : ReachableIn G t v w := by
  rcases temporalDFS_subset_reachableSet v hG (Finset.mem_coe.mpr hw) with ⟨u, hu, hreach⟩
  rw [Set.mem_singleton_iff] at hu; rwa [hu] at hreach

end TemporalDFSAlgorithm

section Measurability

private lemma measurableSet_pi_fin_simpleGraph {V : Type*} [Finite V] (t : ℕ)
    (S : Set (Fin t → SimpleGraph V)) : MeasurableSet S := by
  rw [show S = ⋃ x ∈ S, {x} by ext y; simp]
  refine (Set.toFinite S).measurableSet_biUnion fun x _ ↦ ?_
  rw [show ({x} : Set (Fin t → SimpleGraph V)) =
      ⋂ i : Fin t, (fun y : Fin t → SimpleGraph V ↦ y i) ⁻¹' {x i} by ext y; simp [funext_iff]]
  exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i trivial

/-- Any function on `TemporalGraph V` (for finite `V`) depending only on the first `t` snapshots
is measurable. -/
theorem measurable_of_prefix {V α : Type*} [Finite V] [MeasurableSpace α]
    {f : TemporalGraph V → α} (t : ℕ)
    (hf : ∀ G₁ G₂ : TemporalGraph V, (∀ s < t, G₁ s = G₂ s) → f G₁ = f G₂) : Measurable f := by
  let extG : (Fin t → SimpleGraph V) → TemporalGraph V :=
    fun H s ↦ if h : s < t then H ⟨s, h⟩ else ⊥
  rw [show f = (f ∘ extG) ∘ fun G (i : Fin t) ↦ G i.1 by
    funext G; apply hf; intro s hs; simp [extG, hs]]
  exact Measurable.comp (fun _ _ ↦ measurableSet_pi_fin_simpleGraph t _)
    (Measurable.of_eval fun i : Fin t ↦ measurable_pi_apply i.1)

/-- Any event on `TemporalGraph V` (for finite `V`) depending only on the first `t` snapshots is
measurable. -/
theorem measurableSet_of_prefix {V : Type*} [Finite V] {S : Set (TemporalGraph V)} (t : ℕ)
    (hS : ∀ G₁ G₂ : TemporalGraph V, (∀ s < t, G₁ s = G₂ s) → (G₁ ∈ S ↔ G₂ ∈ S)) :
    MeasurableSet S := by
  classical
  rw [show S = (fun G : TemporalGraph V ↦ decide (G ∈ S)) ⁻¹' {true} by ext G; simp]
  exact (measurable_of_prefix t fun G₁ G₂ h ↦ by simp [hS G₁ G₂ h]) trivial

/-- The temporal DFS output at time `t` is a measurable function of the temporal graph `G`. -/
theorem measurable_temporalDFS {V : Type*} [Fintype V] [LinearOrder V] (v : V) (t : ℕ) :
    Measurable (fun G : TemporalGraph V ↦ temporalDFS G v t) :=
  measurable_of_prefix t fun _ _ h ↦ temporalDFS_congr v h

theorem measurableSet_mem_temporalDFS {V : Type*} [Fintype V] [LinearOrder V]
    (v w : V) (t : ℕ) : MeasurableSet {G : TemporalGraph V | w ∈ temporalDFS G v t} :=
  (measurableSet_mem_finset w).preimage (measurable_temporalDFS v t)

end Measurability

/-! ### Next-vertex distribution and good vertices -/

section NextVertexDistribution

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Next-vertex distribution $\nu_{v, D, \mu}(u) = \mathbb{P}_{F \sim \mu}[\rho(v, D, F) = u]$
of temporal DFS from `v` given visited set `D`. -/
noncomputable def nextVertProb (μ : Measure (SimpleGraph V)) (v : V) (D : Finset V) (u : V) : ℝ :=
  μ.real {F | dfsNext v D F = u}

theorem nextVertProb_def (μ : Measure (SimpleGraph V)) (v : V) (D : Finset V) (u : V) :
    nextVertProb μ v D u = μ.real {F | dfsNext v D F = u} := by rw [nextVertProb]

theorem nextVertProb_nonneg (μ : Measure (SimpleGraph V)) (v : V) (D : Finset V) (u : V) :
    0 ≤ nextVertProb μ v D u := measureReal_nonneg

/-- Probability that the next vertex chosen by temporal DFS lands in a given finite set `S`. -/
theorem measureReal_dfsNext_mem (μ : Measure (SimpleGraph V)) [IsFiniteMeasure μ] (v : V)
    (D S : Finset V) : μ.real {F | dfsNext v D F ∈ S} = ∑ u ∈ S, nextVertProb μ v D u := by
  have hunion : {F : SimpleGraph V | dfsNext v D F ∈ S} =
      ⋃ u ∈ S, {F : SimpleGraph V | dfsNext v D F = u} := by ext F; simp
  rw [hunion, measureReal_biUnion_finset]
  · simp [nextVertProb]
  · intro u₁ _ u₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro F h₁ h₂; exact hne (h₁.symm.trans h₂)
  · intro _ _; exact trivial

/-- The next-vertex probabilities sum to `1` over all vertices `u : V`. -/
theorem sum_nextVertProb_eq_one (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (v : V)
    (D : Finset V) : ∑ u : V, nextVertProb μ v D u = 1 := by
  rw [← measureReal_dfsNext_mem μ v D Finset.univ]
  rw [show {F : SimpleGraph V | dfsNext v D F ∈ (Finset.univ : Finset V)} = Set.univ by
    ext F; simp]
  simp [measureReal_def]

/-- A vertex `u` is `(v, D, μ)`-good if $\nu_{v, D, \mu}(u) \ge \frac{1}{2|V|}$. -/
def IsGoodVertex (μ : Measure (SimpleGraph V)) (v : V) (D : Finset V) (u : V) : Prop :=
  (1 : ℝ) / (2 * Fintype.card V) ≤ nextVertProb μ v D u

theorem isGoodVertex_def (μ : Measure (SimpleGraph V)) (v : V) (D : Finset V) (u : V) :
    IsGoodVertex μ v D u = ((1 : ℝ) / (2 * Fintype.card V) ≤ nextVertProb μ v D u) := by
  rw [IsGoodVertex]

theorem isGoodVertex_iff (μ : Measure (SimpleGraph V)) (v : V) (D : Finset V) (u : V) :
    IsGoodVertex μ v D u ↔ (1 : ℝ) / (2 * Fintype.card V) ≤ nextVertProb μ v D u := Iff.rfl

/-- The finite set of `(v, D, μ)`-good vertices. -/
noncomputable def goodVertices (μ : Measure (SimpleGraph V)) (v : V) (D : Finset V) :
    Finset V := by
  classical exact Finset.univ.filter (IsGoodVertex μ v D)

@[simp]
theorem mem_goodVertices_iff (μ : Measure (SimpleGraph V)) (v : V) (D : Finset V) (u : V) :
    u ∈ goodVertices μ v D ↔ IsGoodVertex μ v D u := by
  classical simp [goodVertices]

/-- Monotonicity of the next-vertex distribution: enlarging `D₁ ⊆ D₂` can only increase
$\nu_{v, D, \mu}(u)$ for vertices `u ∉ D₂`. -/
theorem nextVertProb_mono (μ : Measure (SimpleGraph V)) [IsFiniteMeasure μ] {v u : V}
    {D₁ D₂ : Finset V} (hsub : D₁ ⊆ D₂) (hu : u ∉ D₂) :
    nextVertProb μ v D₁ u ≤ nextVertProb μ v D₂ u := by
  rw [nextVertProb, nextVertProb]
  exact measureReal_mono fun F hF ↦ by
    simp only [Set.mem_ofPred_eq] at hF ⊢
    rw [← hF]; exact (dfsNext_eq_of_subset hsub (hF ▸ hu)).symm

/-- Monotonicity of good vertices: if `D₁ ⊆ D₂`, `u ∉ D₂`, and `u` is `(v, D₁, μ)`-good, then
`u` is `(v, D₂, μ)`-good. -/
theorem isGoodVertex_mono (μ : Measure (SimpleGraph V)) [IsFiniteMeasure μ] {v u : V}
    {D₁ D₂ : Finset V} (hsub : D₁ ⊆ D₂) (hu : u ∉ D₂) (hgood : IsGoodVertex μ v D₁ u) :
    IsGoodVertex μ v D₂ u :=
  hgood.trans (nextVertProb_mono μ hsub hu)

/-- The `(v, D, μ)`-good vertices carry total probability mass at least `1 / 2` under
$\nu_{v, D, \mu}$. -/
theorem sum_nextVertProb_good_ge_half (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (v : V) (D : Finset V) [DecidablePred (IsGoodVertex μ v D)] :
    (1 : ℝ) / 2 ≤ ∑ u ∈ Finset.univ.filter (IsGoodVertex μ v D), nextVertProb μ v D u := by
  set B := Finset.univ.filter (fun u ↦ ¬ IsGoodVertex μ v D u)
  have hsplit : (∑ u ∈ Finset.univ.filter (IsGoodVertex μ v D), nextVertProb μ v D u) +
      ∑ u ∈ B, nextVertProb μ v D u = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_nextVertProb_eq_one]
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have hcard_le : (B.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ B
  have hbad_le : ∑ u ∈ B, nextVertProb μ v D u ≤ (1 : ℝ) / 2 := calc
    ∑ u ∈ B, nextVertProb μ v D u ≤ ∑ _u ∈ B, ((1 : ℝ) / (2 * Fintype.card V)) :=
      Finset.sum_le_sum fun u hu ↦
        le_of_lt (by simpa [isGoodVertex_iff] using (Finset.mem_filter.mp hu).2)
    _ = (B.card : ℝ) * ((1 : ℝ) / (2 * Fintype.card V)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ) * ((1 : ℝ) / (2 * Fintype.card V)) := by gcongr
    _ = (1 : ℝ) / 2 := by field_simp [ne_of_gt hcard_pos]
  linarith

/-- Measure form of the good-vertex half-mass lower bound: a random snapshot `F ~ μ` yields a
`(v, D, μ)`-good next vertex with probability at least `1 / 2`. -/
theorem measureReal_isGoodVertex_dfsNext_ge_half (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (v : V) (D : Finset V) :
    (1 : ℝ) / 2 ≤ μ.real {F | IsGoodVertex μ v D (dfsNext v D F)} := by
  classical
  rw [show {F : SimpleGraph V | IsGoodVertex μ v D (dfsNext v D F)} =
      {F : SimpleGraph V | dfsNext v D F ∈ Finset.univ.filter (IsGoodVertex μ v D)} by
      ext F; simp,
    measureReal_dfsNext_mem]
  exact sum_nextVertProb_good_ge_half μ v D

end NextVertexDistribution

/-! ### Temporal DFS `(t, p)`-ball -/

section DFSBall

variable {V : Type*}

/-- If `μ` is supported on a family of trees, then almost every snapshot under `μ` is
connected. -/
theorem measure_connected_compl_eq_zero_of_isTree {T : Set (SimpleGraph V)}
    (hT : ∀ F ∈ T, F.IsTree) {μ : Measure (SimpleGraph V)} (hμ : μ Tᶜ = 0) :
    μ {F | F.Connected}ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr fun F hFT ↦ (hT F hFT).connected) hμ

variable [Fintype V] [LinearOrder V]

/-- The temporal DFS `(t, p)`-ball $B_t^p(v)$ of vertices discovered by temporal DFS from `v`
within `t` snapshots with probability at least `p`. -/
noncomputable def dfsBall (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w ↦ p ≤ (rstMeasure μ).real {G | w ∈ temporalDFS G v t})

@[simp]
theorem mem_dfsBall_iff (μ : Measure (SimpleGraph V)) (t : ℕ) (p : ℝ) (v w : V) :
    w ∈ dfsBall μ t p v ↔ p ≤ (rstMeasure μ).real {G | w ∈ temporalDFS G v t} := by
  classical simp [dfsBall]

/-- The starting vertex `v` belongs to its own temporal DFS `(t, p)`-ball whenever `p ≤ 1`. -/
theorem self_mem_dfsBall (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (t : ℕ) {p : ℝ}
    (hp : p ≤ 1) (v : V) : v ∈ dfsBall μ t p v := by
  have huniv : {G : TemporalGraph V | v ∈ temporalDFS G v t} = Set.univ := by ext G; simp
  rw [mem_dfsBall_iff, huniv]; simpa [measureReal_def] using hp

/-- Every vertex in the temporal DFS `(t, p)`-ball of `v` is `(t, p)`-close to `v` whenever
`μ` is supported on connected graphs. -/
theorem mem_dfsBall_isClose {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ]
    (hconn : μ {F | F.Connected}ᶜ = 0) {t : ℕ} {p : ℝ} {v w : V}
    (hw : w ∈ dfsBall μ t p v) : IsClose μ t p v w := by
  have hle_ae : {G : TemporalGraph V | w ∈ temporalDFS G v t} ≤ᵐ[rstMeasure μ]
      {G : TemporalGraph V | ReachableIn G t v w} :=
    (rstMeasure_ae_mem μ hconn).mono fun _ hG hmem ↦
      mem_temporalDFS_reachableIn (fun s _ ↦ hG s) hmem
  exact ((mem_dfsBall_iff ..).mp hw).trans (by
    simp only [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle_ae))

/-- The temporal DFS `(t, p)`-ball of `v` is contained in the `(t, p)`-close set of `v`
whenever `μ` is supported on connected graphs. -/
theorem dfsBall_subset_closeSet {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ]
    (hconn : μ {F | F.Connected}ᶜ = 0) (t : ℕ) (p : ℝ) (v : V) :
    (dfsBall μ t p v : Set V) ⊆ closeSet μ t p v :=
  fun _ hw ↦ mem_dfsBall_isClose hconn (Finset.mem_coe.mp hw)

/-- Finset version of `dfsBall_subset_closeSet`: `dfsBall μ t p v ⊆ closeFinset μ t p v`. -/
theorem dfsBall_subset_closeFinset {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ]
    (hconn : μ {F | F.Connected}ᶜ = 0) (t : ℕ) (p : ℝ) (v : V) :
    dfsBall μ t p v ⊆ closeFinset μ t p v :=
  fun _ hw ↦ (mem_closeFinset_iff μ t p v _).mpr (mem_dfsBall_isClose hconn hw)

end DFSBall

end Papers.arxiv_2508_03361
