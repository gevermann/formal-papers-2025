module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan José Montellano-Ballesteros,
   Christian Rubio-Montiel, "On the dib-chromatic number of a digraph", arXiv:2511.08807v1,
   https://arxiv.org/abs/2511.08807. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08807.Defs

/-!
# Minimum Semidegree Bounds for Simple Bipartite Digraphs

Formalization of Section 3.1 ("On simple bipartite digraphs") of Juan José Montellano-Ballesteros
and Christian Rubio-Montiel, *On the dib-chromatic number of a digraph* (`arXiv:2511.08807v1`):
alternating/bad paths (`IsAltSourcePath`, `IsBadPath`), the alternating `C₆` obstruction
(`acyclicBColorable_three_of_altC6`, `not_exists_altC6`), Claims 12–17 (`b8`–`b4` and `2reg`:
`not_exists_badPath_eight`..`not_exists_badPath_four`, `isRegularOfDegree_two_of_dib_le_two`),
Theorem 11 (`three_le_dibChromaticNumber_of_isOriented_bipartite`), Corollary 18 with a `Fin 8`
witness (`dibChromaticNumber_eq_three_of_isOriented_bipartite_two_regular`,
`exists_isOriented_bipartite_two_regular_dib_three`), and Corollary 19
(`dibChromaticNumber_le_ncard_left_of_no_source_or_no_sink`).
-/

public section

namespace Papers.arxiv_2511_08807

open Set Finset

variable {V : Type*}

/-! ### Alternating Source Paths and Bad Paths -/

/-- A sequence `x : Fin k → V` of distinct vertices forms an alternating source-first path in `D`
if every even-indexed vertex points to its adjacent odd-indexed neighbors (`x 0 → x 1`, `x 2 → x 1`,
`x 2 → x 3`, ...). -/
def IsAltSourcePath (D : Digraph V) {k : ℕ} (x : Fin k → V) : Prop :=
  Function.Injective x ∧
    (∀ (i : ℕ) (h1 : 2 * i + 1 < k), D.Adj (x ⟨2 * i, by omega⟩) (x ⟨2 * i + 1, h1⟩)) ∧
    (∀ (i : ℕ) (h2 : 2 * i + 2 < k), D.Adj (x ⟨2 * i + 2, h2⟩) (x ⟨2 * i + 1, by omega⟩))

/-- Definitional unfolding of `IsAltSourcePath`. -/
lemma isAltSourcePath_def (D : Digraph V) {k : ℕ} (x : Fin k → V) :
    IsAltSourcePath D x = (Function.Injective x ∧
      (∀ (i : ℕ) (h1 : 2 * i + 1 < k), D.Adj (x ⟨2 * i, by omega⟩) (x ⟨2 * i + 1, h1⟩)) ∧
      (∀ (i : ℕ) (h2 : 2 * i + 2 < k), D.Adj (x ⟨2 * i + 2, h2⟩) (x ⟨2 * i + 1, by omega⟩))) := by
  rfl

/-- Characterization of `IsAltSourcePath`. -/
theorem isAltSourcePath_iff {D : Digraph V} {k : ℕ} {x : Fin k → V} :
    IsAltSourcePath D x ↔ Function.Injective x ∧
      (∀ (i : ℕ) (h1 : 2 * i + 1 < k), D.Adj (x ⟨2 * i, by omega⟩) (x ⟨2 * i + 1, h1⟩)) ∧
      (∀ (i : ℕ) (h2 : 2 * i + 2 < k), D.Adj (x ⟨2 * i + 2, h2⟩) (x ⟨2 * i + 1, by omega⟩)) := by
  rfl

/-- A bad path of order `k` in `D` is a vertex-disjoint alternating path in which vertices
alternate between sources and sinks along the path (either starting with a source or starting
with a sink). -/
def IsBadPath (D : Digraph V) {k : ℕ} (x : Fin k → V) : Prop :=
  IsAltSourcePath D x ∨ IsAltSourcePath D.reverse x

/-- Definitional unfolding of `IsBadPath`. -/
lemma isBadPath_def (D : Digraph V) {k : ℕ} (x : Fin k → V) :
    IsBadPath D x = (IsAltSourcePath D x ∨ IsAltSourcePath D.reverse x) := by rfl

/-- Characterization of `IsBadPath`. -/
theorem isBadPath_iff {D : Digraph V} {k : ℕ} {x : Fin k → V} :
    IsBadPath D x ↔ IsAltSourcePath D x ∨ IsAltSourcePath D.reverse x := by rfl

/-- Reversing `D` preserves bad paths. -/
@[simp]
theorem isBadPath_reverse_iff {D : Digraph V} {k : ℕ} {x : Fin k → V} :
    IsBadPath D.reverse x ↔ IsBadPath D x := by
  simp only [isBadPath_iff, Digraph.reverse_reverse, or_comm]

/-! ### Private Helpers -/

private theorem exists_two_mem_of_one_lt_ncard [Finite V] {s : Set V} (h : 1 < s.ncard) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  classical
  have := Fintype.ofFinite V; rw [Set.ncard_eq_toFinset_card'] at h
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp h
  exact ⟨a, Set.mem_toFinset.mp ha, b, Set.mem_toFinset.mp hb, hne⟩

private theorem one_lt_ncard_of_mem_ne [Finite V] {s : Set V} {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) : 1 < s.ncard := by
  classical
  have := Fintype.ofFinite V; rw [Set.ncard_eq_toFinset_card']
  exact Finset.one_lt_card.mpr ⟨a, Set.mem_toFinset.mpr ha, b, Set.mem_toFinset.mpr hb, hne⟩

private theorem mem_part_of_isAltSourcePath {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) {k : ℕ} {x : Fin k → V}
    (hx : IsAltSourcePath D x) (hk : 0 < k) (h0 : x ⟨0, hk⟩ ∈ A) :
    ∀ j : Fin k, (j.1 % 2 = 0 → x j ∈ A) ∧ (j.1 % 2 = 1 → x j ∈ B) := by
  intro ⟨n, hn⟩
  induction n with
  | zero => exact ⟨fun _ => h0, fun h => by dsimp only at h; omega⟩
  | succ m ih =>
    have hm : m < k := by omega
    obtain ⟨ih0, ih1⟩ := ih hm
    by_cases hev : m % 2 = 0
    · have hadj : D.Adj (x ⟨m, hm⟩) (x ⟨m + 1, hn⟩) := by
        have h := hx.2.1 (m / 2) (by omega)
        rwa [show (⟨2 * (m / 2), by omega⟩ : Fin k) = ⟨m, hm⟩ from Fin.ext (by dsimp; omega),
          show (⟨2 * (m / 2) + 1, by omega⟩ : Fin k) = ⟨m + 1, hn⟩ from
            Fin.ext (by dsimp; omega)] at h
      exact ⟨fun h => by dsimp only at h; omega, fun _ => hbip.mem_right_of_adj_left (ih0 hev) hadj⟩
    · have hadj : D.Adj (x ⟨m + 1, hn⟩) (x ⟨m, hm⟩) := by
        have h := hx.2.2 (m / 2) (by omega)
        rwa [show (⟨2 * (m / 2) + 2, by omega⟩ : Fin k) = ⟨m + 1, hn⟩ from
            Fin.ext (by dsimp; omega),
          show (⟨2 * (m / 2) + 1, by omega⟩ : Fin k) = ⟨m, hm⟩ from Fin.ext (by dsimp; omega)] at h
      exact ⟨fun _ => hbip.mem_left_of_adj_left (ih1 (by dsimp; omega)) hadj,
        fun h => by dsimp only at h; omega⟩

private theorem not_exists_badPath_wlog [Fintype V] {k : ℕ} (hk : 0 < k)
    (hmain : ∀ (D : Digraph V) (A B : Set V),
      IsBipartiteWith D A B → D.IsOriented → 2 ≤ D.minSemidegree → dibChromaticNumber D ≤ 2 →
      ∀ x : Fin k → V, IsAltSourcePath D x → x ⟨0, hk⟩ ∈ A → False)
    {D : Digraph V} {A B : Set V} (hbip : IsBipartiteWith D A B) (hor : D.IsOriented)
    (hdeg : 2 ≤ D.minSemidegree) (hdib : dibChromaticNumber D ≤ 2) :
    ¬ ∃ x : Fin k → V, IsBadPath D x := by
  rintro ⟨x, hpath | hpath⟩
  · rcases hbip.mem_or_mem (x ⟨0, hk⟩) with hA | hB
    exacts [hmain D A B hbip hor hdeg hdib x hpath hA,
      hmain D B A hbip.symm hor hdeg hdib x hpath hB]
  · have hor' := Digraph.isOriented_reverse_iff.mpr hor
    have hdeg' : 2 ≤ D.reverse.minSemidegree := by simpa using hdeg
    have hdib' : dibChromaticNumber D.reverse ≤ 2 := by simpa using hdib
    rcases hbip.mem_or_mem (x ⟨0, hk⟩) with hA | hB
    exacts [hmain D.reverse A B hbip.reverse hor' hdeg' hdib' x hpath hA,
      hmain D.reverse B A hbip.reverse.symm hor' hdeg' hdib' x hpath hB]

private theorem fin_cons_injective {k : ℕ} {x : Fin k → V} {y : V}
    (hx : Function.Injective x) (hy : ∀ i, y ≠ x i) :
    Function.Injective (Fin.cons (α := fun _ => V) y x) := fun i j hij => by
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => rfl | succ j' => exact False.elim (hy j' (by simpa using hij))
  | succ i' => cases j using Fin.cases with
    | zero => exact False.elim (hy i' (by simpa using hij.symm))
    | succ j' => exact congrArg Fin.succ (hx (by simpa using hij))

private theorem fin_snoc_injective {k : ℕ} {x : Fin k → V} {y : V}
    (hx : Function.Injective x) (hy : ∀ i, y ≠ x i) :
    Function.Injective (Fin.snoc (α := fun _ => V) x y) := fun i j hij => by
  cases i using Fin.lastCases with
  | last => cases j using Fin.lastCases with
    | last => rfl | cast j' => exact False.elim (hy j' (by simpa using hij))
  | cast i' => cases j using Fin.lastCases with
    | last => exact False.elim (hy i' (by simpa using hij.symm))
    | cast j' => exact congrArg Fin.castSucc (hx (by simpa using hij))

private theorem isAltSourcePath_prepend {D : Digraph V} {k : ℕ} (hk : 0 < k) {x : Fin k → V}
    (hx : IsAltSourcePath D x) {y : V} (hy : ∀ i : Fin k, y ≠ x i)
    (h0y : D.Adj (x ⟨0, hk⟩) y) :
    IsAltSourcePath D.reverse (Fin.cons (α := fun _ => V) y x) :=
  ⟨fin_cons_injective hx.1 hy,
    fun i hi => by rcases i with _ | j; exacts [h0y, hx.2.2 j (by omega)],
    fun i hi => hx.2.1 i (by omega)⟩

private theorem fin_snoc_val {n : ℕ} (x : Fin n → V) (y : V) {k : ℕ} (hk : k < n) :
    Fin.snoc (α := fun _ => V) x y ⟨k, by omega⟩ = x ⟨k, hk⟩ :=
  Fin.snoc_castSucc (α := fun _ => V) y x ⟨k, hk⟩

private theorem isAltSourcePath_append_odd {D : Digraph V} {m : ℕ} {x : Fin (2 * m + 1) → V}
    (hx : IsAltSourcePath D x) {y : V} (hy : ∀ i : Fin (2 * m + 1), y ≠ x i)
    (hlast : D.Adj (x ⟨2 * m, by omega⟩) y) :
    IsAltSourcePath D (Fin.snoc (α := fun _ => V) x y) := by
  refine ⟨fin_snoc_injective hx.1 hy, fun i hi => ?_, fun i hi => by
    rw [fin_snoc_val x y (by omega), fin_snoc_val x y (by omega)]; exact hx.2.2 i (by omega)⟩
  rw [fin_snoc_val x y (by omega)]
  by_cases him : i < m
  · rw [fin_snoc_val x y (by omega)]; exact hx.2.1 i (by omega)
  · obtain rfl : i = m := by omega
    rw [show (⟨2 * i + 1, hi⟩ : Fin (2 * i + 2)) = Fin.last (2 * i + 1) from rfl, Fin.snoc_last]
    exact hlast

private theorem isAltSourcePath_append_even {D : Digraph V} {m : ℕ} {x : Fin (2 * m + 2) → V}
    (hx : IsAltSourcePath D x) {y : V} (hy : ∀ i : Fin (2 * m + 2), y ≠ x i)
    (hlast : D.Adj y (x ⟨2 * m + 1, by omega⟩)) :
    IsAltSourcePath D (Fin.snoc (α := fun _ => V) x y) := by
  refine ⟨fin_snoc_injective hx.1 hy, fun i hi => by
    rw [fin_snoc_val x y (by omega), fin_snoc_val x y (by omega)]; exact hx.2.1 i (by omega),
    fun i hi => ?_⟩
  rw [fin_snoc_val x y (k := 2 * i + 1) (by omega)]
  by_cases him : i < m
  · rw [fin_snoc_val x y (k := 2 * i + 2) (by omega)]; exact hx.2.2 i (by omega)
  · obtain rfl : i = m := by omega
    rw [show (⟨2 * i + 2, hi⟩ : Fin (2 * i + 3)) = Fin.last (2 * i + 2) from rfl, Fin.snoc_last]
    exact hlast

private theorem injective_of_alt_bipartite {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) {k : ℕ} {x : Fin k → V}
    (hpart : ∀ i : Fin k, (i.1 % 2 = 0 → x i ∈ A) ∧ (i.1 % 2 = 1 → x i ∈ B))
    (heven : ∀ i j : Fin k, i.1 % 2 = 0 → j.1 % 2 = 0 → i < j → x i ≠ x j)
    (hodd : ∀ i j : Fin k, i.1 % 2 = 1 → j.1 % 2 = 1 → i < j → x i ≠ x j) :
    Function.Injective x := by
  have hlt : ∀ i j : Fin k, i < j → x i ≠ x j := fun i j hij hEq => by
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · exact heven i j hi hj hij hEq
    · exact hbip.not_mem_right ((hpart i).1 hi) (hEq ▸ (hpart j).2 (by omega))
    · exact hbip.not_mem_right ((hpart j).1 hj) (hEq.symm ▸ (hpart i).2 (by omega))
    · exact hodd i j (by omega) (by omega) hij hEq
  intro i j hEq; by_contra hne
  rcases lt_or_gt_of_ne hne with h | h <;> [exact hlt i j h hEq; exact hlt j i h hEq.symm]

private theorem isAltSourcePath_four_of_bipartite {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) {a0 b1 a2 b3 : V}
    (ha0 : a0 ∈ A) (hb1 : b1 ∈ B) (ha2 : a2 ∈ A) (hb3 : b3 ∈ B) (ha : a0 ≠ a2) (hb : b1 ≠ b3)
    (h01 : D.Adj a0 b1) (h21 : D.Adj a2 b1) (h23 : D.Adj a2 b3) :
    IsAltSourcePath D ![a0, b1, a2, b3] :=
  ⟨injective_of_alt_bipartite hbip (fun i => by fin_cases i <;> simp [ha0, hb1, ha2, hb3])
    (fun i j hi hj h => by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j hi hj h => by fin_cases i <;> fin_cases j <;> simp_all),
    fun i hi => match i, hi with | 0, _ => h01 | 1, _ => h23,
    fun i hi => match i, hi with | 0, _ => h21⟩

private theorem isAltSourcePath_five_of_bipartite {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) {a0 b1 a2 b3 a4 : V}
    (ha0 : a0 ∈ A) (hb1 : b1 ∈ B) (ha2 : a2 ∈ A) (hb3 : b3 ∈ B) (ha4 : a4 ∈ A)
    (h02 : a0 ≠ a2) (h04 : a0 ≠ a4) (h24 : a2 ≠ a4) (h13 : b1 ≠ b3)
    (h01 : D.Adj a0 b1) (h21 : D.Adj a2 b1) (h23 : D.Adj a2 b3) (h43 : D.Adj a4 b3) :
    IsAltSourcePath D ![a0, b1, a2, b3, a4] :=
  ⟨injective_of_alt_bipartite hbip (fun i => by fin_cases i <;> simp [ha0, hb1, ha2, hb3, ha4])
    (fun i j hi hj h => by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j hi hj h => by fin_cases i <;> fin_cases j <;> simp_all),
    fun i hi => match i, hi with | 0, _ => h01 | 1, _ => h23,
    fun i hi => match i, hi with | 0, _ => h21 | 1, _ => h43⟩

private theorem isAltSourcePath_six_of_bipartite {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) {a0 b1 a2 b3 a4 b5 : V}
    (ha0 : a0 ∈ A) (hb1 : b1 ∈ B) (ha2 : a2 ∈ A) (hb3 : b3 ∈ B) (ha4 : a4 ∈ A) (hb5 : b5 ∈ B)
    (h02 : a0 ≠ a2) (h04 : a0 ≠ a4) (h24 : a2 ≠ a4)
    (h13 : b1 ≠ b3) (h15 : b1 ≠ b5) (h35 : b3 ≠ b5)
    (h01 : D.Adj a0 b1) (h21 : D.Adj a2 b1) (h23 : D.Adj a2 b3)
    (h43 : D.Adj a4 b3) (h45 : D.Adj a4 b5) :
    IsAltSourcePath D ![a0, b1, a2, b3, a4, b5] :=
  ⟨injective_of_alt_bipartite hbip
    (fun i => by fin_cases i <;> simp [ha0, hb1, ha2, hb3, ha4, hb5])
    (fun i j hi hj h => by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j hi hj h => by fin_cases i <;> fin_cases j <;> simp_all),
    fun i hi => match i, hi with | 0, _ => h01 | 1, _ => h23 | 2, _ => h45,
    fun i hi => match i, hi with | 0, _ => h21 | 1, _ => h43⟩

private theorem exists_two_outNeighbors [Fintype V] {D : Digraph V}
    (hdeg : 2 ≤ D.minSemidegree) (v : V) :
    ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ D.Adj v y₁ ∧ D.Adj v y₂ := by
  have h2 : 2 ≤ D.outDegree v := le_trans hdeg (D.minSemidegree_le_outDegree v)
  rw [Digraph.outDegree_eq_ncard] at h2
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ :=
    exists_two_mem_of_one_lt_ncard (by omega : 1 < (D.outNeighborSet v).ncard)
  exact ⟨y₁, y₂, hne, hy₁, hy₂⟩

private theorem exists_outNeighbor_ne [Fintype V] {D : Digraph V}
    (hdeg : 2 ≤ D.minSemidegree) (v u : V) : ∃ y : V, y ≠ u ∧ D.Adj v y := by
  obtain ⟨y₁, y₂, hne, hy₁, hy₂⟩ := exists_two_outNeighbors hdeg v
  by_cases h1 : y₁ = u
  exacts [⟨y₂, fun h2 => hne (h1.trans h2.symm), hy₂⟩, ⟨y₁, h1, hy₁⟩]

private theorem exists_two_inNeighbors [Fintype V] {D : Digraph V}
    (hdeg : 2 ≤ D.minSemidegree) (v : V) :
    ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ D.Adj y₁ v ∧ D.Adj y₂ v :=
  exists_two_outNeighbors (D := D.reverse) (by simpa using hdeg) v

private theorem exists_inNeighbor_ne [Fintype V] {D : Digraph V}
    (hdeg : 2 ≤ D.minSemidegree) (v u : V) : ∃ y : V, y ≠ u ∧ D.Adj y v :=
  exists_outNeighbor_ne (D := D.reverse) (by simpa using hdeg) v u

private theorem outNeighbor_mem_pair_of_outDegree_eq_two [Fintype V] {D : Digraph V}
    {v y₁ y₂ w : V} (hdeg : D.outDegree v = 2) (hne : y₁ ≠ y₂)
    (h1 : D.Adj v y₁) (h2 : D.Adj v y₂) (hw : D.Adj v w) : w = y₁ ∨ w = y₂ := by
  by_contra hnot; push Not at hnot
  have hsub : ({y₁, y₂, w} : Set V) ⊆ D.outNeighborSet v := fun u hu => by
    rcases hu with rfl | rfl | rfl <;> assumption
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem (by simp [hne, Ne.symm hnot.1]),
    Set.ncard_insert_of_notMem (by simp [Ne.symm hnot.2]), Set.ncard_singleton,
    ← Digraph.outDegree_eq_ncard, hdeg] at hle; omega

private theorem isBColoring_fin3 {D : Digraph V} {c : V → Fin 3} (p0 p1 p2 m0 m1 m2 : V)
    (hp0 : c p0 = 0) (hp1 : c p1 = 1) (hp2 : c p2 = 2)
    (hm0 : c m0 = 0) (hm1 : c m1 = 1) (hm2 : c m2 = 2)
    (hp01 : ∃ w, D.Adj p0 w ∧ c w = 1) (hp02 : ∃ w, D.Adj p0 w ∧ c w = 2)
    (hp10 : ∃ w, D.Adj p1 w ∧ c w = 0) (hp12 : ∃ w, D.Adj p1 w ∧ c w = 2)
    (hp20 : ∃ w, D.Adj p2 w ∧ c w = 0) (hp21 : ∃ w, D.Adj p2 w ∧ c w = 1)
    (hm01 : ∃ w, D.Adj w m0 ∧ c w = 1) (hm02 : ∃ w, D.Adj w m0 ∧ c w = 2)
    (hm10 : ∃ w, D.Adj w m1 ∧ c w = 0) (hm12 : ∃ w, D.Adj w m1 ∧ c w = 2)
    (hm20 : ∃ w, D.Adj w m2 ∧ c w = 0) (hm21 : ∃ w, D.Adj w m2 ∧ c w = 1) :
    IsBColoring D c :=
  isBColoring_iff.mpr fun i => by
    fin_cases i
    · exact ⟨⟨p0, hp0, isBPlusVertex_iff.mpr fun j hj => by
          fin_cases j; exacts [False.elim (hj hp0.symm), hp01, hp02]⟩,
        ⟨m0, hm0, isBMinusVertex_iff.mpr fun j hj => by
          fin_cases j; exacts [False.elim (hj hm0.symm), hm01, hm02]⟩⟩
    · exact ⟨⟨p1, hp1, isBPlusVertex_iff.mpr fun j hj => by
          fin_cases j; exacts [hp10, False.elim (hj hp1.symm), hp12]⟩,
        ⟨m1, hm1, isBMinusVertex_iff.mpr fun j hj => by
          fin_cases j; exacts [hm10, False.elim (hj hm1.symm), hm12]⟩⟩
    · exact ⟨⟨p2, hp2, isBPlusVertex_iff.mpr fun j hj => by
          fin_cases j; exacts [hp20, hp21, False.elim (hj hp2.symm)]⟩,
        ⟨m2, hm2, isBMinusVertex_iff.mpr fun j hj => by
          fin_cases j; exacts [hm20, hm21, False.elim (hj hm2.symm)]⟩⟩

private theorem acyclicBColorable_three_of_fin3 {D : Digraph V} (c : V → Fin 3)
    (h0 : (D.induce (c ⁻¹' {0})).IsAcyclic) (h1 : (D.induce (c ⁻¹' {1})).IsAcyclic)
    (h2 : (D.induce (c ⁻¹' {2})).IsAcyclic) (hbc : IsBColoring D c) : AcyclicBColorable D 3 :=
  acyclicBColorable_iff.mpr ⟨c, isAcyclicBColoring_iff.mpr
    ⟨Digraph.isAcyclicColoring_iff.mpr fun i => by fin_cases i <;> assumption, hbc⟩⟩

private theorem false_of_fin3_coloring [Finite V] {D : Digraph V}
    (hdib : dibChromaticNumber D ≤ 2) (c : V → Fin 3)
    (h0 : (D.induce (c ⁻¹' {0})).IsAcyclic) (h1 : (D.induce (c ⁻¹' {1})).IsAcyclic)
    (h2 : (D.induce (c ⁻¹' {2})).IsAcyclic) (hbc : IsBColoring D c) : False := by
  have hle := le_dibChromaticNumber_of_acyclicBColorable
    (acyclicBColorable_three_of_fin3 c h0 h1 h2 hbc); omega

private theorem isAcyclic_color_uniq_left {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) {c : V → Fin 3} {i : Fin 3} (a : V)
    (h : ∀ w, c w = i → w ∈ A → w = a) : (D.induce (c ⁻¹' {i})).IsAcyclic :=
  hbip.isAcyclic_induce_of_subsingleton_left hor fun u ⟨hu, huA⟩ v ⟨hv, hvA⟩ =>
    (h u hu huA).trans (h v hv hvA).symm

private theorem isAcyclic_color_uniq_right {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) {c : V → Fin 3} {i : Fin 3} (b : V)
    (h : ∀ w, c w = i → w ∈ B → w ∉ A → w = b) : (D.induce (c ⁻¹' {i})).IsAcyclic :=
  hbip.isAcyclic_induce_of_subsingleton_right hor fun u ⟨hu, huB⟩ v ⟨hv, hvB⟩ =>
    (h u hu huB (hbip.not_mem_left huB)).trans (h v hv hvB (hbip.not_mem_left hvB)).symm

private theorem isAcyclic_color_sink_uniq_left {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) {c : V → Fin 3} {i : Fin 3} (v a : V)
    (hsink : ∀ w, c w = i → ¬ D.Adj v w) (h : ∀ w, c w = i → w ≠ v → w ∈ A → w = a) :
    (D.induce (c ⁻¹' {i})).IsAcyclic :=
  isAcyclic_induce_of_sink_in (v := v) (fun w hw => hsink w hw)
    (hbip.isAcyclic_induce_of_subsingleton_left hor fun u ⟨⟨hu, huv⟩, huA⟩ w ⟨⟨hw, hwv⟩, hwA⟩ =>
      (h u hu huv huA).trans (h w hw hwv hwA).symm)

private theorem isAcyclic_color_two_sinks_uniq_left {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) {c : V → Fin 3} {i : Fin 3}
    (v₁ v₂ a : V) (hsink1 : ∀ w, c w = i → ¬ D.Adj v₁ w)
    (hsink2 : ∀ w, c w = i → w ≠ v₁ → ¬ D.Adj v₂ w)
    (h : ∀ w, c w = i → w ≠ v₁ → w ≠ v₂ → w ∈ A → w = a) :
    (D.induce (c ⁻¹' {i})).IsAcyclic :=
  isAcyclic_induce_of_sink_in (v := v₁) (fun w hw => hsink1 w hw)
    (isAcyclic_induce_of_sink_in (v := v₂) (fun w ⟨hw, hw1⟩ => hsink2 w hw hw1)
      (hbip.isAcyclic_induce_of_subsingleton_left hor
        fun u ⟨⟨⟨hu, hu1⟩, hu2⟩, huA⟩ w ⟨⟨⟨hw, hw1⟩, hw2⟩, hwA⟩ =>
          (h u hu hu1 hu2 huA).trans (h w hw hw1 hw2 hwA).symm))

/-! ### Alternating `C₆` Obstruction -/

/-- An oriented bipartite digraph containing an alternating `C₆` (three distinct sources
`a₁, a₂, a₃ ∈ A` and three distinct sinks `b₁, b₂, b₃ ∈ B` with cyclic arcs `a₁ → b₁, b₂`,
`a₂ → b₂, b₃`, `a₃ → b₃, b₁`) admits an acyclic `b`-coloring with `3` colors. -/
theorem acyclicBColorable_three_of_altC6 {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) {a₁ a₂ a₃ b₁ b₂ b₃ : V}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (h11 : D.Adj a₁ b₁) (h12 : D.Adj a₁ b₂) (h22 : D.Adj a₂ b₂)
    (h23 : D.Adj a₂ b₃) (h33 : D.Adj a₃ b₃) (h31 : D.Adj a₃ b₁) :
    AcyclicBColorable D 3 := by
  classical
  have hab : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => hbip.not_mem_right ha (h ▸ hb)
  let c : V → Fin 3 := fun v =>
    if v = a₃ ∨ v = b₂ then 1 else if v = a₂ ∨ v = b₁ then 2
    else if v = b₃ then 0 else if v ∈ A then 0 else 2
  have hca₁ : c a₁ = 0 := by
    simp [c, ha13, ha12, ha₁, hab a₁ ha₁ b₂ hb₂, hab a₁ ha₁ b₁ hb₁, hab a₁ ha₁ b₃ hb₃]
  have hca₂ : c a₂ = 2 := by simp [c, ha23, hab a₂ ha₂ b₂ hb₂]
  have ⟨hca₃, hcb₂⟩ : c a₃ = 1 ∧ c b₂ = 1 := ⟨by simp [c], by simp [c]⟩
  have hcb₁ : c b₁ = 2 := by simp [c, hb12, (hab a₃ ha₃ b₁ hb₁).symm]
  have hcb₃ : c b₃ = 0 := by
    simp [c, hb23.symm, hb13.symm, (hab a₃ ha₃ b₃ hb₃).symm, (hab a₂ ha₂ b₃ hb₃).symm]
  refine acyclicBColorable_three_of_fin3 c ?_ ?_ ?_
    (isBColoring_fin3 a₁ a₃ a₂ b₃ b₂ b₁ hca₁ hca₃ hca₂ hcb₃ hcb₂ hcb₁
      ⟨b₂, h12, hcb₂⟩ ⟨b₁, h11, hcb₁⟩ ⟨b₃, h33, hcb₃⟩ ⟨b₁, h31, hcb₁⟩
      ⟨b₃, h23, hcb₃⟩ ⟨b₂, h22, hcb₂⟩ ⟨a₃, h33, hca₃⟩ ⟨a₂, h23, hca₂⟩
      ⟨a₁, h12, hca₁⟩ ⟨a₂, h22, hca₂⟩ ⟨a₁, h11, hca₁⟩ ⟨a₃, h31, hca₃⟩)
  · exact isAcyclic_color_uniq_right hbip hor b₃ fun w hw _ hwA => by
      by_contra h; simp only [c, h, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
  · exact isAcyclic_color_uniq_left hbip hor a₃ fun w hw hwA => by
      have hwb := hab w hwA b₂ hb₂
      by_contra h; simp only [c, h, hwb, or_self, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
  · exact isAcyclic_color_uniq_left hbip hor a₂ fun w hw hwA => by
      have hwb := hab w hwA b₁ hb₁
      by_contra h
      simp only [c, h, hwb, or_self, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw

/-- An oriented bipartite digraph with `dibChromaticNumber D ≤ 2` contains no alternating `C₆`. -/
theorem not_exists_altC6 [Finite V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) (hdib : dibChromaticNumber D ≤ 2)
    {a₁ a₂ a₃ b₁ b₂ b₃ : V}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (h11 : D.Adj a₁ b₁) (h12 : D.Adj a₁ b₂) (h22 : D.Adj a₂ b₂)
    (h23 : D.Adj a₂ b₃) (h33 : D.Adj a₃ b₃) (h31 : D.Adj a₃ b₁) : False := by
  have hle := le_dibChromaticNumber_of_acyclicBColorable
    (acyclicBColorable_three_of_altC6 hbip hor ha₁ ha₂ ha₃ hb₁ hb₂ hb₃
      ha12 ha13 ha23 hb12 hb13 hb23 h11 h12 h22 h23 h33 h31)
  omega

/-! ### Claims 12–17 of Theorem 11 -/

/-- An oriented bipartite digraph with minimum semidegree at least `2` and
`dibChromaticNumber D ≤ 2` has no bad path of order `8`. -/
theorem not_exists_badPath_eight [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented)
    (hdeg : 2 ≤ D.minSemidegree) (hdib : dibChromaticNumber D ≤ 2) :
    ¬ ∃ x : Fin 8 → V, IsBadPath D x := by
  refine not_exists_badPath_wlog (by omega : 0 < 8) (fun D A B hbip hor _ hdib x hx h0 => ?_)
    hbip hor hdeg hdib
  classical
  have hpart := mem_part_of_isAltSourcePath hbip hx (by omega) h0
  have hA0 := (hpart 0).1 rfl; have hB1 := (hpart 1).2 rfl
  have hB5 := (hpart 5).2 rfl; have hA6 := (hpart 6).1 rfl; have hB7 := (hpart 7).2 rfl
  let c : V → Fin 3 := fun v =>
    if v = x 1 ∨ v = x 4 ∨ v = x 7 then 1 else if v = x 2 ∨ v = x 5 then 2
    else if v = x 3 then 0 else if v ∈ A then 0 else 2
  have ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ : c (x 0) = 0 ∧ c (x 1) = 1 ∧ c (x 2) = 2 ∧
      c (x 3) = 0 ∧ c (x 4) = 1 ∧ c (x 5) = 2 ∧ c (x 6) = 0 ∧ c (x 7) = 1 := by
    simp [c, hA0, hA6, hx.1.eq_iff]
  refine false_of_fin3_coloring hdib c ?_ ?_ ?_
    (isBColoring_fin3 (x 6) (x 4) (x 2) (x 3) (x 1) (x 5) hc6 hc4 hc2 hc3 hc1 hc5
      ⟨x 7, hx.2.1 3 (by omega), hc7⟩ ⟨x 5, hx.2.2 2 (by omega), hc5⟩
      ⟨x 3, hx.2.2 1 (by omega), hc3⟩ ⟨x 5, hx.2.1 2 (by omega), hc5⟩
      ⟨x 3, hx.2.1 1 (by omega), hc3⟩ ⟨x 1, hx.2.2 0 (by omega), hc1⟩
      ⟨x 4, hx.2.2 1 (by omega), hc4⟩ ⟨x 2, hx.2.1 1 (by omega), hc2⟩
      ⟨x 0, hx.2.1 0 (by omega), hc0⟩ ⟨x 2, hx.2.2 0 (by omega), hc2⟩
      ⟨x 6, hx.2.2 2 (by omega), hc6⟩ ⟨x 4, hx.2.1 2 (by omega), hc4⟩)
  · exact isAcyclic_color_uniq_right hbip hor (x 3) fun w hw _ hwA => by
      by_contra h; simp only [c, h, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
  · exact isAcyclic_color_uniq_left hbip hor (x 4) fun w hw hwA => by
      have h1 : w ≠ x 1 := fun h => hbip.not_mem_right hwA (h ▸ hB1)
      have h7 : w ≠ x 7 := fun h => hbip.not_mem_right hwA (h ▸ hB7); by_contra h
      simp only [c, h1, h, h7, or_self, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
  · exact isAcyclic_color_uniq_left hbip hor (x 2) fun w hw hwA => by
      have h5 : w ≠ x 5 := fun h => hbip.not_mem_right hwA (h ▸ hB5); by_contra h
      simp only [c, h, h5, or_self, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw

/-- An oriented bipartite digraph with minimum semidegree at least `2` and
`dibChromaticNumber D ≤ 2` has no bad path of order `7`. -/
theorem not_exists_badPath_seven [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented)
    (hdeg : 2 ≤ D.minSemidegree) (hdib : dibChromaticNumber D ≤ 2) :
    ¬ ∃ x : Fin 7 → V, IsBadPath D x := by
  refine not_exists_badPath_wlog (by omega : 0 < 7) (fun D A B hbip hor hdeg hdib x hx h0 => ?_)
    hbip hor hdeg hdib
  classical
  have hpart := mem_part_of_isAltSourcePath hbip hx (by omega) h0
  have hA0 := (hpart 0).1 rfl; have hB1 := (hpart 1).2 rfl; have hA2 := (hpart 2).1 rfl
  have hB3 := (hpart 3).2 rfl; have hA4 := (hpart 4).1 rfl; have hB5 := (hpart 5).2 rfl
  have hA6 := (hpart 6).1 rfl
  have h01 := hx.2.1 0 (by omega); have h21 := hx.2.2 0 (by omega); have h23 := hx.2.1 1 (by omega)
  have h43 := hx.2.2 1 (by omega); have h45 := hx.2.1 2 (by omega); have h65 := hx.2.2 2 (by omega)
  have hne : ∀ i j : Fin 7, i ≠ j → x i ≠ x j := fun _ _ h => hx.1.ne h
  have hab : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => hbip.not_mem_right ha (h ▸ hb)
  have hnot_range_B : ∀ y ∈ B, y ≠ x 1 → y ≠ x 3 → y ≠ x 5 → ∀ i : Fin 7, y ≠ x i :=
    fun y hyB h1 h3 h5 i => by
      fin_cases i <;> [exact (hab _ hA0 _ hyB).symm; exact h1; exact (hab _ hA2 _ hyB).symm;
        exact h3; exact (hab _ hA4 _ hyB).symm; exact h5; exact (hab _ hA6 _ hyB).symm]
  have hnb6 : ∀ y, D.Adj (x 6) y → y = x 1 ∨ y = x 3 ∨ y = x 5 := fun y h6y => by
    by_contra hnot; push Not at hnot
    exact not_exists_badPath_eight hbip hor hdeg hdib ⟨Fin.snoc x y, Or.inl
      (isAltSourcePath_append_odd (m := 3) hx
        (hnot_range_B y (hbip.mem_right_of_adj_left hA6 h6y) hnot.1 hnot.2.1 hnot.2.2) h6y)⟩
  have hnot61 : ¬ D.Adj (x 6) (x 1) := fun h61 =>
    not_exists_altC6 hbip hor hdib hA2 hA4 hA6 hB1 hB3 hB5 (hne 2 4 (by decide))
      (hne 2 6 (by decide)) (hne 4 6 (by decide)) (hne 1 3 (by decide)) (hne 1 5 (by decide))
      (hne 3 5 (by decide)) h21 h23 h43 h45 h65 h61
  have hnb6' : ∀ y, D.Adj (x 6) y → y = x 3 ∨ y = x 5 := fun y h6y =>
    (hnb6 y h6y).resolve_left fun h => hnot61 (h ▸ h6y)
  have h63 : D.Adj (x 6) (x 3) := by
    obtain ⟨y, hyne, h6y⟩ := exists_outNeighbor_ne hdeg (x 6) (x 5)
    rcases hnb6' y h6y with rfl | rfl <;> [exact h6y; exact False.elim (hyne rfl)]
  have hnb0 : ∀ y, D.Adj (x 0) y → y = x 1 ∨ y = x 3 ∨ y = x 5 := fun y h0y => by
    by_contra hnot; push Not at hnot
    exact not_exists_badPath_eight hbip hor hdeg hdib ⟨Fin.cons y x, Or.inr
      (isAltSourcePath_prepend (by omega) hx
        (hnot_range_B y (hbip.mem_right_of_adj_left hA0 h0y) hnot.1 hnot.2.1 hnot.2.2) h0y)⟩
  have hnot05 : ¬ D.Adj (x 0) (x 5) := fun h05 =>
    not_exists_altC6 hbip hor hdib hA2 hA4 hA0 hB1 hB3 hB5 (hne 2 4 (by decide))
      (hne 2 0 (by decide)) (hne 4 0 (by decide)) (hne 1 3 (by decide)) (hne 1 5 (by decide))
      (hne 3 5 (by decide)) h21 h23 h43 h45 h05 h01
  have h03 : D.Adj (x 0) (x 3) := by
    obtain ⟨y, hyne, h0y⟩ := exists_outNeighbor_ne hdeg (x 0) (x 1)
    rcases hnb0 y h0y with rfl | rfl | rfl
    exacts [False.elim (hyne rfl), h0y, False.elim (hnot05 h0y)]
  obtain ⟨z₁, z₂, hz12, h3z1, h3z2⟩ := exists_two_outNeighbors hdeg (x 3)
  have hout3 : ∀ z, D.Adj (x 3) z → z ∈ A ∧ z ≠ x 0 ∧ z ≠ x 2 ∧ z ≠ x 4 ∧ z ≠ x 6 := fun z h3z =>
    ⟨hbip.mem_left_of_adj_right hB3 h3z, fun h => hor.not_adj_symm h03 (h ▸ h3z),
      fun h => hor.not_adj_symm h23 (h ▸ h3z), fun h => hor.not_adj_symm h43 (h ▸ h3z),
      fun h => hor.not_adj_symm h63 (h ▸ h3z)⟩
  obtain ⟨hz₁A, hz1_0, hz1_2, hz1_4, _⟩ := hout3 z₁ h3z1
  obtain ⟨hz₂A, hz2_0, _, hz2_4, hz2_6⟩ := hout3 z₂ h3z2
  let c : V → Fin 3 := fun v =>
    if v = x 0 ∨ v = x 3 ∨ v = x 4 then 0 else if v = x 1 ∨ v = x 6 ∨ v = z₁ then 1
    else if v = x 5 then 2 else if v ∈ A then 2 else 1
  have ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ : c (x 0) = 0 ∧ c (x 1) = 1 ∧ c (x 2) = 2 ∧
      c (x 3) = 0 ∧ c (x 4) = 0 ∧ c (x 5) = 2 ∧ c (x 6) = 1 := by
    simp [c, hA2, hx.1.eq_iff, hz1_2.symm, (hab z₁ hz₁A (x 5) hB5).symm]
  have hcz1 : c z₁ = 1 := by simp [c, hz1_0, hz1_4, hab z₁ hz₁A (x 3) hB3]
  have hcz2 : c z₂ = 2 := by
    simp [c, hz₂A, hz2_0, hz2_4, hz2_6, hz12.symm,
      hab z₂ hz₂A (x 3) hB3, hab z₂ hz₂A (x 1) hB1, hab z₂ hz₂A (x 5) hB5]
  refine false_of_fin3_coloring hdib c ?_ ?_ ?_
    (isBColoring_fin3 (x 3) (x 6) (x 2) (x 3) (x 1) (x 5) hc3 hc6 hc2 hc3 hc1 hc5
      ⟨z₁, h3z1, hcz1⟩ ⟨z₂, h3z2, hcz2⟩ ⟨x 3, h63, hc3⟩ ⟨x 5, h65, hc5⟩
      ⟨x 3, h23, hc3⟩ ⟨x 1, h21, hc1⟩ ⟨x 6, h63, hc6⟩ ⟨x 2, h23, hc2⟩
      ⟨x 0, h01, hc0⟩ ⟨x 2, h21, hc2⟩ ⟨x 4, h45, hc4⟩ ⟨x 6, h65, hc6⟩)
  · exact isAcyclic_color_uniq_right hbip hor (x 3) fun w hw hwB _ => by
      have h0' := (hab (x 0) hA0 w hwB).symm; have h4' := (hab (x 4) hA4 w hwB).symm; by_contra h
      simp only [c, h0', h, h4', or_self, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
  · refine isAcyclic_color_sink_uniq_left hbip hor (x 6) z₁ (fun w hw h6w => ?_) ?_
    · rcases hnb6' w h6w with rfl | rfl <;> [simp [hc3] at hw; simp [hc5] at hw]
    · intro w hw hw6 hwA; have hw1' := hab w hwA (x 1) hB1; by_contra h
      simp only [c, hw1', hw6, h, or_self, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
  · exact isAcyclic_color_uniq_right hbip hor (x 5) fun w hw _ hwA => by
      by_contra h; simp only [c, h, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw

/-- An oriented bipartite digraph with minimum semidegree at least `2` and
`dibChromaticNumber D ≤ 2` has no bad path of order `6`. -/
theorem not_exists_badPath_six [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented)
    (hdeg : 2 ≤ D.minSemidegree) (hdib : dibChromaticNumber D ≤ 2) :
    ¬ ∃ x : Fin 6 → V, IsBadPath D x := by
  refine not_exists_badPath_wlog (by omega : 0 < 6) (fun D A B hbip hor hdeg hdib x hx h0 => ?_)
    hbip hor hdeg hdib
  classical
  have hpart := mem_part_of_isAltSourcePath hbip hx (by omega) h0
  have hA0 := (hpart 0).1 rfl; have hB1 := (hpart 1).2 rfl; have hA2 := (hpart 2).1 rfl
  have hB3 := (hpart 3).2 rfl; have hA4 := (hpart 4).1 rfl; have hB5 := (hpart 5).2 rfl
  have h01 := hx.2.1 0 (by omega); have h21 := hx.2.2 0 (by omega)
  have h23 := hx.2.1 1 (by omega); have h43 := hx.2.2 1 (by omega); have h45 := hx.2.1 2 (by omega)
  have hne : ∀ i j : Fin 6, i ≠ j → x i ≠ x j := fun _ _ h => hx.1.ne h
  have hab : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => hbip.not_mem_right ha (h ▸ hb)
  have hnot05 : ¬ D.Adj (x 0) (x 5) := fun h05 =>
    not_exists_altC6 hbip hor hdib hA2 hA4 hA0 hB1 hB3 hB5 (hne 2 4 (by decide))
      (hne 2 0 (by decide)) (hne 4 0 (by decide)) (hne 1 3 (by decide)) (hne 1 5 (by decide))
      (hne 3 5 (by decide)) h21 h23 h43 h45 h05 h01
  have h03 : D.Adj (x 0) (x 3) := by
    obtain ⟨y, hy1, h0y⟩ := exists_outNeighbor_ne hdeg (x 0) (x 1)
    by_cases h3 : y = x 3; · exact h3 ▸ h0y
    by_cases h5 : y = x 5; · exact False.elim (hnot05 (h5 ▸ h0y))
    have hyB := hbip.mem_right_of_adj_left hA0 h0y
    have hy : ∀ i : Fin 6, y ≠ x i := fun i => by
      fin_cases i <;> [exact (hab _ hA0 _ hyB).symm; exact hy1; exact (hab _ hA2 _ hyB).symm;
        exact h3; exact (hab _ hA4 _ hyB).symm; exact h5]
    exact False.elim (not_exists_badPath_seven hbip hor hdeg hdib
      ⟨Fin.cons y x, Or.inr (isAltSourcePath_prepend (by omega) hx hy h0y)⟩)
  have h25 : D.Adj (x 2) (x 5) := by
    obtain ⟨u, hu4, hu5⟩ := exists_inNeighbor_ne hdeg (x 5) (x 4)
    by_cases h2 : u = x 2; · exact h2 ▸ hu5
    by_cases h0' : u = x 0; · exact False.elim (hnot05 (h0' ▸ hu5))
    have huA := hbip.mem_left_of_adj_left hB5 hu5
    have hu : ∀ i : Fin 6, u ≠ x i := fun i => by
      fin_cases i <;> [exact h0'; exact hab _ huA _ hB1; exact h2; exact hab _ huA _ hB3;
        exact hu4; exact hab _ huA _ hB5]
    exact False.elim (not_exists_badPath_seven hbip hor hdeg hdib
      ⟨Fin.snoc x u, Or.inl (isAltSourcePath_append_even (m := 2) hx hu hu5)⟩)
  let c : V → Fin 3 := fun v =>
    if v = x 2 ∨ v = x 3 then 1 else if v = x 4 ∨ v = x 1 then 2
    else if v = x 5 then 0 else if v ∈ A then 0 else 2
  have ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ : c (x 0) = 0 ∧ c (x 1) = 2 ∧ c (x 2) = 1 ∧
      c (x 3) = 1 ∧ c (x 4) = 2 ∧ c (x 5) = 0 := by simp [c, hA0, hx.1.eq_iff]
  refine false_of_fin3_coloring hdib c ?_ ?_ ?_
    (isBColoring_fin3 (x 0) (x 2) (x 4) (x 5) (x 3) (x 1) hc0 hc2 hc4 hc5 hc3 hc1
      ⟨x 3, h03, hc3⟩ ⟨x 1, h01, hc1⟩ ⟨x 5, h25, hc5⟩ ⟨x 1, h21, hc1⟩
      ⟨x 5, h45, hc5⟩ ⟨x 3, h43, hc3⟩ ⟨x 2, h25, hc2⟩ ⟨x 4, h45, hc4⟩
      ⟨x 0, h03, hc0⟩ ⟨x 4, h43, hc4⟩ ⟨x 0, h01, hc0⟩ ⟨x 2, h21, hc2⟩)
  · exact isAcyclic_color_uniq_right hbip hor (x 5) fun w hw _ hwA => by
      by_contra h; simp only [c, h, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
  · exact isAcyclic_color_uniq_left hbip hor (x 2) fun w hw hwA => by
      have h3 := hab w hwA (x 3) hB3; by_contra h
      simp only [c, h, h3, or_self, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
  · exact isAcyclic_color_uniq_left hbip hor (x 4) fun w hw hwA => by
      have h1 := hab w hwA (x 1) hB1; by_contra h
      simp only [c, h, h1, or_self, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw

/-- An oriented bipartite digraph with minimum semidegree at least `2` and
`dibChromaticNumber D ≤ 2` has no bad path of order `5`. -/
theorem not_exists_badPath_five [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented)
    (hdeg : 2 ≤ D.minSemidegree) (hdib : dibChromaticNumber D ≤ 2) :
    ¬ ∃ x : Fin 5 → V, IsBadPath D x := by
  refine not_exists_badPath_wlog (by omega : 0 < 5) (fun D A B hbip hor hdeg hdib x hx h0 => ?_)
    hbip hor hdeg hdib
  classical
  have hpart := mem_part_of_isAltSourcePath hbip hx (by omega) h0
  have hA0 := (hpart 0).1 rfl; have hB1 := (hpart 1).2 rfl; have hA2 := (hpart 2).1 rfl
  have hB3 := (hpart 3).2 rfl; have hA4 := (hpart 4).1 rfl
  have h01 := hx.2.1 0 (by omega); have h21 := hx.2.2 0 (by omega)
  have h23 := hx.2.1 1 (by omega); have h43 := hx.2.2 1 (by omega)
  have hne : ∀ i j : Fin 5, i ≠ j → x i ≠ x j := fun _ _ h => hx.1.ne h
  have hab : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => hbip.not_mem_right ha (h ▸ hb)
  have hnot_range_B : ∀ y ∈ B, y ≠ x 1 → y ≠ x 3 → ∀ i : Fin 5, y ≠ x i :=
    fun y hyB h1 h3 i => by
      fin_cases i <;> [exact (hab _ hA0 _ hyB).symm; exact h1; exact (hab _ hA2 _ hyB).symm;
        exact h3; exact (hab _ hA4 _ hyB).symm]
  have hnb0 : ∀ y, D.Adj (x 0) y → y = x 1 ∨ y = x 3 := fun y h0y => by
    by_contra hnot; push Not at hnot
    exact not_exists_badPath_six hbip hor hdeg hdib ⟨Fin.cons y x, Or.inr
      (isAltSourcePath_prepend (by omega) hx
        (hnot_range_B y (hbip.mem_right_of_adj_left hA0 h0y) hnot.1 hnot.2) h0y)⟩
  have h03 : D.Adj (x 0) (x 3) := by
    obtain ⟨y, hyne, h0y⟩ := exists_outNeighbor_ne hdeg (x 0) (x 1)
    rcases hnb0 y h0y with rfl | rfl <;> [exact False.elim (hyne rfl); exact h0y]
  have hnb4 : ∀ y, D.Adj (x 4) y → y = x 1 ∨ y = x 3 := fun y h4y => by
    by_contra hnot; push Not at hnot
    exact not_exists_badPath_six hbip hor hdeg hdib ⟨Fin.snoc x y, Or.inl
      (isAltSourcePath_append_odd (m := 2) hx
        (hnot_range_B y (hbip.mem_right_of_adj_left hA4 h4y) hnot.1 hnot.2) h4y)⟩
  have h41 : D.Adj (x 4) (x 1) := by
    obtain ⟨y, hyne, h4y⟩ := exists_outNeighbor_ne hdeg (x 4) (x 3)
    rcases hnb4 y h4y with rfl | rfl <;> [exact h4y; exact False.elim (hyne rfl)]
  have hnb2 : ∀ y, D.Adj (x 2) y → y = x 1 ∨ y = x 3 := fun y h2y => by
    by_contra hnot; push Not at hnot
    exact not_exists_badPath_six hbip hor hdeg hdib
      ⟨![x 0, x 3, x 4, x 1, x 2, y], Or.inl (isAltSourcePath_six_of_bipartite hbip
        hA0 hB3 hA4 hB1 hA2 (hbip.mem_right_of_adj_left hA2 h2y)
        (hne 0 4 (by decide)) (hne 0 2 (by decide)) (hne 4 2 (by decide))
        (hne 3 1 (by decide)) hnot.2.symm hnot.1.symm h03 h43 h41 h21 h2y)⟩
  have hout1_ne : ∀ z, D.Adj (x 1) z → z ∈ A ∧ z ≠ x 0 ∧ z ≠ x 2 ∧ z ≠ x 4 := fun z h1z =>
    ⟨hbip.mem_left_of_adj_right hB1 h1z, fun h => hor.not_adj_symm h01 (h ▸ h1z),
     fun h => hor.not_adj_symm h21 (h ▸ h1z), fun h => hor.not_adj_symm h41 (h ▸ h1z)⟩
  have hout3_ne : ∀ z, D.Adj (x 3) z → z ∈ A ∧ z ≠ x 0 ∧ z ≠ x 2 ∧ z ≠ x 4 := fun z h3z =>
    ⟨hbip.mem_left_of_adj_right hB3 h3z, fun h => hor.not_adj_symm h03 (h ▸ h3z),
     fun h => hor.not_adj_symm h23 (h ▸ h3z), fun h => hor.not_adj_symm h43 (h ▸ h3z)⟩
  let S : Set V := D.outNeighborSet (x 1) ∩ D.outNeighborSet (x 3)
  by_cases hS2 : 1 < S.ncard
  · -- Case 1: at least two common out-neighbors `z₁ ≠ z₂`
    obtain ⟨z₁, ⟨h1z1, h3z1⟩, z₂, ⟨h1z2, h3z2⟩, hz12⟩ := exists_two_mem_of_one_lt_ncard hS2
    obtain ⟨hz1A, hz10, hz12x, _⟩ := hout1_ne z₁ h1z1
    obtain ⟨hz2A, hz20, _, hz24⟩ := hout1_ne z₂ h1z2
    obtain ⟨y₁, y₂, hy12, hzy1, hzy2⟩ := exists_two_outNeighbors hdeg z₁
    have hy1B := hbip.mem_right_of_adj_left hz1A hzy1
    have hy2B := hbip.mem_right_of_adj_left hz1A hzy2
    have hy11 : y₁ ≠ x 1 := fun h => hor.not_adj_symm h1z1 (h ▸ hzy1)
    have hy13 : y₁ ≠ x 3 := fun h => hor.not_adj_symm h3z1 (h ▸ hzy1)
    have hy21 : y₂ ≠ x 1 := fun h => hor.not_adj_symm h1z1 (h ▸ hzy2)
    let c : V → Fin 3 := fun v =>
      if v = x 2 ∨ v = y₁ ∨ v = z₂ then 2 else if v = x 0 then 1
      else if v = x 1 then 0 else if v ∈ A then 0 else 1
    have ⟨hc0, hc1, hc2, hc3, hc4, hcz2, hcy1⟩ : c (x 0) = 1 ∧ c (x 1) = 0 ∧ c (x 2) = 2 ∧
        c (x 3) = 1 ∧ c (x 4) = 0 ∧ c z₂ = 2 ∧ c y₁ = 2 := by
      simp [c, hA4, hx.1.eq_iff, hab (x 0) hA0 y₁ hy1B, hab (x 4) hA4 y₁ hy1B, hz20.symm,
        hz24.symm, hy11.symm, hy13.symm, (hab z₂ hz2A (x 1) hB1).symm,
        (hab z₂ hz2A (x 3) hB3).symm, hbip.not_mem_left hB3]
    have hcz1 : c z₁ = 0 := by
      simp [c, hz1A, hz12x, hab z₁ hz1A y₁ hy1B, hz12, hz10, hab z₁ hz1A (x 1) hB1]
    have hcy2 : c y₂ = 1 := by
      simp [c, (hab (x 2) hA2 y₂ hy2B).symm, hy12.symm, (hab z₂ hz2A y₂ hy2B).symm,
        (hab (x 0) hA0 y₂ hy2B).symm, hy21, hbip.not_mem_left hy2B]
    refine false_of_fin3_coloring hdib c ?_ ?_ ?_
      (isBColoring_fin3 z₁ (x 3) (x 2) (x 1) (x 3) z₂ hcz1 hc3 hc2 hc1 hc3 hcz2
        ⟨y₂, hzy2, hcy2⟩ ⟨y₁, hzy1, hcy1⟩ ⟨z₁, h3z1, hcz1⟩ ⟨z₂, h3z2, hcz2⟩
        ⟨x 1, h21, hc1⟩ ⟨x 3, h23, hc3⟩ ⟨x 0, h01, hc0⟩ ⟨x 2, h21, hc2⟩
        ⟨x 4, h43, hc4⟩ ⟨x 2, h23, hc2⟩ ⟨x 1, h1z2, hc1⟩ ⟨x 3, h3z2, hc3⟩)
    · exact isAcyclic_color_uniq_right hbip hor (x 1) fun w hw _ hwA => by
        by_contra h; simp only [c, h, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
    · exact isAcyclic_color_uniq_left hbip hor (x 0) fun w hw hwA => by
        by_contra h; simp only [c, h, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
    · exact isAcyclic_color_uniq_right hbip hor y₁ fun w hw hwB _ => by
        have h2' := (hab (x 2) hA2 w hwB).symm; have hz' := (hab z₂ hz2A w hwB).symm; by_contra h
        simp only [c, h2', h, hz', or_self, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
  · by_cases hS1 : S.Nonempty
    · -- Case 2: exactly one common out-neighbor `z₁`
      obtain ⟨z₁, h1z1, h3z1⟩ := hS1
      have hSuniv : ∀ u ∈ S, u = z₁ := fun u hu => by
        by_contra hne'; exact hS2 (one_lt_ncard_of_mem_ne hu ⟨h1z1, h3z1⟩ hne')
      obtain ⟨z₂, hz21, h1z2⟩ := exists_outNeighbor_ne hdeg (x 1) z₁
      have hnot3z2 : ¬ D.Adj (x 3) z₂ := fun h3z2 => hz21 (hSuniv z₂ ⟨h1z2, h3z2⟩)
      obtain ⟨w₂, hw21, h3w2⟩ := exists_outNeighbor_ne hdeg (x 3) z₁
      have hz2w2 : z₂ ≠ w₂ := fun h => hnot3z2 (h ▸ h3w2)
      obtain ⟨hz1A, hz10, hz12x, _⟩ := hout1_ne z₁ h1z1
      obtain ⟨hz2A, _, hz22x, hz24⟩ := hout1_ne z₂ h1z2
      obtain ⟨hw2A, hw20, _, hw24⟩ := hout3_ne w₂ h3w2
      let c : V → Fin 3 := fun v =>
        if v = x 4 ∨ v = z₁ then 1 else if v = x 0 ∨ v = z₂ then 0
        else if v = x 1 then 2 else if v ∈ A then 2 else 0
      have ⟨hc0, hc1, hc2, hc3, hc4, hcz1, hcz2⟩ : c (x 0) = 0 ∧ c (x 1) = 2 ∧ c (x 2) = 2 ∧
          c (x 3) = 0 ∧ c (x 4) = 1 ∧ c z₁ = 1 ∧ c z₂ = 0 := by
        simp [c, hA2, hx.1.eq_iff, hz10.symm, hz12x.symm, hz22x.symm, hz24, hz21,
          (hab z₁ hz1A (x 1) hB1).symm, (hab z₂ hz2A (x 1) hB1).symm,
          (hab z₁ hz1A (x 3) hB3).symm, (hab z₂ hz2A (x 3) hB3).symm, hbip.not_mem_left hB3]
      have hcw2 : c w₂ = 2 := by
        simp [c, hw2A, hw24, hw21, hw20, hz2w2.symm, hab w₂ hw2A (x 1) hB1]
      refine false_of_fin3_coloring hdib c ?_ ?_ ?_
        (isBColoring_fin3 (x 3) (x 4) (x 1) (x 3) z₁ (x 1) hc3 hc4 hc1 hc3 hcz1 hc1
          ⟨z₁, h3z1, hcz1⟩ ⟨w₂, h3w2, hcw2⟩ ⟨x 3, h43, hc3⟩ ⟨x 1, h41, hc1⟩
          ⟨z₂, h1z2, hcz2⟩ ⟨z₁, h1z1, hcz1⟩ ⟨x 4, h43, hc4⟩ ⟨x 2, h23, hc2⟩
          ⟨x 3, h3z1, hc3⟩ ⟨x 1, h1z1, hc1⟩ ⟨x 0, h01, hc0⟩ ⟨x 4, h41, hc4⟩)
      · refine isAcyclic_color_two_sinks_uniq_left hbip hor (x 3) (x 0) z₂
          (fun w hw h3w => ?_) (fun w hw hw3 h0w => ?_) (fun w hw _ hw0 hwA => ?_)
        · have hwA := hbip.mem_left_of_adj_right hB3 h3w
          have hw_or : w = x 0 ∨ w = z₂ := by
            by_contra hnot; push Not at hnot
            simp only [c, hnot.1, hnot.2, or_self, hwA, ↓reduceIte] at hw
            split_ifs at hw <;> simp at hw
          rcases hw_or with h | h
          exacts [hor.not_adj_symm h03 (h ▸ h3w), hnot3z2 (h ▸ h3w)]
        · rcases hnb0 w h0w with rfl | rfl <;> [simp [hc1] at hw; exact hw3 rfl]
        · by_contra h
          simp only [c, hw0, h, or_self, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
      · refine hbip.isAcyclic_induce_of_subset_left fun w hw => by
          by_cases h4' : w = x 4; · exact h4' ▸ hA4
          by_cases hz' : w = z₁; · exact hz' ▸ hz1A
          simp only [Set.mem_preimage, Set.mem_singleton_iff, c, h4', hz', or_self,
            ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
      · exact isAcyclic_color_uniq_right hbip hor (x 1) fun w hw _ hwA => by
          by_contra h; simp only [c, h, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
    · -- Case 3: `N⁺(x 1)` and `N⁺(x 3)` are disjoint
      have hdisj : ∀ z, D.Adj (x 1) z → ¬ D.Adj (x 3) z := fun z h1z h3z => hS1 ⟨z, h1z, h3z⟩
      obtain ⟨z₁, z₂, hz12, h1z1, h1z2⟩ := exists_two_outNeighbors hdeg (x 1)
      obtain ⟨w₁, w₂, hw12, h3w1, h3w2⟩ := exists_two_outNeighbors hdeg (x 3)
      obtain ⟨hz1A, _, hz12x, hz14⟩ := hout1_ne z₁ h1z1
      obtain ⟨hz2A, hz20, hz22x, _⟩ := hout1_ne z₂ h1z2
      obtain ⟨hw1A, hw10, hw12x, _⟩ := hout3_ne w₁ h3w1
      obtain ⟨hw2A, hw20, _, hw24⟩ := hout3_ne w₂ h3w2
      have hzw11 : z₁ ≠ w₁ := fun h => hdisj z₁ h1z1 (h ▸ h3w1)
      have hzw12 : z₁ ≠ w₂ := fun h => hdisj z₁ h1z1 (h ▸ h3w2)
      have hzw22 : z₂ ≠ w₂ := fun h => hdisj z₂ h1z2 (h ▸ h3w2)
      obtain ⟨y₁, hy13, hy1w1⟩ := exists_inNeighbor_ne hdeg w₁ (x 3)
      have hy1B := hbip.mem_right_of_adj_right hw1A hy1w1
      let c : V → Fin 3 := fun v =>
        if v = x 4 ∨ v = w₁ ∨ v = z₂ then 2 else if v = x 2 ∨ v = w₂ then 1
        else if v = x 3 then 0 else if v ∈ A then 0 else 1
      have ⟨hc0, hc1, hc2, hc3, hc4, hcz2, hcw1⟩ : c (x 0) = 0 ∧ c (x 1) = 1 ∧ c (x 2) = 1 ∧
          c (x 3) = 0 ∧ c (x 4) = 2 ∧ c z₂ = 2 ∧ c w₁ = 2 := by
        simp [c, hA0, hx.1.eq_iff, hw10.symm, hz20.symm, hw20.symm, hw12x.symm, hz22x.symm,
          (hab w₁ hw1A (x 1) hB1).symm, (hab z₂ hz2A (x 1) hB1).symm,
          (hab w₂ hw2A (x 1) hB1).symm, (hab w₁ hw1A (x 3) hB3).symm,
          (hab z₂ hz2A (x 3) hB3).symm, (hab w₂ hw2A (x 3) hB3).symm, hbip.not_mem_left hB1]
      have hcz1 : c z₁ = 0 := by
        simp [c, hz1A, hz14, hzw11, hz12, hz12x, hzw12, hab z₁ hz1A (x 3) hB3]
      have hcw2 : c w₂ = 1 := by simp [c, hw24, hw12.symm, hzw22.symm]
      have hcy1 : c y₁ = 1 := by
        simp [c, (hab (x 4) hA4 y₁ hy1B).symm, (hab w₁ hw1A y₁ hy1B).symm,
          (hab z₂ hz2A y₁ hy1B).symm, (hab (x 2) hA2 y₁ hy1B).symm,
          (hab w₂ hw2A y₁ hy1B).symm, hy13, hbip.not_mem_left hy1B]
      refine false_of_fin3_coloring hdib c ?_ ?_ ?_
        (isBColoring_fin3 (x 3) (x 1) (x 4) (x 3) (x 1) w₁ hc3 hc1 hc4 hc3 hc1 hcw1
          ⟨w₂, h3w2, hcw2⟩ ⟨w₁, h3w1, hcw1⟩ ⟨z₁, h1z1, hcz1⟩ ⟨z₂, h1z2, hcz2⟩
          ⟨x 3, h43, hc3⟩ ⟨x 1, h41, hc1⟩ ⟨x 2, h23, hc2⟩ ⟨x 4, h43, hc4⟩
          ⟨x 0, h01, hc0⟩ ⟨x 4, h41, hc4⟩ ⟨x 3, h3w1, hc3⟩ ⟨y₁, hy1w1, hcy1⟩)
      · exact isAcyclic_color_uniq_right hbip hor (x 3) fun w hw _ hwA => by
          by_contra h; simp only [c, h, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
      · refine isAcyclic_color_two_sinks_uniq_left hbip hor (x 1) (x 2) w₂
          (fun w hw h1w => ?_) (fun w hw hw1 h2w => ?_) (fun w hw _ hw2 hwA => ?_)
        · have hwA := hbip.mem_left_of_adj_right hB1 h1w
          have hw_or : w = x 2 ∨ w = w₂ := by
            by_contra hnot; push Not at hnot
            simp only [c, hnot.1, hnot.2, or_self, hwA, ↓reduceIte] at hw
            split_ifs at hw <;> simp at hw
          rcases hw_or with h | h
          exacts [hor.not_adj_symm h21 (h ▸ h1w), hdisj w₂ (h ▸ h1w) h3w2]
        · rcases hnb2 w h2w with rfl | rfl <;> [exact hw1 rfl; simp [hc3] at hw]
        · by_contra h
          simp only [c, hw2, h, or_self, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
      · refine hbip.isAcyclic_induce_of_subset_left fun w hw => by
          by_cases h4' : w = x 4; · exact h4' ▸ hA4
          by_cases hw' : w = w₁; · exact hw' ▸ hw1A
          by_cases hz' : w = z₂; · exact hz' ▸ hz2A
          simp only [Set.mem_preimage, Set.mem_singleton_iff, c, h4', hw', hz', or_self,
            ↓reduceIte] at hw; split_ifs at hw <;> simp at hw

private theorem outDegree_eq_two_of_dib_le_two [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented)
    (hdeg : 2 ≤ D.minSemidegree) (hdib : dibChromaticNumber D ≤ 2) (x : V) :
    D.outDegree x = 2 := by
  have hge : 2 ≤ D.outDegree x := le_trans hdeg (D.minSemidegree_le_outDegree x)
  suffices hle : D.outDegree x ≤ 2 by omega
  by_contra hgt
  have hcard : 2 < (D.outNeighborSet x).ncard := by rw [← Digraph.outDegree_eq_ncard]; omega
  obtain ⟨y₁, hy₁, y₂, hy₂, h12⟩ :=
    exists_two_mem_of_one_lt_ncard (by omega : 1 < (D.outNeighborSet x).ncard)
  have hsub : (D.outNeighborSet x \ {y₁, y₂}).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have := Set.ncard_le_ncard hempty (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (by simp [h12]), Set.ncard_singleton] at this; omega
  obtain ⟨y₃, hy₃, hy3not⟩ := hsub
  have h13 : y₁ ≠ y₃ := fun h => hy3not (by simp [h])
  have h23 : y₂ ≠ y₃ := fun h => hy3not (by simp [h])
  obtain ⟨z, hzx, hzy1⟩ := exists_inNeighbor_ne hdeg y₁ x
  have hmain : ∀ {P Q : Set V}, IsBipartiteWith D P Q → x ∈ P → False := fun {P Q} hPQ hxP => by
    have hy1Q := hPQ.mem_right_of_adj_left hxP hy₁; have hy2Q := hPQ.mem_right_of_adj_left hxP hy₂
    have hy3Q := hPQ.mem_right_of_adj_left hxP hy₃; have hzP := hPQ.mem_left_of_adj_left hy1Q hzy1
    have hall : ∀ y, D.Adj x y → y ≠ y₁ → D.Adj z y := fun y hxy hy1 => by
      obtain ⟨w, hwx, hwy⟩ := exists_inNeighbor_ne hdeg y x
      by_cases hwz : w = z; · exact hwz ▸ hwy
      exact False.elim (not_exists_badPath_five hPQ hor hdeg hdib
        ⟨![z, y₁, x, y, w], Or.inl (isAltSourcePath_five_of_bipartite hPQ
          hzP hy1Q hxP (hPQ.mem_right_of_adj_left hxP hxy)
          (hPQ.mem_left_of_adj_left (hPQ.mem_right_of_adj_left hxP hxy) hwy)
          hzx (Ne.symm hwz) hwx.symm hy1.symm hzy1 hy₁ hxy hwy)⟩)
    exact not_exists_badPath_five hPQ hor hdeg hdib
      ⟨![y₁, x, y₂, z, y₃], Or.inr (isAltSourcePath_five_of_bipartite hPQ.reverse.symm
        hy1Q hxP hy2Q hzP hy3Q h12 h13 h23 hzx.symm hy₁ hy₂ (hall y₂ hy₂ h12.symm)
        (hall y₃ hy₃ h13.symm))⟩
  rcases hbip.mem_or_mem x with hxA | hxB <;> [exact hmain hbip hxA; exact hmain hbip.symm hxB]

/-- An oriented bipartite digraph with minimum semidegree at least `2` and
`dibChromaticNumber D ≤ 2` is `2`-regular. -/
theorem isRegularOfDegree_two_of_dib_le_two [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented)
    (hdeg : 2 ≤ D.minSemidegree) (hdib : dibChromaticNumber D ≤ 2) :
    D.IsRegularOfDegree 2 := fun x =>
  ⟨outDegree_eq_two_of_dib_le_two hbip hor hdeg hdib x, by
    rw [← Digraph.outDegree_reverse]
    exact outDegree_eq_two_of_dib_le_two hbip.reverse (Digraph.isOriented_reverse_iff.mpr hor)
      (by simpa using hdeg) (by simpa using hdib) x⟩

private theorem exists_splitting_set_of_two_pairs {y₁ y₂ y₃ y₄ : V}
    (h12 : y₁ ≠ y₂) (h34 : y₃ ≠ y₄) :
    ∃ T : Set V,
      (∃ u, (u = y₁ ∨ u = y₂) ∧ u ∈ T) ∧ (∃ u, (u = y₁ ∨ u = y₂) ∧ u ∉ T) ∧
      (∃ u, (u = y₃ ∨ u = y₄) ∧ u ∈ T) ∧ (∃ u, (u = y₃ ∨ u = y₄) ∧ u ∉ T) := by
  by_cases h1 : y₁ = y₃ ∨ y₁ = y₄
  · refine ⟨{y₁}, ⟨y₁, Or.inl rfl, rfl⟩, ⟨y₂, Or.inr rfl, h12.symm⟩, ?_, ?_⟩ <;>
      rcases h1 with rfl | rfl <;> simp [h34, h34.symm]
  · push Not at h1; by_cases h2 : y₂ = y₃ ∨ y₂ = y₄
    · refine ⟨{y₂}, ⟨y₂, Or.inr rfl, rfl⟩, ⟨y₁, Or.inl rfl, h12⟩, ?_, ?_⟩ <;>
        rcases h2 with rfl | rfl <;> simp [h34, h34.symm]
    · push Not at h2
      exact ⟨{y₁, y₃}, ⟨y₁, Or.inl rfl, Or.inl rfl⟩, ⟨y₂, Or.inr rfl, by simp [h12.symm, h2.1]⟩,
        ⟨y₃, Or.inl rfl, Or.inr rfl⟩, ⟨y₄, Or.inr rfl, by simp [h1.2.symm, h34.symm]⟩⟩

/-- An oriented bipartite digraph with minimum semidegree at least `2` and
`dibChromaticNumber D ≤ 2` has no bad path of order `4`. -/
theorem not_exists_badPath_four [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented)
    (hdeg : 2 ≤ D.minSemidegree) (hdib : dibChromaticNumber D ≤ 2) :
    ¬ ∃ x : Fin 4 → V, IsBadPath D x := by
  refine not_exists_badPath_wlog (by omega : 0 < 4) (fun D A B hbip hor hdeg hdib x hx h0 => ?_)
    hbip hor hdeg hdib
  classical
  have hreg := isRegularOfDegree_two_of_dib_le_two hbip hor hdeg hdib
  have hpart := mem_part_of_isAltSourcePath hbip hx (by omega) h0
  have hA0 := (hpart 0).1 rfl; have hB1 := (hpart 1).2 rfl
  have hA2 := (hpart 2).1 rfl; have hB3 := (hpart 3).2 rfl
  have h01 := hx.2.1 0 (by omega); have h21 := hx.2.2 0 (by omega); have h23 := hx.2.1 1 (by omega)
  have hne : ∀ i j : Fin 4, i ≠ j → x i ≠ x j := fun _ _ h => hx.1.ne h
  have hab : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => hbip.not_mem_right ha (h ▸ hb)
  have h03 : D.Adj (x 0) (x 3) := by
    obtain ⟨y, hy1, h0y⟩ := exists_outNeighbor_ne hdeg (x 0) (x 1)
    by_cases h3 : y = x 3; · exact h3 ▸ h0y
    have hyB := hbip.mem_right_of_adj_left hA0 h0y
    have hy : ∀ i : Fin 4, y ≠ x i := fun i => by
      fin_cases i <;> [exact (hab _ hA0 _ hyB).symm; exact hy1;
        exact (hab _ hA2 _ hyB).symm; exact h3]
    exact False.elim (not_exists_badPath_five hbip hor hdeg hdib
      ⟨Fin.cons y x, Or.inr (isAltSourcePath_prepend (by omega) hx hy h0y)⟩)
  have hnb2 : ∀ y, D.Adj (x 2) y → y = x 1 ∨ y = x 3 := fun y h2y =>
    outNeighbor_mem_pair_of_outDegree_eq_two (hreg.outDegree_eq (x 2))
      (hne 1 3 (by decide)) h21 h23 h2y
  obtain ⟨z₁, z₂, hz12, h1z1, h1z2⟩ := exists_two_outNeighbors hdeg (x 1)
  obtain ⟨w₁, w₂, hw12, h3w1, h3w2⟩ := exists_two_outNeighbors hdeg (x 3)
  have hout1 : ∀ u, D.Adj (x 1) u → u ∈ A ∧ u ≠ x 0 ∧ u ≠ x 2 := fun u h1u =>
    ⟨hbip.mem_left_of_adj_right hB1 h1u, fun h => hor.not_adj_symm h01 (h ▸ h1u),
      fun h => hor.not_adj_symm h21 (h ▸ h1u)⟩
  have hout3 : ∀ u, D.Adj (x 3) u → u ∈ A ∧ u ≠ x 0 ∧ u ≠ x 2 := fun u h3u =>
    ⟨hbip.mem_left_of_adj_right hB3 h3u, fun h => hor.not_adj_symm h03 (h ▸ h3u),
      fun h => hor.not_adj_symm h23 (h ▸ h3u)⟩
  obtain ⟨hz1A, _, hz1_2⟩ := hout1 z₁ h1z1; obtain ⟨hz2A, hz2_0, hz2_2⟩ := hout1 z₂ h1z2
  obtain ⟨hw1A, _, hw1_2⟩ := hout3 w₁ h3w1; obtain ⟨hw2A, hw2_0, _⟩ := hout3 w₂ h3w2
  have hnb1 : ∀ u, D.Adj (x 1) u → u = z₁ ∨ u = z₂ := fun u h1u =>
    outNeighbor_mem_pair_of_outDegree_eq_two (hreg.outDegree_eq (x 1)) hz12 h1z1 h1z2 h1u
  by_cases hS : (D.outNeighborSet (x 1) ∩ D.outNeighborSet (x 3)).Nonempty
  · -- Case 2: `N⁺(x 1) = N⁺(x 3) = {z₁, z₂}`
    obtain ⟨u₀, h1u0, h3u0⟩ := hS
    have hother : ∀ z', D.Adj (x 1) z' → z' ≠ u₀ → D.Adj (x 3) z' := fun z' h1z' hz'u => by
      obtain ⟨w', hw'u, h3w'⟩ := exists_outNeighbor_ne hdeg (x 3) u₀
      by_cases heqw : z' = w'; · exact heqw ▸ h3w'
      exact False.elim (not_exists_badPath_five hbip hor hdeg hdib
        ⟨![z', x 1, u₀, x 3, w'], Or.inr (isAltSourcePath_five_of_bipartite hbip.reverse
          (hbip.mem_left_of_adj_right hB1 h1z') hB1 (hbip.mem_left_of_adj_right hB1 h1u0) hB3
          (hbip.mem_left_of_adj_right hB3 h3w') hz'u heqw hw'u.symm (hne 1 3 (by decide))
          h1z' h1u0 h3u0 h3w')⟩)
    have ⟨h3z1, h3z2⟩ : D.Adj (x 3) z₁ ∧ D.Adj (x 3) z₂ := by
      rcases hnb1 u₀ h1u0 with rfl | rfl
      exacts [⟨h3u0, hother z₂ h1z2 hz12.symm⟩, ⟨hother z₁ h1z1 hz12, h3u0⟩]
    obtain ⟨y₁, y₂, hy12, hz1y1, hz1y2⟩ := exists_two_outNeighbors hdeg z₁
    obtain ⟨y₃, y₄, hy34, hy3x0, hy4x0⟩ := exists_two_inNeighbors hdeg (x 0)
    obtain ⟨T, ⟨u₁, hu₁, hu₁T⟩, ⟨u₂, hu₂, hu₂T⟩, ⟨u₃, hu₃, hu₃T⟩, ⟨u₄, hu₄, hu₄T⟩⟩ :=
      exists_splitting_set_of_two_pairs hy12 hy34
    let c : V → Fin 3 := fun v =>
      if v = x 3 then 0 else if v = x 1 then 1 else if v = x 2 ∨ v = z₂ then 2
      else if v ∈ A then 1 else if v ∈ T then 2 else 0
    have ⟨hc0, hc1, hc2, hc3⟩ : c (x 0) = 1 ∧ c (x 1) = 1 ∧ c (x 2) = 2 ∧ c (x 3) = 0 := by
      simp [c, hA0, hx.1.eq_iff, hz2_0.symm]
    have hcz1 : c z₁ = 1 := by
      simp [c, hz1A, hab z₁ hz1A (x 3) hB3, hab z₁ hz1A (x 1) hB1, hz1_2, hz12]
    have hcz2 : c z₂ = 2 := by simp [c, hab z₂ hz2A (x 3) hB3, hab z₂ hz2A (x 1) hB1]
    have hcolB : ∀ v ∈ B, v ≠ x 1 → v ≠ x 3 → c v = if v ∈ T then 2 else 0 := fun v hvB h1 h3 => by
      simp [c, h3, h1, (hab (x 2) hA2 v hvB).symm, (hab z₂ hz2A v hvB).symm, hbip.not_mem_left hvB]
    have hz1_col : ∀ u, (u = y₁ ∨ u = y₂) → D.Adj z₁ u ∧ c u = if u ∈ T then 2 else 0 := by
      intro u hu; have hadj : D.Adj z₁ u := by rcases hu with rfl | rfl <;> assumption
      exact ⟨hadj, hcolB u (hbip.mem_right_of_adj_left hz1A hadj)
        (fun h => hor.not_adj_symm h1z1 (h ▸ hadj)) (fun h => hor.not_adj_symm h3z1 (h ▸ hadj))⟩
    have hx0_col : ∀ u, (u = y₃ ∨ u = y₄) → D.Adj u (x 0) ∧ c u = if u ∈ T then 2 else 0 := by
      intro u hu; have hadj : D.Adj u (x 0) := by rcases hu with rfl | rfl <;> assumption
      exact ⟨hadj, hcolB u (hbip.mem_right_of_adj_right hA0 hadj)
        (fun h => hor.not_adj_symm h01 (h ▸ hadj)) (fun h => hor.not_adj_symm h03 (h ▸ hadj))⟩
    refine false_of_fin3_coloring hdib c ?_ ?_ ?_
      (isBColoring_fin3 (x 3) z₁ (x 2) (x 3) (x 0) z₂ hc3 hcz1 hc2 hc3 hc0 hcz2
        ⟨z₁, h3z1, hcz1⟩ ⟨z₂, h3z2, hcz2⟩
        ⟨u₂, (hz1_col u₂ hu₂).1, by simp [(hz1_col u₂ hu₂).2, hu₂T]⟩
        ⟨u₁, (hz1_col u₁ hu₁).1, by simp [(hz1_col u₁ hu₁).2, hu₁T]⟩
        ⟨x 3, h23, hc3⟩ ⟨x 1, h21, hc1⟩ ⟨x 0, h03, hc0⟩ ⟨x 2, h23, hc2⟩
        ⟨u₄, (hx0_col u₄ hu₄).1, by simp [(hx0_col u₄ hu₄).2, hu₄T]⟩
        ⟨u₃, (hx0_col u₃ hu₃).1, by simp [(hx0_col u₃ hu₃).2, hu₃T]⟩
        ⟨x 3, h3z2, hc3⟩ ⟨x 1, h1z2, hc1⟩)
    · refine hbip.isAcyclic_induce_of_subset_right fun w hw => (hbip.mem_or_mem w).resolve_left ?_
      intro hwA; have h3' := hab w hwA (x 3) hB3; have h1' := hab w hwA (x 1) hB1
      simp only [Set.mem_preimage, Set.mem_singleton_iff, c, h3', h1', hwA, ↓reduceIte] at hw
      split_ifs at hw <;> simp at hw
    · exact isAcyclic_color_uniq_right hbip hor (x 1) fun w hw _ hwA => by
        by_contra h; simp only [c, h, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
    · refine isAcyclic_color_sink_uniq_left hbip hor (x 2) z₂ (fun w hw h2w => ?_) ?_
      · rcases hnb2 w h2w with rfl | rfl <;> [simp [hc1] at hw; simp [hc3] at hw]
      · intro w hw hw2 hwA; by_contra h
        simp only [c, hw2, h, or_self, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
  · -- Case 1: `N⁺(x 1)` and `N⁺(x 3)` are disjoint
    have hdisj : ∀ z, D.Adj (x 1) z → ¬ D.Adj (x 3) z := fun z h1z h3z => hS ⟨z, h1z, h3z⟩
    have hzw11 : z₁ ≠ w₁ := fun h => hdisj z₁ h1z1 (h ▸ h3w1)
    have hzw12 : z₁ ≠ w₂ := fun h => hdisj z₁ h1z1 (h ▸ h3w2)
    have hzw21 : z₂ ≠ w₁ := fun h => hdisj z₂ h1z2 (h ▸ h3w1)
    have hzw22 : z₂ ≠ w₂ := fun h => hdisj z₂ h1z2 (h ▸ h3w2)
    have hmate : ∀ {b u₁ u₂ y : V}, b ∈ B → u₁ ∈ A → u₂ ∈ A → u₁ ≠ u₂ →
        D.Adj b u₁ → D.Adj b u₂ → y ≠ b → D.Adj y u₁ → D.Adj y u₂ := by
      intro b u₁ u₂ y hbB hu₁A hu₂A hu12 hbu1 hbu2 hyb hyu1
      obtain ⟨u, hub, huu2⟩ := exists_inNeighbor_ne hdeg u₂ b
      by_cases huy : u = y; · exact huy ▸ huu2
      exact False.elim (not_exists_badPath_five hbip hor hdeg hdib
        ⟨![y, u₁, b, u₂, u], Or.inl (isAltSourcePath_five_of_bipartite hbip.symm
          (hbip.mem_right_of_adj_right hu₁A hyu1) hu₁A hbB hu₂A
          (hbip.mem_right_of_adj_right hu₂A huu2) hyb (Ne.symm huy) hub.symm hu12
          hyu1 hbu1 hbu2 huu2)⟩)
    obtain ⟨y₁, hy11, hy1z1⟩ := exists_inNeighbor_ne hdeg z₁ (x 1)
    have hy1B := hbip.mem_right_of_adj_right hz1A hy1z1
    have hy1z2 := hmate hB1 hz1A hz2A hz12 h1z1 h1z2 hy11 hy1z1
    obtain ⟨y₂, hy23, hy2w1⟩ := exists_inNeighbor_ne hdeg w₁ (x 3)
    have hy2B := hbip.mem_right_of_adj_right hw1A hy2w1
    have hy21 : y₂ ≠ x 1 := fun h => hdisj w₁ (h ▸ hy2w1) h3w1
    have hy2w2 := hmate hB3 hw1A hw2A hw12 h3w1 h3w2 hy23 hy2w1
    have hy12 : y₁ ≠ y₂ := fun heq => by
      rcases outNeighbor_mem_pair_of_outDegree_eq_two (hreg.outDegree_eq y₁) hz12
          hy1z1 hy1z2 (heq ▸ hy2w1) with h1 | h2 <;> [exact hzw11 h1.symm; exact hzw21 h2.symm]
    let c : V → Fin 3 := fun v =>
      if v = x 0 ∨ v = y₂ ∨ v = z₁ ∨ v = w₁ then 0 else if v = x 1 then 1
      else if v = z₂ then 2 else if v ∈ A then 1 else 2
    have ⟨hc0, hc1, hc2, hc3, hcy2, hcz1, hcw1⟩ : c (x 0) = 0 ∧ c (x 1) = 1 ∧ c (x 2) = 1 ∧
        c (x 3) = 2 ∧ c y₂ = 0 ∧ c z₁ = 0 ∧ c w₁ = 0 := by
      simp [c, hA2, hx.1.eq_iff, hy21.symm, hy23.symm, hab (x 2) hA2 y₂ hy2B,
        hz1_2.symm, hw1_2.symm, hz2_2.symm, (hab z₁ hz1A (x 1) hB1).symm,
        (hab w₁ hw1A (x 1) hB1).symm, (hab z₁ hz1A (x 3) hB3).symm,
        (hab w₁ hw1A (x 3) hB3).symm, (hab z₂ hz2A (x 3) hB3).symm, hbip.not_mem_left hB3]
    have hcy1 : c y₁ = 2 := by
      simp [c, (hab (x 0) hA0 y₁ hy1B).symm, hy12, (hab z₁ hz1A y₁ hy1B).symm,
        (hab w₁ hw1A y₁ hy1B).symm, hy11, (hab z₂ hz2A y₁ hy1B).symm, hbip.not_mem_left hy1B]
    have hcz2 : c z₂ = 2 := by
      simp [c, hz2_0, hab z₂ hz2A y₂ hy2B, hz12.symm, hzw21, hab z₂ hz2A (x 1) hB1]
    have hcw2 : c w₂ = 1 := by
      simp [c, hw2A, hw2_0, hab w₂ hw2A y₂ hy2B, hzw12.symm, hw12.symm,
        hab w₂ hw2A (x 1) hB1, hzw22.symm]
    refine false_of_fin3_coloring hdib c ?_ ?_ ?_
      (isBColoring_fin3 (x 0) (x 1) (x 3) z₁ w₂ (x 3) hc0 hc1 hc3 hcz1 hcw2 hc3
        ⟨x 1, h01, hc1⟩ ⟨x 3, h03, hc3⟩ ⟨z₁, h1z1, hcz1⟩ ⟨z₂, h1z2, hcz2⟩
        ⟨w₁, h3w1, hcw1⟩ ⟨w₂, h3w2, hcw2⟩ ⟨x 1, h1z1, hc1⟩ ⟨y₁, hy1z1, hcy1⟩
        ⟨y₂, hy2w2, hcy2⟩ ⟨x 3, h3w2, hc3⟩ ⟨x 0, h03, hc0⟩ ⟨x 2, h23, hc2⟩)
    · exact isAcyclic_color_uniq_right hbip hor y₂ fun w hw hwB _ => by
        have h0' := (hab (x 0) hA0 w hwB).symm; have hz' := (hab z₁ hz1A w hwB).symm
        have hw' := (hab w₁ hw1A w hwB).symm; by_contra h
        simp only [c, h0', h, hz', hw', or_self, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
    · exact isAcyclic_color_uniq_right hbip hor (x 1) fun w hw _ hwA => by
        by_contra h; simp only [c, h, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw
    · exact isAcyclic_color_uniq_left hbip hor z₂ fun w hw hwA => by
        by_contra h; simp only [c, h, hwA, ↓reduceIte] at hw; split_ifs at hw <;> simp at hw

/-! ### Theorem 11, Corollary 18, Concrete Witness, and Corollary 19 -/

/-- Every oriented (simple) bipartite digraph with minimum semidegree at least `2` has
`dib`-chromatic number at least `3`. -/
theorem three_le_dibChromaticNumber_of_isOriented_bipartite [Fintype V] {D : Digraph V}
    {A B : Set V} (hbip : IsBipartiteWith D A B) (hor : D.IsOriented)
    (hdeg : 2 ≤ D.minSemidegree) : 3 ≤ dibChromaticNumber D := by
  by_contra hlt; have hdib : dibChromaticNumber D ≤ 2 := by omega
  have hne : Nonempty V := by
    by_contra hE; rw [not_nonempty_iff] at hE
    have h0 : D.minSemidegree = 0 := by
      simp [Digraph.minSemidegree_def, Digraph.minOutDegree_def, Set.range_eq_empty]
    omega
  obtain ⟨x₀⟩ := hne
  obtain ⟨x₁, _, _, hx01, _⟩ := exists_two_outNeighbors hdeg x₀
  obtain ⟨x₂, hx20, hx21⟩ := exists_inNeighbor_ne hdeg x₁ x₀
  obtain ⟨x₃, hx31, hx23⟩ := exists_outNeighbor_ne hdeg x₂ x₁
  have hbuild : ∀ {P Q : Set V}, IsBipartiteWith D P Q → x₀ ∈ P → False := fun {P Q} hPQ hx0P => by
    have hx1Q := hPQ.mem_right_of_adj_left hx0P hx01
    have hx2P := hPQ.mem_left_of_adj_left hx1Q hx21
    exact not_exists_badPath_four hPQ hor hdeg hdib ⟨![x₀, x₁, x₂, x₃],
      Or.inl (isAltSourcePath_four_of_bipartite hPQ hx0P hx1Q hx2P
        (hPQ.mem_right_of_adj_left hx2P hx23) hx20.symm hx31.symm hx01 hx21 hx23)⟩
  rcases hbip.mem_or_mem x₀ with hx0A | hx0B
  exacts [hbuild hbip hx0A, hbuild hbip.symm hx0B]

/-- Every nonempty oriented (simple) bipartite `2`-regular digraph has `dib`-chromatic number
equal to `3`. -/
theorem dibChromaticNumber_eq_three_of_isOriented_bipartite_two_regular [Fintype V] [Nonempty V]
    {D : Digraph V} {A B : Set V} (hbip : IsBipartiteWith D A B) (hor : D.IsOriented)
    (hreg : D.IsRegularOfDegree 2) : dibChromaticNumber D = 3 := by
  have hdeg : 2 ≤ D.minSemidegree := Digraph.le_minSemidegree_iff.mpr fun v =>
    ⟨le_of_eq (hreg.outDegree_eq v).symm, le_of_eq (hreg.inDegree_eq v).symm⟩
  have hge := three_le_dibChromaticNumber_of_isOriented_bipartite hbip hor hdeg
  have hle := dibChromaticNumber_le_of_forall_outDegree_le fun v => le_of_eq (hreg.outDegree_eq v)
  omega

private def twoRegBipWitness : Digraph (Fin 8) :=
  ⟨fun u v =>
    (u.1 < 4 ∧ 4 ≤ v.1 ∧ ((v.1 - 4) = u.1 ∨ (v.1 - 4) = (u.1 + 1) % 4)) ∨
    (4 ≤ u.1 ∧ v.1 < 4 ∧ ((u.1 - 4) = (v.1 + 2) % 4 ∨ (u.1 - 4) = (v.1 + 3) % 4))⟩

private instance instDecidableRelTwoRegBipWitness : DecidableRel twoRegBipWitness.Adj :=
  fun _ _ => by dsimp only [twoRegBipWitness]; infer_instance

/-- Concrete non-vacuity witness on `Fin 8`: an orientation of `K_{4,4}` that is bipartite,
oriented, `2`-regular, and attains `dibChromaticNumber D = 3`. -/
theorem exists_isOriented_bipartite_two_regular_dib_three :
    ∃ (D : Digraph (Fin 8)) (A B : Set (Fin 8)),
      IsBipartiteWith D A B ∧ D.IsOriented ∧ D.IsRegularOfDegree 2 ∧
      dibChromaticNumber D = 3 := by
  let A : Set (Fin 8) := {v : Fin 8 | v.1 < 4}; let B : Set (Fin 8) := {v : Fin 8 | 4 ≤ v.1}
  have hbip : IsBipartiteWith twoRegBipWitness A B :=
    { disjoint := Set.disjoint_left.mpr fun v hvA hvB => by
        change v.1 < 4 at hvA; change 4 ≤ v.1 at hvB; omega
      union_eq := by
        ext v; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_ofPred_eq]; omega
      adj_mem := fun u v huv => by
        rcases huv with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
        exacts [Or.inl ⟨hu, hv⟩, Or.inr ⟨hu, hv⟩] }
  have hor : twoRegBipWitness.IsOriented := fun u v huv hvu => by
    rcases huv with ⟨hu, hv, h1⟩ | ⟨hu, hv, h1⟩ <;>
      rcases hvu with ⟨hv', hu', h2⟩ | ⟨hv', hu', h2⟩ <;> omega
  have hreg : twoRegBipWitness.IsRegularOfDegree 2 := fun v => by
    rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]; fin_cases v <;> decide
  exact ⟨twoRegBipWitness, A, B, hbip, hor, hreg,
    dibChromaticNumber_eq_three_of_isOriented_bipartite_two_regular hbip hor hreg⟩

private theorem exists_isSource_in_right_of_dib_eq [Finite V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented)
    (heq : dibChromaticNumber D = A.ncard + 1) : ∃ y ∈ B, D.IsSource y := by
  classical
  have hcol : AcyclicBColorable D (A.ncard + 1) :=
    heq ▸ acyclicBColorable_dibChromaticNumber hbip.isLoopless
  obtain ⟨c, hcol'⟩ := acyclicBColorable_iff.mp hcol
  have hex_miss : ∃ i₀ : Fin (A.ncard + 1), i₀ ∉ c '' A := by
    by_contra hall; push Not at hall
    have hcard : (c '' A).ncard = A.ncard + 1 := by
      rw [Set.eq_univ_iff_forall.mpr hall, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have := Set.ncard_image_le (f := c) (Set.toFinite A); omega
  obtain ⟨i₀, hi₀⟩ := hex_miss
  obtain ⟨⟨y, hy_col, hy_b⟩, _⟩ := (isBColoring_iff.mp (isAcyclicBColoring_iff.mp hcol').2) i₀
  have hyB : y ∈ B := (hbip.mem_or_mem y).resolve_left fun hA => hi₀ ⟨y, hA, hy_col⟩
  refine ⟨y, hyB, Digraph.isSource_iff.mpr fun u huy => ?_⟩
  have hsub : (Set.univ \ {i₀} : Set (Fin (A.ncard + 1))) ⊆ c '' (D.outNeighborSet y ∩ A) := by
    intro j hj
    obtain ⟨w, hyw, hcw⟩ := (isBPlusVertex_iff.mp hy_b) j (by simpa [hy_col] using hj)
    exact ⟨w, ⟨hyw, hbip.mem_left_of_adj_right hyB hyw⟩, hcw⟩
  have hcard1 : (Set.univ \ {i₀} : Set (Fin (A.ncard + 1))).ncard = A.ncard := by
    rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton]; omega
  have hcard2 : A.ncard ≤ (D.outNeighborSet y ∩ A).ncard := hcard1 ▸
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have heqA := Set.eq_of_subset_of_ncard_le Set.inter_subset_right hcard2 (Set.toFinite A)
  exact hor.not_adj_symm (heqA ▸ hbip.mem_left_of_adj_left hyB huy).1 huy

/-- If `D = (A, B)` is an oriented (simple) bipartite digraph with `|A| ≤ |B|` such that `B`
contains no source or `B` contains no sink, then `dibChromaticNumber D ≤ |A|`. -/
theorem dibChromaticNumber_le_ncard_left_of_no_source_or_no_sink [Finite V] {D : Digraph V}
    {A B : Set V} (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) (hAB : A.ncard ≤ B.ncard)
    (hsrc_or_sink : (∀ y ∈ B, ¬ D.IsSource y) ∨ (∀ y ∈ B, ¬ D.IsSink y)) :
    dibChromaticNumber D ≤ A.ncard := by
  have hle := dibChromaticNumber_le_ncard_left_add_one hbip hAB
  by_contra hgt; have heq : dibChromaticNumber D = A.ncard + 1 := by omega
  rcases hsrc_or_sink with hnosrc | hnosink
  · obtain ⟨y, hyB, hsrc⟩ := exists_isSource_in_right_of_dib_eq hbip hor heq
    exact hnosrc y hyB hsrc
  · obtain ⟨y, hyB, hsrc⟩ := exists_isSource_in_right_of_dib_eq hbip.reverse
      (Digraph.isOriented_reverse_iff.mpr hor) (by simpa using heq)
    exact hnosink y hyB (Digraph.isSource_reverse_iff.mp hsrc)

end Papers.arxiv_2511_08807
