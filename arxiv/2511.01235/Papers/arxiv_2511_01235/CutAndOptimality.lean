module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi Kannappan, Ashwina Kumar, Rupesh
   Nasre, "Scalable Maxflow Processing for Dynamic Graphs", arXiv:2511.01235,
   https://arxiv.org/abs/2511.01235. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01235.BackwardBFS
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Cuts, Residual Augmenting Paths, and Static/Dynamic Max-Flow Optimality (`arXiv:2511.01235`)

Formalizes the cut characterizations, residual augmenting-path lemmas, constructive flow-repair
reductions, and max-flow / min-cut optimality theorems of Shruthi Kannappan, Ashwina Kumar, and
Rupesh Nasre, *Scalable Maxflow Processing for Dynamic Graphs* (`arXiv:2511.01235`):

* **Theorem `abcut` (`main.tex:336-348`)** — at termination, the gap cut `(A, B)` (and, after a
  final Backward BFS pass, the level-`|V|` cut `{u | h(u) = |V|}`) has all forward arcs saturated,
  all backward arcs empty, and capacity equal to `e(t)` (static) or `∑_{h(v) = 0} e(v)` (dynamic).
* **Lemma `path1` (`main.tex:349-361`)** — every overflowing vertex `v ∈ A \ {s}` admits a simple
  residual path to `s` lying entirely inside `A`.
* **Claim `path2` (`main.tex:464-476`)** — every deficient vertex `v ∈ B \ {t}` admits a simple
  residual path from `t` to `v` lying entirely inside `B`.
* **Theorem (`main.tex:362-367`)** — at termination of GPU-Static-Maxflow, `e(t)` equals the
  maximum flow value of `N` and `(A, B)` is a minimum `s`–`t` cut.
* **Theorem (`main.tex:477-484`)** — at termination of Dynamic Maxflow,
  `maxflow = ∑_{h(v) = 0} e(v)` equals the maximum flow value of `N` and `(A, B)` is a minimum
  `s`–`t` cut.
-/

public section

namespace Papers.arxiv_2511_01235

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.Network

section CutsAndPaths

variable {V : Type*} [Fintype V] {N : Network V}

/-! ### Gap cut and level-`|V|` cut -/

/-- By pigeonhole, every valid GPU labeling leaves some level `0 < g < |V|` unoccupied. -/
theorem Pseudoflow.IsGPUValidLabeling.exists_gap {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) :
    ∃ k, 0 < k ∧ k < Fintype.card V ∧ ∀ v, h v ≠ k := by
  classical
  by_contra! hocc
  have hsub : Finset.range (Fintype.card V + 1) ⊆ Finset.univ.image h := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_image]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨N.t, Finset.mem_univ _, hh.sink⟩
    · by_cases hkn : k = Fintype.card V
      · exact ⟨N.s, Finset.mem_univ _, hkn ▸ hh.source⟩
      · obtain ⟨v, hv⟩ := hocc k hk0 (by omega)
        exact ⟨v, Finset.mem_univ _, hv⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (f := h) (s := Finset.univ)
  rw [Finset.card_range] at h1
  rw [Finset.card_univ] at h2
  omega

/-- Specification of `Preflow.gapLevel h` under any valid GPU labeling `f.IsGPUValidLabeling h`. -/
theorem Pseudoflow.IsGPUValidLabeling.gapLevel_spec {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) :
    0 < Preflow.gapLevel h ∧ Preflow.gapLevel h < Fintype.card V ∧
      ∀ v, h v ≠ Preflow.gapLevel h := by
  obtain ⟨k, hk0, hkn, hk⟩ := hh.exists_gap
  unfold Preflow.gapLevel
  cases hfind : (List.range (Fintype.card V)).find?
      (fun k => decide (0 < k ∧ ∀ v, h v ≠ k)) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (decide_eq_true ⟨hk0, hk⟩) (hfind k (List.mem_range.mpr hkn))
  | some j =>
    obtain ⟨hj0, hj⟩ := of_decide_eq_true
      (List.find?_some (p := fun k => decide (0 < k ∧ ∀ v, h v ≠ k)) hfind)
    exact ⟨hj0, List.mem_range.mp (List.mem_of_find?_eq_some hfind), hj⟩

/-- `Preflow.gapCut h` is a valid `s`–`t` cut for any valid GPU labeling. -/
theorem Pseudoflow.IsGPUValidLabeling.isCut_gapCut {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) : N.IsCut (Preflow.gapCut h) := by
  obtain ⟨_, hlt, _⟩ := hh.gapLevel_spec
  exact ⟨Preflow.mem_gapCut.mpr (hh.source.symm ▸ hlt),
    fun ht => Nat.not_lt_zero _ (hh.sink ▸ Preflow.mem_gapCut.mp ht)⟩

/-- No residual arc crosses from `Preflow.gapCut h` to its complement. -/
theorem Pseudoflow.IsGPUValidLabeling.resCap_eq_zero_of_mem_gapCut {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) {a b : V} (ha : a ∈ Preflow.gapCut h)
    (hb : b ∉ Preflow.gapCut h) : f.resCap a b = 0 := by
  obtain ⟨_, _, hg⟩ := hh.gapLevel_spec
  have ha' := Preflow.mem_gapCut.mp ha
  have hb' : ¬ Preflow.gapLevel h < h b := fun h' => hb (Preflow.mem_gapCut.mpr h')
  have hne := hg b
  by_contra hpos
  have := hh.le_add_one a b (Nat.pos_of_ne_zero hpos)
  omega

/-- The paper's explicit level-`|V|` vertex set `A = {u ∈ V | h(u) = |V|}` (`main.tex:337, 379,
494`). -/
@[expose] def levelCardCut (h : V → ℕ) : Finset V :=
  Finset.univ.filter fun u => h u = Fintype.card V

/-- Membership characterization for `levelCardCut`. -/
theorem mem_levelCardCut {h : V → ℕ} {u : V} : u ∈ levelCardCut h ↔ h u = Fintype.card V := by
  simp [levelCardCut]

/-- After a Backward BFS pass (`h = backwardBFSDyn f`), `levelCardCut h` is a valid `s`–`t` cut
with zero outgoing residual capacity (`main.tex:337-340, 379, 494`). -/
theorem levelCardCut_backwardBFSDyn_spec [DecidableEq V] {f : Pseudoflow N} (hst : N.s ≠ N.t)
    (hsat : f.SourceSaturated) :
    N.IsCut (levelCardCut (backwardBFSDyn f)) ∧
      ∀ a ∈ levelCardCut (backwardBFSDyn f), ∀ b ∉ levelCardCut (backwardBFSDyn f),
        f.resCap a b = 0 := by
  have hh := isGPUValidLabeling_backwardBFSDyn hst hsat
  refine ⟨⟨mem_levelCardCut.mpr hh.source, ?_⟩, ?_⟩
  · intro ht
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨N.s⟩
    have h0 := mem_levelCardCut.mp ht
    rw [hh.sink] at h0
    omega
  · intro a ha b hb
    by_cases has : a = N.s
    · subst has
      by_cases hbs : b = N.s
      · exact absurd (hbs ▸ mem_levelCardCut.mpr hh.source) hb
      · exact hsat b hbs
    · have ha_eq : f.resDistTo f.IsDynamicTarget a = Fintype.card V := by
        simpa [backwardBFSDyn_eq_resDistTo] using mem_levelCardCut.mp ha
      have hb_lt : f.resDistTo f.IsDynamicTarget b < Fintype.card V := by
        have hle := f.resDistTo_le_card f.IsDynamicTarget b
        have hne : f.resDistTo f.IsDynamicTarget b ≠ Fintype.card V := fun heq =>
          hb (mem_levelCardCut.mpr (by rw [backwardBFSDyn_eq_resDistTo, heq]))
        omega
      have hsT : ¬ f.IsDynamicTarget N.s := by
        rintro (h | ⟨h, _, _⟩)
        · exact hst h
        · exact h rfl
      have hsub := f.resDistTo_le_card_sub_two_of_lt_card hsat hsT hb_lt
      by_contra hpos
      have htri := f.resDistTo_le_add_one f.IsDynamicTarget (Nat.pos_of_ne_zero hpos)
      omega

/-- General saturated-cut identity (`main.tex:339-348`): if no residual arc leaves a cut `A`, then
every forward arc `(a, b) ∈ A × (V \ A)` is saturated, every backward arc `(b, a)` carries zero
flow, and the sum of excesses on `V \ A` equals `N.cutCapacity A`. -/
theorem cut_saturated_and_sum_excess_eq_cutCapacity [DecidableEq V] (f : Pseudoflow N)
    {A : Finset V} (h0 : ∀ a ∈ A, ∀ b ∉ A, f.resCap a b = 0) :
    (∀ a ∈ A, ∀ b ∈ Finset.univ \ A, f a b = N.cap a b) ∧
      (∀ a ∈ A, ∀ b ∈ Finset.univ \ A, f b a = 0) ∧
      ∑ v ∈ Finset.univ \ A, f.excess v = (N.cutCapacity A : ℤ) := by
  have hsat : ∀ a ∈ A, ∀ b ∈ Finset.univ \ A, f a b = N.cap a b ∧ f b a = 0 := by
    intro a ha b hb
    exact (f.resCap_eq_zero_iff a b).mp (h0 a ha b (Finset.mem_sdiff.mp hb).2)
  refine ⟨fun a ha b hb => (hsat a ha b hb).1, fun a ha b hb => (hsat a ha b hb).2, ?_⟩
  rw [f.sum_excess_eq_in_sub_out (Finset.univ \ A)]
  have hcompl : Finset.univ \ (Finset.univ \ A) = A := by
    ext x
    simp
  rw [hcompl]
  have hfwd : (∑ b ∈ Finset.univ \ A, ∑ a ∈ A, (f a b : ℤ)) = (N.cutCapacity A : ℤ) := by
    rw [Finset.sum_comm]
    simp only [cutCapacity, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
      rw [(hsat a ha b hb).1]
  have hbwd : (∑ b ∈ Finset.univ \ A, ∑ a ∈ A, (f b a : ℤ)) = 0 :=
    Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun a ha => by
      simp [(hsat a ha b hb).2]
  rw [hfwd, hbwd, sub_zero]

/-- **Dynamic output value (`main.tex:424-429`)**: sum of excesses over all vertices at height `0`.
-/
@[expose] def dynamicMaxflowOutput (f : Pseudoflow N) (h : V → ℕ) : ℤ :=
  ∑ v ∈ Finset.univ.filter fun v => h v = 0, f.excess v

/-- For a valid GPU labeling with no active vertices, `∑_{v ∈ V \ A} e(v)` equals
`dynamicMaxflowOutput f h` for any cut `A` with `∀ v ∈ V \ A, h v < |V|` and
`∀ v, h v = 0 → v ∈ V \ A`. -/
theorem sum_excess_compl_eq_dynamicMaxflowOutput [DecidableEq V] {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) (hno : ∀ v, ¬ f.IsGPUActive h v) {A : Finset V}
    (hA_hi : ∀ v ∈ Finset.univ \ A, h v < Fintype.card V)
    (hA_zero : ∀ v, h v = 0 → v ∈ Finset.univ \ A) :
    ∑ v ∈ Finset.univ \ A, f.excess v = dynamicMaxflowOutput f h := by
  unfold dynamicMaxflowOutput
  symm
  refine Finset.sum_subset (fun v hv => hA_zero v (Finset.mem_filter.mp hv).2) fun v hv hvz => ?_
  have hv_ne0 : h v ≠ 0 := fun h0 => hvz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
  have hvs : v ≠ N.s := fun hEq => by
    have := hA_hi v hv
    rw [hEq, hh.source] at this
    omega
  have hvt : v ≠ N.t := fun hEq => hv_ne0 (hEq ▸ hh.sink)
  have hnonneg : 0 ≤ f.excess v := by
    by_contra hlt
    exact hv_ne0 (hh.deficient_zero v ⟨hvs, hvt, not_le.mp hlt⟩)
  have hnonpos : f.excess v ≤ 0 := by
    by_contra hgt
    exact hno v ⟨hvs, hvt, not_le.mp hgt, hA_hi v hv⟩
  omega

/-- For a static preflow with valid GPU labeling and no active vertices, `dynamicMaxflowOutput f h`
equals the sink excess `e(t)`. -/
theorem dynamicMaxflowOutput_eq_sink_excess {f : Pseudoflow N} {h : V → ℕ}
    (hp : f.IsPreflow) (hh : f.IsGPUValidLabeling h) (hno : ∀ v, ¬ f.IsGPUActive h v) :
    dynamicMaxflowOutput f h = f.excess N.t := by
  classical
  unfold dynamicMaxflowOutput
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨N.s⟩
  rw [Finset.sum_eq_single N.t]
  · intro v hv hvt
    have hv0 : h v = 0 := (Finset.mem_filter.mp hv).2
    have hvs : v ≠ N.s := fun hEq => by
      rw [hEq, hh.source] at hv0
      omega
    have hnn := hp v hvs
    have hnp : f.excess v ≤ 0 := by
      by_contra hgt
      exact hno v ⟨hvs, hvt, not_le.mp hgt, by omega⟩
    omega
  · intro ht
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ N.t, hh.sink⟩) ht

/-- **Theorem `abcut` (`main.tex:336-348`)**: After termination of GPU-Static-Maxflow (valid GPU
labeling on a preflow with no active vertices), the gap cut `A = Preflow.gapCut h` and its
complement `B = V \ A` satisfy: `N.IsCut A`, every forward edge `(a, b) ∈ A × B` is saturated,
every backward edge `(b, a) ∈ B × A` carries zero flow, and `C(A, B) = e(t)`. -/
theorem theorem_abcut [DecidableEq V] {f : Pseudoflow N} {h : V → ℕ}
    (hp : f.IsPreflow) (hh : f.IsGPUValidLabeling h) (hno : ∀ v, ¬ f.IsGPUActive h v) :
    let A := Preflow.gapCut h
    N.IsCut A ∧
      (∀ a ∈ A, ∀ b ∈ Finset.univ \ A, f a b = N.cap a b) ∧
      (∀ a ∈ A, ∀ b ∈ Finset.univ \ A, f b a = 0) ∧
      (N.cutCapacity A : ℤ) = f.excess N.t := by
  dsimp only
  obtain ⟨hfwd, hbwd, hsum⟩ :=
    cut_saturated_and_sum_excess_eq_cutCapacity f fun a ha b hb =>
      hh.resCap_eq_zero_of_mem_gapCut ha hb
  obtain ⟨hg0, hglt, _⟩ := hh.gapLevel_spec
  have heq := sum_excess_compl_eq_dynamicMaxflowOutput hh hno (A := Preflow.gapCut h)
    (fun v hv => by
      have hnot : ¬ Preflow.gapLevel h < h v := fun h' =>
        (Finset.mem_sdiff.mp hv).2 (Preflow.mem_gapCut.mpr h')
      omega)
    (fun v hv0 => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
      have := Preflow.mem_gapCut.mp hmem
      omega⟩)
  rw [dynamicMaxflowOutput_eq_sink_excess hp hh hno] at heq
  exact ⟨hh.isCut_gapCut, hfwd, hbwd, by omega⟩

/-- **Theorem `abcut` (exact Backward-BFS cut form, `main.tex:337-348, 379, 494`)**: After a final
Backward BFS pass (`h = backwardBFSDyn f`), the paper's explicit cut `A = {u | h(u) = |V|}` has
saturated forward edges, empty backward edges, and capacity equal to `dynamicMaxflowOutput f h`
(and equal to `e(t)` when `f` is a preflow). -/
theorem theorem_abcut_bfs [DecidableEq V] {f : Pseudoflow N} (hst : N.s ≠ N.t)
    (hsat : f.SourceSaturated) (hno : ∀ v, ¬ f.IsGPUActive (backwardBFSDyn f) v) :
    let A := levelCardCut (backwardBFSDyn f)
    N.IsCut A ∧
      (∀ a ∈ A, ∀ b ∈ Finset.univ \ A, f a b = N.cap a b) ∧
      (∀ a ∈ A, ∀ b ∈ Finset.univ \ A, f b a = 0) ∧
      (N.cutCapacity A : ℤ) = dynamicMaxflowOutput f (backwardBFSDyn f) := by
  dsimp only
  obtain ⟨hcut, hzero⟩ := levelCardCut_backwardBFSDyn_spec hst hsat
  obtain ⟨hfwd, hbwd, hsum⟩ := cut_saturated_and_sum_excess_eq_cutCapacity f hzero
  have hh := isGPUValidLabeling_backwardBFSDyn hst hsat
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨N.s⟩
  have heq := sum_excess_compl_eq_dynamicMaxflowOutput hh hno
    (A := levelCardCut (backwardBFSDyn f))
    (fun v hv => by
      have hle := backwardBFSDyn_le_card f v
      have hne : backwardBFSDyn f v ≠ Fintype.card V := fun hEq =>
        (Finset.mem_sdiff.mp hv).2 (mem_levelCardCut.mpr hEq)
      omega)
    (fun v hv0 => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
      have := mem_levelCardCut.mp hmem
      omega⟩)
  exact ⟨hcut, hfwd, hbwd, by omega⟩

/-! ### Lemma `path1` (`main.tex:349-361`) and Claim `path2` (`main.tex:464-476`) -/

omit [Fintype V] in
/-- Any residual walk starting inside a zero-outgoing-residual cut `A` stays entirely inside `A`.
-/
theorem mem_of_resReachable_in_cut {f : Pseudoflow N} {A : Finset V}
    (h0 : ∀ a ∈ A, ∀ b ∉ A, f.resCap a b = 0) {u v : V} (hu : u ∈ A) (hr : f.ResReachable u v) :
    v ∈ A := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact hu
  | @head x y hxy _ ih =>
    apply ih
    by_contra hy
    have := h0 x hu y hy
    omega

omit [Fintype V] in
/-- Any residual walk ending inside `V \ A` (where no residual arc leaves `A`) must start and stay
entirely inside `V \ A`. -/
theorem not_mem_of_resReachable_in_compl {f : Pseudoflow N} {A : Finset V}
    (h0 : ∀ a ∈ A, ∀ b ∉ A, f.resCap a b = 0) {u v : V} (hv : v ∉ A) (hr : f.ResReachable u v) :
    u ∉ A :=
  fun hu => hv (mem_of_resReachable_in_cut h0 hu hr)

/-- **Lemma `path1` (`main.tex:349-361`, general cut form)**: Given a vertex set `A` with zero
outgoing residual capacity from `A` to `V \ A` and `e(u) ≥ 0` on `A \ {s}`, every vertex `u₀ ∈ A`
with `e(u₀) > 0` has a simple (`Nodup`) residual path to `s` contained entirely in `A`. -/
theorem lemma_path1_in_cut {f : Pseudoflow N} {A : Finset V}
    (h0 : ∀ a ∈ A, ∀ b ∉ A, f.resCap a b = 0)
    (hnn : ∀ u ∈ A, u ≠ N.s → 0 ≤ f.excess u) {u₀ : V} (hu₀A : u₀ ∈ A)
    (hpos : 0 < f.excess u₀) :
    ∃ p : List V, p.Nodup ∧ p.head? = some u₀ ∧ p.getLast? = some N.s ∧
      (∀ x ∈ p, x ∈ A) ∧ ∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2 := by
  classical
  have hreach : f.ResReachable u₀ N.s := by
    by_contra hns
    -- Follow `main.tex:352-361`: `X = {u ∈ A | u ⟿ s}`, `Y = {u ∈ A | u ⇝ s}`.
    let X : Finset V := A.filter fun u => ¬ f.ResReachable u N.s
    have hu₀X : u₀ ∈ X := Finset.mem_filter.mpr ⟨hu₀A, hns⟩
    have hsX : N.s ∉ X := fun h => (Finset.mem_filter.mp h).2 .refl
    have hX_pos : 0 < ∑ u ∈ X, f.excess u := by
      have hle : f.excess u₀ ≤ ∑ u ∈ X, f.excess u := Finset.single_le_sum
        (fun u hu => hnn u (Finset.mem_filter.mp hu).1 fun hEq => hsX (hEq ▸ hu)) hu₀X
      omega
    rw [f.sum_excess_eq_in_sub_out X] at hX_pos
    have hno_in : ∀ u ∈ X, ∀ v ∈ Finset.univ \ X, f v u = 0 := by
      intro u hu v hv
      have huA : u ∈ A := (Finset.mem_filter.mp hu).1
      have huns : ¬ f.ResReachable u N.s := (Finset.mem_filter.mp hu).2
      have hvnotX : v ∉ X := (Finset.mem_sdiff.mp hv).2
      by_cases hvA : v ∈ A
      · have hvs : f.ResReachable v N.s := by
          by_contra hvns
          exact hvnotX (Finset.mem_filter.mpr ⟨hvA, hvns⟩)
        by_contra hfv
        exact huns (.head (f.pos_resCap_of_flow_swap_pos (Nat.pos_of_ne_zero hfv)) hvs)
      · exact ((f.resCap_eq_zero_iff u v).mp (h0 u huA v hvA)).2
    have hin0 : ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (f v u : ℤ) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by simp [hno_in u hu v hv]
    have hout_nn : 0 ≤ ∑ u ∈ X, ∑ w ∈ Finset.univ \ X, (f u w : ℤ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    omega
  obtain ⟨p, hnd, hhd, hlast, harcs⟩ := exists_nodup_list_of_reflTransGen hreach
  refine ⟨p, hnd, hhd, hlast, ?_, harcs⟩
  intro x hx
  obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hx
  have hux : f.ResReachable u₀ x := by
    have hpre_hd : (l₁ ++ [x]).head? = some u₀ := by
      rcases l₁ with _ | ⟨a, rest⟩
      · simpa using hhd
      · simpa using hhd
    have hpre_last : (l₁ ++ [x]).getLast? = some x := by simp
    refine reflTransGen_of_pathArcs hpre_hd hpre_last fun e he => harcs e ?_
    clear hnd hhd hlast harcs hx hpre_hd hpre_last
    induction l₁ with
    | nil => simp at he
    | cons a rest ih =>
      simp only [List.cons_append] at he ⊢
      rcases rest with _ | ⟨b, rest'⟩
      · simp only [List.nil_append, pathArcs_cons_cons, pathArcs_singleton,
          List.mem_singleton] at he
        subst he
        exact List.mem_cons_self
      · simp only [List.cons_append, pathArcs_cons_cons, List.mem_cons] at he ⊢
        rcases he with rfl | he'
        · exact .inl rfl
        · exact .inr (ih he')
  exact mem_of_resReachable_in_cut h0 hu₀A hux

/-- **Lemma `path1` (`main.tex:349-361`)** specialized to any terminating static or dynamic GPU
state: every intermediate vertex `v ∈ V \ {s, t}` with `e(v) > 0` lies in `A = Preflow.gapCut h`
and admits a simple residual path to `s` contained entirely in `A`. -/
theorem lemma_path1 {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) (hno : ∀ v, ¬ f.IsGPUActive h v)
    {v : V} (hvs : v ≠ N.s) (hvt : v ≠ N.t) (hpos : 0 < f.excess v) :
    ∃ p : List V, p.Nodup ∧ p.head? = some v ∧ p.getLast? = some N.s ∧
      (∀ x ∈ p, x ∈ Preflow.gapCut h) ∧ ∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2 := by
  obtain ⟨hg0, hglt, _⟩ := hh.gapLevel_spec
  have hv_ge : Fintype.card V ≤ h v := by
    by_contra hlt
    exact hno v ⟨hvs, hvt, hpos, not_le.mp hlt⟩
  have hvA : v ∈ Preflow.gapCut h := Preflow.mem_gapCut.mpr (by omega)
  refine lemma_path1_in_cut (fun a ha b hb =>
    hh.resCap_eq_zero_of_mem_gapCut ha hb) ?_ hvA hpos
  intro u hu hus
  have hu_gt : 0 < h u := lt_trans hg0 (Preflow.mem_gapCut.mp hu)
  by_contra hneg
  by_cases hut : u = N.t
  · rw [hut, hh.sink] at hu_gt; omega
  · have := hh.deficient_zero u ⟨hus, hut, not_le.mp hneg⟩
    omega

/-- **Claim `path2` (`main.tex:464-476`, general cut form)**: Given a vertex set `A` with zero
outgoing residual capacity from `A` to `V \ A` and `e(u) ≤ 0` on `(V \ A) \ {t}`, every vertex
`u₀ ∈ V \ A` with `e(u₀) < 0` admits a simple (`Nodup`) residual path from `t` to `u₀` contained
entirely in `V \ A`. -/
theorem claim_path2_in_cut [DecidableEq V] {f : Pseudoflow N} {A : Finset V}
    (h0 : ∀ a ∈ A, ∀ b ∉ A, f.resCap a b = 0)
    (hnp : ∀ u ∈ Finset.univ \ A, u ≠ N.t → f.excess u ≤ 0) {u₀ : V}
    (hu₀B : u₀ ∈ Finset.univ \ A) (hneg : f.excess u₀ < 0) :
    ∃ p : List V, p.Nodup ∧ p.head? = some N.t ∧ p.getLast? = some u₀ ∧
      (∀ x ∈ p, x ∈ Finset.univ \ A) ∧ ∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2 := by
  classical
  have hreach : f.ResReachable N.t u₀ := by
    by_contra hnt
    -- Follow `main.tex:467-476`: `X' = {u ∈ B | t ⟿ u}`, `Y' = {u ∈ B | t ⇝ u}`.
    let B : Finset V := Finset.univ \ A
    let X' : Finset V := B.filter fun u => ¬ f.ResReachable N.t u
    have hu₀X : u₀ ∈ X' := Finset.mem_filter.mpr ⟨hu₀B, hnt⟩
    have htX : N.t ∉ X' := fun h => (Finset.mem_filter.mp h).2 .refl
    have hX_neg : ∑ u ∈ X', f.excess u < 0 := by
      have hle : ∑ u ∈ X', f.excess u ≤ f.excess u₀ := by
        have hsum_neg := Finset.single_le_sum (f := fun u => -f.excess u)
          (fun u hu => by
            have := hnp u (Finset.mem_filter.mp hu).1 fun hEq => htX (hEq ▸ hu)
            omega) hu₀X
        rw [Finset.sum_neg_distrib] at hsum_neg
        omega
      omega
    rw [f.sum_excess_eq_in_sub_out X'] at hX_neg
    have hno_out : ∀ u ∈ X', ∀ v ∈ Finset.univ \ X', f u v = 0 := by
      intro u hu v hv
      have huB : u ∈ B := (Finset.mem_filter.mp hu).1
      have hnotA : u ∉ A := (Finset.mem_sdiff.mp huB).2
      have hntu : ¬ f.ResReachable N.t u := (Finset.mem_filter.mp hu).2
      have hvnotX : v ∉ X' := (Finset.mem_sdiff.mp hv).2
      by_cases hvA : v ∈ A
      · exact ((f.resCap_eq_zero_iff v u).mp (h0 v hvA u hnotA)).2
      · have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩
        have htv : f.ResReachable N.t v := by
          by_contra hntv
          exact hvnotX (Finset.mem_filter.mpr ⟨hvB, hntv⟩)
        by_contra hfuv
        exact hntu (htv.tail (f.pos_resCap_of_flow_swap_pos (Nat.pos_of_ne_zero hfuv)))
    have hout0 : ∑ u ∈ X', ∑ v ∈ Finset.univ \ X', (f u v : ℤ) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by simp [hno_out u hu v hv]
    have hin_nn : 0 ≤ ∑ u ∈ X', ∑ v ∈ Finset.univ \ X', (f v u : ℤ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    omega
  obtain ⟨p, hnd, hhd, hlast, harcs⟩ := exists_nodup_list_of_reflTransGen hreach
  refine ⟨p, hnd, hhd, hlast, ?_, harcs⟩
  intro x hx
  have hu₀_notA : u₀ ∉ A := (Finset.mem_sdiff.mp hu₀B).2
  obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hx
  have hxu₀ : f.ResReachable x u₀ := by
    have hsuf_last : (x :: l₂).getLast? = some u₀ := by
      simpa [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil x l₂)] using hlast
    refine reflTransGen_of_pathArcs rfl hsuf_last fun e he => harcs e ?_
    clear hnd hhd hlast harcs hx hsuf_last
    induction l₁ with
    | nil => exact he
    | cons a rest ih =>
      simp only [List.cons_append]
      rcases htail : rest ++ x :: l₂ with _ | ⟨b, tl⟩
      · simp at htail
      · rw [pathArcs_cons_cons]
        exact List.mem_cons_of_mem _ (htail ▸ ih)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    not_mem_of_resReachable_in_compl h0 hu₀_notA hxu₀⟩

/-- **Claim `path2` (`main.tex:464-476`)** specialized to any terminating dynamic GPU state: every
deficient intermediate vertex `v ∈ V \ {s, t}` (`e(v) < 0`) lies in `B = V \ Preflow.gapCut h` and
admits a simple residual path from `t` to `v` contained entirely in `B`. -/
theorem claim_path2 [DecidableEq V] {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) (hno : ∀ v, ¬ f.IsGPUActive h v)
    {v : V} (hvs : v ≠ N.s) (hvt : v ≠ N.t) (hneg : f.excess v < 0) :
    ∃ p : List V, p.Nodup ∧ p.head? = some N.t ∧ p.getLast? = some v ∧
      (∀ x ∈ p, x ∈ Finset.univ \ Preflow.gapCut h) ∧ ∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2 := by
  obtain ⟨hg0, hglt, _⟩ := hh.gapLevel_spec
  have hv0 : h v = 0 := hh.deficient_zero v ⟨hvs, hvt, hneg⟩
  have hvB : v ∈ Finset.univ \ Preflow.gapCut h :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
      have := Preflow.mem_gapCut.mp hmem; omega⟩
  refine claim_path2_in_cut (fun a ha b hb =>
    hh.resCap_eq_zero_of_mem_gapCut ha hb) ?_ hvB hneg
  intro u hu hut
  have hnotA : u ∉ Preflow.gapCut h := (Finset.mem_sdiff.mp hu).2
  have hu_le : h u ≤ Preflow.gapLevel h := not_lt.mp fun hgt =>
    hnotA (Preflow.mem_gapCut.mpr hgt)
  have hus : u ≠ N.s := fun hEq => by
    rw [hEq, hh.source] at hu_le
    omega
  by_contra hpos
  exact hno u ⟨hus, hut, not_le.mp hpos, by omega⟩

/-! ### Constructive Flow Repair (`main.tex:363-367, 478-484`) -/

/-- Stage 1 of the paper's optimality proof (`main.tex:364-365, 479-480`): iteratively drain all
overflowing vertices in `A \ {s}` to `s` along simple residual paths contained in `A`, leaving the
cut `(A, V \ A)` and all excesses in `V \ A` undisturbed. -/
theorem exists_drain_overflow_in_cut (f : Pseudoflow N) {A : Finset V}
    (hsA : N.s ∈ A) (h0 : ∀ a ∈ A, ∀ b ∉ A, f.resCap a b = 0)
    (hnn : ∀ u ∈ A, u ≠ N.s → 0 ≤ f.excess u) :
    ∃ f₁ : Pseudoflow N,
      (∀ u ∈ A, u ≠ N.s → f₁.excess u = 0) ∧
      (∀ v ∉ A, f₁.excess v = f.excess v) ∧
      (∀ a ∈ A, ∀ b ∉ A, f₁.resCap a b = 0) := by
  classical
  suffices hrec : ∀ k : ℕ, ∀ g : Pseudoflow N,
      (∀ a ∈ A, ∀ b ∉ A, g.resCap a b = 0) →
      (∀ u ∈ A, u ≠ N.s → 0 ≤ g.excess u) →
      (∑ u ∈ A.erase N.s, (g.excess u).toNat) ≤ k →
      ∃ f₁ : Pseudoflow N,
        (∀ u ∈ A, u ≠ N.s → f₁.excess u = 0) ∧
        (∀ v ∉ A, f₁.excess v = g.excess v) ∧
        (∀ a ∈ A, ∀ b ∉ A, f₁.resCap a b = 0) from
    hrec (∑ u ∈ A.erase N.s, (f.excess u).toNat) f h0 hnn le_rfl
  intro k
  induction k with
  | zero =>
    intro g hg0 hgnn hsum
    have hzero : ∀ u ∈ A, u ≠ N.s → g.excess u = 0 := by
      intro u hu hus
      have huE : u ∈ A.erase N.s := Finset.mem_erase.mpr ⟨hus, hu⟩
      have hle := Finset.single_le_sum (f := fun x => (g.excess x).toNat)
        (fun _ _ => Nat.zero_le _) huE
      have hge := hgnn u hu hus
      omega
    exact ⟨g, hzero, fun _ _ => rfl, hg0⟩
  | succ k ih =>
    intro g hg0 hgnn hsum
    by_cases hall : ∀ u ∈ A, u ≠ N.s → g.excess u = 0
    · exact ⟨g, hall, fun _ _ => rfl, hg0⟩
    · push Not at hall
      obtain ⟨u₀, hu₀A, hu₀s, hu₀ne⟩ := hall
      have hu₀pos : 0 < g.excess u₀ := by
        have := hgnn u₀ hu₀A hu₀s
        omega
      obtain ⟨p, hnd, hhd, hlast, hpA, harcs⟩ :=
        lemma_path1_in_cut hg0 hgnn hu₀A hu₀pos
      let δ : ℕ := min (g.excess u₀).toNat (g.bottleneck p)
      have hδ_pos : 0 < δ :=
        lt_min (Int.pos_iff_toNat_pos.mp hu₀pos) (g.bottleneck_pos hu₀s hhd hlast harcs)
      have hδ_cap : ∀ e ∈ pathArcs p, δ ≤ g.resCap e.1 e.2 :=
        fun e he => (min_le_right _ _).trans (g.bottleneck_le_resCap he)
      let g' : Pseudoflow N := g.augmentPath p δ hδ_cap
      have hg'0 : ∀ a ∈ A, ∀ b ∉ A, g'.resCap a b = 0 := by
        intro a ha b hb
        rw [g.resCap_augmentPath hnd hδ_cap a b]
        have hab : (a, b) ∉ pathArcs p := fun hmem => hb (hpA b (snd_mem_of_mem_pathArcs hmem))
        have hba : (b, a) ∉ pathArcs p := fun hmem => hb (hpA b (fst_mem_of_mem_pathArcs hmem))
        simp [hab, hba, hg0 a ha b hb]
      have hg'ex : ∀ x, g'.excess x =
          g.excess x - (if u₀ = x then (δ : ℤ) else 0) + (if N.s = x then (δ : ℤ) else 0) :=
        g.excess_augmentPath hnd hhd hlast hδ_cap
      have hg'nn : ∀ u ∈ A, u ≠ N.s → 0 ≤ g'.excess u := by
        intro u hu hus
        rw [hg'ex u]
        have h1 := hgnn u hu hus
        by_cases heq : u₀ = u
        · subst heq
          have hδ_le : (δ : ℤ) ≤ g.excess u₀ := by
            have : δ ≤ (g.excess u₀).toNat := min_le_left _ _
            omega
          simp [hus.symm]; omega
        · simp [heq, hus.symm, h1]
      have hg'sum : ∑ u ∈ A.erase N.s, (g'.excess u).toNat ≤ k := by
        have hsplit : ∑ u ∈ A.erase N.s, (g'.excess u).toNat + δ =
            ∑ u ∈ A.erase N.s, (g.excess u).toNat := by
          have hu₀E : u₀ ∈ A.erase N.s := Finset.mem_erase.mpr ⟨hu₀s, hu₀A⟩
          rw [← Finset.add_sum_erase _ _ hu₀E, ← Finset.add_sum_erase _ _ hu₀E]
          have hrest : ∑ x ∈ (A.erase N.s).erase u₀, (g'.excess x).toNat =
              ∑ x ∈ (A.erase N.s).erase u₀, (g.excess x).toNat :=
            Finset.sum_congr rfl fun x hx => by
              have hxu₀ : u₀ ≠ x := (Finset.ne_of_mem_erase hx).symm
              have hxs : N.s ≠ x := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)).symm
              simp [hg'ex x, hxu₀, hxs]
          have hhead : (g'.excess u₀).toNat + δ = (g.excess u₀).toNat := by
            have hδ_le : δ ≤ (g.excess u₀).toNat := min_le_left _ _
            have := hg'ex u₀
            simp only [↓reduceIte, hu₀s.symm] at this
            omega
          omega
        omega
      obtain ⟨f₁, hf₁0, hf₁B, hf₁cap⟩ := ih g' hg'0 hg'nn hg'sum
      refine ⟨f₁, hf₁0, fun v hv => ?_, hf₁cap⟩
      rw [hf₁B v hv, hg'ex v]
      have hvu₀ : u₀ ≠ v := fun hEq => hv (hEq ▸ hu₀A)
      have hvs : N.s ≠ v := fun hEq => hv (hEq ▸ hsA)
      simp [hvu₀, hvs]

/-- Stage 2 of the paper's optimality proof (`main.tex:481-484`): iteratively route flow from `t`
to every deficient vertex in `(V \ A) \ {t}` along simple residual paths contained in `V \ A`,
producing a genuine feasible flow `f* : N.Flow` without disturbing the cut `(A, V \ A)`. -/
theorem exists_fill_deficit_in_compl [DecidableEq V] (f : Pseudoflow N) {A : Finset V}
    (hcut : N.IsCut A) (h0 : ∀ a ∈ A, ∀ b ∉ A, f.resCap a b = 0)
    (hA0 : ∀ u ∈ A, u ≠ N.s → f.excess u = 0)
    (hBnp : ∀ u ∈ Finset.univ \ A, u ≠ N.t → f.excess u ≤ 0) :
    ∃ f_star : N.Flow,
      (∀ a ∈ A, ∀ b ∉ A, f_star.resCap a b = 0) ∧
      f_star.value = (N.cutCapacity A : ℤ) := by
  suffices hrec : ∀ k : ℕ, ∀ g : Pseudoflow N,
      (∀ a ∈ A, ∀ b ∉ A, g.resCap a b = 0) →
      (∀ u ∈ A, u ≠ N.s → g.excess u = 0) →
      (∀ u ∈ Finset.univ \ A, u ≠ N.t → g.excess u ≤ 0) →
      (∑ u ∈ (Finset.univ \ A).erase N.t, (-g.excess u).toNat) ≤ k →
      ∃ f_star : N.Flow,
        (∀ a ∈ A, ∀ b ∉ A, f_star.resCap a b = 0) ∧
        f_star.value = (N.cutCapacity A : ℤ) from
    hrec (∑ u ∈ (Finset.univ \ A).erase N.t, (-f.excess u).toNat) f h0 hA0 hBnp le_rfl
  intro k
  induction k with
  | zero =>
    intro g hg0 hgA0 hgBnp hsum
    have hzero : ∀ v, v ≠ N.s → v ≠ N.t → g.excess v = 0 := by
      intro v hvs hvt
      by_cases hvA : v ∈ A
      · exact hgA0 v hvA hvs
      · have hvB : v ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩
        have hvE : v ∈ (Finset.univ \ A).erase N.t := Finset.mem_erase.mpr ⟨hvt, hvB⟩
        have hle := Finset.single_le_sum (f := fun x => (-g.excess x).toNat)
          (fun _ _ => Nat.zero_le _) hvE
        have hnp := hgBnp v hvB hvt
        omega
    let f_star : N.Flow := g.toFlow hzero
    refine ⟨f_star, hg0, ?_⟩
    exact f_star.value_eq_cutCapacity_of_resCap_eq_zero hcut fun a ha b hb =>
      hg0 a ha b (Finset.mem_sdiff.mp hb).2
  | succ k ih =>
    intro g hg0 hgA0 hgBnp hsum
    by_cases hall : ∀ u ∈ Finset.univ \ A, u ≠ N.t → g.excess u = 0
    · have hzero : ∀ v, v ≠ N.s → v ≠ N.t → g.excess v = 0 := fun v hvs hvt =>
        if hvA : v ∈ A then hgA0 v hvA hvs
        else hall v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩) hvt
      let f_star : N.Flow := g.toFlow hzero
      refine ⟨f_star, hg0, ?_⟩
      exact f_star.value_eq_cutCapacity_of_resCap_eq_zero hcut fun a ha b hb =>
        hg0 a ha b (Finset.mem_sdiff.mp hb).2
    · push Not at hall
      obtain ⟨u₀, hu₀B, hu₀t, hu₀ne⟩ := hall
      have hu₀neg : g.excess u₀ < 0 := by
        have := hgBnp u₀ hu₀B hu₀t
        omega
      obtain ⟨p, hnd, hhd, hlast, hpB, harcs⟩ :=
        claim_path2_in_cut hg0 hgBnp hu₀B hu₀neg
      let δ : ℕ := min (-g.excess u₀).toNat (g.bottleneck p)
      have hδ_pos : 0 < δ :=
        lt_min (Int.pos_iff_toNat_pos.mp (by omega))
          (g.bottleneck_pos hu₀t.symm hhd hlast harcs)
      have hδ_cap : ∀ e ∈ pathArcs p, δ ≤ g.resCap e.1 e.2 :=
        fun e he => (min_le_right _ _).trans (g.bottleneck_le_resCap he)
      let g' : Pseudoflow N := g.augmentPath p δ hδ_cap
      have hg'0 : ∀ a ∈ A, ∀ b ∉ A, g'.resCap a b = 0 := by
        intro a ha b hb
        rw [g.resCap_augmentPath hnd hδ_cap a b]
        have hab : (a, b) ∉ pathArcs p := fun hmem =>
          (Finset.mem_sdiff.mp (hpB a (fst_mem_of_mem_pathArcs hmem))).2 ha
        have hba : (b, a) ∉ pathArcs p := fun hmem =>
          (Finset.mem_sdiff.mp (hpB a (snd_mem_of_mem_pathArcs hmem))).2 ha
        simp [hab, hba, hg0 a ha b hb]
      have hg'ex : ∀ x, g'.excess x =
          g.excess x - (if N.t = x then (δ : ℤ) else 0) + (if u₀ = x then (δ : ℤ) else 0) :=
        g.excess_augmentPath hnd hhd hlast hδ_cap
      have hg'A0 : ∀ u ∈ A, u ≠ N.s → g'.excess u = 0 := by
        intro u hu hus
        rw [hg'ex u, hgA0 u hu hus]
        have hut : N.t ≠ u := fun hEq => hcut.2 (hEq ▸ hu)
        have huu₀ : u₀ ≠ u := fun hEq => (Finset.mem_sdiff.mp hu₀B).2 (hEq ▸ hu)
        simp [hut, huu₀]
      have hg'Bnp : ∀ u ∈ Finset.univ \ A, u ≠ N.t → g'.excess u ≤ 0 := by
        intro u hu hut
        rw [hg'ex u]
        have h1 := hgBnp u hu hut
        by_cases heq : u₀ = u
        · subst heq
          have hδ_le : (δ : ℤ) ≤ -g.excess u₀ := by
            have : δ ≤ (-g.excess u₀).toNat := min_le_left _ _
            omega
          simp [hut.symm]; omega
        · simp [heq, hut.symm, h1]
      have hg'sum : ∑ u ∈ (Finset.univ \ A).erase N.t, (-g'.excess u).toNat ≤ k := by
        have hsplit : ∑ u ∈ (Finset.univ \ A).erase N.t, (-g'.excess u).toNat + δ =
            ∑ u ∈ (Finset.univ \ A).erase N.t, (-g.excess u).toNat := by
          have hu₀E : u₀ ∈ (Finset.univ \ A).erase N.t := Finset.mem_erase.mpr ⟨hu₀t, hu₀B⟩
          rw [← Finset.add_sum_erase _ _ hu₀E, ← Finset.add_sum_erase _ _ hu₀E]
          have hrest : ∑ x ∈ ((Finset.univ \ A).erase N.t).erase u₀, (-g'.excess x).toNat =
              ∑ x ∈ ((Finset.univ \ A).erase N.t).erase u₀, (-g.excess x).toNat :=
            Finset.sum_congr rfl fun x hx => by
              have hxu₀ : u₀ ≠ x := (Finset.ne_of_mem_erase hx).symm
              have hxt : N.t ≠ x := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)).symm
              simp [hg'ex x, hxu₀, hxt]
          have hhead : (-g'.excess u₀).toNat + δ = (-g.excess u₀).toNat := by
            have hδ_le : δ ≤ (-g.excess u₀).toNat := min_le_left _ _
            have := hg'ex u₀
            simp only [↓reduceIte, hu₀t.symm] at this
            omega
          omega
        omega
      exact ih g' hg'0 hg'A0 hg'Bnp hg'sum

/-! ### Headline Static & Dynamic Optimality Theorems (`main.tex:362, 477`) -/

/-- **Theorem (`main.tex:477`, Dynamic Maxflow Optimality)**: After termination of Dynamic Maxflow
(valid GPU labeling with no active vertices), `dynamicMaxflowOutput f h = ∑_{h(v) = 0} e(v)` is
the maximum flow value of `N`: there exists a maximum feasible flow `f* : N.Flow` with
`f*.value = dynamicMaxflowOutput f h`, and `Preflow.gapCut h` is a minimum `s`–`t` cut of equal
capacity. -/
theorem dynamic_termination_isMaxFlow [DecidableEq V] {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) (hno : ∀ v, ¬ f.IsGPUActive h v) :
    ∃ f_star : N.Flow,
      f_star.IsMaxFlow ∧
      f_star.value = dynamicMaxflowOutput f h ∧
      N.IsMinCut (Preflow.gapCut h) ∧
      (N.cutCapacity (Preflow.gapCut h) : ℤ) = dynamicMaxflowOutput f h := by
  let A := Preflow.gapCut h
  have hcut : N.IsCut A := hh.isCut_gapCut
  have h0 : ∀ a ∈ A, ∀ b ∉ A, f.resCap a b = 0 := fun a ha b hb =>
    hh.resCap_eq_zero_of_mem_gapCut ha hb
  obtain ⟨hg0, hglt, _⟩ := hh.gapLevel_spec
  have hAnn : ∀ u ∈ A, u ≠ N.s → 0 ≤ f.excess u := by
    intro u hu hus
    have hu_gt : 0 < h u := lt_trans hg0 (Preflow.mem_gapCut.mp hu)
    by_contra hneg
    by_cases hut : u = N.t
    · rw [hut, hh.sink] at hu_gt; omega
    · have := hh.deficient_zero u ⟨hus, hut, not_le.mp hneg⟩
      omega
  have hBnp : ∀ u ∈ Finset.univ \ A, u ≠ N.t → f.excess u ≤ 0 := by
    intro u hu hut
    have hnotA : u ∉ A := (Finset.mem_sdiff.mp hu).2
    have hu_le : h u ≤ Preflow.gapLevel h := not_lt.mp fun hgt =>
      hnotA (Preflow.mem_gapCut.mpr hgt)
    have hus : u ≠ N.s := fun hEq => by
      rw [hEq, hh.source] at hu_le
      omega
    by_contra hpos
    exact hno u ⟨hus, hut, not_le.mp hpos, by omega⟩
  -- Stage 1: drain overflowing vertices in `A \ {s}` to `s`.
  obtain ⟨f₁, hf₁A0, hf₁B, hf₁0⟩ := exists_drain_overflow_in_cut f hcut.1 h0 hAnn
  have hf₁Bnp : ∀ u ∈ Finset.univ \ A, u ≠ N.t → f₁.excess u ≤ 0 := fun u hu hut => by
    rw [hf₁B u (Finset.mem_sdiff.mp hu).2]
    exact hBnp u hu hut
  -- Stage 2: fill deficient vertices in `(V \ A) \ {t}` from `t`.
  obtain ⟨f_star, _, hf_val⟩ := exists_fill_deficit_in_compl f₁ hcut hf₁0 hf₁A0 hf₁Bnp
  have hcap_eq : (N.cutCapacity A : ℤ) = dynamicMaxflowOutput f h := by
    have hsum := (cut_saturated_and_sum_excess_eq_cutCapacity f h0).2.2
    have heq := sum_excess_compl_eq_dynamicMaxflowOutput hh hno (A := A)
      (fun v hv => by
        have hnot : ¬ Preflow.gapLevel h < h v := fun h' =>
          (Finset.mem_sdiff.mp hv).2 (Preflow.mem_gapCut.mpr h')
        omega)
      (fun v hv0 => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
        have := Preflow.mem_gapCut.mp hmem
        omega⟩)
    omega
  have hmax : f_star.IsMaxFlow :=
    (f_star.isMaxFlow_iff_exists_cut_value_eq hh.source_ne_sink).mpr ⟨A, hcut, hf_val⟩
  have hmin : N.IsMinCut A := f_star.isMinCut_of_value_eq_cutCapacity hcut hf_val
  exact ⟨f_star, hmax, hf_val.trans hcap_eq, hmin, hcap_eq⟩

/-- **Theorem (`main.tex:362-367`, Static Maxflow Optimality)**: After termination of
GPU-Static-Maxflow (valid GPU labeling on a preflow with no active vertices), the sink excess
`e(t)` equals the maximum flow value of `N`: there exists a maximum feasible flow `f* : N.Flow`
with `f*.value = e(t)`, and `Preflow.gapCut h` is a minimum `s`–`t` cut of capacity `e(t)`. -/
theorem static_termination_isMaxFlow [DecidableEq V] {f : Pseudoflow N} {h : V → ℕ}
    (hp : f.IsPreflow) (hh : f.IsGPUValidLabeling h) (hno : ∀ v, ¬ f.IsGPUActive h v) :
    ∃ f_star : N.Flow,
      f_star.IsMaxFlow ∧
      f_star.value = f.excess N.t ∧
      N.IsMinCut (Preflow.gapCut h) ∧
      (N.cutCapacity (Preflow.gapCut h) : ℤ) = f.excess N.t := by
  have heq := dynamicMaxflowOutput_eq_sink_excess hp hh hno
  simpa only [heq] using dynamic_termination_isMaxFlow hh hno

end CutsAndPaths

end Papers.arxiv_2511_01235
