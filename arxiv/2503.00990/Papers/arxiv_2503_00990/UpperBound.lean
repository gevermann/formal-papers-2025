module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Maximum Percolation Time on
   the q-ary Hypercube", arXiv:2503.00990, https://arxiv.org/abs/2503.00990. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00990.SpreadSummary

/-!
# Upper Bounds on Maximum Percolation Time for Q_{n, q}

This module formalizes the upper bound half of Theorem 2 (`Theorem1` recurrence) from Section 3 of
Fengxing Zhu, *Maximum Percolation Time on the q-ary Hypercube* (`arXiv:2503.00990`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Minimal percolating subset reduction & `M_q(2) ≤ 3`**: monotonicity of percolation time with
   respect to subset inclusion (`neighborBootstrapTime_anti_of_subset`), existence of minimal
   percolating subsets (`exists_minimal_isNeighborPercolating_subset`), and
   `maxNeighborPercolationTime_uniformHammingGraph_two_le`.
2. **Unified `q = 3` codimension-`1` avoiding-pair lemma & `main.tex:857` counterexample**:
   `neighborBootstrapSet_eq_univ_of_codimOne_avoiding_pair` handles the late stage of Cases 4 and
   5 when `q = 3` without invoking the erroneous claim at `main.tex:857`, and
   `case5_step857_counterexample` exhibits the `n = 4, q = 3` counterexample `![2, 2, 2, 0]` at
   `t = 3`.
3. **Recursive upper bounds (`3 ≤ n`)**: `maxNeighborPercolationTime_upper_three` and
   `maxNeighborPercolationTime_upper_ge_four` via the five-case analysis of a minimal percolating
   set's nested internally spanned subcube sequence.

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 647--648 and
767--909).

## Formalization Notes

In `main.tex:857` (Case 5, `q = 3`), the proof states that after `M_3(n - 3) + n - 1` steps all
vertices `x` in `[*]^{n-1} 0` with `1 ≤ ‖x‖^{k l 0} ≤ n - 3` (`k ∉ {0, i}`, `l ∉ {0, j}`) are
already infected. When `p = 0` and the weight is `n - 3`, `ST3` and `ST6` only give infection of
such vertices at time `M_3(n - 3) + n`, as witnessed by `case5_step857_counterexample` (`n = 4,
q = 3`). Replacing that step with `neighborBootstrapSet_eq_univ_of_codimOne_avoiding_pair` yields
the full `M_3(n - 3) + 2n - 1` bound unconditionally.
-/

namespace Papers.arxiv_2503_00990

public section

open Finset SimpleGraph

section HelpersAndSmallDim

/-- Passing to a percolating subset does not decrease the stabilization time. -/
theorem neighborBootstrapTime_anti_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} {A' A : Finset V} (hsub : A' ⊆ A)
    (hA' : G.IsNeighborPercolating r A') :
    G.neighborBootstrapTime r A ≤ G.neighborBootstrapTime r A' := by
  let t' := G.neighborBootstrapTime r A'
  have huniv : G.neighborBootstrapSet r A t' = Finset.univ := Finset.Subset.antisymm
    (Finset.subset_univ _)
    ((neighborBootstrapSet_neighborBootstrapTime_of_isNeighborPercolating hA') ▸
      neighborBootstrapSet_mono_set r hsub t')
  refine neighborBootstrapTime_le_of_step_eq ?_; rw [huniv, neighborBootstrapStep_univ]

/-- Every `r`-neighbor percolating subset contains a minimal `r`-neighbor percolating subset. -/
theorem exists_minimal_isNeighborPercolating_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} {A : Finset V} (hA : G.IsNeighborPercolating r A) :
    ∃ A' ⊆ A, G.IsNeighborPercolating r A' ∧
      ∀ v ∈ A', ¬ G.IsNeighborPercolating r (A'.erase v) := by
  classical
  let P : Finset (Finset V) := A.powerset.filter (G.IsNeighborPercolating r)
  obtain ⟨A', hA'P, hmin⟩ := Finset.exists_min_image P Finset.card
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hA⟩⟩
  obtain ⟨hA'sub, hA'perc⟩ := Finset.mem_filter.mp hA'P
  refine ⟨A', Finset.mem_powerset.mp hA'sub, hA'perc, fun v hv hdel ↦ ?_⟩
  have hle := hmin (A'.erase v) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset v A').trans (Finset.mem_powerset.mp hA'sub)),
      hdel⟩)
  have hcard := Finset.card_erase_add_one hv; omega

private lemma neighborBootstrapSet_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (S : Finset V) (s t : ℕ) :
    G.neighborBootstrapSet r S (s + t) =
      G.neighborBootstrapSet r (G.neighborBootstrapSet r S s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, neighborBootstrapSet_succ, neighborBootstrapSet_succ, ih]

private lemma dim_lt_of_lt {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (h : c₁ < c₂) : c₁.dim < c₂.dim := by
  rw [HammingSubcube.dim_eq_card_freeFinset, HammingSubcube.dim_eq_card_freeFinset]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨HammingSubcube.freeFinset_mono h.le, fun heq ↦ h.ne (HammingSubcube.ext fun i ↦ ?_)⟩)
  cases hc₂ : c₂ i with
  | none => exact HammingSubcube.mem_freeFinset_iff.mp
              (heq.symm ▸ HammingSubcube.mem_freeFinset_iff.mpr hc₂)
  | some a => exact h.le i a hc₂

private lemma eq_top_of_dim_eq {n q : ℕ} {c : HammingSubcube (Fin n) (Fin q)}
    (hdim : c.dim = n) : c = ⊤ := by
  rw [HammingSubcube.dim_eq_card_freeFinset] at hdim
  have huniv : c.freeFinset = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hdim)
  exact HammingSubcube.ext fun i ↦
    HammingSubcube.mem_freeFinset_iff.mp (huniv.symm ▸ Finset.mem_univ i)

private lemma freeFinset_card_add_fixed {n q : ℕ} (c : HammingSubcube (Fin n) (Fin q)) :
    c.freeFinset.card + #{i : Fin n | c i ≠ none} = n := by
  have heq : (Finset.univ.filter fun i : Fin n ↦ c i ≠ none) = c.freeFinsetᶜ := by
    ext i; simp [HammingSubcube.mem_freeFinset_iff]
  rw [heq, Finset.card_add_card_compl, Fintype.card_fin]

private lemma subcubeDist_le_sub_dim {n q : ℕ} (c d : HammingSubcube (Fin n) (Fin q)) :
    c.subcubeDist d ≤ n - c.dim := by
  rw [HammingSubcube.subcubeDist_def, HammingSubcube.dim_eq_card_freeFinset]
  have hfree_card := freeFinset_card_add_fixed c
  have hsum_le : ∑ i : Fin n, HammingSubcube.coordDist (c i) (d i) ≤
      ∑ i : Fin n, if c i = none then 0 else 1 := Finset.sum_le_sum fun i _ ↦ by
    cases hc : c i with
    | none => simp
    | some a =>
      simp only [Option.some_ne_none, ↓reduceIte]; exact HammingSubcube.coordDist_le_one _ (d i)
  have hcard_eq : (∑ i : Fin n, if c i = none then 0 else 1) = #{i : Fin n | c i ≠ none} := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : c i = none <;> simp [h]
  omega

private lemma isInternallySpanned_vertFinset_subset {n q m : ℕ}
    {A : Finset (Fin n → Fin q)} {c : HammingSubcube (Fin n) (Fin q)}
    (hc : IsInternallySpanned A c) (hdim : c.dim ≤ m) :
    c.vertFinset ⊆ (uniformHammingGraph n q).neighborBootstrapSet 2 A
      ((uniformHammingGraph m q).maxNeighborPercolationTime 2) :=
  hc.vertFinset_subset_neighborBootstrapSet.trans
    (neighborBootstrapSet_mono_time 2 A
      (maxNeighborPercolationTime_uniformHammingGraph_mono_of_le hdim q))

private lemma maxNeighborPercolationTime_uniformHammingGraph_zero_eq (q : ℕ) :
    (uniformHammingGraph 0 q).maxNeighborPercolationTime 2 = 0 := by
  rw [← Nat.le_zero, maxNeighborPercolationTime_le_iff]
  intro S hS
  have huniv : S = Finset.univ := by
    have hne : S.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; obtain ⟨t, ht⟩ := hS
      have hcl : (uniformHammingGraph 0 q).IsNeighborClosed 2 ∅ :=
        isNeighborClosed_empty_of_pos (by decide)
      rw [hemp, neighborBootstrapSet_eq_of_isNeighborClosed hcl] at ht
      have hmem : (Fin.elim0 : Fin 0 → Fin q) ∈ (∅ : Finset (Fin 0 → Fin q)) :=
        ht ▸ Finset.mem_univ _
      simp at hmem
    obtain ⟨y, hy⟩ := hne
    ext x; exact iff_of_true (Subsingleton.elim x y ▸ hy) (Finset.mem_univ x)
  rw [huniv, neighborBootstrapTime_univ]

private lemma maxNeighborPercolationTime_uniformHammingGraph_one_le (q : ℕ) :
    (uniformHammingGraph 1 q).maxNeighborPercolationTime 2 ≤ 1 := by
  rw [maxNeighborPercolationTime_le_iff]
  intro S hS
  by_cases hcard : S.card ≤ 1
  · have hclosed : (uniformHammingGraph 1 q).IsNeighborClosed 2 S := by
      rw [isNeighborClosed_iff_forall]; intro v _
      have := Finset.card_filter_le S (fun w ↦ (uniformHammingGraph 1 q).Adj v w); omega
    rw [neighborBootstrapTime_eq_of_isNeighborClosed hclosed]; exact Nat.zero_le 1
  · rw [neighborBootstrapTime_le_iff_of_isNeighborPercolating hS]
    refine Finset.Subset.antisymm (Finset.subset_univ _) fun x _ ↦ ?_
    rw [neighborBootstrapSet_succ, neighborBootstrapSet_zero, mem_neighborBootstrapStep]
    by_cases hx : x ∈ S
    · exact Or.inl hx
    · right
      have hfilt : S.filter ((uniformHammingGraph 1 q).Adj x) = S := by
        ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hw
        rw [uniformHammingGraph_adj]
        refine ⟨0, fun heq ↦ hx (by
          have hxw : x = w := funext fun i ↦ by
            have hi : i = 0 := Fin.ext (by omega); rw [hi, heq]
          rwa [hxw]), fun j hj ↦ absurd (Fin.ext (by omega)) hj⟩
      rw [hfilt]; omega

/-- For `3 ≤ q`, the maximum `2`-neighbor percolation time on `Q_{2, q}` is at most `3`. -/
theorem maxNeighborPercolationTime_uniformHammingGraph_two_le {q : ℕ} (hq : 3 ≤ q) :
    (uniformHammingGraph 2 q).maxNeighborPercolationTime 2 ≤ 3 := by
  have : NeZero q := ⟨by omega⟩
  rw [maxNeighborPercolationTime_le_iff]; intro A hA
  rw [neighborBootstrapTime_le_iff_of_isNeighborPercolating hA]
  refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
  obtain ⟨cs, ds, hne, _, hhead, hlast, hsp, hdsp, hstep⟩ :=
    exists_nested_internallySpanned_sequence (by omega : 2 ≤ q) hA
  have hlen2 : 2 ≤ cs.length := by
    by_contra! hlt
    have hlen1 : cs.length = 1 := by have := List.length_pos_of_ne_nil hne; omega
    have h0 : cs[0].dim = 0 := by simpa [List.head_eq_getElem_zero] using hhead hne
    have hl : cs[0] = ⊤ := by simpa [List.getLast_eq_getElem, hlen1] using hlast hne
    rw [hl, HammingSubcube.dim_top, Fintype.card_fin] at h0; omega
  let j := cs.length - 2
  obtain ⟨hlt, hsup, hdist, hdim_d, _⟩ := hstep j (by omega)
  let c := cs[j]; let d := ds[j]
  change c.subcubeDist d ≤ 2 at hdist; change d.dim ≤ c.dim at hdim_d
  have hc_top : cs[j + 1] = ⊤ := by
    simpa [j, show j + 1 = cs.length - 1 by omega, List.getLast_eq_getElem] using hlast hne
  have htop : c ⊔ d = ⊤ := hc_top ▸ hsup.symm
  have hcdim_lt : c.dim < 2 := by
    have h := dim_lt_of_lt (hc_top ▸ hlt)
    simpa [c, HammingSubcube.dim_top, Fintype.card_fin] using h
  have hc_sp := hsp c (List.getElem_mem (by omega))
  have hd_sp := hdsp d (List.getElem_mem (by omega))
  by_cases hc0 : c.dim = 0
  · have hc_sub : c.vertFinset ⊆ (uniformHammingGraph 2 q).neighborBootstrapSet 2 A 0 := by
      have h := isInternallySpanned_vertFinset_subset hc_sp (by omega : c.dim ≤ 0)
      rwa [maxNeighborPercolationTime_uniformHammingGraph_zero_eq] at h
    have hd_sub : d.vertFinset ⊆ (uniformHammingGraph 2 q).neighborBootstrapSet 2 A 0 := by
      have h := isInternallySpanned_vertFinset_subset hd_sp (by omega : d.dim ≤ 0)
      rwa [maxNeighborPercolationTime_uniformHammingGraph_zero_eq] at h
    have hmerge := vertFinset_sup_subset_neighborBootstrapSet_union (n := 2) (q := q) hdist
    rw [htop, HammingSubcube.vertFinset_top, HammingSubcube.dim_top, Fintype.card_fin] at hmerge
    have hmon := neighborBootstrapSet_mono_set (G := uniformHammingGraph 2 q) 2
      (Finset.union_subset hc_sub hd_sub) 3
    rw [neighborBootstrapSet_zero] at hmon
    exact hmerge.trans ((neighborBootstrapSet_mono_time 2 _ (by omega : _ ≤ 3)).trans hmon)
  · have hc1 : c.dim = 1 := by omega
    have hc_sub : c.vertFinset ⊆ (uniformHammingGraph 2 q).neighborBootstrapSet 2 A 1 :=
      (isInternallySpanned_vertFinset_subset hc_sp hc1.le).trans
        (neighborBootstrapSet_mono_time 2 A
          (maxNeighborPercolationTime_uniformHammingGraph_one_le q))
    have hd_sub : d.vertFinset ⊆ (uniformHammingGraph 2 q).neighborBootstrapSet 2 A 1 :=
      (isInternallySpanned_vertFinset_subset hd_sp (by omega)).trans
        (neighborBootstrapSet_mono_time 2 A
          (maxNeighborPercolationTime_uniformHammingGraph_one_le q))
    have hdist1 : c.subcubeDist d ≤ 1 := by
      have := subcubeDist_le_sub_dim c d; omega
    have hmerge := vertFinset_sup_subset_neighborBootstrapSet_union (n := 2) (q := q) hdist
    rw [htop, HammingSubcube.vertFinset_top, HammingSubcube.dim_top, Fintype.card_fin] at hmerge
    have hmon := neighborBootstrapSet_mono_set (G := uniformHammingGraph 2 q) 2
      (Finset.union_subset hc_sub hd_sub) 2
    rw [← neighborBootstrapSet_add] at hmon
    exact hmerge.trans ((neighborBootstrapSet_mono_time 2 _ (by omega : _ ≤ 2)).trans hmon)

end HelpersAndSmallDim

section CodimOneAndCounterexample

private lemma mem_triple_fin_three {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : Fin 3) :
    z = a ∨ z = b ∨ z = c := by
  have hcard : ({a, b, c} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have huniv : ({a, b, c} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  have hz : z ∈ ({a, b, c} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ z
  simpa using hz

private lemma exists_ne_zero_ne_fin_three (a : Fin 3) :
    ∃ k : Fin 3, k ≠ 0 ∧ k ≠ a := by
  have hcard : 0 < (Finset.univ \ ({0, a} : Finset (Fin 3))).card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 3)) {0, a}
    have h2 : (Finset.univ ∩ ({0, a} : Finset (Fin 3))).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and] at hk
  push Not at hk; exact ⟨k, hk.1, hk.2⟩

/-- Unified `q = 3` Case-4 / Case-5 late-stage helper: if every vertex of a codimension-`1`
subcube `c₁` avoiding a fixed `(k, l')` pair on two free coordinates `(d₁, d₂)` is infected by
step `s`, `c₁` is fully infected by step `s + 1`, and some initial seed vertex `y ∈ B` lies
outside `c₁`, then `B` infects the entire cube `Q_{n, 3}` by step `s + n`. -/
theorem neighborBootstrapSet_eq_univ_of_codimOne_avoiding_pair
    {n : ℕ} (hn : 3 ≤ n) {i₀ : Fin n} {a₀ : Fin 3}
    {c₁ : HammingSubcube (Fin n) (Fin 3)}
    (hc₁ : c₁ = ⟨fun i ↦ if i = i₀ then some a₀ else none⟩)
    {d₁ d₂ : Fin n} (hdne : d₁ ≠ d₂) (hd₁ : d₁ ≠ i₀) (hd₂ : d₂ ≠ i₀)
    {k l' : Fin 3} {s : ℕ} {B : Finset (Fin n → Fin 3)}
    (havoid : ∀ x ∈ c₁.vertFinset, ¬ (x d₁ = k ∧ x d₂ = l') →
      x ∈ (uniformHammingGraph n 3).neighborBootstrapSet 2 B s)
    (hc₁_full : c₁.vertFinset ⊆ (uniformHammingGraph n 3).neighborBootstrapSet 2 B (s + 1))
    (hyB : ∃ y ∈ B, y ∉ c₁.vertFinset) :
    Finset.univ = (uniformHammingGraph n 3).neighborBootstrapSet 2 B (s + n) := by
  obtain ⟨y, hy_mem, hy_not⟩ := hyB
  have hyi₀ : y i₀ ≠ a₀ := by
    intro heq; apply hy_not
    rw [HammingSubcube.mem_vertFinset_iff, HammingSubcube.mem_verts_iff, hc₁]
    intro i a ha; change (if i = i₀ then some a₀ else none) = some a at ha
    split_ifs at ha with hii; cases ha; exact hii ▸ heq
  let d : Fin n := if y d₁ = k then d₁ else d₂
  have hdi₀ : d ≠ i₀ := by dsimp [d]; split_ifs <;> assumption
  let c₂ : HammingSubcube (Fin n) (Fin 3) := ⟨fun i ↦ if i = d then none else some (y i)⟩
  have hc₂_sub : c₂.vertFinset ⊆ (uniformHammingGraph n 3).neighborBootstrapSet 2 B (s + 1) := by
    intro u hu; rw [HammingSubcube.mem_vertFinset_iff, HammingSubcube.mem_verts_iff] at hu
    by_cases huy : u = y
    · exact huy ▸ subset_neighborBootstrapSet 2 B (s + 1) hy_mem
    · have hu_eq : ∀ i, i ≠ d → u i = y i := fun i hid ↦
        hu i (y i) (by dsimp [c₂]; simp [hid])
      have hud : u d ≠ y d := fun heq ↦ huy (funext fun i ↦
        if hid : i = d then hid ▸ heq else hu_eq i hid)
      let u' : Fin n → Fin 3 := Function.update u i₀ a₀
      have hui₀ : u i₀ ≠ a₀ := (hu_eq i₀ hdi₀.symm).symm ▸ hyi₀
      have hy_ne_u' : y ≠ u' := fun h ↦ hyi₀ ((congrFun h i₀).trans (by simp [u']))
      have hu'_mem : u' ∈ c₁.vertFinset := by
        rw [HammingSubcube.mem_vertFinset_iff, HammingSubcube.mem_verts_iff, hc₁]
        intro i a ha; change (if i = i₀ then some a₀ else none) = some a at ha
        split_ifs at ha with hii; subst hii; cases ha; simp [u']
      have hu'_d1 : u' d₁ ≠ k := by
        dsimp [u']; rw [Function.update_of_ne hd₁]
        by_cases hyk : y d₁ = k
        · have hd_eq : d = d₁ := ite_eq_left_iff.mpr fun h ↦ absurd hyk h
          rw [← hyk, ← hd_eq]; exact hud
        · have hd_eq : d = d₂ := ite_eq_right_iff.mpr fun h ↦ absurd h hyk
          rw [hu_eq d₁ (hd_eq ▸ hdne)]; exact hyk
      have hu'_inf := havoid u' hu'_mem (fun ⟨h1, _⟩ ↦ hu'_d1 h1)
      have hy_inf : y ∈ (uniformHammingGraph n 3).neighborBootstrapSet 2 B s :=
        subset_neighborBootstrapSet 2 B s hy_mem
      rw [neighborBootstrapSet_succ, mem_neighborBootstrapStep]; right
      have hsub : ({y, u'} : Finset (Fin n → Fin 3)) ⊆
          ((uniformHammingGraph n 3).neighborBootstrapSet 2 B s).filter
            ((uniformHammingGraph n 3).Adj u) := fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_filter.mpr ⟨hy_inf, d, hud, fun j hj ↦ hu_eq j hj⟩
        · rw [Finset.mem_singleton.mp hw']
          exact Finset.mem_filter.mpr ⟨hu'_inf, adj_uniformHammingGraph_update u i₀ hui₀.symm⟩
      calc 2 = ({y, u'} : Finset (Fin n → Fin 3)).card := (Finset.card_pair hy_ne_u').symm
        _ ≤ _ := Finset.card_le_card hsub
  have hsup : c₁ ⊔ c₂ = ⊤ := by
    refine HammingSubcube.ext fun i ↦ ?_
    rw [HammingSubcube.sup_apply, HammingSubcube.top_apply]; split_ifs with heq
    · by_cases hii₀ : i = i₀
      · subst hii₀; exfalso
        have hc1_v : c₁ i = some a₀ := by rw [hc₁]; simp
        have hc2_v : c₂ i = some (y i) := by dsimp [c₂]; simp [hdi₀.symm]
        rw [hc1_v, hc2_v, Option.some.injEq] at heq; exact hyi₀ heq.symm
      · rw [hc₁]; simp [hii₀]
    · rfl
  have hp_card : #{i : Fin n | c₁ i = none ∧ c₂ i = none} = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ c₁ i = none ∧ c₂ i = none) = {d} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hc₁]
      by_cases hid : i = d <;> simp [c₂, hid, hdi₀]
    rw [hfilt, Finset.card_singleton]
  have hdist : c₁.subcubeDist c₂ = 1 := by
    rw [HammingSubcube.subcubeDist_def]
    have hsum : (∑ i : Fin n, HammingSubcube.coordDist (c₁ i) (c₂ i)) =
        HammingSubcube.coordDist (c₁ i₀) (c₂ i₀) :=
      Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ by
        rw [show c₁ i = none by rw [hc₁]; simp [hii₀], HammingSubcube.coordDist_none_left])
        (fun hi ↦ absurd (Finset.mem_univ _) hi)
    rw [hsum, hc₁]; simp [c₂, hdi₀.symm, hyi₀.symm]
  have hmerge := vertFinset_sup_subset_neighborBootstrapSet_union (n := n) (q := 3)
    (c₁ := c₁) (c₂ := c₂) (by omega)
  rw [hsup, HammingSubcube.vertFinset_top, HammingSubcube.dim_top, Fintype.card_fin,
    hp_card, hdist, show n - 1 + 1 - 1 = n - 1 by omega] at hmerge
  have hsub := neighborBootstrapSet_mono_set (G := uniformHammingGraph n 3) 2
    (Finset.union_subset hc₁_full hc₂_sub) (n - 1)
  rw [← neighborBootstrapSet_add, show s + 1 + (n - 1) = s + n by omega] at hsub
  exact Finset.Subset.antisymm (hmerge.trans hsub) (Finset.subset_univ _)

private def freeA {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ c₁ i = none ∧ c₂ i ≠ none

private def freeB {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ c₁ i ≠ none ∧ c₂ i = none

private def confD {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ c₁ i ≠ none ∧ c₂ i ≠ none ∧ c₁ i ≠ c₂ i

private def freeP {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ c₁ i = none ∧ c₂ i = none

private lemma card_confD_eq {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    (confD c₁ c₂).card = c₁.subcubeDist c₂ := by
  rw [confD, Finset.card_filter, HammingSubcube.subcubeDist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases h₁ : c₁ i with
  | none => cases c₂ i <;> simp
  | some a =>
    cases h₂ : c₂ i with
    | none => simp
    | some b => rw [HammingSubcube.coordDist_some_some]; by_cases hab : a = b <;> simp [hab]

private lemma disjoint_freeA_freeB {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    Disjoint (freeA c₁ c₂) (freeB c₁ c₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1

private lemma disjoint_freeAB_confD {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    Disjoint (freeA c₁ c₂ ∪ freeB c₁ c₂) (confD c₁ c₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [freeA, freeB, confD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with h1 | h1 <;> [exact h2.1 h1.1; exact h2.2.1 h1.2]

private lemma disjoint_freeABD_freeP {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    Disjoint (freeA c₁ c₂ ∪ freeB c₁ c₂ ∪ confD c₁ c₂) (freeP c₁ c₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [freeA, freeB, confD, freeP, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> [exact h1.2 h2.2; exact h1.1 h2.1; exact h1.1 h2.1]

private lemma freeFinset_sup_eq {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    (c₁ ⊔ c₂).freeFinset =
      freeA c₁ c₂ ∪ freeB c₁ c₂ ∪ confD c₁ c₂ ∪ freeP c₁ c₂ := by
  ext i
  simp only [HammingSubcube.mem_freeFinset_iff, HammingSubcube.sup_apply, Finset.mem_union,
    freeA, freeB, confD, freeP, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with heq
  · refine ⟨fun h1 ↦ Or.inr ⟨h1, heq ▸ h1⟩, ?_⟩
    rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨_, _, hne⟩) | ⟨h1, _⟩)
    · exact False.elim (h2 (heq ▸ h1))
    · exact False.elim (h1 (heq ▸ h2))
    · exact False.elim (hne heq)
    · exact h1
  · simp only [true_iff]
    by_cases h1 : c₁ i = none
    · left; left; left; exact ⟨h1, fun h ↦ heq (h1.trans h.symm)⟩
    · by_cases h2 : c₂ i = none
      · left; left; right; exact ⟨h1, h2⟩
      · left; right; exact ⟨h1, h2, heq⟩

private def unionEquiv {α : Type*} [DecidableEq α] {X Y : Finset α} (hXY : Disjoint X Y) :
    ↥X ⊕ ↥Y ≃ ↥(X ∪ Y) where
  toFun := Sum.elim (fun x ↦ ⟨x.1, Finset.mem_union_left Y x.2⟩)
    (fun y ↦ ⟨y.1, Finset.mem_union_right X y.2⟩)
  invFun z := if hz : z.1 ∈ X then Sum.inl ⟨z.1, hz⟩
    else Sum.inr ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩
  left_inv s := by
    rcases s with ⟨x, hx⟩ | ⟨y, hy⟩
    · simp [hx]
    · simp [Finset.disjoint_right.mp hXY hy]
  right_inv z := by by_cases hz : z.1 ∈ X <;> simp [hz]

private noncomputable def finEquiv {α : Type*} (S : Finset α) : Fin S.card ≃ ↥S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

private noncomputable def confDEquiv2 {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    (hd2 : c₁.subcubeDist c₂ = 2) : Fin 2 ≃ ↥(confD c₁ c₂) :=
  (Fintype.equivFinOfCardEq
    ((Fintype.card_coe (confD c₁ c₂)).trans ((card_confD_eq c₁ c₂).trans hd2))).symm

private noncomputable def freeABEquiv {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card) ≃ ↥(freeA c₁ c₂ ∪ freeB c₁ c₂) :=
  finSumFinEquiv.symm.trans (((finEquiv (freeA c₁ c₂)).sumCongr (finEquiv (freeB c₁ c₂))).trans
    (unionEquiv (disjoint_freeA_freeB c₁ c₂)))

private noncomputable def freeABDEquiv2 {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    (hd2 : c₁.subcubeDist c₂ = 2) :
    Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2) ≃
      ↥(freeA c₁ c₂ ∪ freeB c₁ c₂ ∪ confD c₁ c₂) :=
  finSumFinEquiv.symm.trans (((freeABEquiv c₁ c₂).sumCongr (confDEquiv2 c₁ c₂ hd2)).trans
    (unionEquiv (disjoint_freeAB_confD c₁ c₂)))

private noncomputable def codimOneFreeEquiv {n q : ℕ}
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) (hd2 : c₁.subcubeDist c₂ = 2) :
    Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card) ≃
      ↥((c₁ ⊔ c₂).freeFinset) :=
  finSumFinEquiv.symm.trans
    (((freeABDEquiv2 c₁ c₂ hd2).sumCongr (finEquiv (freeP c₁ c₂))).trans
      ((unionEquiv (disjoint_freeABD_freeP c₁ c₂)).trans
        (Equiv.subtypeEquivRight fun _ ↦ by rw [freeFinset_sup_eq])))

private lemma finSumFinEquiv_symm_lt {m n : ℕ} {j : Fin (m + n)} (hj : j.1 < m) :
    finSumFinEquiv.symm j = Sum.inl ⟨j.1, hj⟩ := by
  conv_lhs => rw [show j = Fin.castAdd n ⟨j.1, hj⟩ from Fin.ext rfl]
  exact finSumFinEquiv_symm_apply_castAdd _

private lemma finSumFinEquiv_symm_ge {m n : ℕ} {j : Fin (m + n)} (hj : m ≤ j.1) :
    finSumFinEquiv.symm j = Sum.inr ⟨j.1 - m, by omega⟩ := by
  conv_lhs => rw [show j = Fin.natAdd m ⟨j.1 - m, by omega⟩ from Fin.ext (by simp; omega)]
  exact finSumFinEquiv_symm_apply_natAdd _

private lemma codimOneFreeEquiv_lt_val {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hd2 : c₁.subcubeDist c₂ = 2)
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card)}
    (hj : j.1 < (freeA c₁ c₂).card + (freeB c₁ c₂).card + 2) :
    (codimOneFreeEquiv c₁ c₂ hd2 j).1 = (freeABDEquiv2 c₁ c₂ hd2 ⟨j.1, hj⟩).1 := by
  rw [codimOneFreeEquiv, Equiv.trans_apply, finSumFinEquiv_symm_lt hj, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply]; rfl

private lemma freeABDEquiv2_lt_val {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hd2 : c₁.subcubeDist c₂ = 2)
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2)}
    (hj : j.1 < (freeA c₁ c₂).card + (freeB c₁ c₂).card) :
    (freeABDEquiv2 c₁ c₂ hd2 j).1 = (freeABEquiv c₁ c₂ ⟨j.1, hj⟩).1 := by
  rw [freeABDEquiv2, Equiv.trans_apply, finSumFinEquiv_symm_lt hj, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl]; rfl

private lemma codimOneFreeEquiv_mem_freeA {n q : ℕ}
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd2 : c₁.subcubeDist c₂ = 2)
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card)}
    (hj : j.1 < (freeA c₁ c₂).card) : (codimOneFreeEquiv c₁ c₂ hd2 j).1 ∈ freeA c₁ c₂ := by
  rw [codimOneFreeEquiv_lt_val hd2 (by omega), freeABDEquiv2_lt_val hd2 (by dsimp; omega),
    freeABEquiv, Equiv.trans_apply, finSumFinEquiv_symm_lt (by dsimp; omega),
    Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
  exact (finEquiv (freeA c₁ c₂) ⟨j.1, hj⟩).2

private lemma codimOneFreeEquiv_mem_freeB {n q : ℕ}
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd2 : c₁.subcubeDist c₂ = 2)
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card)}
    (hj1 : (freeA c₁ c₂).card ≤ j.1)
    (hj2 : j.1 < (freeA c₁ c₂).card + (freeB c₁ c₂).card) :
    (codimOneFreeEquiv c₁ c₂ hd2 j).1 ∈ freeB c₁ c₂ := by
  rw [codimOneFreeEquiv_lt_val hd2 (by omega), freeABDEquiv2_lt_val hd2 (by dsimp; omega),
    freeABEquiv, Equiv.trans_apply, finSumFinEquiv_symm_ge (by dsimp; omega),
    Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
  exact (finEquiv (freeB c₁ c₂) ⟨j.1 - (freeA c₁ c₂).card, by omega⟩).2

private lemma codimOneFreeEquiv_mem_confD {n q : ℕ}
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd2 : c₁.subcubeDist c₂ = 2)
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card)}
    (hj1 : (freeA c₁ c₂).card + (freeB c₁ c₂).card ≤ j.1)
    (hj2 : j.1 < (freeA c₁ c₂).card + (freeB c₁ c₂).card + 2) :
    (codimOneFreeEquiv c₁ c₂ hd2 j).1 ∈ confD c₁ c₂ := by
  rw [codimOneFreeEquiv_lt_val hd2 hj2, freeABDEquiv2, Equiv.trans_apply,
    finSumFinEquiv_symm_ge (by dsimp; omega), Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inr]
  exact (confDEquiv2 c₁ c₂ hd2 ⟨j.1 - ((freeA c₁ c₂).card + (freeB c₁ c₂).card), by omega⟩).2

private lemma codimOneFreeEquiv_mem_freeP {n q : ℕ}
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd2 : c₁.subcubeDist c₂ = 2)
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card)}
    (hj : (freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 ≤ j.1) :
    (codimOneFreeEquiv c₁ c₂ hd2 j).1 ∈ freeP c₁ c₂ := by
  rw [codimOneFreeEquiv, Equiv.trans_apply, finSumFinEquiv_symm_ge hj, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.trans_apply]
  exact (finEquiv (freeP c₁ c₂)
    ⟨j.1 - ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2), by omega⟩).2

private noncomputable def codimOneShiftPerm {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) (hd2 : c₁.subcubeDist c₂ = 2) :
    Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card) →
      Fin q ≃ Fin q := fun j ↦
  let i := (codimOneFreeEquiv c₁ c₂ hd2 j).1
  if j.1 < (freeA c₁ c₂).card then Equiv.swap 0 ((c₂ i).getD 0)
  else if j.1 < (freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 then Equiv.swap 0 ((c₁ i).getD 0)
  else Equiv.refl (Fin q)

private lemma codimOneShiftPerm_lt {n q : ℕ} [NeZero q]
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd2 : c₁.subcubeDist c₂ = 2)
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card)}
    (hj : j.1 < (freeA c₁ c₂).card) :
    codimOneShiftPerm c₁ c₂ hd2 j =
      Equiv.swap 0 ((c₂ (codimOneFreeEquiv c₁ c₂ hd2 j).1).getD 0) := by
  dsimp [codimOneShiftPerm]; split_ifs; rfl

private lemma codimOneShiftPerm_mid {n q : ℕ} [NeZero q]
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd2 : c₁.subcubeDist c₂ = 2)
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card)}
    (hj1 : (freeA c₁ c₂).card ≤ j.1)
    (hj2 : j.1 < (freeA c₁ c₂).card + (freeB c₁ c₂).card + 2) :
    codimOneShiftPerm c₁ c₂ hd2 j =
      Equiv.swap 0 ((c₁ (codimOneFreeEquiv c₁ c₂ hd2 j).1).getD 0) := by
  dsimp [codimOneShiftPerm]; split_ifs with h1; · omega
  rfl

private noncomputable def codimOneSupEmb {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) (hd2 : c₁.subcubeDist c₂ = 2) :
    uniformHammingGraph ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card) q ↪g
      uniformHammingGraph n q :=
  ((c₁ ⊔ c₂).vertEmbedding.comp
    (hammingGraphCongr (codimOneFreeEquiv c₁ c₂ hd2) (Equiv.refl (Fin q))).toRelEmbedding).comp
    (piAutIso (codimOneShiftPerm c₁ c₂ hd2)).toRelEmbedding

private lemma codimOneSupEmb_apply_free {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) (hd2 : c₁.subcubeDist c₂ = 2)
    (v : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card) → Fin q)
    (j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card)) :
    codimOneSupEmb c₁ c₂ hd2 v (codimOneFreeEquiv c₁ c₂ hd2 j).1 =
      codimOneShiftPerm c₁ c₂ hd2 j (v j) := by
  dsimp [codimOneSupEmb]
  change (c₁ ⊔ c₂).vertEmbedding
    (hammingGraphCongr (codimOneFreeEquiv c₁ c₂ hd2) (Equiv.refl (Fin q))
      (piAutIso (codimOneShiftPerm c₁ c₂ hd2) v)) (codimOneFreeEquiv c₁ c₂ hd2 j).1 = _
  rw [HammingSubcube.vertEmbedding_apply_free]; simp [hammingGraphCongr_apply]

private lemma range_codimOneSupEmb {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) (hd2 : c₁.subcubeDist c₂ = 2) :
    Set.range (codimOneSupEmb c₁ c₂ hd2) = (c₁ ⊔ c₂).verts := by
  dsimp [codimOneSupEmb]
  change Set.range ((c₁ ⊔ c₂).vertEmbedding ∘
    ⇑(hammingGraphCongr (codimOneFreeEquiv c₁ c₂ hd2) (Equiv.refl (Fin q))) ∘
    ⇑(piAutIso (codimOneShiftPerm c₁ c₂ hd2))) = (c₁ ⊔ c₂).verts
  rw [Set.range_comp, Set.range_comp, EquivLike.range_eq_univ, Set.image_univ,
    EquivLike.range_eq_univ, Set.image_univ, HammingSubcube.range_vertEmbedding]

private lemma isNeighborClosed_codimOneSupEmb {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) (hd2 : c₁.subcubeDist c₂ = 2) :
    (uniformHammingGraph n q).IsNeighborClosed 2
      (Finset.univ.map (codimOneSupEmb c₁ c₂ hd2).toEmbedding) := by
  have hmap : Finset.univ.map (codimOneSupEmb c₁ c₂ hd2).toEmbedding = (c₁ ⊔ c₂).vertFinset := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding,
      HammingSubcube.mem_vertFinset_iff]
    change x ∈ Set.range (codimOneSupEmb c₁ c₂ hd2) ↔ x ∈ (c₁ ⊔ c₂).verts
    rw [range_codimOneSupEmb]
  rw [hmap, isNeighborClosed_iff, uniformHammingGraph_eq_hammingGraph]
  exact HammingSubcube.neighborBootstrapStep_two_vertFinset (c₁ ⊔ c₂)

private lemma codimOneSupEmb_fixed {n q : ℕ} [NeZero q]
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd2 : c₁.subcubeDist c₂ = 2)
    (v : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card) → Fin q)
    {c : HammingSubcube (Fin n) (Fin q)} (hc : c ≤ c₁ ⊔ c₂) {i : Fin n} {a : Fin q}
    (hnot : i ∉ (c₁ ⊔ c₂).freeFinset) (hci : c i = some a) :
    codimOneSupEmb c₁ c₂ hd2 v i = a := by
  have hsup : (c₁ ⊔ c₂) i = some a := by
    rcases HammingSubcube.le_iff_forall_eq_or_eq_none.mp hc i with heq | hnone
    · exact heq.symm.trans hci
    · exact absurd (HammingSubcube.mem_freeFinset_iff.mpr hnone) hnot
  exact HammingSubcube.mem_verts_iff.mp
    ((range_codimOneSupEmb c₁ c₂ hd2) ▸ Set.mem_range_self v) i a hsup

private lemma codimOneFreeEquiv_symm_val {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hd2 : c₁.subcubeDist c₂ = 2) {i : Fin n} (hfree : i ∈ (c₁ ⊔ c₂).freeFinset) :
    (codimOneFreeEquiv c₁ c₂ hd2 ((codimOneFreeEquiv c₁ c₂ hd2).symm ⟨i, hfree⟩)).1 = i :=
  congrArg Subtype.val ((codimOneFreeEquiv c₁ c₂ hd2).apply_symm_apply ⟨i, hfree⟩)

private lemma codimOneFreeEquiv_symm_lt_P {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hd2 : c₁.subcubeDist c₂ = 2) {i : Fin n} (hfree : i ∈ (c₁ ⊔ c₂).freeFinset)
    (hnot : ¬ (c₁ i = none ∧ c₂ i = none)) :
    ((codimOneFreeEquiv c₁ c₂ hd2).symm ⟨i, hfree⟩).1 <
      (freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 := by
  by_contra hge
  have hP := codimOneFreeEquiv_mem_freeP hd2 (Nat.le_of_not_lt hge)
  rw [codimOneFreeEquiv_symm_val hd2 hfree] at hP; exact hnot (Finset.mem_filter.mp hP).2

private lemma codimOneSupEmb_mem_c₁_iff {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) (hd2 : c₁.subcubeDist c₂ = 2)
    (v : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card) → Fin q) :
    codimOneSupEmb c₁ c₂ hd2 v ∈ c₁.verts ↔
      ∀ j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2),
        (freeA c₁ c₂).card ≤ j.1 → v (Fin.castAdd (freeP c₁ c₂).card j) = 0 := by
  rw [HammingSubcube.mem_verts_iff]; constructor
  · intro hv j hj
    let j' := Fin.castAdd (freeP c₁ c₂).card j
    have hc1_ne : c₁ (codimOneFreeEquiv c₁ c₂ hd2 j').1 ≠ none := by
      by_cases hlt : j.1 < (freeA c₁ c₂).card + (freeB c₁ c₂).card
      · exact (Finset.mem_filter.mp (codimOneFreeEquiv_mem_freeB hd2 (j := j') hj hlt)).2.1
      · exact (Finset.mem_filter.mp
          (codimOneFreeEquiv_mem_confD hd2 (j := j') (by dsimp [j']; omega) j.isLt)).2.1
    cases hc1 : c₁ (codimOneFreeEquiv c₁ c₂ hd2 j').1 with
    | none => exact absurd hc1 hc1_ne
    | some a =>
      have hval := hv (codimOneFreeEquiv c₁ c₂ hd2 j').1 a hc1
      rw [codimOneSupEmb_apply_free,
        codimOneShiftPerm_mid hd2 (by dsimp [j']; exact hj) j.isLt, hc1] at hval
      exact (Equiv.swap (0 : Fin q) a).injective (by simpa using hval)
  · intro hv i a hc1
    by_cases hfree : i ∈ (c₁ ⊔ c₂).freeFinset
    · let j' := (codimOneFreeEquiv c₁ c₂ hd2).symm ⟨i, hfree⟩
      have hei := codimOneFreeEquiv_symm_val hd2 hfree
      have hj_ge : (freeA c₁ c₂).card ≤ j'.1 := by
        by_contra hlt; have hA := codimOneFreeEquiv_mem_freeA hd2 (Nat.lt_of_not_ge hlt)
        rw [hei] at hA; exact absurd hc1 (by simp [(Finset.mem_filter.mp hA).2.1])
      have hj_lt := codimOneFreeEquiv_symm_lt_P hd2 hfree (by simp [hc1])
      have hv0 := hv ⟨j'.1, hj_lt⟩ hj_ge
      rw [show Fin.castAdd (freeP c₁ c₂).card ⟨j'.1, hj_lt⟩ = j' from Fin.ext rfl] at hv0
      rw [← hei, codimOneSupEmb_apply_free, codimOneShiftPerm_mid hd2 hj_ge hj_lt,
        show c₁ (codimOneFreeEquiv c₁ c₂ hd2 j').1 = some a from hei ▸ hc1,
        hv0, Option.getD_some, Equiv.swap_apply_left]
    · exact codimOneSupEmb_fixed hd2 v le_sup_left hfree hc1

private lemma codimOneSupEmb_mem_c₂_iff {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) (hd2 : c₁.subcubeDist c₂ = 2)
    (v : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2 + (freeP c₁ c₂).card) → Fin q) :
    codimOneSupEmb c₁ c₂ hd2 v ∈ c₂.verts ↔
      (∀ j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2),
        j.1 < (freeA c₁ c₂).card → v (Fin.castAdd (freeP c₁ c₂).card j) = 0) ∧
      (∀ j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2),
        (freeA c₁ c₂).card + (freeB c₁ c₂).card ≤ j.1 →
        v (Fin.castAdd (freeP c₁ c₂).card j) = Equiv.swap 0
          ((c₁ (codimOneFreeEquiv c₁ c₂ hd2 (Fin.castAdd (freeP c₁ c₂).card j)).1).getD 0)
          ((c₂ (codimOneFreeEquiv c₁ c₂ hd2 (Fin.castAdd (freeP c₁ c₂).card j)).1).getD 0)) := by
  rw [HammingSubcube.mem_verts_iff]; constructor
  · intro hv; refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · let j' := Fin.castAdd (freeP c₁ c₂).card j
      have hA := codimOneFreeEquiv_mem_freeA hd2 (j := j') hj
      cases hc2 : c₂ (codimOneFreeEquiv c₁ c₂ hd2 j').1 with
      | none => exact absurd hc2 (Finset.mem_filter.mp hA).2.2
      | some b =>
        have hval := hv (codimOneFreeEquiv c₁ c₂ hd2 j').1 b hc2
        rw [codimOneSupEmb_apply_free, codimOneShiftPerm_lt hd2 hj, hc2] at hval
        exact (Equiv.swap (0 : Fin q) b).injective (by simpa using hval)
    · let j' := Fin.castAdd (freeP c₁ c₂).card j
      have hD := codimOneFreeEquiv_mem_confD hd2 (j := j') hj j.isLt
      cases hc1 : c₁ (codimOneFreeEquiv c₁ c₂ hd2 j').1 with
      | none => exact absurd hc1 (Finset.mem_filter.mp hD).2.1
      | some a =>
        cases hc2 : c₂ (codimOneFreeEquiv c₁ c₂ hd2 j').1 with
        | none => exact absurd hc2 (Finset.mem_filter.mp hD).2.2.1
        | some b =>
          have hval := hv (codimOneFreeEquiv c₁ c₂ hd2 j').1 b hc2
          rw [codimOneSupEmb_apply_free,
            codimOneShiftPerm_mid hd2 (by dsimp [j']; omega) j.isLt, hc1] at hval
          simpa [j', hc1, hc2] using congrArg (Equiv.swap (0 : Fin q) a) hval
  · rintro ⟨hvA, hvD⟩ i b hc2
    by_cases hfree : i ∈ (c₁ ⊔ c₂).freeFinset
    · let j' := (codimOneFreeEquiv c₁ c₂ hd2).symm ⟨i, hfree⟩
      have hei := codimOneFreeEquiv_symm_val hd2 hfree
      have hj_lt := codimOneFreeEquiv_symm_lt_P hd2 hfree (by simp [hc2])
      have hj'_eq : Fin.castAdd (freeP c₁ c₂).card ⟨j'.1, hj_lt⟩ = j' := Fin.ext rfl
      by_cases hjA : j'.1 < (freeA c₁ c₂).card
      · have hv0 := hvA ⟨j'.1, hj_lt⟩ hjA; rw [hj'_eq] at hv0
        rw [← hei, codimOneSupEmb_apply_free, codimOneShiftPerm_lt hd2 hjA,
          show c₂ (codimOneFreeEquiv c₁ c₂ hd2 j').1 = some b from hei ▸ hc2,
          hv0, Option.getD_some, Equiv.swap_apply_left]
      · have hj_ge : (freeA c₁ c₂).card + (freeB c₁ c₂).card ≤ j'.1 := by
          by_contra hlt
          have hB := codimOneFreeEquiv_mem_freeB hd2 (Nat.le_of_not_lt hjA)
            (Nat.lt_of_not_ge hlt)
          rw [hei] at hB; exact absurd hc2 (by simp [(Finset.mem_filter.mp hB).2.2])
        have hD := codimOneFreeEquiv_mem_confD hd2 hj_ge hj_lt
        cases hc1 : c₁ (codimOneFreeEquiv c₁ c₂ hd2 j').1 with
        | none => exact absurd hc1 (Finset.mem_filter.mp hD).2.1
        | some a =>
          have hvd := hvD ⟨j'.1, hj_lt⟩ hj_ge
          rw [hj'_eq, hei, hc2, ← hei, hc1] at hvd
          rw [← hei, codimOneSupEmb_apply_free,
            codimOneShiftPerm_mid hd2 (Nat.le_of_not_lt hjA) hj_lt, hc1]
          change Equiv.swap 0 a (v j') = b; simp [hvd]
    · exact codimOneSupEmb_fixed hd2 v le_sup_right hfree hc2

private lemma map_codimOneSupEmb_eq_of_iff {n q : ℕ} [NeZero q]
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd2 : c₁.subcubeDist c₂ = 2)
    (S : Finset (Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + 2) → Fin q))
    {c : HammingSubcube (Fin n) (Fin q)} (hc : c ≤ c₁ ⊔ c₂)
    (hiff : ∀ v, v ∈ liftPow (p := (freeP c₁ c₂).card) S ↔
      codimOneSupEmb c₁ c₂ hd2 v ∈ c.verts) :
    (liftPow (p := (freeP c₁ c₂).card) S).map (codimOneSupEmb c₁ c₂ hd2).toEmbedding =
      c.vertFinset := by
  ext x; simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding,
    HammingSubcube.mem_vertFinset_iff]
  refine ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ (hiff v).mp hv, fun hx ↦ ?_⟩
  obtain ⟨v, hv⟩ : x ∈ Set.range (codimOneSupEmb c₁ c₂ hd2) :=
    (range_codimOneSupEmb c₁ c₂ hd2).symm ▸ HammingSubcube.verts_subset_verts_of_le hc hx
  exact ⟨v, (hiff v).mpr (hv ▸ hx), hv⟩

private lemma map_codimOneSupEmb_c₁_c₂ {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) (hd2 : c₁.subcubeDist c₂ = 2) :
    let k' := (freeA c₁ c₂).card
    let l' := (freeB c₁ c₂).card
    let p := (freeP c₁ c₂).card
    ∃ a b : Fin q, a ≠ 0 ∧ b ≠ 0 ∧
      (liftPow (p := p) (prefixStarCube k' (l' + 2) q).vertFinset).map
        (codimOneSupEmb c₁ c₂ hd2).toEmbedding = c₁.vertFinset ∧
      (liftPow (p := p) (middleStarCubeTwo k' l' q a b).vertFinset).map
        (codimOneSupEmb c₁ c₂ hd2).toEmbedding = c₂.vertFinset := by
  let k' := (freeA c₁ c₂).card; let l' := (freeB c₁ c₂).card; let p := (freeP c₁ c₂).card
  let j₀ : Fin (k' + l' + 2 + p) := ⟨k' + l', by omega⟩
  let j₁ : Fin (k' + l' + 2 + p) := ⟨k' + l' + 1, by omega⟩
  let a := Equiv.swap 0 ((c₁ (codimOneFreeEquiv c₁ c₂ hd2 j₀).1).getD 0)
    ((c₂ (codimOneFreeEquiv c₁ c₂ hd2 j₀).1).getD 0)
  let b := Equiv.swap 0 ((c₁ (codimOneFreeEquiv c₁ c₂ hd2 j₁).1).getD 0)
    ((c₂ (codimOneFreeEquiv c₁ c₂ hd2 j₁).1).getD 0)
  have hswap_ne : ∀ j : Fin (k' + l' + 2 + p), k' + l' ≤ j.1 → j.1 < k' + l' + 2 →
      Equiv.swap (0 : Fin q) ((c₁ (codimOneFreeEquiv c₁ c₂ hd2 j).1).getD 0)
        ((c₂ (codimOneFreeEquiv c₁ c₂ hd2 j).1).getD 0) ≠ 0 := by
    intro j hj1 hj2 heq
    have hmem := (Finset.mem_filter.mp (codimOneFreeEquiv_mem_confD hd2 hj1 hj2)).2
    cases hc1 : c₁ (codimOneFreeEquiv c₁ c₂ hd2 j).1 with
    | none => exact hmem.1 hc1
    | some u =>
      cases hc2 : c₂ (codimOneFreeEquiv c₁ c₂ hd2 j).1 with
      | none => exact hmem.2.1 hc2
      | some w =>
        rw [hc1, hc2] at heq
        have huw : u = w := ((Equiv.swap (0 : Fin q) u).injective (by simpa using heq)).symm
        exact hmem.2.2 (by rw [hc1, hc2, huw])
  refine ⟨a, b, hswap_ne j₀ (by dsimp [j₀]; omega) (by dsimp [j₀]; omega),
    hswap_ne j₁ (by dsimp [j₁]; omega) (by dsimp [j₁]; omega), ?_, ?_⟩
  · refine map_codimOneSupEmb_eq_of_iff hd2 _ le_sup_left fun v ↦ ?_
    rw [codimOneSupEmb_mem_c₁_iff, mem_liftPow, HammingSubcube.mem_vertFinset_iff,
      mem_verts_prefixStarCube]
    exact ⟨fun hv j hj ↦ hv ⟨j.1, by omega⟩ hj, fun hv j hj ↦ hv ⟨j.1, by omega⟩ hj⟩
  · refine map_codimOneSupEmb_eq_of_iff hd2 _ le_sup_right fun v ↦ ?_
    rw [codimOneSupEmb_mem_c₂_iff, mem_liftPow, HammingSubcube.mem_vertFinset_iff,
      mem_verts_middleStarCubeTwo]
    refine ⟨fun ⟨hv0, hva, hvb⟩ ↦ ⟨fun j hj ↦ hv0 ⟨j.1, by omega⟩ hj, fun j hj ↦ ?_⟩,
      fun ⟨hvA, hvD⟩ ↦ ⟨fun j hj ↦ hvA ⟨j.1, by omega⟩ hj,
        hvD ⟨k' + l', by omega⟩ le_rfl, hvD ⟨k' + l' + 1, by omega⟩ (Nat.le_succ _)⟩⟩
    rcases (by have := j.isLt; omega : j.1 = k' + l' ∨ j.1 = k' + l' + 1) with hj0 | hj1
    · rwa [show Fin.castAdd p j = j₀ from Fin.ext hj0]
    · rwa [show Fin.castAdd p j = j₁ from Fin.ext hj1]

private lemma not_mem_step_of_adj_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {x : V} (hx : x ∉ S)
    (huniq : ∀ v₁ ∈ S, ∀ v₂ ∈ S, G.Adj x v₁ → G.Adj x v₂ → v₁ = v₂) :
    x ∉ G.neighborBootstrapStep 2 S := by
  classical
  rw [mem_neighborBootstrapStep]; push Not
  have hle : #{w ∈ S | G.Adj x w} ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦
    huniq v₁ (Finset.mem_filter.mp hv₁).1 v₂ (Finset.mem_filter.mp hv₂).1
      (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
  exact ⟨hx, by omega⟩

private def cs5Inv0 (w : Fin 4 → Fin 3) : Prop :=
  w 3 = 0 ∧ ((w 1 = 0 ∧ w 2 = 0) ∨ (w 0 = 0 ∧ w 1 = 1 ∧ w 2 = 1))

private def cs5Inv1 (w : Fin 4 → Fin 3) : Prop :=
  w 3 = 0 ∧ ((w 1 = 0 ∧ w 2 = 0) ∨ (w 0 = 0 ∧ w 1 ≠ 2 ∧ w 2 ≠ 2))

private def cs5Inv2 (w : Fin 4 → Fin 3) : Prop :=
  w 3 = 0 ∧ (w 0 = 0 ∨ (w 1 ≠ 2 ∧ w 2 ≠ 2))

private lemma cs5_eq_off {w v₁ v₂ : Fin 4 → Fin 3} (d : Fin 4) (hd : v₁ d = v₂ d)
    (h1 : ∀ j, j ≠ d → w j = v₁ j) (h2 : ∀ j, j ≠ d → w j = v₂ j) : v₁ = v₂ :=
  funext fun j ↦ if hj : j = d then hj ▸ hd else (h1 j hj).symm.trans (h2 j hj)

private lemma cs5_coord_eq {w z : Fin 4 → Fin 3} {d k : Fin 4}
    (heq : ∀ j, j ≠ d → w j = z j) (hne : w k ≠ z k) : d = k :=
  by_contra fun hdn ↦ hne (heq k (Ne.symm hdn))

private lemma cs5_step1 {S : Finset (Fin 4 → Fin 3)} (hS : ∀ w ∈ S, cs5Inv0 w) :
    ∀ w ∈ (uniformHammingGraph 4 3).neighborBootstrapStep 2 S, cs5Inv1 w := by
  intro w hw; by_contra hnw
  refine not_mem_step_of_adj_le_one (fun h ↦ hnw (by
    rcases hS w h with ⟨h3, h00 | ⟨h0, h1, h2⟩⟩
    · exact ⟨h3, Or.inl h00⟩
    · exact ⟨h3, Or.inr ⟨h0, by rw [h1]; decide, by rw [h2]; decide⟩⟩))
    (fun v₁ hv₁ v₂ hv₂ ha₁ ha₂ ↦ ?_) hw
  have hp₁ := hS v₁ hv₁; have hp₂ := hS v₂ hv₂
  rw [uniformHammingGraph_adj] at ha₁ ha₂
  obtain ⟨d₁, _, heq₁⟩ := ha₁; obtain ⟨d₂, _, heq₂⟩ := ha₂
  by_cases hw3 : w 3 = 0
  · have h12 : w 1 ≠ 0 ∨ w 2 ≠ 0 := by
      by_contra h; push Not at h; exact hnw ⟨hw3, Or.inl h⟩
    by_cases hw0 : w 0 = 0
    · have hw22 : w 1 = 2 ∨ w 2 = 2 := by
        by_contra h; push Not at h; exact hnw ⟨hw3, Or.inr ⟨hw0, h.1, h.2⟩⟩
      have hz12 : ∀ {z}, cs5Inv0 z → z 1 = z 2 ∧ z 1 ≠ 2 := by
        rintro z ⟨_, ⟨a1, a2⟩ | ⟨_, a1, a2⟩⟩ <;> simp [a1, a2]
      rcases hw22 with h1 | h2
      · obtain rfl := cs5_coord_eq heq₁ (h1 ▸ (hz12 hp₁).2.symm)
        obtain hd2 := cs5_coord_eq heq₂ (h1 ▸ (hz12 hp₂).2.symm); subst hd2
        exact cs5_eq_off 1 ((hz12 hp₁).1.trans ((heq₁ 2 (by decide)).symm.trans
          ((heq₂ 2 (by decide)).trans (hz12 hp₂).1.symm))) heq₁ heq₂
      · obtain rfl := cs5_coord_eq heq₁ (h2 ▸ (hz12 hp₁).1 ▸ (hz12 hp₁).2.symm)
        obtain hd2 := cs5_coord_eq heq₂ (h2 ▸ (hz12 hp₂).1 ▸ (hz12 hp₂).2.symm); subst hd2
        exact cs5_eq_off 2 ((hz12 hp₁).1.symm.trans ((heq₁ 1 (by decide)).symm.trans
          ((heq₂ 1 (by decide)).trans (hz12 hp₂).1))) heq₁ heq₂
    · have huniq : ∀ {z d}, cs5Inv0 z → (∀ j, j ≠ d → w j = z j) →
          z = if w 1 = 1 ∧ w 2 = 1 then ![0, 1, 1, 0] else ![w 0, 0, 0, 0] := by
        intro z d hz heq; split_ifs with h11
        · rcases hz.2 with ⟨hz1, hz2⟩ | ⟨hz0, hz1, hz2⟩
          · have hd1 : d = 1 := cs5_coord_eq heq (by rw [h11.1, hz1]; decide)
            have hd2 : d = 2 := cs5_coord_eq heq (by rw [h11.2, hz2]; decide)
            exact absurd (hd1.symm.trans hd2) (by decide)
          · funext i; fin_cases i <;> simp [hz0, hz1, hz2, hz.1]
        · rcases hz.2 with ⟨hz1, hz2⟩ | ⟨hz0, hz1, hz2⟩
          · have hd12 : d = 1 ∨ d = 2 := h12.elim
              (fun h ↦ Or.inl (cs5_coord_eq heq (hz1.symm ▸ h)))
              (fun h ↦ Or.inr (cs5_coord_eq heq (hz2.symm ▸ h)))
            have hz0 : z 0 = w 0 := (heq 0 (by rcases hd12 with rfl | rfl <;> decide)).symm
            funext i; fin_cases i <;> simp [hz0, hz1, hz2, hz.1]
          · exfalso
            obtain rfl := cs5_coord_eq heq (hz0.symm ▸ hw0)
            exact h11 ⟨(heq 1 (by decide)).trans hz1, (heq 2 (by decide)).trans hz2⟩
      exact (huniq hp₁ heq₁).trans (huniq hp₂ heq₂).symm
  · obtain rfl := cs5_coord_eq heq₁ (hp₁.1.symm ▸ hw3)
    obtain hd2 := cs5_coord_eq heq₂ (hp₂.1.symm ▸ hw3); subst hd2
    exact cs5_eq_off 3 (hp₁.1.trans hp₂.1.symm) heq₁ heq₂

private lemma cs5_step2 {S : Finset (Fin 4 → Fin 3)} (hS : ∀ w ∈ S, cs5Inv1 w) :
    ∀ w ∈ (uniformHammingGraph 4 3).neighborBootstrapStep 2 S, cs5Inv2 w := by
  intro w hw; by_contra hnw
  refine not_mem_step_of_adj_le_one (fun h ↦ hnw (by
    rcases hS w h with ⟨h3, ⟨h1, h2⟩ | ⟨h0, _⟩⟩
    · exact ⟨h3, Or.inr ⟨by rw [h1]; decide, by rw [h2]; decide⟩⟩
    · exact ⟨h3, Or.inl h0⟩)) (fun v₁ hv₁ v₂ hv₂ ha₁ ha₂ ↦ ?_) hw
  have hp₁ := hS v₁ hv₁; have hp₂ := hS v₂ hv₂
  rw [uniformHammingGraph_adj] at ha₁ ha₂
  obtain ⟨d₁, _, heq₁⟩ := ha₁; obtain ⟨d₂, _, heq₂⟩ := ha₂
  by_cases hw3 : w 3 = 0
  · have hw0 : w 0 ≠ 0 := fun h ↦ hnw ⟨hw3, Or.inl h⟩
    have hw22 : w 1 = 2 ∨ w 2 = 2 := by
      by_contra h; push Not at h; exact hnw ⟨hw3, Or.inr h⟩
    have huniq : ∀ {z d}, cs5Inv1 z → (∀ j, j ≠ d → w j = z j) → z = ![w 0, 0, 0, 0] := by
      intro z d hz heq
      rcases hz.2 with ⟨hz1, hz2⟩ | ⟨hz0, hz1, hz2⟩
      · have hd12 : d = 1 ∨ d = 2 := hw22.elim
          (fun h ↦ Or.inl (cs5_coord_eq heq (by rw [h, hz1]; decide)))
          (fun h ↦ Or.inr (cs5_coord_eq heq (by rw [h, hz2]; decide)))
        have hz0 : z 0 = w 0 := (heq 0 (by rcases hd12 with rfl | rfl <;> decide)).symm
        funext i; fin_cases i <;> simp [hz0, hz1, hz2, hz.1]
      · exfalso
        have hd0 : d = 0 := cs5_coord_eq heq (hz0.symm ▸ hw0)
        subst hd0
        exact hw22.elim (fun h ↦ hz1 ((heq 1 (by decide)).symm.trans h))
          (fun h ↦ hz2 ((heq 2 (by decide)).symm.trans h))
    exact (huniq hp₁ heq₁).trans (huniq hp₂ heq₂).symm
  · obtain rfl := cs5_coord_eq heq₁ (hp₁.1.symm ▸ hw3)
    obtain hd2 := cs5_coord_eq heq₂ (hp₂.1.symm ▸ hw3); subst hd2
    exact cs5_eq_off 3 (hp₁.1.trans hp₂.1.symm) heq₁ heq₂

private lemma cs5_step3 {S : Finset (Fin 4 → Fin 3)} (hS : ∀ w ∈ S, cs5Inv2 w) :
    (![2, 2, 2, 0] : Fin 4 → Fin 3) ∉ (uniformHammingGraph 4 3).neighborBootstrapStep 2 S := by
  refine not_mem_step_of_adj_le_one (fun h ↦ by
    rcases (hS _ h).2 with h0 | ⟨h1, _⟩
    · exact absurd h0 (by decide)
    · exact absurd (by decide : (![2, 2, 2, 0] : Fin 4 → Fin 3) 1 = 2) h1)
    fun v₁ hv₁ v₂ hv₂ ha₁ ha₂ ↦ ?_
  have hp₁ := hS v₁ hv₁; have hp₂ := hS v₂ hv₂
  rw [uniformHammingGraph_adj] at ha₁ ha₂
  obtain ⟨d₁, _, heq₁⟩ := ha₁; obtain ⟨d₂, _, heq₂⟩ := ha₂
  have hz0 : ∀ {z d}, cs5Inv2 z →
      (∀ j, j ≠ d → (![2, 2, 2, 0] : Fin 4 → Fin 3) j = z j) → d = 0 ∧ z 0 = 0 := by
    intro z d hz heq
    have hz0' : z 0 = 0 := by
      by_contra hne0
      have h12 := hz.2.resolve_left hne0
      have hd1 : d = 1 := cs5_coord_eq heq fun h ↦ h12.1 (h.symm.trans (by decide))
      have hd2 : d = 2 := cs5_coord_eq heq fun h ↦ h12.2 (h.symm.trans (by decide))
      exact absurd (hd1.symm.trans hd2) (by decide)
    exact ⟨cs5_coord_eq heq (by rw [hz0']; decide), hz0'⟩
  obtain ⟨rfl, hv₁0⟩ := hz0 hp₁ heq₁; obtain ⟨hd2, hv₂0⟩ := hz0 hp₂ heq₂; subst hd2
  exact cs5_eq_off 0 (hv₁0.trans hv₂0.symm) heq₁ heq₂

/-- Concrete counterexample to the intermediate claim at `main.tex:857` (Case 5, `q = 3`):
for `n = 4, q = 3`, `c₁ = [*][0][0][0]`, `c₂ = [0][1][1][0]`, the vertex `x = ![2, 2, 2, 0]` has
`weightSuffix (d := 3) ![2, 2, 0] x = 1 ≤ 4 - 3`, `2 ≠ 0`, `2 ≠ 1`, yet `x ∉ A_3` (`3 = n - 1`).
-/
theorem case5_step857_counterexample :
    let c₁ : HammingSubcube (Fin 4) (Fin 3) := ⟨![none, some 0, some 0, some 0]⟩
    let c₂ : HammingSubcube (Fin 4) (Fin 3) := ⟨![some 0, some 1, some 1, some 0]⟩
    let A₀ : Finset (Fin 4 → Fin 3) := c₁.vertFinset ∪ c₂.vertFinset
    let x : Fin 4 → Fin 3 := ![2, 2, 2, 0]
    weightSuffix (d := 3) (by decide) ![2, 2, 0] x = 1 ∧
      (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 ∧
      x ∉ (uniformHammingGraph 4 3).neighborBootstrapSet 2 A₀ 3 := by
  intro c₁ c₂ A₀ x
  refine ⟨by rw [weightSuffix_def]; decide, by decide, by decide, ?_⟩
  have hA0 : ∀ w ∈ A₀, cs5Inv0 w := by
    intro w hw
    rw [Finset.mem_union, HammingSubcube.mem_vertFinset_iff, HammingSubcube.mem_verts_iff,
      HammingSubcube.mem_vertFinset_iff, HammingSubcube.mem_verts_iff] at hw
    rcases hw with hw1 | hw2
    · exact ⟨hw1 3 0 rfl, Or.inl ⟨hw1 1 0 rfl, hw1 2 0 rfl⟩⟩
    · exact ⟨hw2 3 0 rfl, Or.inr ⟨hw2 0 0 rfl, hw2 1 1 rfl, hw2 2 1 rfl⟩⟩
  change x ∉ (uniformHammingGraph 4 3).neighborBootstrapSet 2 A₀ (0 + 1 + 1 + 1)
  rw [neighborBootstrapSet_succ, neighborBootstrapSet_succ, neighborBootstrapSet_succ,
    neighborBootstrapSet_zero]
  exact cs5_step3 (cs5_step2 (cs5_step1 hA0))

end CodimOneAndCounterexample

section MainUpperBounds

private lemma exists_mem_diff_of_lt_sup {n q : ℕ} (hq : 2 ≤ q)
    {A : Finset (Fin n → Fin q)} {c d : HammingSubcube (Fin n) (Fin q)}
    (hd : IsInternallySpanned A d) (hlt : c < c ⊔ d) :
    ∃ v ∈ A ∩ d.vertFinset, v ∉ c.vertFinset := by
  have hnt : Nontrivial (Fin q) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simpa using congrArg Fin.val h⟩⟩
  by_contra! hsub
  have hd_sub : d.vertFinset ⊆ c.vertFinset := by
    rw [← isInternallySpanned_iff.mp hd]
    exact neighborBootstrapClosure_subset_subcube hsub
  have hd_le : d ≤ c := HammingSubcube.le_iff_verts_subset.mpr fun x hx ↦
    HammingSubcube.mem_vertFinset_iff.mp (hd_sub (HammingSubcube.mem_vertFinset_iff.mpr hx))
  exact hlt.ne' (sup_eq_left.mpr hd_le)

private lemma exists_mem_outside_codimOne {n q : ℕ} (hq : 2 ≤ q)
    {A : Finset (Fin n → Fin q)} (hA : (uniformHammingGraph n q).IsNeighborPercolating 2 A)
    {c : HammingSubcube (Fin n) (Fin q)} (hc : c ≠ ⊤) :
    ∃ y ∈ A, y ∉ c.vertFinset := by
  have hnt : Nontrivial (Fin q) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simpa using congrArg Fin.val h⟩⟩
  by_contra! hsub
  have hperc : (uniformHammingGraph n q).IsNeighborPercolating 2 c.vertFinset := hA.mono hsub
  rw [uniformHammingGraph_eq_hammingGraph] at hperc
  exact HammingSubcube.not_isNeighborPercolating_vertFinset (by decide : 2 ≤ 2) hc hperc

private lemma codimOne_eq_single_fixed {n q : ℕ}
    {c : HammingSubcube (Fin n) (Fin q)} (hdim : c.dim = n - 1) (hn : 1 ≤ n) :
    ∃ (i₀ : Fin n) (a₀ : Fin q), c = ⟨fun i ↦ if i = i₀ then some a₀ else none⟩ := by
  let F : Finset (Fin n) := Finset.univ.filter fun i ↦ c i ≠ none
  have hfree_card := freeFinset_card_add_fixed c
  change c.freeFinset.card + F.card = n at hfree_card
  have hF1 : F.card = 1 := by rw [HammingSubcube.dim_eq_card_freeFinset] at hdim; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hF1
  have hi₀_mem : i₀ ∈ F := by rw [hi₀]; exact Finset.mem_singleton_self i₀
  have hne : c i₀ ≠ none := (Finset.mem_filter.mp hi₀_mem).2
  cases hci₀ : c i₀ with
  | none => exact absurd hci₀ hne
  | some a₀ =>
    refine ⟨i₀, a₀, HammingSubcube.ext fun i ↦ ?_⟩
    by_cases hii₀ : i = i₀
    · subst hii₀; simp [hci₀]
    · have hni : i ∉ F := by rw [hi₀, Finset.mem_singleton]; exact hii₀
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
      simp [hii₀, hni]

private lemma card_commonFree_vertex {n q : ℕ} (c : HammingSubcube (Fin n) (Fin q))
    (v : Fin n → Fin q) :
    #{i : Fin n | c i = none ∧ HammingSubcube.vertex v i = none} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; simp

private lemma subcubeDist_vertex_pos {n q : ℕ} [Nonempty (Fin q)]
    {c : HammingSubcube (Fin n) (Fin q)} {v : Fin n → Fin q} (hv : v ∉ c.vertFinset) :
    1 ≤ c.subcubeDist (HammingSubcube.vertex v) := by
  by_contra! h0
  have h0' : c.subcubeDist (HammingSubcube.vertex v) = 0 := by omega
  rw [HammingSubcube.subcubeDist_eq_zero_iff_verts_inter_nonempty] at h0'
  obtain ⟨z, hzc, hzv⟩ := h0'
  rw [HammingSubcube.verts_vertex, Set.mem_singleton_iff] at hzv
  exact hv (HammingSubcube.mem_vertFinset_iff.mpr (hzv ▸ hzc))

private lemma vertex_vertFinset_subset {n q : ℕ} {A : Finset (Fin n → Fin q)}
    {v : Fin n → Fin q} (hv : v ∈ A) (s : ℕ) :
    (HammingSubcube.vertex v).vertFinset ⊆ (uniformHammingGraph n q).neighborBootstrapSet 2 A s :=
  fun _ hz ↦ by
    rw [HammingSubcube.mem_vertFinset_iff, HammingSubcube.verts_vertex,
      Set.mem_singleton_iff] at hz
    exact hz ▸ subset_neighborBootstrapSet 2 A s hv

private lemma case_one_bound {n q : ℕ} (hq : 3 ≤ q) {A : Finset (Fin n → Fin q)}
    {c d : HammingSubcube (Fin n) (Fin q)}
    (hc_sp : IsInternallySpanned A c) (hd_sp : IsInternallySpanned A d)
    (hsup : c ⊔ d = ⊤) (hdist : c.subcubeDist d ≤ 2) (hdim_d : d.dim ≤ c.dim)
    (hc_le : c.dim ≤ n - 2) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 A ≤
      (uniformHammingGraph (n - 2) q).maxNeighborPercolationTime 2 + n + 1 := by
  have : NeZero q := ⟨by omega⟩
  let s := (uniformHammingGraph (n - 2) q).maxNeighborPercolationTime 2
  have hc_sub := isInternallySpanned_vertFinset_subset hc_sp hc_le
  have hd_sub := isInternallySpanned_vertFinset_subset hd_sp (hdim_d.trans hc_le)
  have hmerge := vertFinset_sup_subset_neighborBootstrapSet_union (n := n) (q := q) hdist
  rw [hsup, HammingSubcube.vertFinset_top, HammingSubcube.dim_top, Fintype.card_fin] at hmerge
  have hfull :
      (uniformHammingGraph n q).neighborBootstrapSet 2 A (s + (n + 1)) = Finset.univ := by
    refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
    have hmon := neighborBootstrapSet_mono_set (G := uniformHammingGraph n q) 2
      (Finset.union_subset hc_sub hd_sub) (n + 1)
    rw [← neighborBootstrapSet_add] at hmon
    exact hmerge.trans ((neighborBootstrapSet_mono_time 2 _ (by omega : _ ≤ n + 1)).trans hmon)
  rw [neighborBootstrapTime_le_iff_of_isNeighborPercolating ⟨_, hfull⟩,
    show s + n + 1 = s + (n + 1) by omega]
  exact hfull

private lemma case_two_bound {n q : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ q)
    {A : Finset (Fin n → Fin q)} (hA : (uniformHammingGraph n q).IsNeighborPercolating 2 A)
    (hmin : ∀ v ∈ A, ¬ (uniformHammingGraph n q).IsNeighborPercolating 2 (A.erase v))
    {c₁ d₁ c₂ d₂ : HammingSubcube (Fin n) (Fin q)}
    (hc₁_sp : IsInternallySpanned A c₁) (hd₁_sp : IsInternallySpanned A d₁)
    (hlt₁ : c₁ < c₂) (hsup₁ : c₂ = c₁ ⊔ d₁) (hc₁_dim : c₁.dim = n - 2)
    (hc₂_dim : c₂.dim = n - 1) (hsup₂ : c₂ ⊔ d₂ = ⊤) (hd₂_sp : IsInternallySpanned A d₂) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 A ≤
      (uniformHammingGraph (n - 2) q).maxNeighborPercolationTime 2 + n + 1 := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨v, hv_inter, hv_not⟩ := exists_mem_diff_of_lt_sup (by omega) hd₁_sp (hsup₁ ▸ hlt₁)
  obtain ⟨hvA, hvd₁⟩ := Finset.mem_inter.mp hv_inter
  have hvc₂ : v ∈ c₂.vertFinset := HammingSubcube.mem_vertFinset_iff.mpr (hsup₁ ▸
    HammingSubcube.verts_subset_verts_sup_right c₁ d₁ (HammingSubcube.mem_vertFinset_iff.mp hvd₁))
  have hc₂_lt_top : c₂ < c₂ ⊔ d₂ := hsup₂ ▸ lt_top_iff_ne_top.mpr fun h ↦ by
    rw [h, HammingSubcube.dim_top, Fintype.card_fin] at hc₂_dim; omega
  obtain ⟨w, hw_inter, hw_not⟩ := exists_mem_diff_of_lt_sup (by omega) hd₂_sp hc₂_lt_top
  obtain ⟨hwA, _⟩ := Finset.mem_inter.mp hw_inter
  have hvw : v ≠ w := fun heq ↦ hw_not (heq ▸ hvc₂)
  have hwc₁ : w ∉ c₁.vertFinset := fun h ↦ hw_not (HammingSubcube.mem_vertFinset_iff.mpr
    (HammingSubcube.verts_subset_verts_of_le hlt₁.le (HammingSubcube.mem_vertFinset_iff.mp h)))
  have hw_dist_le : c₁.subcubeDist (HammingSubcube.vertex w) ≤ 2 := by
    have := subcubeDist_le_sub_dim c₁ (HammingSubcube.vertex w); omega
  have hw_dist_pos := subcubeDist_vertex_pos hwc₁
  have hw_dist_ne_two : c₁.subcubeDist (HammingSubcube.vertex w) ≠ 2 := by
    intro hw2
    have hdim_sup : (c₁ ⊔ HammingSubcube.vertex w).dim = n := by
      have h := HammingSubcube.dim_sup_add_card_commonFree c₁ (HammingSubcube.vertex w)
      rw [card_commonFree_vertex, hc₁_dim, HammingSubcube.dim_vertex, hw2] at h; omega
    have hc₁_cl : c₁.vertFinset ⊆
        (uniformHammingGraph n q).neighborBootstrapClosure 2 (A.erase v) := by
      rw [← isInternallySpanned_iff.mp hc₁_sp]
      exact neighborBootstrapClosure_mono 2 fun z hz ↦ Finset.mem_erase.mpr
        ⟨fun heq ↦ hv_not (heq ▸ (Finset.mem_inter.mp hz).2), (Finset.mem_inter.mp hz).1⟩
    have hw_cl : (HammingSubcube.vertex w).vertFinset ⊆
        (uniformHammingGraph n q).neighborBootstrapClosure 2 (A.erase v) := fun z hz ↦ by
      rw [HammingSubcube.mem_vertFinset_iff, HammingSubcube.verts_vertex,
        Set.mem_singleton_iff] at hz
      exact hz ▸ subset_neighborBootstrapClosure 2 _ (Finset.mem_erase.mpr ⟨hvw.symm, hwA⟩)
    have huniv_cl : Finset.univ ⊆
        (uniformHammingGraph n q).neighborBootstrapClosure 2 (A.erase v) := by
      calc Finset.univ = (c₁ ⊔ HammingSubcube.vertex w).vertFinset := by
            rw [eq_top_of_dim_eq hdim_sup, HammingSubcube.vertFinset_top]
        _ = (uniformHammingGraph n q).neighborBootstrapClosure 2
              (c₁.vertFinset ∪ (HammingSubcube.vertex w).vertFinset) :=
            (neighborBootstrapClosure_union_subcube_eq_sup hw_dist_le).symm
        _ ⊆ (uniformHammingGraph n q).neighborBootstrapClosure 2
              ((uniformHammingGraph n q).neighborBootstrapClosure 2 (A.erase v)) :=
            neighborBootstrapClosure_mono 2 (Finset.union_subset hc₁_cl hw_cl)
        _ = _ := neighborBootstrapClosure_idem 2 _
    exact hmin v hvA (isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ.mpr
      (Finset.Subset.antisymm (Finset.subset_univ _) huniv_cl))
  have hw_dist1 : c₁.subcubeDist (HammingSubcube.vertex w) = 1 := by omega
  have hv_dist1 : c₁.subcubeDist (HammingSubcube.vertex v) = 1 := by
    have hle : c₁.subcubeDist (HammingSubcube.vertex v) ≤ 1 := by
      rw [HammingSubcube.subcubeDist_def]
      have hsum_le : ∑ i : Fin n, HammingSubcube.coordDist (c₁ i) (HammingSubcube.vertex v i) ≤
          ∑ _ ∈ c₂.freeFinset \ c₁.freeFinset, 1 := by
        calc ∑ i : Fin n, HammingSubcube.coordDist (c₁ i) (HammingSubcube.vertex v i)
            = ∑ i ∈ c₂.freeFinset \ c₁.freeFinset,
                HammingSubcube.coordDist (c₁ i) (HammingSubcube.vertex v i) := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
              by_cases h2 : i ∈ c₂.freeFinset
              · have h1 : i ∈ c₁.freeFinset := by
                  by_contra h1'; exact hi (Finset.mem_sdiff.mpr ⟨h2, h1'⟩)
                rw [HammingSubcube.mem_freeFinset_iff.mp h1, HammingSubcube.coordDist_none_left]
              · cases hc2i : c₂ i with
                | none => exact absurd (HammingSubcube.mem_freeFinset_iff.mpr hc2i) h2
                | some a =>
                  have hvi : v i = a := HammingSubcube.mem_verts_iff.mp
                    (HammingSubcube.mem_vertFinset_iff.mp hvc₂) i a hc2i
                  rw [hlt₁.le i a hc2i, HammingSubcube.vertex_apply, hvi,
                    HammingSubcube.coordDist_some_some]; simp
          _ ≤ ∑ _ ∈ c₂.freeFinset \ c₁.freeFinset, 1 := Finset.sum_le_sum fun _ _ ↦
                HammingSubcube.coordDist_le_one _ _
      rw [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_sdiff_of_subset (HammingSubcube.freeFinset_mono hlt₁.le),
        ← HammingSubcube.dim_eq_card_freeFinset,
        ← HammingSubcube.dim_eq_card_freeFinset] at hsum_le
      omega
    have hpos := subcubeDist_vertex_pos hv_not; omega
  let c' := c₁ ⊔ HammingSubcube.vertex v; let c'' := c₁ ⊔ HammingSubcube.vertex w
  let s := (uniformHammingGraph (n - 2) q).maxNeighborPercolationTime 2
  have hc₁_sub := isInternallySpanned_vertFinset_subset hc₁_sp hc₁_dim.le
  have hstep_u : ∀ u ∈ A, c₁.subcubeDist (HammingSubcube.vertex u) = 1 →
      (c₁ ⊔ HammingSubcube.vertex u).dim = n - 1 ∧
      (c₁ ⊔ HammingSubcube.vertex u).vertFinset ⊆
        (uniformHammingGraph n q).neighborBootstrapSet 2 A (s + (n - 1)) := by
    intro u hu hdu
    have hdim : (c₁ ⊔ HammingSubcube.vertex u).dim = n - 1 := by
      have h := HammingSubcube.dim_sup_add_card_commonFree c₁ (HammingSubcube.vertex u)
      rw [card_commonFree_vertex, hc₁_dim, HammingSubcube.dim_vertex, hdu] at h; omega
    refine ⟨hdim, ?_⟩
    have hmerge := vertFinset_sup_subset_neighborBootstrapSet_union (n := n) (q := q)
      (c₁ := c₁) (c₂ := HammingSubcube.vertex u) (by omega)
    rw [hdim, card_commonFree_vertex, hdu, show n - 1 - 0 + 1 - 1 = n - 1 by omega] at hmerge
    have hmon := neighborBootstrapSet_mono_set (G := uniformHammingGraph n q) 2
      (Finset.union_subset hc₁_sub (vertex_vertFinset_subset hu s)) (n - 1)
    rw [← neighborBootstrapSet_add] at hmon; exact hmerge.trans hmon
  obtain ⟨hc'_dim, hc'_sub⟩ := hstep_u v hvA hv_dist1
  obtain ⟨hc''_dim, hc''_sub⟩ := hstep_u w hwA hw_dist1
  change c'.dim = n - 1 at hc'_dim; change c''.dim = n - 1 at hc''_dim
  have hc'_eq_c₂ : c' = c₂ := by
    have hle : c' ≤ c₂ := sup_le hlt₁.le (HammingSubcube.vertex_le_iff.mpr
      (HammingSubcube.mem_vertFinset_iff.mp hvc₂))
    by_contra hne; have := dim_lt_of_lt (lt_of_le_of_ne hle hne); omega
  have hc'c''_dist0 : c'.subcubeDist c'' = 0 := by
    obtain ⟨z, hz⟩ := c₁.verts_nonempty
    exact HammingSubcube.subcubeDist_eq_zero_iff_verts_inter_nonempty.mpr
      ⟨z, HammingSubcube.verts_subset_verts_sup_left _ _ hz,
        HammingSubcube.verts_subset_verts_sup_left _ _ hz⟩
  have hc'c''_top : c' ⊔ c'' = ⊤ := by
    have hne : c' ≠ c' ⊔ c'' := fun heq ↦ hw_not (HammingSubcube.mem_vertFinset_iff.mpr
      (hc'_eq_c₂ ▸ HammingSubcube.verts_subset_verts_of_le (heq ▸ le_sup_right : c'' ≤ c')
        (HammingSubcube.verts_subset_verts_sup_right c₁ (HammingSubcube.vertex w) (by simp))))
    have hdim := dim_lt_of_lt (lt_of_le_of_ne le_sup_left hne)
    have := (c' ⊔ c'').dim_eq_card_freeFinset
    have hle_n := Finset.card_le_univ (c' ⊔ c'').freeFinset; rw [Fintype.card_fin] at hle_n
    exact eq_top_of_dim_eq (by omega)
  have hp_eq : #{i : Fin n | c' i = none ∧ c'' i = none} = n - 2 := by
    have h := HammingSubcube.dim_sup_add_card_commonFree c' c''
    rw [hc'c''_top, HammingSubcube.dim_top, Fintype.card_fin, hc'_dim, hc''_dim,
      hc'c''_dist0] at h
    omega
  have hmerge := vertFinset_sup_subset_neighborBootstrapSet_union (n := n) (q := q)
    (c₁ := c') (c₂ := c'') (by omega)
  rw [hc'c''_top, HammingSubcube.vertFinset_top, HammingSubcube.dim_top, Fintype.card_fin,
    hp_eq, hc'c''_dist0, show n - (n - 2) + 0 - 1 = 1 by omega] at hmerge
  have hfull : (uniformHammingGraph n q).neighborBootstrapSet 2 A (s + n + 1) = Finset.univ := by
    refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
    have hmon := neighborBootstrapSet_mono_set (G := uniformHammingGraph n q) 2
      (Finset.union_subset hc'_sub hc''_sub) 1
    rw [← neighborBootstrapSet_add] at hmon
    exact (hmerge.trans hmon).trans (neighborBootstrapSet_mono_time 2 A (by omega))
  rwa [neighborBootstrapTime_le_iff_of_isNeighborPercolating hA]

private lemma merge_codimOne_with_outside {n q : ℕ} (hq : 2 ≤ q)
    {A : Finset (Fin n → Fin q)} (hA : (uniformHammingGraph n q).IsNeighborPercolating 2 A)
    {c : HammingSubcube (Fin n) (Fin q)} (hc_dim : c.dim = n - 1) (hn : 1 ≤ n)
    {s : ℕ} (hc_sub : c.vertFinset ⊆ (uniformHammingGraph n q).neighborBootstrapSet 2 A s) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 A ≤ s + n := by
  have : NeZero q := ⟨by omega⟩
  have hc_ne : c ≠ ⊤ := fun h ↦ by
    rw [h, HammingSubcube.dim_top, Fintype.card_fin] at hc_dim; omega
  obtain ⟨y, hyA, hy_not⟩ := exists_mem_outside_codimOne hq hA hc_ne
  have hdist : c.subcubeDist (HammingSubcube.vertex y) = 1 := by
    have hle := subcubeDist_le_sub_dim c (HammingSubcube.vertex y)
    have hpos := subcubeDist_vertex_pos hy_not; omega
  have htop : c ⊔ HammingSubcube.vertex y = ⊤ := by
    have hdim := HammingSubcube.dim_sup_add_card_commonFree c (HammingSubcube.vertex y)
    rw [card_commonFree_vertex, hc_dim, HammingSubcube.dim_vertex, hdist] at hdim
    exact eq_top_of_dim_eq (by omega)
  have hmerge := vertFinset_sup_subset_neighborBootstrapSet_union (n := n) (q := q)
    (c₁ := c) (c₂ := HammingSubcube.vertex y) (by omega)
  rw [htop, HammingSubcube.vertFinset_top, HammingSubcube.dim_top, Fintype.card_fin,
    card_commonFree_vertex, hdist, show n - 0 + 1 - 1 = n by omega] at hmerge
  have hfull : (uniformHammingGraph n q).neighborBootstrapSet 2 A (s + n) = Finset.univ := by
    refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
    have hmon := neighborBootstrapSet_mono_set (G := uniformHammingGraph n q) 2
      (Finset.union_subset hc_sub (vertex_vertFinset_subset hyA s)) n
    rw [← neighborBootstrapSet_add] at hmon
    exact hmerge.trans hmon
  rwa [neighborBootstrapTime_le_iff_of_isNeighborPercolating hA]

private lemma codimOne_sup_subset {n q m t : ℕ} (hq : 2 ≤ q)
    {A : Finset (Fin n → Fin q)} {c₁ d₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hc₁_sp : IsInternallySpanned A c₁) (hd₁_sp : IsInternallySpanned A d₁)
    (hsup : c₂ = c₁ ⊔ d₁) (hc₂_dim : c₂.dim = n - 1)
    (hc₁_dim : c₁.dim ≤ m) (hd₁_dim : d₁.dim ≤ c₁.dim) (hdist : c₁.subcubeDist d₁ ≤ 2)
    (ht : n - 1 - #{i : Fin n | c₁ i = none ∧ d₁ i = none} + c₁.subcubeDist d₁ - 1 ≤ t) :
    c₂.vertFinset ⊆ (uniformHammingGraph n q).neighborBootstrapSet 2 A
      ((uniformHammingGraph m q).maxNeighborPercolationTime 2 + t) := by
  have : NeZero q := ⟨by omega⟩
  have hc₁_sub := isInternallySpanned_vertFinset_subset hc₁_sp hc₁_dim
  have hd₁_sub := isInternallySpanned_vertFinset_subset hd₁_sp (hd₁_dim.trans hc₁_dim)
  have hmerge := vertFinset_sup_subset_neighborBootstrapSet_union (n := n) (q := q)
    (c₁ := c₁) (c₂ := d₁) hdist
  rw [← hsup, hc₂_dim] at hmerge
  have hmon := neighborBootstrapSet_mono_set (G := uniformHammingGraph n q) 2
    (Finset.union_subset hc₁_sub hd₁_sub) t
  rw [← neighborBootstrapSet_add] at hmon
  exact hmerge.trans ((neighborBootstrapSet_mono_time 2 _ ht).trans hmon)

private lemma case_three_bound {n q : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ q)
    {A : Finset (Fin n → Fin q)} (hA : (uniformHammingGraph n q).IsNeighborPercolating 2 A)
    {c₁ d₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hc₁_sp : IsInternallySpanned A c₁) (hd₁_sp : IsInternallySpanned A d₁)
    (hsup₁ : c₂ = c₁ ⊔ d₁) (hc₂_dim : c₂.dim = n - 1)
    (hc₁_dim : c₁.dim ≤ n - 3) (hd₁_dim : d₁.dim ≤ c₁.dim) (hdist : c₁.subcubeDist d₁ ≤ 1) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 A ≤
      (uniformHammingGraph (n - 3) q).maxNeighborPercolationTime 2 + 2 * n - 1 := by
  have hc₂_sub := codimOne_sup_subset (by omega) hc₁_sp hd₁_sp hsup₁ hc₂_dim hc₁_dim hd₁_dim
    (by omega) (by omega : _ ≤ n - 1)
  have hle := merge_codimOne_with_outside (by omega) hA hc₂_dim (by omega) hc₂_sub
  omega

private lemma case_four_five_general_bound {n q : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ q)
    {A : Finset (Fin n → Fin q)} (hA : (uniformHammingGraph n q).IsNeighborPercolating 2 A)
    {c₁ d₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hc₁_sp : IsInternallySpanned A c₁) (hd₁_sp : IsInternallySpanned A d₁)
    (hsup₁ : c₂ = c₁ ⊔ d₁) (hc₂_dim : c₂.dim = n - 1)
    (hc₁_dim : c₁.dim ≤ n - 3) (hd₁_dim : d₁.dim ≤ c₁.dim) (hdist : c₁.subcubeDist d₁ ≤ 2) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 A ≤
      (uniformHammingGraph (n - 3) q).maxNeighborPercolationTime 2 + 2 * n := by
  have hc₂_sub := codimOne_sup_subset (by omega) hc₁_sp hd₁_sp hsup₁ hc₂_dim hc₁_dim hd₁_dim
    hdist (by omega : _ ≤ n)
  have hle := merge_codimOne_with_outside (by omega) hA hc₂_dim (by omega) hc₂_sub
  omega

private lemma mem_middleTwo_q3_avoiding {k' l' t₁ : ℕ}
    (ht₁ : 2 ≤ t₁) (hkl : k' + l' ≤ t₁ - 2)
    {a b k₀ l₀ : Fin 3} (ha : a ≠ 0) (hb : b ≠ 0)
    (hk₀0 : k₀ ≠ 0) (hk₀a : k₀ ≠ a) (hl₀0 : l₀ ≠ 0) (hl₀b : l₀ ≠ b)
    {u : Fin (k' + l' + 2) → Fin 3}
    (hu_not : ¬ (u ⟨k' + l', by omega⟩ = k₀ ∧ u ⟨k' + l' + 1, by omega⟩ = l₀)) :
    u ∈ (uniformHammingGraph (k' + l' + 2) 3).neighborBootstrapSet 2
      ((prefixStarCube k' (l' + 2) 3).vertFinset ∪
        (middleStarCubeTwo k' l' 3 a b).vertFinset) t₁ := by
  have hdisj : u ⟨k' + l', by omega⟩ = 0 ∨ u ⟨k' + l', by omega⟩ = a ∨
      u ⟨k' + l' + 1, by omega⟩ = 0 ∨ u ⟨k' + l' + 1, by omega⟩ = b := by
    rcases not_and_or.mp hu_not with h1 | h2
    · rcases mem_triple_fin_three ha.symm hk₀0.symm hk₀a.symm (u ⟨k' + l', by omega⟩) with
        h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact absurd h h1]
    · rcases mem_triple_fin_three hb.symm hl₀0.symm hl₀b.symm
          (u ⟨k' + l' + 1, by omega⟩) with h | h | h <;>
        [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); exact absurd h h2]
  by_cases hpre : ∀ m : Fin (k' + l' + 2), m.1 < k' + l' → u m = 0
  · exact neighborBootstrapSet_mono_time 2 _ ht₁
      (mem_neighborBootstrapSet_prefix_middleTwo_two ha hb hpre hdisj)
  · push Not at hpre
    obtain ⟨m₀, hm₀_lt, hm₀_ne⟩ := hpre
    have hw1 : ∀ c d : Fin 3, u ⟨k' + l', by omega⟩ = c → u ⟨k' + l' + 1, by omega⟩ = d →
        1 ≤ weightSuffix (d := 2) (by omega) ![c, d] u := fun c d hc hd ↦
      Nat.succ_le_of_lt (weightSuffix_pos_iff.mpr ⟨suffix_two_iff.mpr ⟨hc, hd⟩, m₀, by omega,
        hm₀_ne⟩)
    have hwle : ∀ c d : Fin 3,
        weightSuffix (d := 2) (by omega) ![c, d] u ≤ t₁ - 2 := fun c d ↦
      (weightSuffix_le (d := 2) (by omega) ![c, d] u).trans (by omega)
    rcases hdisj with hc0 | hca | hd0 | hdb
    · by_cases hdb : u ⟨k' + l' + 1, by omega⟩ = b
      · exact mem_neighborBootstrapSet_prefix_middleTwo_zero_snd ha hb
          (hw1 0 b hc0 hdb) ((hwle 0 b).trans (by omega))
      · exact mem_neighborBootstrapSet_prefix_middleTwo_zero_ne ha hb hdb
          (hw1 0 _ hc0 rfl) (hwle 0 _)
    · by_cases hd0 : u ⟨k' + l' + 1, by omega⟩ = 0
      · exact mem_neighborBootstrapSet_prefix_middleTwo_fst_zero ha hb
          (hw1 a 0 hca hd0) ((hwle a 0).trans (by omega))
      · exact mem_neighborBootstrapSet_prefix_middleTwo_fst_ne_zero ha hb hd0
          (hw1 a _ hca rfl) (hwle a _)
    · by_cases hca : u ⟨k' + l', by omega⟩ = a
      · exact mem_neighborBootstrapSet_prefix_middleTwo_fst_zero ha hb
          (hw1 a 0 hca hd0) ((hwle a 0).trans (by omega))
      · exact mem_neighborBootstrapSet_prefix_middleTwo_ne_zero ha hb hca
          (hw1 _ 0 rfl hd0) (hwle _ 0)
    · by_cases hc0 : u ⟨k' + l', by omega⟩ = 0
      · exact mem_neighborBootstrapSet_prefix_middleTwo_zero_snd ha hb
          (hw1 0 b hc0 hdb) ((hwle 0 b).trans (by omega))
      · exact mem_neighborBootstrapSet_prefix_middleTwo_ne_zero_snd ha hb hc0
          (hw1 _ b rfl hdb) (hwle _ b)

private lemma codimOne_avoiding_q3_bound {n t₁ : ℕ} (hn : 3 ≤ n) (ht₁ : 2 ≤ t₁)
    {A : Finset (Fin n → Fin 3)} (hA : (uniformHammingGraph n 3).IsNeighborPercolating 2 A)
    {c₁ d₁ c₂ : HammingSubcube (Fin n) (Fin 3)}
    (hc₁_sp : IsInternallySpanned A c₁) (hd₁_sp : IsInternallySpanned A d₁)
    (hsup₁ : c₂ = c₁ ⊔ d₁) (hc₂_dim : c₂.dim = n - 1)
    (hc₁_dim : c₁.dim ≤ n - 3) (hd₁_dim : d₁.dim ≤ c₁.dim) (hd₂ : c₁.subcubeDist d₁ = 2)
    (hkl : (freeA c₁ d₁).card + (freeB c₁ d₁).card ≤ t₁ - 2)
    (hc₂_full : c₂.vertFinset ⊆ (uniformHammingGraph n 3).neighborBootstrapSet 2 A
      ((uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2 + t₁ + 1)) :
    (uniformHammingGraph n 3).neighborBootstrapTime 2 A ≤
      (uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2 + t₁ + n := by
  let s₀ := (uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2
  have hc₁_sub := isInternallySpanned_vertFinset_subset hc₁_sp hc₁_dim
  have hd₁_sub := isInternallySpanned_vertFinset_subset hd₁_sp (hd₁_dim.trans hc₁_dim)
  obtain ⟨i₀, a₀, hc₂_eq⟩ := codimOne_eq_single_fixed hc₂_dim (by omega)
  have hyA := exists_mem_outside_codimOne (c := c₂) (by decide) hA (fun h ↦ by
    rw [h, HammingSubcube.dim_top, Fintype.card_fin] at hc₂_dim; omega)
  obtain ⟨a, b, ha, hb, hmap₁, hmap₂⟩ := map_codimOneSupEmb_c₁_c₂ c₁ d₁ hd₂
  obtain ⟨k₀, hk₀0, hk₀a⟩ := exists_ne_zero_ne_fin_three a
  obtain ⟨l₀, hl₀0, hl₀b⟩ := exists_ne_zero_ne_fin_three b
  let k' := (freeA c₁ d₁).card; let l' := (freeB c₁ d₁).card; let p := (freeP c₁ d₁).card
  let j₀ : Fin (k' + l' + 2 + p) := ⟨k' + l', by omega⟩
  let j₁ : Fin (k' + l' + 2 + p) := ⟨k' + l' + 1, by omega⟩
  let d_1 := (codimOneFreeEquiv c₁ d₁ hd₂ j₀).1
  let d_2 := (codimOneFreeEquiv c₁ d₁ hd₂ j₁).1
  have hd_ne : d_1 ≠ d_2 := fun h ↦ by
    have hval := congrArg Fin.val ((codimOneFreeEquiv c₁ d₁ hd₂).injective (Subtype.ext h))
    dsimp [j₀, j₁] at hval; omega
  have hd_free1 : d_1 ∈ c₂.freeFinset := hsup₁ ▸ (codimOneFreeEquiv c₁ d₁ hd₂ j₀).2
  have hd_free2 : d_2 ∈ c₂.freeFinset := hsup₁ ▸ (codimOneFreeEquiv c₁ d₁ hd₂ j₁).2
  have hd₁_i₀ : d_1 ≠ i₀ := fun h ↦ by
    rw [h, HammingSubcube.mem_freeFinset_iff, hc₂_eq] at hd_free1; simp at hd_free1
  have hd₂_i₀ : d_2 ≠ i₀ := fun h ↦ by
    rw [h, HammingSubcube.mem_freeFinset_iff, hc₂_eq] at hd_free2; simp at hd_free2
  let k_target := codimOneShiftPerm c₁ d₁ hd₂ j₀ k₀
  let l_target := codimOneShiftPerm c₁ d₁ hd₂ j₁ l₀
  have havoid : ∀ x ∈ c₂.vertFinset, ¬ (x d_1 = k_target ∧ x d_2 = l_target) →
      x ∈ (uniformHammingGraph n 3).neighborBootstrapSet 2 A (s₀ + t₁) := by
    intro x hx hnot
    obtain ⟨v, hv⟩ : x ∈ Set.range (codimOneSupEmb c₁ d₁ hd₂) :=
      (range_codimOneSupEmb c₁ d₁ hd₂).symm ▸ HammingSubcube.mem_vertFinset_iff.mp (hsup₁ ▸ hx)
    have hu_not : ¬ ((fun j ↦ v (Fin.castAdd p j)) ⟨k' + l', by omega⟩ = k₀ ∧
        (fun j ↦ v (Fin.castAdd p j)) ⟨k' + l' + 1, by omega⟩ = l₀) := by
      rintro ⟨h1, h2⟩; refine hnot ⟨?_, ?_⟩
      · rw [← hv, codimOneSupEmb_apply_free]
        exact congrArg (codimOneShiftPerm c₁ d₁ hd₂ j₀) h1
      · rw [← hv, codimOneSupEmb_apply_free]
        exact congrArg (codimOneShiftPerm c₁ d₁ hd₂ j₁) h2
    have hv_mem : v ∈ (uniformHammingGraph (k' + l' + 2 + p) 3).neighborBootstrapSet 2
        (liftPow (p := p) ((prefixStarCube k' (l' + 2) 3).vertFinset ∪
          (middleStarCubeTwo k' l' 3 a b).vertFinset)) t₁ := by
      rw [neighborBootstrapSet_liftPow, mem_liftPow]
      exact mem_middleTwo_q3_avoiding ht₁ hkl ha hb hk₀0 hk₀a hl₀0 hl₀b hu_not
    have hmap_union : (liftPow (p := p) ((prefixStarCube k' (l' + 2) 3).vertFinset ∪
          (middleStarCubeTwo k' l' 3 a b).vertFinset)).map
        (codimOneSupEmb c₁ d₁ hd₂).toEmbedding = c₁.vertFinset ∪ d₁.vertFinset := by
      rw [liftPow_union, Finset.map_union, hmap₁, hmap₂]
    have hx_mem : x ∈ (uniformHammingGraph n 3).neighborBootstrapSet 2
        (c₁.vertFinset ∪ d₁.vertFinset) t₁ := by
      rw [← hmap_union, Embedding.map_neighborBootstrapSet_of_isNeighborClosed
        (codimOneSupEmb c₁ d₁ hd₂) (isNeighborClosed_codimOneSupEmb c₁ d₁ hd₂)]
      exact Finset.mem_map.mpr ⟨v, hv_mem, hv⟩
    have hmon := neighborBootstrapSet_mono_set (G := uniformHammingGraph n 3) 2
      (Finset.union_subset hc₁_sub hd₁_sub) t₁
    rw [← neighborBootstrapSet_add] at hmon; exact hmon hx_mem
  have hfull := neighborBootstrapSet_eq_univ_of_codimOne_avoiding_pair hn hc₂_eq hd_ne hd₁_i₀
    hd₂_i₀ havoid hc₂_full hyA
  rwa [neighborBootstrapTime_le_iff_of_isNeighborPercolating hA, eq_comm]

private lemma case_four_five_three_bound {n : ℕ} (hn : 3 ≤ n)
    {A : Finset (Fin n → Fin 3)} (hA : (uniformHammingGraph n 3).IsNeighborPercolating 2 A)
    {c₁ d₁ c₂ : HammingSubcube (Fin n) (Fin 3)}
    (hc₁_sp : IsInternallySpanned A c₁) (hd₁_sp : IsInternallySpanned A d₁)
    (hsup₁ : c₂ = c₁ ⊔ d₁) (hc₂_dim : c₂.dim = n - 1)
    (hc₁_dim : c₁.dim ≤ n - 3) (hd₁_dim : d₁.dim ≤ c₁.dim)
    (hd₂ : c₁.subcubeDist d₁ = 2) :
    (uniformHammingGraph n 3).neighborBootstrapTime 2 A ≤
      (uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2 + 2 * n - 1 := by
  have hdim_sum : (freeA c₁ d₁).card + (freeB c₁ d₁).card + 2 + (freeP c₁ d₁).card = n - 1 := by
    have hcard := Fintype.card_congr (codimOneFreeEquiv c₁ d₁ hd₂)
    rw [Fintype.card_fin, Fintype.card_coe, ← HammingSubcube.dim_eq_card_freeFinset,
      ← hsup₁, hc₂_dim] at hcard
    exact hcard
  have hp_def : #{i : Fin n | c₁ i = none ∧ d₁ i = none} = (freeP c₁ d₁).card := rfl
  by_cases hd₁_eq : d₁.dim = n - 3
  · have hc₁_eq : c₁.dim = n - 3 := by omega
    have hp_eq : (freeP c₁ d₁).card = n - 3 := by
      have h := HammingSubcube.dim_sup_add_card_commonFree c₁ d₁
      rw [← hsup₁, hc₂_dim, hc₁_eq, hd₁_eq, hd₂, hp_def] at h; omega
    have hc₂_full := codimOne_sup_subset (by decide) hc₁_sp hd₁_sp hsup₁ hc₂_dim hc₁_dim hd₁_dim
      (by omega) (by rw [hp_def, hp_eq, hd₂]; omega : _ ≤ 3)
    rw [show (uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2 + 3 =
      (uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2 + 2 + 1 by omega] at hc₂_full
    have hle := codimOne_avoiding_q3_bound hn (t₁ := 2) le_rfl hA hc₁_sp hd₁_sp hsup₁ hc₂_dim
      hc₁_dim hd₁_dim hd₂ (by omega) hc₂_full
    omega
  · have hn4 : 4 ≤ n := by have := hd₁_dim.trans hc₁_dim; omega
    by_cases hp_pos : 1 ≤ (freeP c₁ d₁).card
    · have hc₂_sub := codimOne_sup_subset (by decide) hc₁_sp hd₁_sp hsup₁ hc₂_dim hc₁_dim
        hd₁_dim (by omega) (by rw [hp_def, hd₂]; omega : _ ≤ n - 1)
      have hle := merge_codimOne_with_outside (by decide) hA hc₂_dim (by omega) hc₂_sub
      omega
    · have hp0 : (freeP c₁ d₁).card = 0 := by omega
      have hc₂_full := codimOne_sup_subset (by decide) hc₁_sp hd₁_sp hsup₁ hc₂_dim hc₁_dim
        hd₁_dim (by omega) (by rw [hp_def, hp0, hd₂]; omega : _ ≤ n)
      rw [show (uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2 + n =
        (uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2 + (n - 1) + 1 by omega]
        at hc₂_full
      have hle := codimOne_avoiding_q3_bound hn (t₁ := n - 1) (by omega) hA hc₁_sp hd₁_sp hsup₁
        hc₂_dim hc₁_dim hd₁_dim hd₂ (by omega) hc₂_full
      omega

private lemma upper_recurrence_dispatch {n q B : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ q)
    (hsmall : ∀ {A : Finset (Fin n → Fin q)},
      (uniformHammingGraph n q).IsNeighborPercolating 2 A →
      ∀ (c₁ d₁ c₂ : HammingSubcube (Fin n) (Fin q)),
        IsInternallySpanned A c₁ → IsInternallySpanned A d₁ → c₂ = c₁ ⊔ d₁ →
        c₂.dim = n - 1 → c₁.dim ≤ n - 3 → d₁.dim ≤ c₁.dim → c₁.subcubeDist d₁ ≤ 2 →
        (uniformHammingGraph n q).neighborBootstrapTime 2 A ≤ B) :
    (uniformHammingGraph n q).maxNeighborPercolationTime 2 ≤
      max ((uniformHammingGraph (n - 2) q).maxNeighborPercolationTime 2 + n + 1) B := by
  rw [maxNeighborPercolationTime_le_iff]; intro A₀ hA₀
  obtain ⟨A, hAA₀, hA, hmin⟩ := exists_minimal_isNeighborPercolating_subset hA₀
  refine (neighborBootstrapTime_anti_of_subset hAA₀ hA).trans ?_
  obtain ⟨cs, ds, hne, _, hhead, hlast, hsp, hdsp, hstep⟩ :=
    exists_nested_internallySpanned_sequence (by omega : 2 ≤ q) hA
  have hlen2 : 2 ≤ cs.length := by
    by_contra! hlt
    have hlen1 : cs.length = 1 := by have := List.length_pos_of_ne_nil hne; omega
    have h0 : cs[0].dim = 0 := by simpa [List.head_eq_getElem_zero] using hhead hne
    have hl : cs[0] = ⊤ := by simpa [List.getLast_eq_getElem, hlen1] using hlast hne
    rw [hl, HammingSubcube.dim_top, Fintype.card_fin] at h0; omega
  let j₂ := cs.length - 2
  obtain ⟨hlt₂, hsup₂, hdist₂, hdim_d₂, _⟩ := hstep j₂ (by omega)
  let c₂ := cs[j₂]; let d₂ := ds[j₂]
  have hc₂_top : cs[j₂ + 1] = ⊤ := by
    simpa [j₂, show j₂ + 1 = cs.length - 1 by omega, List.getLast_eq_getElem] using hlast hne
  have htop₂ : c₂ ⊔ d₂ = ⊤ := hc₂_top ▸ hsup₂.symm
  have hc₂_lt : c₂.dim < n := by
    have h := dim_lt_of_lt (hc₂_top ▸ hlt₂)
    simpa [c₂, HammingSubcube.dim_top, Fintype.card_fin] using h
  have hc₂_sp := hsp c₂ (List.getElem_mem (by omega))
  have hd₂_sp := hdsp d₂ (List.getElem_mem (by omega))
  by_cases hc₂_le : c₂.dim ≤ n - 2
  · exact (case_one_bound hq hc₂_sp hd₂_sp htop₂ hdist₂ hdim_d₂ hc₂_le).trans (le_max_left _ _)
  · have hc₂_dim : c₂.dim = n - 1 := by omega
    have hlen3 : 3 ≤ cs.length := by
      by_contra! hlt; have hlen2' : cs.length = 2 := by omega
      have h0 : cs[0].dim = 0 := by simpa [List.head_eq_getElem_zero] using hhead hne
      have hc2_eq0 : c₂ = cs[0] := by simp [c₂, j₂, hlen2']
      rw [← hc2_eq0, hc₂_dim] at h0; omega
    let j₁ := cs.length - 3
    obtain ⟨hlt₁, hsup₁, hdist₁, hdim_d₁, _⟩ := hstep j₁ (by omega)
    let c₁ := cs[j₁]; let d₁ := ds[j₁]
    have hc₁_eq : cs[j₁ + 1] = c₂ := by
      simp [c₂, j₁, j₂, show cs.length - 3 + 1 = cs.length - 2 by omega]
    have hc₁_lt : c₁.dim < n - 1 := hc₂_dim ▸ dim_lt_of_lt (hc₁_eq ▸ hlt₁)
    by_cases hc₁_eq_dim : c₁.dim = n - 2
    · exact (case_two_bound hn hq hA hmin (hsp c₁ (List.getElem_mem (by omega)))
        (hdsp d₁ (List.getElem_mem (by omega))) (hc₁_eq ▸ hlt₁) (hc₁_eq ▸ hsup₁) hc₁_eq_dim
        hc₂_dim htop₂ hd₂_sp).trans (le_max_left _ _)
    · exact (hsmall hA c₁ d₁ c₂ (hsp c₁ (List.getElem_mem (by omega)))
        (hdsp d₁ (List.getElem_mem (by omega))) (hc₁_eq ▸ hsup₁) hc₂_dim (by omega)
        hdim_d₁ hdist₁).trans (le_max_right _ _)

/-- Upper bound recurrence for `q = 3` and `3 ≤ n` (`main.tex:767--909`):
`M_3(n) ≤ max (M_3(n - 2) + n + 1) (M_3(n - 3) + 2 * n - 1)`. -/
theorem maxNeighborPercolationTime_upper_three {n : ℕ} (hn : 3 ≤ n) :
    (uniformHammingGraph n 3).maxNeighborPercolationTime 2 ≤
      max ((uniformHammingGraph (n - 2) 3).maxNeighborPercolationTime 2 + n + 1)
        ((uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2 + 2 * n - 1) := by
  refine upper_recurrence_dispatch hn (by decide) fun hA c₁ d₁ _ hc₁_sp hd₁_sp hsup₁ hc₂_dim
      hc₁_le hdim_d₁ hdist₁ ↦ ?_
  by_cases hdist1_le : c₁.subcubeDist d₁ ≤ 1
  · exact case_three_bound hn (by decide) hA hc₁_sp hd₁_sp hsup₁ hc₂_dim hc₁_le hdim_d₁ hdist1_le
  · exact case_four_five_three_bound hn hA hc₁_sp hd₁_sp hsup₁ hc₂_dim hc₁_le hdim_d₁ (by omega)

/-- General upper bound recurrence for `3 ≤ q` and `3 ≤ n` (`main.tex:767--843`):
`M_q(n) ≤ max (M_q(n - 2) + n + 1) (M_q(n - 3) + 2 * n)`. -/
theorem maxNeighborPercolationTime_upper_ge_four {n q : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ q) :
    (uniformHammingGraph n q).maxNeighborPercolationTime 2 ≤
      max ((uniformHammingGraph (n - 2) q).maxNeighborPercolationTime 2 + n + 1)
        ((uniformHammingGraph (n - 3) q).maxNeighborPercolationTime 2 + 2 * n) :=
  upper_recurrence_dispatch hn hq fun hA _ _ _ hc₁_sp hd₁_sp hsup₁ hc₂_dim hc₁_le hdim_d₁
      hdist₁ ↦
    case_four_five_general_bound hn hq hA hc₁_sp hd₁_sp hsup₁ hc₂_dim hc₁_le hdim_d₁ hdist₁

end MainUpperBounds

end

end Papers.arxiv_2503_00990
