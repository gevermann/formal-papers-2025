module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302, https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11302.Defs
public import Papers.arxiv_2511_11302.PathAssemblyHelpers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_11302.PathAssemblyCase1

/-!
# Cycle Gluing and `C₁` Covering Chains for the Non-Expander Case

Implements the path-extension chains and cycle-gluing step used in Theorem 4.1 of *Ore-type
condition for antidirected Hamilton cycles in
oriented graphs* (`arXiv:2511.11302`):

1. **Cycle gluing and induced degrees (`glue_altPath_orientedPath_to_antidirectedCycle`,
   `induce_outDegree_eq_outDegreeIn`, `induce_inDegree_eq_inDegreeIn`)**: glues an alternating path
   `P'` between `x, y ∈ C₁` with an oriented Hamilton path from `y` to `x` inside
   `C₀' = C₂ ∪ (C₁ \ V(P')) ∪ {x, y}` into an antidirected Hamilton cycle of `D`.
2. **Covering remaining `D₀` and `B₀` vertices (`extend_odd_altPath_covering_D_subset`,
   `extend_even_altPath_covering_B_subset`)**: extends alternating paths through `C₁` to absorb
   prescribed subsets of `D₀ \ V(P)` and `B₀ \ V(P)` using `exists_exactCover_altChain`.

## Main declarations

- `Papers.arxiv_2511_11302.glue_altPath_orientedPath_to_antidirectedCycle`
- `Papers.arxiv_2511_11302.induce_outDegree_eq_outDegreeIn`
- `Papers.arxiv_2511_11302.induce_inDegree_eq_inDegreeIn`
- `Papers.arxiv_2511_11302.extend_odd_altPath_covering_D_subset`
- `Papers.arxiv_2511_11302.extend_even_altPath_covering_B_subset`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 4 (`\label{THM:non-expander-case}`, lines 849–867):
    `glue_altPath_orientedPath_to_antidirectedCycle`,
    `extend_odd_altPath_covering_D_subset`, `extend_even_altPath_covering_B_subset`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2511_11302

section CycleGluingAndInduce

private lemma zmod_add_one_val_of_lt {n : ℕ} [NeZero n] {i : ZMod n} (hi : i.val + 1 < n) :
    (i + 1).val = i.val + 1 := by
  have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [h1, ZMod.val_natCast_of_lt hi]

private lemma zmod_add_one_eq_zero_of_eq {n : ℕ} [NeZero n] {i : ZMod n} (hi : i.val + 1 = n) :
    i + 1 = 0 := by
  have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [h1, hi, ZMod.natCast_self]

private lemma zmod_eq_of_val_eq {n : ℕ} [NeZero n] {i j : ZMod n} (h : i.val = j.val) :
    i = j := by
  rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, h]

/-- Glue an alternating path `P' : Fin (L + 1) → V` (`1 ≤ L`) from `x` to `y` (`x ≠ y`) with an
oriented Hamilton path from `y` to `x` inside `S : Finset V` (sharing only `{x, y}` with
`V(P')` and covering `V`) into an antidirected Hamilton cycle of `D`. -/
theorem glue_altPath_orientedPath_to_antidirectedCycle {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (heven : Even (Fintype.card V)) {L : ℕ} (hL : 1 ≤ L)
    {P' : Fin (L + 1) → V} (hP' : IsAltPath D L P')
    {S : Finset V} (hx : P' 0 ∈ S) (hy : P' (Fin.last L) ∈ S)
    (hxy : P' 0 ≠ P' (Fin.last L))
    (hcov : univ.image P' ∪ S = univ)
    (hinter : univ.image P' ∩ S = {P' 0, P' (Fin.last L)})
    (hpath : (D.induce (S : Set V)).ContainsOrientedPathFromTo
      (fun j : Fin (#S - 1) ↦ decide (Even (L + j.val)))
      ⟨P' (Fin.last L), hy⟩ ⟨P' 0, hx⟩) :
    HasAntiDirectedHamiltonCycle D := by
  let n : ℕ := Fintype.card V
  have hS_ge2 : 2 ≤ #S := by
    have hsub : ({P' 0, P' (Fin.last L)} : Finset V) ⊆ S := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc := card_le_card hsub
    rwa [card_pair hxy] at hc
  have hn_eq : n = L + (#S - 1) := by
    have h1 := card_union_add_card_inter (univ.image P') S
    rw [hcov, card_univ, hinter, card_pair hxy,
      card_image_of_injective univ hP'.injective, card_univ, Fintype.card_fin] at h1
    dsimp [n]
    omega
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨fS, hfS0, hfSlast⟩ := hpath
  have hS_card_eq : Fintype.card S = #S - 1 + 1 := by rw [Fintype.card_coe]; omega
  let P'' : Fin ((#S - 1) + 1) → V := fun j ↦ (fS j).1
  have hP''_inj : Injective P'' := fun a b h ↦ fS.injective (Subtype.ext h)
  have hP''_0 : P'' 0 = P' (Fin.last L) := congrArg Subtype.val hfS0
  have hP''_last : P'' (Fin.last (#S - 1)) = P' 0 := congrArg Subtype.val hfSlast
  have hP''_img : univ.image P'' = S := by
    refine eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · rcases mem_image.mp hz with ⟨j, _, rfl⟩
      exact (fS j).2
    · rw [card_image_of_injective univ hP''_inj, card_univ, Fintype.card_fin]
      omega
  let dirs'' : Fin (#S - 1) → Bool := fun j ↦ decide (Even (L + j.val))
  let g : ZMod n → V := fun i ↦
    if hi : i.val ≤ L then P' ⟨i.val, Nat.lt_succ_of_le hi⟩
    else P'' ⟨i.val - L, by have := ZMod.val_lt i; omega⟩
  have hg_of_le : ∀ (i : ZMod n) (hi : i.val ≤ L),
      g i = P' ⟨i.val, Nat.lt_succ_of_le hi⟩ := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]
  have hg_of_ge : ∀ (i : ZMod n) (hi : L ≤ i.val),
      g i = P'' ⟨i.val - L, by have := ZMod.val_lt i; omega⟩ := by
    intro i hi
    by_cases heq : i.val = L
    · rw [hg_of_le i (le_of_eq heq)]
      have hidx1 : (⟨i.val, Nat.lt_succ_of_le (le_of_eq heq)⟩ : Fin (L + 1)) = Fin.last L := by
        ext; exact heq
      have hidx2 : (⟨i.val - L, by have := ZMod.val_lt i; omega⟩ : Fin ((#S - 1) + 1)) = 0 := by
        ext; simp [heq]
      rw [hidx1, hidx2, hP''_0]
    · have hnot : ¬ i.val ≤ L := by omega
      simp only [g, hnot, ↓reduceDIte]
  have hg_inj : Injective g := by
    intro i j hij
    by_cases hi : i.val ≤ L <;> by_cases hj : j.val ≤ L
    · rw [hg_of_le i hi, hg_of_le j hj] at hij
      have hval := congrArg Fin.val (hP'.injective hij)
      exact zmod_eq_of_val_eq hval
    · exfalso
      rw [hg_of_le i hi] at hij
      simp only [g, hj, ↓reduceDIte] at hij
      have hv_mem : P'' ⟨j.val - L, by have := ZMod.val_lt j; omega⟩ ∈ univ.image P' ∩ S := by
        refine mem_inter.mpr ⟨?_, (fS _).2⟩
        rw [← hij]; exact mem_image_of_mem P' (mem_univ _)
      rw [hinter, mem_insert, mem_singleton] at hv_mem
      have hne0 : (⟨j.val - L, by have := ZMod.val_lt j; omega⟩ : Fin ((#S - 1) + 1)) ≠ 0 := by
        intro heq; have hval := congrArg Fin.val heq; simp at hval; omega
      have hnel : (⟨j.val - L, by have := ZMod.val_lt j; omega⟩ : Fin ((#S - 1) + 1)) ≠
          Fin.last (#S - 1) := by
        intro heq; have hval := congrArg Fin.val heq; have hlt := ZMod.val_lt j; simp at hval; omega
      rcases hv_mem with h0 | hl
      · exact hnel (hP''_inj (h0.trans hP''_last.symm))
      · exact hne0 (hP''_inj (hl.trans hP''_0.symm))
    · exfalso
      rw [hg_of_le j hj] at hij
      simp only [g, hi, ↓reduceDIte] at hij
      have hv_mem : P'' ⟨i.val - L, by have := ZMod.val_lt i; omega⟩ ∈ univ.image P' ∩ S := by
        refine mem_inter.mpr ⟨?_, (fS _).2⟩
        rw [hij]; exact mem_image_of_mem P' (mem_univ _)
      rw [hinter, mem_insert, mem_singleton] at hv_mem
      have hne0 : (⟨i.val - L, by have := ZMod.val_lt i; omega⟩ : Fin ((#S - 1) + 1)) ≠ 0 := by
        intro heq; have hval := congrArg Fin.val heq; simp at hval; omega
      have hnel : (⟨i.val - L, by have := ZMod.val_lt i; omega⟩ : Fin ((#S - 1) + 1)) ≠
          Fin.last (#S - 1) := by
        intro heq; have hval := congrArg Fin.val heq; have hlt := ZMod.val_lt i; simp at hval; omega
      rcases hv_mem with h0 | hl
      · exact hnel (hP''_inj (h0.trans hP''_last.symm))
      · exact hne0 (hP''_inj (hl.trans hP''_0.symm))
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (hP''_inj hij)
      dsimp at hval
      exact zmod_eq_of_val_eq (by omega)
  refine ⟨alternatingCycleDirs n, isAntiDirected_orientedCycle_alternating hn_pos heven,
    ⟨⟨⟨g, fun {i j} hij ↦ ?_⟩, hg_inj⟩⟩⟩
  rw [Digraph.orientedCycle_adj] at hij
  rcases hij with ⟨rfl, hdi⟩ | ⟨rfl, hdj⟩
  · have hi_ev : Even i.val := of_decide_eq_true hdi
    have hi_not_last : i.val + 1 < n := by
      have hilt := ZMod.val_lt i
      by_contra hge
      have heq : i.val = n - 1 := by omega
      rcases heven with ⟨m, hm⟩
      rcases hi_ev with ⟨r, hr⟩
      omega
    have hs_val : (i + 1).val = i.val + 1 := zmod_add_one_val_of_lt hi_not_last
    by_cases hiL : i.val < L
    · rw [hg_of_le i (by omega), hg_of_le (i + 1) (by omega)]
      have hstep := hP'.step_adj ⟨i.val, hiL⟩
      simp only [hi_ev, ↓reduceIte] at hstep
      have h1 : (⟨i.val, hiL⟩ : Fin L).castSucc = ⟨i.val, Nat.lt_succ_of_le (by omega)⟩ :=
        Fin.ext rfl
      have h2 : (⟨i.val, hiL⟩ : Fin L).succ = ⟨(i + 1).val, Nat.lt_succ_of_le (by omega)⟩ := by
        ext; simp [hs_val]
      rwa [h1, h2] at hstep
    · have hi_ge : L ≤ i.val := by omega
      have hj_ge : L ≤ (i + 1).val := by omega
      rw [hg_of_ge i hi_ge, hg_of_ge (i + 1) hj_ge]
      have hadjP : (Digraph.orientedPath (#S - 1) dirs'').Adj
          ⟨i.val - L, by omega⟩ ⟨(i + 1).val - L, by omega⟩ := by
        rw [Digraph.orientedPath_adj]
        refine Or.inl ⟨by dsimp only; omega, by simp [hs_val]; omega, ?_⟩
        simp only [dirs'', decide_eq_true_eq]
        have heq : L + (i.val - L) = i.val := by omega
        rwa [heq]
      exact Digraph.induce_adj.mp (fS.map_adj hadjP)
  · have hj_odd : ¬ Even j.val := of_decide_eq_false hdj
    by_cases hj_last : j.val + 1 = n
    · have hj_zero : j + 1 = 0 := zmod_add_one_eq_zero_of_eq hj_last
      have hj_ge : L ≤ j.val := by omega
      rw [hj_zero, hg_of_le 0 (by rw [ZMod.val_zero]; exact Nat.zero_le L), hg_of_ge j hj_ge]
      have hzero_val : (0 : ZMod n).val = 0 := ZMod.val_zero
      have hidx0 : (⟨(0 : ZMod n).val, Nat.lt_succ_of_le (by omega)⟩ : Fin (L + 1)) = 0 := by
        ext; exact hzero_val
      rw [hidx0, ← hP''_last]
      have hadjP : (Digraph.orientedPath (#S - 1) dirs'').Adj
          (Fin.last (#S - 1)) ⟨j.val - L, by omega⟩ := by
        rw [Digraph.orientedPath_adj]
        refine Or.inr ⟨by dsimp only; omega, by simp; omega, ?_⟩
        simp only [dirs'', decide_eq_false_iff_not]
        have heq : L + (j.val - L) = j.val := by omega
        rwa [heq]
      exact Digraph.induce_adj.mp (fS.map_adj hadjP)
    · have hj_lt : j.val + 1 < n := by have := ZMod.val_lt j; omega
      have hs_val : (j + 1).val = j.val + 1 := zmod_add_one_val_of_lt hj_lt
      by_cases hjL : j.val < L
      · rw [hg_of_le (j + 1) (by omega), hg_of_le j (by omega)]
        have hstep := hP'.step_adj ⟨j.val, hjL⟩
        simp only [hj_odd, ↓reduceIte] at hstep
        have h1 : (⟨j.val, hjL⟩ : Fin L).castSucc = ⟨j.val, Nat.lt_succ_of_le (by omega)⟩ :=
          Fin.ext rfl
        have h2 : (⟨j.val, hjL⟩ : Fin L).succ = ⟨(j + 1).val, Nat.lt_succ_of_le (by omega)⟩ := by
          ext; simp [hs_val]
        rwa [h1, h2] at hstep
      · have hj_ge : L ≤ j.val := by omega
        have hjs_ge : L ≤ (j + 1).val := by omega
        rw [hg_of_ge (j + 1) hjs_ge, hg_of_ge j hj_ge]
        have hadjP : (Digraph.orientedPath (#S - 1) dirs'').Adj
            ⟨(j + 1).val - L, by omega⟩ ⟨j.val - L, by omega⟩ := by
          rw [Digraph.orientedPath_adj]
          refine Or.inr ⟨by dsimp only; omega, by simp [hs_val]; omega, ?_⟩
          simp only [dirs'', decide_eq_false_iff_not]
          have heq : L + (j.val - L) = j.val := by omega
          rwa [heq]
        exact Digraph.induce_adj.mp (fS.map_adj hadjP)

/-- Out-degree in `D.induce S` equals `outDegreeIn D v.1 S`. -/
theorem induce_outDegree_eq_outDegreeIn {V : Type*}
    (D : Digraph V) (S : Finset V) (v : S) :
    (D.induce (S : Set V)).outDegree v = outDegreeIn D v.1 S := by
  classical
  rw [Digraph.outDegree_eq_card_filter, outDegreeIn_def]
  refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, Digraph.induce_adj] at hw
    exact mem_outNeighborsIn_iff.mpr ⟨w.2, hw⟩
  · intro w hw
    rw [mem_outNeighborsIn_iff] at hw
    exact ⟨⟨w, hw.1⟩, mem_filter.mpr ⟨mem_univ _, Digraph.induce_adj.mpr hw.2⟩, rfl⟩

/-- In-degree in `D.induce S` equals `inDegreeIn D v.1 S`. -/
theorem induce_inDegree_eq_inDegreeIn {V : Type*}
    (D : Digraph V) (S : Finset V) (v : S) :
    (D.induce (S : Set V)).inDegree v = inDegreeIn D v.1 S := by
  rw [← Digraph.outDegree_reverse, Digraph.reverse_induce, induce_outDegree_eq_outDegreeIn,
    outDegreeIn_reverse]

end CycleGluingAndInduce

section CoveringChainsInC1

/-- Extend an odd-length alternating path ending in `D₀` through `C₁` to cover `R_sub ⊆ D₀` while
avoiding `Forbidden ⊆ C₁`, using `#R_sub` vertices of `C₁`. -/
theorem extend_odd_altPath_covering_D_subset {V : Type*} [DecidableEq V]
    {D : Digraph V} {D₀ C₁ Forbidden R_sub : Finset V}
    (hCD : Disjoint C₁ D₀) (hRD : R_sub ⊆ D₀) (hForb : Forbidden ⊆ C₁)
    {k_i : ℕ} {P_init : Fin (k_i + 1) → V}
    (hP_i : IsAltPath D k_i P_init) (hk_i : Odd k_i)
    (hPi_end : P_init (Fin.last k_i) ∈ D₀)
    (hdisj_R : Disjoint R_sub (univ.image P_init))
    (hdisj_F : Disjoint Forbidden (univ.image P_init))
    (hpair : ∀ d₁ ∈ R_sub ∪ {P_init (Fin.last k_i)},
      ∀ d₂ ∈ R_sub ∪ {P_init (Fin.last k_i)},
      #R_sub + #(univ.image P_init ∩ C₁) + #Forbidden + 2 ≤
        #(inNeighborsIn D d₁ C₁ ∩ inNeighborsIn D d₂ C₁)) :
    ∃ (k' : ℕ) (P' : Fin (k' + 1) → V),
      Odd k' ∧ IsAltPath D k' P' ∧ P' 0 = P_init 0 ∧ P' (Fin.last k') ∈ D₀ ∧
      P' (Fin.last k') ∈ R_sub ∪ {P_init (Fin.last k_i)} ∧
      univ.image P_init ∪ R_sub ⊆ univ.image P' ∧
      univ.image P' ⊆ univ.image P_init ∪ R_sub ∪ C₁ ∧
      Disjoint Forbidden (univ.image P') ∧
      #(univ.image P' ∩ C₁) = #(univ.image P_init ∩ C₁) + #R_sub := by
  have hPi_end_mem : P_init (Fin.last k_i) ∈ R_sub ∪ {P_init (Fin.last k_i)} :=
    mem_union_right _ (mem_singleton_self _)
  by_cases hR0 : R_sub = ∅
  · subst hR0
    refine ⟨k_i, P_init, hk_i, hP_i, rfl, hPi_end, hPi_end_mem, ?_, ?_, hdisj_F, by simp⟩
    · simp
    · exact subset_union_left.trans subset_union_left
  by_cases hR1 : #R_sub = 1
  · obtain ⟨d, rfl⟩ := card_eq_one.mp hR1
    have hdD : d ∈ D₀ := hRD (mem_singleton_self d)
    have hd_mem : d ∈ ({d} : Finset V) ∪ {P_init (Fin.last k_i)} :=
      mem_union_left _ (mem_singleton_self d)
    have hd_not_Pi : d ∉ univ.image P_init :=
      disjoint_left.mp hdisj_R (mem_singleton_self d)
    let U₁ := (univ.image P_init ∩ C₁) ∪ Forbidden
    have hU₁_card : #U₁ ≤ #(univ.image P_init ∩ C₁) + #Forbidden := card_union_le _ _
    have hc_ne : ((inNeighborsIn D (P_init (Fin.last k_i)) C₁ ∩
        inNeighborsIn D d C₁) \ U₁).Nonempty := by
      rw [← card_pos]
      have h1 := card_le_card_sdiff_add_card
        (s := inNeighborsIn D (P_init (Fin.last k_i)) C₁ ∩ inNeighborsIn D d C₁) (t := U₁)
      have h2 := hpair (P_init (Fin.last k_i)) hPi_end_mem d hd_mem
      rw [card_singleton] at h2
      omega
    obtain ⟨c, hc⟩ := hc_ne
    rw [mem_sdiff, mem_inter, mem_inNeighborsIn_iff, mem_inNeighborsIn_iff] at hc
    obtain ⟨⟨⟨hcC₁, hc_end⟩, ⟨_, hc_d⟩⟩, hc_not_U₁⟩ := hc
    have hc_not_Pi : c ∉ univ.image P_init := fun hm ↦
      hc_not_U₁ (mem_union_left _ (mem_inter.mpr ⟨hm, hcC₁⟩))
    have hc_not_F : c ∉ Forbidden := fun hm ↦ hc_not_U₁ (mem_union_right _ hm)
    have hcd : c ≠ d := fun h ↦ disjoint_left.mp hCD hcC₁ (h ▸ hdD)
    have hP1 : IsAltPath D (k_i + 1) (appendVertex P_init c) :=
      hP_i.append_in_of_odd hk_i
        (fun j h ↦ hc_not_Pi (h ▸ mem_image_of_mem P_init (mem_univ j))) hc_end
    have hP2 : IsAltPath D (k_i + 2) (appendVertex (appendVertex P_init c) d) :=
      hP1.append_out_of_even hk_i.add_one
        (fun j h ↦ by
          have hm : appendVertex P_init c j ∈ univ.image (appendVertex P_init c) :=
            mem_image_of_mem _ (mem_univ j)
          rw [image_appendVertex, mem_insert] at hm
          rcases hm with heq | hm'
          · exact hcd (heq.symm.trans h)
          · exact hd_not_Pi (h ▸ hm'))
        (by simpa using hc_d)
    have himg : univ.image (appendVertex (appendVertex P_init c) d) =
        insert d (insert c (univ.image P_init)) := by
      rw [image_appendVertex, image_appendVertex]
    have hc_inter : univ.image (appendVertex (appendVertex P_init c) d) ∩ C₁ =
        insert c (univ.image P_init ∩ C₁) := by
      rw [himg]
      ext z
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | rfl | hz, hzC⟩
        · exact False.elim (disjoint_left.mp hCD hzC hdD)
        · exact Or.inl rfl
        · exact Or.inr ⟨hz, hzC⟩
      · rintro (rfl | ⟨hz, hzC⟩)
        · exact ⟨Or.inr (Or.inl rfl), hcC₁⟩
        · exact ⟨Or.inr (Or.inr hz), hzC⟩
    refine ⟨k_i + 2, appendVertex (appendVertex P_init c) d, hk_i.add_one.add_one, hP2,
      by simp, by simp [hdD], by simp, ?_, ?_, ?_, ?_⟩
    · rw [himg]
      intro z hz
      simp only [mem_union, mem_singleton] at hz
      rcases hz with hz | rfl
      · exact mem_insert_of_mem (mem_insert_of_mem hz)
      · exact mem_insert_self _ _
    · rw [himg]
      intro z hz
      simp only [mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact mem_union_left _ (mem_union_right _ (mem_singleton_self z))
      · exact mem_union_right _ hcC₁
      · exact mem_union_left _ (mem_union_left _ hz)
    · rw [himg, disjoint_insert_right, disjoint_insert_right]
      exact ⟨fun h ↦ disjoint_left.mp hCD (hForb h) hdD, hc_not_F, hdisj_F⟩
    · rw [hc_inter, card_insert_of_notMem (fun h ↦ hc_not_Pi (mem_inter.mp h).1), card_singleton]
  · have hR_ge2 : 2 ≤ #R_sub := by
      have hpos : 0 < #R_sub := card_pos.mpr (nonempty_iff_ne_empty.mpr hR0)
      omega
    let Used₀ := univ.image P_init ∪ Forbidden
    have hUsed₀_disj : Disjoint Used₀ R_sub :=
      disjoint_union_left.mpr ⟨hdisj_R.symm,
        disjoint_of_subset_left hForb (disjoint_of_subset_right hRD hCD)⟩
    have hUsed₀_inter : #(Used₀ ∩ C₁) ≤ #(univ.image P_init ∩ C₁) + #Forbidden := by
      have hsub : Used₀ ∩ C₁ ⊆ (univ.image P_init ∩ C₁) ∪ Forbidden := by
        intro z hz
        rw [mem_inter] at hz
        rcases mem_union.mp hz.1 with h1 | h2
        · exact mem_union_left _ (mem_inter.mpr ⟨h1, hz.2⟩)
        · exact mem_union_right _ h2
      exact (card_le_card hsub).trans (card_union_le _ _)
    obtain ⟨k_Q, Q, hk_Q_ev, _, hk_Q_eq, hQ, hQ0, hQlast, hQ_cov, hQ_sub, hQ_disj⟩ :=
      exists_exactCover_altChain (D := D.reverse) hCD.symm hRD hUsed₀_disj hR_ge2
        (fun x₁ hx₁ x₂ hx₂ ↦ by
          have hx₁' : x₁ ∈ R_sub ∪ {P_init (Fin.last k_i)} := mem_union_left _ hx₁
          have hx₂' : x₂ ∈ R_sub ∪ {P_init (Fin.last k_i)} := mem_union_left _ hx₂
          have h1 := hpair x₁ hx₁' x₂ hx₂'
          have hrev : ∀ x, outNeighborsIn D.reverse x C₁ = inNeighborsIn D x C₁ := fun x ↦
            outNeighborsIn_reverse D x C₁
          rw [hrev, hrev]
          omega)
    have hQ_inter_card : #(univ.image Q ∩ C₁) = #R_sub - 1 := by
      have hsplit : univ.image Q = R_sub ∪ (univ.image Q ∩ C₁) := by
        ext z
        simp only [mem_union, mem_inter]
        constructor
        · intro hz
          rcases mem_union.mp (hQ_sub hz) with hzR | hzC
          · exact Or.inl hzR
          · exact Or.inr ⟨hz, hzC⟩
        · rintro (hzR | ⟨hz, _⟩)
          · exact hQ_cov hzR
          · exact hz
      have hd_RC : Disjoint R_sub (univ.image Q ∩ C₁) :=
        disjoint_of_subset_right inter_subset_right (disjoint_of_subset_left hRD hCD.symm)
      have hc_Q : #(univ.image Q) = 2 * #R_sub - 1 := by
        rw [card_image_of_injective univ hQ.injective, card_univ, Fintype.card_fin, hk_Q_eq]
        omega
      rw [hsplit, card_union_of_disjoint hd_RC] at hc_Q
      omega
    have hQ0_mem : Q 0 ∈ R_sub ∪ {P_init (Fin.last k_i)} := mem_union_left _ hQ0
    let U₂ := (univ.image P_init ∩ C₁) ∪ Forbidden ∪ (univ.image Q ∩ C₁)
    have hc_ne : ((inNeighborsIn D (P_init (Fin.last k_i)) C₁ ∩
        inNeighborsIn D (Q 0) C₁) \ U₂).Nonempty := by
      rw [← card_pos]
      have h1 := card_le_card_sdiff_add_card
        (s := inNeighborsIn D (P_init (Fin.last k_i)) C₁ ∩ inNeighborsIn D (Q 0) C₁) (t := U₂)
      have hu1 : #U₂ ≤ #((univ.image P_init ∩ C₁) ∪ Forbidden) + #(univ.image Q ∩ C₁) :=
        card_union_le _ _
      have hu2 := card_union_le (univ.image P_init ∩ C₁) Forbidden
      have h2 := hpair (P_init (Fin.last k_i)) hPi_end_mem (Q 0) hQ0_mem
      omega
    obtain ⟨c, hc⟩ := hc_ne
    rw [mem_sdiff, mem_inter, mem_inNeighborsIn_iff, mem_inNeighborsIn_iff] at hc
    obtain ⟨⟨⟨hcC₁, hc_end⟩, ⟨_, hc_Q0⟩⟩, hc_not_U₂⟩ := hc
    have hc_not_Pi : c ∉ univ.image P_init := fun hm ↦
      hc_not_U₂ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hm, hcC₁⟩)))
    have hc_not_F : c ∉ Forbidden := fun hm ↦
      hc_not_U₂ (mem_union_left _ (mem_union_right _ hm))
    have hc_not_Q : c ∉ univ.image Q := fun hm ↦
      hc_not_U₂ (mem_union_right _ (mem_inter.mpr ⟨hm, hcC₁⟩))
    have hP1 : IsAltPath D (k_i + 1) (appendVertex P_init c) :=
      hP_i.append_in_of_odd hk_i
        (fun j h ↦ hc_not_Pi (h ▸ mem_image_of_mem P_init (mem_univ j))) hc_end
    have hQ_disj_Pi : Disjoint (univ.image P_init) (univ.image Q) :=
      disjoint_of_subset_left subset_union_left hQ_disj.symm
    have hP1_disj_Q : Disjoint (univ.image (appendVertex P_init c)) (univ.image Q) := by
      rw [image_appendVertex, disjoint_insert_left]
      exact ⟨hc_not_Q, hQ_disj_Pi⟩
    have hjoin : IsAltPath D ((k_i + 1) + k_Q + 1)
        (joinAltPaths (appendVertex P_init c) Q) := by
      simpa using IsAltPath.join_even_with_dual (D := D.reverse) hk_i.add_one
        (by simpa using hP1) hQ hP1_disj_Q (by simpa using hc_Q0)
    have hodd_len : Odd ((k_i + 1) + k_Q + 1) := by
      obtain ⟨a, ha⟩ := hk_i
      obtain ⟨b, hb⟩ := hk_Q_ev
      exact ⟨a + b + 1, by omega⟩
    have himg : univ.image (joinAltPaths (appendVertex P_init c) Q) =
        insert c (univ.image P_init) ∪ univ.image Q := by
      rw [image_joinAltPaths, image_appendVertex]
    have hc_inter : univ.image (joinAltPaths (appendVertex P_init c) Q) ∩ C₁ =
        insert c ((univ.image P_init ∩ C₁) ∪ (univ.image Q ∩ C₁)) := by
      rw [himg]
      ext z
      simp only [mem_inter, mem_union, mem_insert]
      constructor
      · rintro ⟨(rfl | hzP) | hzQ, hzC⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hzP, hzC⟩)
        · exact Or.inr (Or.inr ⟨hzQ, hzC⟩)
      · rintro (rfl | ⟨hzP, hzC⟩ | ⟨hzQ, hzC⟩)
        · exact ⟨Or.inl (Or.inl rfl), hcC₁⟩
        · exact ⟨Or.inl (Or.inr hzP), hzC⟩
        · exact ⟨Or.inr hzQ, hzC⟩
    have hdisj_PQ_inter : Disjoint (univ.image P_init ∩ C₁) (univ.image Q ∩ C₁) :=
      hQ_disj_Pi.mono inter_subset_left inter_subset_left
    have hc_not_PQ_inter : c ∉ (univ.image P_init ∩ C₁) ∪ (univ.image Q ∩ C₁) := by
      simp only [mem_union, mem_inter, not_or, not_and]
      exact ⟨fun h _ ↦ hc_not_Pi h, fun h _ ↦ hc_not_Q h⟩
    refine ⟨(k_i + 1) + k_Q + 1, joinAltPaths (appendVertex P_init c) Q, hodd_len, hjoin,
      by simp, by rw [joinAltPaths_last]; exact hRD hQlast,
      by rw [joinAltPaths_last]; exact mem_union_left _ hQlast, ?_, ?_, ?_, ?_⟩
    · rw [himg]
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact mem_union_left _ (mem_insert_of_mem hz)
      · exact mem_union_right _ (hQ_cov hz)
    · rw [himg]
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · rcases mem_insert.mp hz with rfl | hz'
        · exact mem_union_right _ hcC₁
        · exact mem_union_left _ (mem_union_left _ hz')
      · rcases mem_union.mp (hQ_sub hz) with hzR | hzC
        · exact mem_union_left _ (mem_union_right _ hzR)
        · exact mem_union_right _ hzC
    · rw [himg, disjoint_union_right, disjoint_insert_right]
      have hF_disj_Q : Disjoint Forbidden (univ.image Q) :=
        disjoint_of_subset_left subset_union_right hQ_disj.symm
      exact ⟨⟨hc_not_F, hdisj_F⟩, hF_disj_Q⟩
    · rw [hc_inter, card_insert_of_notMem hc_not_PQ_inter,
        card_union_of_disjoint hdisj_PQ_inter, hQ_inter_card]
      omega

/-- Extend an even-length alternating path ending in `B₀` through `C₁` to cover `R_sub ⊆ B₀`
using `#R_sub` vertices of `C₁`. -/
theorem extend_even_altPath_covering_B_subset {V : Type*} [DecidableEq V]
    {D : Digraph V} {B₀ C₁ R_sub : Finset V}
    (hCB : Disjoint C₁ B₀) (hRB : R_sub ⊆ B₀)
    {k_i : ℕ} {P_init : Fin (k_i + 1) → V}
    (hP_i : IsAltPath D k_i P_init) (hk_i : Even k_i)
    (hPi_end : P_init (Fin.last k_i) ∈ B₀)
    (hdisj_R : Disjoint R_sub (univ.image P_init))
    (hpair : ∀ b₁ ∈ R_sub ∪ {P_init (Fin.last k_i)},
      ∀ b₂ ∈ R_sub ∪ {P_init (Fin.last k_i)},
      #R_sub + #(univ.image P_init ∩ C₁) + 2 ≤
        #(outNeighborsIn D b₁ C₁ ∩ outNeighborsIn D b₂ C₁)) :
    ∃ (k' : ℕ) (P' : Fin (k' + 1) → V),
      Even k' ∧ IsAltPath D k' P' ∧ P' 0 = P_init 0 ∧ P' (Fin.last k') ∈ B₀ ∧
      P' (Fin.last k') ∈ R_sub ∪ {P_init (Fin.last k_i)} ∧
      univ.image P_init ∪ R_sub ⊆ univ.image P' ∧
      univ.image P' ⊆ univ.image P_init ∪ R_sub ∪ C₁ ∧
      #(univ.image P' ∩ C₁) = #(univ.image P_init ∩ C₁) + #R_sub := by
  have hPi_end_mem : P_init (Fin.last k_i) ∈ R_sub ∪ {P_init (Fin.last k_i)} :=
    mem_union_right _ (mem_singleton_self _)
  by_cases hR0 : R_sub = ∅
  · subst hR0
    refine ⟨k_i, P_init, hk_i, hP_i, rfl, hPi_end, hPi_end_mem, by simp,
      subset_union_left.trans subset_union_left, by simp⟩
  by_cases hR1 : #R_sub = 1
  · obtain ⟨b, rfl⟩ := card_eq_one.mp hR1
    have hbB : b ∈ B₀ := hRB (mem_singleton_self b)
    have hb_mem : b ∈ ({b} : Finset V) ∪ {P_init (Fin.last k_i)} :=
      mem_union_left _ (mem_singleton_self b)
    have hb_not_Pi : b ∉ univ.image P_init :=
      disjoint_left.mp hdisj_R (mem_singleton_self b)
    let U₁ := univ.image P_init ∩ C₁
    have hc_ne : ((outNeighborsIn D (P_init (Fin.last k_i)) C₁ ∩
        outNeighborsIn D b C₁) \ U₁).Nonempty := by
      rw [← card_pos]
      have h1 := card_le_card_sdiff_add_card
        (s := outNeighborsIn D (P_init (Fin.last k_i)) C₁ ∩ outNeighborsIn D b C₁) (t := U₁)
      have hU₁ : #U₁ = #(univ.image P_init ∩ C₁) := rfl
      have h2 := hpair (P_init (Fin.last k_i)) hPi_end_mem b hb_mem
      rw [card_singleton] at h2
      omega
    obtain ⟨c, hc⟩ := hc_ne
    rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hc
    obtain ⟨⟨⟨hcC₁, h_end_c⟩, ⟨_, h_b_c⟩⟩, hc_not_U₁⟩ := hc
    have hc_not_Pi : c ∉ univ.image P_init := fun hm ↦
      hc_not_U₁ (mem_inter.mpr ⟨hm, hcC₁⟩)
    have hcb : c ≠ b := fun h ↦ disjoint_left.mp hCB hcC₁ (h ▸ hbB)
    have hP1 : IsAltPath D (k_i + 1) (appendVertex P_init c) :=
      hP_i.append_out_of_even hk_i
        (fun j h ↦ hc_not_Pi (h ▸ mem_image_of_mem P_init (mem_univ j))) h_end_c
    have hP2 : IsAltPath D (k_i + 2) (appendVertex (appendVertex P_init c) b) :=
      hP1.append_in_of_odd hk_i.add_one
        (fun j h ↦ by
          have hm : appendVertex P_init c j ∈ univ.image (appendVertex P_init c) :=
            mem_image_of_mem _ (mem_univ j)
          rw [image_appendVertex, mem_insert] at hm
          rcases hm with heq | hm'
          · exact hcb (heq.symm.trans h)
          · exact hb_not_Pi (h ▸ hm'))
        (by simpa using h_b_c)
    have himg : univ.image (appendVertex (appendVertex P_init c) b) =
        insert b (insert c (univ.image P_init)) := by
      rw [image_appendVertex, image_appendVertex]
    have hc_inter : univ.image (appendVertex (appendVertex P_init c) b) ∩ C₁ =
        insert c (univ.image P_init ∩ C₁) := by
      rw [himg]
      ext z
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | rfl | hz, hzC⟩
        · exact False.elim (disjoint_left.mp hCB hzC hbB)
        · exact Or.inl rfl
        · exact Or.inr ⟨hz, hzC⟩
      · rintro (rfl | ⟨hz, hzC⟩)
        · exact ⟨Or.inr (Or.inl rfl), hcC₁⟩
        · exact ⟨Or.inr (Or.inr hz), hzC⟩
    refine ⟨k_i + 2, appendVertex (appendVertex P_init c) b, hk_i.add_one.add_one, hP2,
      by simp, by simp [hbB], by simp, ?_, ?_, ?_⟩
    · rw [himg]
      intro z hz
      simp only [mem_union, mem_singleton] at hz
      rcases hz with hz | rfl
      · exact mem_insert_of_mem (mem_insert_of_mem hz)
      · exact mem_insert_self _ _
    · rw [himg]
      intro z hz
      simp only [mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact mem_union_left _ (mem_union_right _ (mem_singleton_self z))
      · exact mem_union_right _ hcC₁
      · exact mem_union_left _ (mem_union_left _ hz)
    · rw [hc_inter, card_insert_of_notMem (fun h ↦ hc_not_Pi (mem_inter.mp h).1), card_singleton]
  · have hR_ge2 : 2 ≤ #R_sub := by
      have hpos : 0 < #R_sub := card_pos.mpr (nonempty_iff_ne_empty.mpr hR0)
      omega
    obtain ⟨k_Q, Q, hk_Q_ev, _, hk_Q_eq, hQ, hQ0, hQlast, hQ_cov, hQ_sub, hQ_disj⟩ :=
      exists_exactCover_altChain (D := D) hCB.symm hRB hdisj_R.symm hR_ge2
        (fun x₁ hx₁ x₂ hx₂ ↦ by
          have h1 := hpair x₁ (mem_union_left _ hx₁) x₂ (mem_union_left _ hx₂)
          omega)
    have hQ_inter_card : #(univ.image Q ∩ C₁) = #R_sub - 1 := by
      have hsplit : univ.image Q = R_sub ∪ (univ.image Q ∩ C₁) := by
        ext z
        simp only [mem_union, mem_inter]
        constructor
        · intro hz
          rcases mem_union.mp (hQ_sub hz) with hzR | hzC
          · exact Or.inl hzR
          · exact Or.inr ⟨hz, hzC⟩
        · rintro (hzR | ⟨hz, _⟩)
          · exact hQ_cov hzR
          · exact hz
      have hd_RC : Disjoint R_sub (univ.image Q ∩ C₁) :=
        disjoint_of_subset_right inter_subset_right (disjoint_of_subset_left hRB hCB.symm)
      have hc_Q : #(univ.image Q) = 2 * #R_sub - 1 := by
        rw [card_image_of_injective univ hQ.injective, card_univ, Fintype.card_fin, hk_Q_eq]
        omega
      rw [hsplit, card_union_of_disjoint hd_RC] at hc_Q
      omega
    have hQ0_mem : Q 0 ∈ R_sub ∪ {P_init (Fin.last k_i)} := mem_union_left _ hQ0
    let U₂ := (univ.image P_init ∩ C₁) ∪ (univ.image Q ∩ C₁)
    have hc_ne : ((outNeighborsIn D (P_init (Fin.last k_i)) C₁ ∩
        outNeighborsIn D (Q 0) C₁) \ U₂).Nonempty := by
      rw [← card_pos]
      have h1 := card_le_card_sdiff_add_card
        (s := outNeighborsIn D (P_init (Fin.last k_i)) C₁ ∩ outNeighborsIn D (Q 0) C₁) (t := U₂)
      have hu : #U₂ ≤ #(univ.image P_init ∩ C₁) + #(univ.image Q ∩ C₁) := card_union_le _ _
      have h2 := hpair (P_init (Fin.last k_i)) hPi_end_mem (Q 0) hQ0_mem
      omega
    obtain ⟨c, hc⟩ := hc_ne
    rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hc
    obtain ⟨⟨⟨hcC₁, h_end_c⟩, ⟨_, h_Q0_c⟩⟩, hc_not_U₂⟩ := hc
    have hc_not_Pi : c ∉ univ.image P_init := fun hm ↦
      hc_not_U₂ (mem_union_left _ (mem_inter.mpr ⟨hm, hcC₁⟩))
    have hc_not_Q : c ∉ univ.image Q := fun hm ↦
      hc_not_U₂ (mem_union_right _ (mem_inter.mpr ⟨hm, hcC₁⟩))
    have hjoin : IsAltPath D ((k_i + 1) + k_Q + 1) (joinViaOutNeighbor P_init Q c) :=
      hP_i.joinVia hk_i hQ hQ_disj.symm hc_not_Pi hc_not_Q h_end_c h_Q0_c
    have hev_len : Even ((k_i + 1) + k_Q + 1) := by
      obtain ⟨a, ha⟩ := hk_i
      obtain ⟨b, hb⟩ := hk_Q_ev
      exact ⟨a + b + 1, by omega⟩
    have himg : univ.image (joinViaOutNeighbor P_init Q c) =
        insert c (univ.image P_init) ∪ univ.image Q :=
      image_joinViaOutNeighbor P_init Q c
    have hc_inter : univ.image (joinViaOutNeighbor P_init Q c) ∩ C₁ =
        insert c ((univ.image P_init ∩ C₁) ∪ (univ.image Q ∩ C₁)) := by
      rw [himg]
      ext z
      simp only [mem_inter, mem_union, mem_insert]
      constructor
      · rintro ⟨(rfl | hzP) | hzQ, hzC⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hzP, hzC⟩)
        · exact Or.inr (Or.inr ⟨hzQ, hzC⟩)
      · rintro (rfl | ⟨hzP, hzC⟩ | ⟨hzQ, hzC⟩)
        · exact ⟨Or.inl (Or.inl rfl), hcC₁⟩
        · exact ⟨Or.inl (Or.inr hzP), hzC⟩
        · exact ⟨Or.inr hzQ, hzC⟩
    have hdisj_PQ_inter : Disjoint (univ.image P_init ∩ C₁) (univ.image Q ∩ C₁) :=
      hQ_disj.symm.mono inter_subset_left inter_subset_left
    have hc_not_PQ_inter : c ∉ (univ.image P_init ∩ C₁) ∪ (univ.image Q ∩ C₁) := by
      simp only [mem_union, mem_inter, not_or, not_and]
      exact ⟨fun h _ ↦ hc_not_Pi h, fun h _ ↦ hc_not_Q h⟩
    refine ⟨(k_i + 1) + k_Q + 1, joinViaOutNeighbor P_init Q c, hev_len, hjoin,
      by simp, by rw [joinViaOutNeighbor_last]; exact hRB hQlast,
      by rw [joinViaOutNeighbor_last]; exact mem_union_left _ hQlast, ?_, ?_, ?_⟩
    · rw [himg]
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact mem_union_left _ (mem_insert_of_mem hz)
      · exact mem_union_right _ (hQ_cov hz)
    · rw [himg]
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · rcases mem_insert.mp hz with rfl | hz'
        · exact mem_union_right _ hcC₁
        · exact mem_union_left _ (mem_union_left _ hz')
      · rcases mem_union.mp (hQ_sub hz) with hzR | hzC
        · exact mem_union_left _ (mem_union_right _ hzR)
        · exact mem_union_right _ hzC
    · rw [hc_inter, card_insert_of_notMem hc_not_PQ_inter,
        card_union_of_disjoint hdisj_PQ_inter, hQ_inter_card]
      omega

end CoveringChainsInC1

end Papers.arxiv_2511_11302
