module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16230.DefectMerging

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences

/-!
# Bolzano–Weierstrass Compactness and Modulated-Block Subsequence Extraction

This module formalizes Bolzano–Weierstrass compactness for equibounded-energy spin sequences under
Definition 3.2 convergence (`ConvergesToPhaseProfile` / `TwistedStepProfile` convergence) and
the modulated-block subsequence extraction step of Theorem 3.8 (`arXiv:2503.16230v1`), linking
macroscopic jump points and jump sizes of the limit profile to coalescing microscopic defect sums.

## Main declarations

* `exists_subseq_modulatedBlocks_extraction`: full equibounded subsequence extraction returning a
  strictly monotone subsequence `φ`, a limit profile `r`, and rotated/merged `modulatedBlocks`
  presentations `(τ, defects, counts)` whose periodic counts diverge to `∞` and whose coalescing
  defect residues sum to each macroscopic jump size `r.jumpSize x`.
* `exists_subseq_convergesToPhaseProfile`: Bolzano–Weierstrass compactness corollary for
  equibounded spin sequences in Definition 3.2 and `TwistedStepProfile` topologies.
* `exists_subseq_modulatedBlocks_of_tendsto`: Theorem 3.8 extraction specialized to an already
  convergent equibounded sequence `phaseProfile hStar (σ m) → r`.

## Source correspondence

* Compiled lines 353–355 and 646–675 of `BraCar.tex`
  (`arXiv:2503.16230v1`): Definition 3.2 Bolzano–Weierstrass compactness and Theorem 3.8
  subsequence extraction, limit profile construction, and coalescing defect jump-size relation.

## Formalization Notes

* Follows the Erratum #3 twisted `1`-periodicity `r(x + 1) = r(x) + j` in `TwistedStepProfile`.
-/

public section

namespace Papers.arxiv_2503_16230

open Filter Set
open scoped Topology

private theorem list_take_add_one_eq {α : Type*} (L : List α) {i : ℕ} (hi : i < L.length) :
    L.take (i + 1) = L.take i ++ [L[i]'hi] :=
  List.take_add_one.trans (by simp [hi])

/-! ### Limit profile reconstruction and jump-size formula -/

private noncomputable def lastLtIdx {S : ℕ} (hS : 0 < S) (z : Fin S → ℝ) (y : ℝ) : Fin S :=
  if h : ∃ idx : Fin S, z idx < y then
    Finset.max' (Finset.univ.filter fun idx : Fin S ↦ z idx < y)
      (by rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  else ⟨0, hS⟩

private theorem lastLtIdx_lt {S : ℕ} (hS : 0 < S) (z : Fin S → ℝ) {y : ℝ}
    (hy : z ⟨0, hS⟩ < y) :
    z (lastLtIdx hS z y) < y := by
  have hex : ∃ idx : Fin S, z idx < y := ⟨⟨0, hS⟩, hy⟩
  simp only [lastLtIdx, hex, ↓reduceDIte]
  have hmem := Finset.max'_mem (Finset.univ.filter fun idx : Fin S ↦ z idx < y)
    ⟨⟨0, hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private theorem le_lastLtIdx {S : ℕ} (hS : 0 < S) (z : Fin S → ℝ) {y : ℝ}
    (hy : z ⟨0, hS⟩ < y) {idx : Fin S} (hidx : z idx < y) :
    idx ≤ lastLtIdx hS z y := by
  have hex : ∃ i : Fin S, z i < y := ⟨⟨0, hS⟩, hy⟩
  simp only [lastLtIdx, hex, ↓reduceDIte]
  exact Finset.le_max' _ idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩)

private theorem le_of_lastLtIdx_lt {S : ℕ} (hS : 0 < S) (z : Fin S → ℝ) {y : ℝ}
    (hy : z ⟨0, hS⟩ < y) {idx : Fin S} (hidx : lastLtIdx hS z y < idx) :
    y ≤ z idx := by
  by_contra hnot
  exact absurd (le_lastLtIdx hS z hy (lt_of_not_ge hnot)) (not_le_of_gt hidx)

private noncomputable def lastLeIdx {S : ℕ} (hS : 0 < S) (z : Fin S → ℝ) (y : ℝ) : Fin S :=
  if h : ∃ idx : Fin S, z idx ≤ y then
    Finset.max' (Finset.univ.filter fun idx : Fin S ↦ z idx ≤ y)
      (by rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  else ⟨0, hS⟩

private theorem lastLeIdx_le {S : ℕ} (hS : 0 < S) (z : Fin S → ℝ) {y : ℝ}
    (hy : z ⟨0, hS⟩ ≤ y) :
    z (lastLeIdx hS z y) ≤ y := by
  have hex : ∃ idx : Fin S, z idx ≤ y := ⟨⟨0, hS⟩, hy⟩
  simp only [lastLeIdx, hex, ↓reduceDIte]
  have hmem := Finset.max'_mem (Finset.univ.filter fun idx : Fin S ↦ z idx ≤ y)
    ⟨⟨0, hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private theorem le_lastLeIdx {S : ℕ} (hS : 0 < S) (z : Fin S → ℝ) {y : ℝ}
    (hy : z ⟨0, hS⟩ ≤ y) {idx : Fin S} (hidx : z idx ≤ y) :
    idx ≤ lastLeIdx hS z y := by
  have hex : ∃ i : Fin S, z i ≤ y := ⟨⟨0, hS⟩, hy⟩
  simp only [lastLeIdx, hex, ↓reduceDIte]
  exact Finset.le_max' _ idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩)

private noncomputable def shiftWrap (z₀ x : ℝ) : ℝ :=
  x - ((Int.ceil (x - z₀) - 1 : ℤ) : ℝ)

private theorem shiftWrap_mem_Ioc (z₀ x : ℝ) :
    shiftWrap z₀ x ∈ Set.Ioc z₀ (z₀ + 1) := by
  rw [shiftWrap, Set.mem_Ioc]
  have h1 : (Int.ceil (x - z₀) : ℝ) < (x - z₀) + 1 := Int.ceil_lt_add_one _
  have h2 : x - z₀ ≤ (Int.ceil (x - z₀) : ℝ) := Int.le_ceil _
  push_cast
  exact ⟨by linarith, by linarith⟩

private theorem shiftWrap_add_one (z₀ x : ℝ) :
    shiftWrap z₀ (x + 1) = shiftWrap z₀ x := by
  simp only [shiftWrap, show x + 1 - z₀ = (x - z₀) + 1 by ring, Int.ceil_add_one]
  push_cast
  ring

private noncomputable def limitFun {S m : ℕ} (hS : 0 < S) (z : Fin S → ℝ)
    (v : Fin S → ZMod m) (j : ZMod m) (x : ℝ) : ZMod m :=
  v (lastLtIdx hS z (shiftWrap (z ⟨0, hS⟩) x)) +
    ((Int.ceil (x - z ⟨0, hS⟩) - 1 : ℤ) : ZMod m) * j

private theorem limitFun_add_one {S m : ℕ} (hS : 0 < S) (z : Fin S → ℝ)
    (v : Fin S → ZMod m) (j : ZMod m) (x : ℝ) :
    limitFun hS z v j (x + 1) = limitFun hS z v j x + j := by
  simp only [limitFun, shiftWrap_add_one, show x + 1 - z ⟨0, hS⟩ = (x - z ⟨0, hS⟩) + 1 by ring,
    Int.ceil_add_one]
  push_cast
  ring

private theorem finset_sort_pairwise_lt (s : Finset ℝ) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp fun {_ _} h ↦ lt_of_le_of_ne h.1 h.2

private theorem list_pairwise_getElem_lt {xs : List ℝ} (hpw : xs.Pairwise (· < ·))
    {i j : ℕ} (hij : i < j) (hj : j < xs.length) : xs[i] < xs[j] :=
  List.pairwise_iff_getElem.mp hpw i j (hij.trans hj) hj hij

private theorem sort_points_props {S : ℕ} (z : Fin S → ℝ) :
    let pts : Finset ℝ := insert 1 (Finset.univ.image fun idx : Fin S ↦ periodicWrap (z idx))
    let xs : List ℝ := pts.sort (· ≤ ·)
    xs ≠ [] ∧ xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, x ∈ Set.Ioc (0 : ℝ) 1) ∧
    ∃ hpos : 0 < xs.length, xs[xs.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = 1 := by
  intro pts xs
  have h1_mem : (1 : ℝ) ∈ xs := (Finset.mem_sort _).mpr (Finset.mem_insert_self _ _)
  have hne : xs ≠ [] := List.ne_nil_of_mem h1_mem
  have hpw : xs.Pairwise (· < ·) := finset_sort_pairwise_lt pts
  have hmem : ∀ x ∈ xs, x ∈ Set.Ioc (0 : ℝ) 1 := fun x hx ↦ by
    rw [Finset.mem_sort, Finset.mem_insert] at hx
    rcases hx with rfl | hx_img
    · exact ⟨zero_lt_one, le_rfl⟩
    · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx_img
      exact periodicWrap_mem_Ioc _
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
  have hlast_le : xs[xs.length - 1]'(Nat.sub_lt hpos Nat.one_pos) ≤ 1 :=
    (hmem _ (List.getElem_mem (Nat.sub_lt hpos Nat.one_pos))).2
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp h1_mem
  have hle_last : 1 ≤ xs[xs.length - 1]'(Nat.sub_lt hpos Nat.one_pos) := by
    by_cases heq : k = xs.length - 1
    · subst heq; exact hkx.symm.le
    · have hlt : k < xs.length - 1 := by omega
      exact hkx ▸ (list_pairwise_getElem_lt hpw hlt (Nat.sub_lt hpos Nat.one_pos)).le
  exact ⟨hne, hpw, hmem, hpos, le_antisymm hlast_le hle_last⟩

private theorem isValidSteps_map_of_xs {m : ℕ} {xs : List ℝ} (hne : xs ≠ [])
    (hpw : xs.Pairwise (· < ·)) (hmem : ∀ x ∈ xs, x ∈ Set.Ioc (0 : ℝ) 1)
    (hpos : 0 < xs.length) (hlast : xs[xs.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = 1)
    (f : ℝ → ZMod m) :
    IsValidSteps (xs.map fun a ↦ (a, f a)) := by
  have hind : ∀ (L : List ℝ) (lo : ℝ), L ≠ [] → L.Pairwise (· < ·) →
      (∀ x ∈ L, lo < x) → (∃ h : 0 < L.length, L[L.length - 1]'(Nat.sub_lt h Nat.one_pos) = 1) →
      IsValidStepsFrom lo (L.map fun a ↦ (a, f a)) := by
    intro L
    induction L with
    | nil => intro _ h0; exact (h0 rfl).elim
    | cons a rest ih =>
      intro lo _ hpw' hlo ⟨_, hlast'⟩
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, isValidStepsFrom_singleton]
        refine ⟨hlo a (List.mem_cons_self ..), ?_⟩
        simpa using hlast'
      | cons b rest' =>
        simp only [List.map_cons, isValidStepsFrom_cons_cons]
        refine ⟨hlo a (List.mem_cons_self ..), ih a (by simp) (List.pairwise_cons.mp hpw').2
          (fun x hx ↦ (List.pairwise_cons.mp hpw').1 x hx) ?_⟩
        refine ⟨by simp, ?_⟩
        simpa [List.length_cons] using hlast'
  rw [isValidSteps_def]
  exact hind xs 0 hne hpw (fun x hx ↦ (hmem x hx).1) ⟨hpos, hlast⟩

private theorem evalSteps_map_of_xs {m : ℕ} (xs : List ℝ) (hmem : ∀ x ∈ xs, x ∈ Set.Ioc (0 : ℝ) 1)
    (f : ℝ → ZMod m) :
    ∀ (L : List ℝ) (lo : ℝ), L ≠ [] → L.Pairwise (· < ·) →
      (∀ x ∈ L, lo < x) → (∀ p ∈ xs, p ≤ lo ∨ p ∈ L) →
      (∃ h : 0 < L.length, L[L.length - 1]'(Nat.sub_lt h Nat.one_pos) = 1) →
      ∀ {x : ℝ}, lo < x → x ≤ 1 →
      ∃ a ∈ L, x ≤ a ∧ (∀ p ∈ xs, ¬ (x ≤ p ∧ p < a)) ∧
        evalSteps (L.map fun y ↦ (y, f y)) x = f a
  | [], _, h0, _, _, _, _, _, _, _ => (h0 rfl).elim
  | a :: rest, lo, _, hpw', hlo, hpart, ⟨hlen, hlast⟩, x, hx_lo, hx_hi => by
    by_cases hxa : x ≤ a
    · refine ⟨a, List.mem_cons_self .., hxa, fun p hp ⟨hp1, hp2⟩ ↦ ?_, by simp [hxa]⟩
      rcases hpart p hp with hp_le | hp_mem
      · linarith
      · rcases List.mem_cons.mp hp_mem with rfl | hp_rest
        · exact lt_irrefl _ hp2
        · have hlt := (List.pairwise_cons.mp hpw').1 p hp_rest
          linarith
    · have hax : a < x := lt_of_not_ge hxa
      cases rest with
      | nil =>
        have ha1 : a = 1 := by simpa using hlast
        linarith
      | cons b rest' =>
        have hpw_r := (List.pairwise_cons.mp hpw').2
        have hlo_r : ∀ y ∈ (b :: rest'), a < y := (List.pairwise_cons.mp hpw').1
        have hpart_r : ∀ p ∈ xs, p ≤ a ∨ p ∈ (b :: rest') := fun p hp ↦ by
          rcases hpart p hp with hp_le | hp_mem
          · exact Or.inl (hp_le.trans (hlo a (List.mem_cons_self ..)).le)
          · rcases List.mem_cons.mp hp_mem with rfl | hp_rest
            · exact Or.inl le_rfl
            · exact Or.inr hp_rest
        obtain ⟨c, hc_mem, hxc, hc_no, heval⟩ :=
          evalSteps_map_of_xs xs hmem f (b :: rest') a (by simp) hpw_r hlo_r hpart_r
            ⟨by simp, by simpa [List.length_cons] using hlast⟩ hax hx_hi
        refine ⟨c, List.mem_cons_of_mem _ hc_mem, hxc, hc_no, ?_⟩
        rw [List.map_cons, evalSteps_cons, ite_eq_right_iff.mpr fun h ↦ False.elim (hxa h)]
        exact heval

private noncomputable def limitProfile {S m : ℕ} [NeZero m] (hS : 0 < S) (z : Fin S → ℝ)
    (v : Fin S → ZMod m) (j : ZMod m) : TwistedStepProfile m j where
  toFun := limitFun hS z v j
  twist_add_one' := limitFun_add_one hS z v j
  exists_steps' := by
    obtain ⟨hne, hpw, hmem, hpos, hlast⟩ := sort_points_props z
    let xs := (insert (1 : ℝ) (Finset.univ.image fun idx : Fin S ↦ periodicWrap (z idx))).sort
      (· ≤ ·)
    let steps := xs.map fun a ↦ (a, limitFun hS z v j a)
    have hvalid : IsValidSteps steps := isValidSteps_map_of_xs hne hpw hmem hpos hlast _
    refine ⟨steps, hvalid, fun x hx ↦ ?_⟩
    obtain ⟨a, ha_mem, hxa, hno, heval⟩ :=
      evalSteps_map_of_xs xs hmem (limitFun hS z v j) xs 0 hne hpw
        (fun y hy ↦ (hmem y hy).1) (fun p hp ↦ Or.inr hp) ⟨hpos, hlast⟩ hx.1 hx.2
    rw [heval]
    have ha_le1 : a ≤ 1 := (hmem a ha_mem).2
    have hno_z : ∀ (idx : Fin S) (q : ℤ), ¬ (x ≤ z idx + q ∧ z idx + q < a) := by
      intro idx q ⟨h1, h2⟩
      have hzq_Ioc : z idx + (q : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨hx.1.trans_le h1, h2.le.trans ha_le1⟩
      have hpw_eq : periodicWrap (z idx) = z idx + (q : ℝ) := by
        rw [← periodicWrap_add_int (z idx) q, periodicWrap_eq_self hzq_Ioc]
      have hpw_mem : periodicWrap (z idx) ∈ xs := by
        rw [Finset.mem_sort]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
      exact hno _ hpw_mem ⟨hpw_eq ▸ h1, hpw_eq ▸ h2⟩
    let z₀ := z ⟨0, hS⟩
    have hceil_eq : Int.ceil (x - z₀) = Int.ceil (a - z₀) := by
      apply le_antisymm
      · exact Int.ceil_mono (sub_le_sub_right hxa z₀)
      · by_contra hnot
        have hlt : Int.ceil (x - z₀) < Int.ceil (a - z₀) := lt_of_not_ge hnot
        have h1 : x - z₀ ≤ (Int.ceil (x - z₀) : ℝ) := Int.le_ceil _
        have h2 : (Int.ceil (x - z₀) : ℝ) < a - z₀ := by
          have : ((Int.ceil (x - z₀) : ℤ) : ℝ) ≤ (Int.ceil (a - z₀) : ℝ) - 1 := by
            exact_mod_cast (by omega : Int.ceil (x - z₀) ≤ Int.ceil (a - z₀) - 1)
          linarith [Int.ceil_lt_add_one (a - z₀)]
        exact hno_z ⟨0, hS⟩ (Int.ceil (x - z₀)) ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith⟩
    have hidx_eq : lastLtIdx hS z (shiftWrap z₀ x) = lastLtIdx hS z (shiftWrap z₀ a) := by
      have hiff : ∀ idx : Fin S, z idx < shiftWrap z₀ x ↔ z idx < shiftWrap z₀ a := fun idx ↦ by
        simp only [shiftWrap, hceil_eq]
        constructor
        · intro hlt; linarith
        · intro hlt
          by_contra hnot
          have h1 : x - ((Int.ceil (a - z₀) - 1 : ℤ) : ℝ) ≤ z idx := le_of_not_gt hnot
          exact hno_z idx (Int.ceil (a - z₀) - 1) ⟨by linarith, by linarith⟩
      simp only [lastLtIdx]
      have hex_x : ∃ idx : Fin S, z idx < shiftWrap z₀ x := ⟨⟨0, hS⟩, (shiftWrap_mem_Ioc z₀ x).1⟩
      have hex_a : ∃ idx : Fin S, z idx < shiftWrap z₀ a := ⟨⟨0, hS⟩, (shiftWrap_mem_Ioc z₀ a).1⟩
      simp only [hex_x, hex_a, ↓reduceDIte]
      congr 1
      ext idx
      simp [hiff idx]
    simp only [limitFun, z₀, hceil_eq]
    rw [hidx_eq]

private theorem limitProfile_jumpSize_eq {S m : ℕ} [NeZero m] (hS : 0 < S) {z : Fin S → ℝ}
    (hz_mono : ∀ a b : Fin S, a ≤ b → z a ≤ z b) (hz_bd : ∀ a : Fin S, z a ≤ z ⟨0, hS⟩ + 1)
    (t₀ : ZMod m) (j_seg : Fin S → ZMod m) {j : ZMod m} (hj_sum : (∑ a : Fin S, j_seg a) = j) :
    let v : Fin S → ZMod m := fun idx ↦ t₀ + ∑ a : Fin S, if a ≤ idx then j_seg a else 0
    ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      (limitProfile hS z v j).jumpSize x =
        ∑ a ∈ Finset.univ.filter (fun a : Fin S ↦ periodicWrap (z a) = x), j_seg a := by
  intro v x hx
  have : NeZero S := ⟨hS.ne'⟩
  let z₀ := z ⟨0, hS⟩
  let q : ℤ := Int.ceil (x - z₀) - 1
  let x₀ : ℝ := shiftWrap z₀ x
  have hx₀_Ioc : x₀ ∈ Set.Ioc z₀ (z₀ + 1) := shiftWrap_mem_Ioc z₀ x
  have hx₀_eq : x₀ = x - (q : ℝ) := rfl
  have hx_eq : x = x₀ + (q : ℝ) := by rw [hx₀_eq]; ring
  have hrx : (limitProfile hS z v j).toFun x = v (lastLtIdx hS z x₀) + (q : ZMod m) * j := rfl
  have hv_sub : ∀ {i₁ i₂ : Fin S}, i₁ ≤ i₂ →
      v i₂ - v i₁ = ∑ a ∈ Finset.univ.filter (fun a : Fin S ↦ i₁ < a ∧ a ≤ i₂), j_seg a := by
    intro i₁ i₂ h12
    dsimp only [v]
    rw [Finset.sum_filter, show (t₀ + ∑ a, if a ≤ i₂ then j_seg a else 0) -
        (t₀ + ∑ a, if a ≤ i₁ then j_seg a else 0) =
        (∑ a, if a ≤ i₂ then j_seg a else 0) - (∑ a, if a ≤ i₁ then j_seg a else 0) by ring,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha1 : a ≤ i₁
    · have ha2 : a ≤ i₂ := ha1.trans h12
      simp [ha1, ha2, not_lt_of_ge ha1]
    · have hgt : i₁ < a := lt_of_not_ge ha1
      by_cases ha2 : a ≤ i₂
      · simp [ha1, ha2, hgt]
      · simp [ha1, ha2]
  by_cases hx₀_lt : x₀ < z₀ + 1
  · let upperPts : Finset ℝ := insert 1
      ((Finset.univ.filter fun a : Fin S ↦ x₀ < z a).image fun a ↦ z a - x₀)
    have hup_pos : ∀ d ∈ upperPts, 0 < d := fun d hd ↦ by
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · exact zero_lt_one
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd'
        exact sub_pos.mpr (Finset.mem_filter.mp ha).2
    let δ₂ : ℝ := upperPts.min' (Finset.insert_nonempty _ _)
    have hδ₂_pos : 0 < δ₂ := hup_pos _ (Finset.min'_mem _ _)
    let δ : ℝ := min (z₀ + 1 - x₀) δ₂ / 2
    have hδ_pos : 0 < δ := by positivity
    let m₂ := lastLeIdx hS z x₀
    have hright : (limitProfile hS z v j).rightLim x = v m₂ + (q : ZMod m) * j := by
      refine (limitProfile hS z v j).rightLim_eq_of_eventually hδ_pos fun y hy1 hy2 ↦ ?_
      have hy_lo : z₀ < y - (q : ℝ) := hx₀_Ioc.1.trans (by linarith)
      have hy_hi : y - (q : ℝ) < z₀ + 1 := by
        have : δ ≤ (z₀ + 1 - x₀) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        linarith
      have hceil_y : Int.ceil (y - z₀) = Int.ceil (x - z₀) := by
        rw [Int.ceil_eq_iff]
        dsimp only [q] at hy_lo hy_hi
        push_cast at hy_lo hy_hi
        exact ⟨by linarith, by linarith⟩
      have hy_wrap : shiftWrap z₀ y = y - (q : ℝ) := by
        simp only [shiftWrap, hceil_y]
        rfl
      have hiff : ∀ a : Fin S, z a < y - (q : ℝ) ↔ z a ≤ x₀ := fun a ↦ by
        constructor
        · intro hlt
          by_contra hnot
          have hxa : x₀ < z a := lt_of_not_ge hnot
          have hmem : z a - x₀ ∈ upperPts :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩))
          have hle := Finset.min'_le _ _ hmem
          have : δ ≤ δ₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          linarith
        · intro hle
          linarith
      have hidx_y : lastLtIdx hS z (y - (q : ℝ)) = m₂ := le_antisymm
        (le_lastLeIdx hS z hx₀_Ioc.1.le ((hiff _).mp (lastLtIdx_lt hS z hy_lo)))
        (le_lastLtIdx hS z hy_lo ((hiff _).mpr (lastLeIdx_le hS z hx₀_Ioc.1.le)))
      change v (lastLtIdx hS z (shiftWrap z₀ y)) + ((Int.ceil (y - z₀) - 1 : ℤ) : ZMod m) * j =
        v m₂ + (q : ZMod m) * j
      rw [hy_wrap, hceil_y, hidx_y]
    let m₁ := lastLtIdx hS z x₀
    have hm₁_le : m₁ ≤ m₂ :=
      le_lastLeIdx hS z hx₀_Ioc.1.le ((lastLtIdx_lt hS z hx₀_Ioc.1).le)
    rw [TwistedStepProfile.jumpSize_apply, hright, hrx,
      show v m₂ + (q : ZMod m) * j - (v m₁ + (q : ZMod m) * j) = v m₂ - v m₁ by ring,
      hv_sub hm₁_le]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hm₁, hm₂⟩
      have hna : ¬ (z a < x₀) := fun hlt ↦ not_lt_of_ge (le_lastLtIdx hS z hx₀_Ioc.1 hlt) hm₁
      have hle : z a ≤ x₀ := (hz_mono a m₂ hm₂).trans (lastLeIdx_le hS z hx₀_Ioc.1.le)
      have hza_eq : z a = x₀ := le_antisymm hle (le_of_not_gt hna)
      rw [hza_eq]
      conv_rhs => rw [hx_eq]
      rw [← periodicWrap_add_int x₀ q, periodicWrap_eq_self (hx_eq ▸ hx)]
    · intro hpw
      have hdiff_int : ∃ d : ℤ, z a - x₀ = (d : ℝ) := by
        refine ⟨(Int.ceil (z a) - 1) + q, ?_⟩
        have hpw_z := (periodicWrap_def (z a)).symm.trans hpw
        push_cast at hpw_z ⊢
        linarith [hpw_z, hx_eq]
      obtain ⟨d, hd⟩ := hdiff_int
      have hza_lo : z₀ ≤ z a := hz_mono ⟨0, hS⟩ a (Fin.zero_le a)
      have hza_hi : z a ≤ z₀ + 1 := hz_bd a
      have hd_eq : d = 0 := by
        have : -1 < (d : ℝ) ∧ (d : ℝ) < 1 :=
          ⟨by linarith [hx₀_lt, hza_lo, hd], by linarith [hx₀_Ioc.1, hza_hi, hd]⟩
        have : -1 < d ∧ d < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
        omega
      have hza_eq : z a = x₀ := by rw [hd_eq, Int.cast_zero] at hd; linarith
      refine ⟨?_, le_lastLeIdx hS z hx₀_Ioc.1.le hza_eq.le⟩
      by_contra hle1
      have h1 : a ≤ m₁ := le_of_not_gt hle1
      have := (hz_mono a m₁ h1).trans_lt (lastLtIdx_lt hS z hx₀_Ioc.1)
      linarith
  · have hx₀_eq1 : x₀ = z₀ + 1 := le_antisymm hx₀_Ioc.2 (le_of_not_gt hx₀_lt)
    let upperPts : Finset ℝ := insert 1
      ((Finset.univ.filter fun a : Fin S ↦ z₀ < z a).image fun a ↦ z a - z₀)
    have hup_pos : ∀ d ∈ upperPts, 0 < d := fun d hd ↦ by
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · exact zero_lt_one
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd'
        exact sub_pos.mpr (Finset.mem_filter.mp ha).2
    let δ₂ : ℝ := upperPts.min' (Finset.insert_nonempty _ _)
    have hδ₂_pos : 0 < δ₂ := hup_pos _ (Finset.min'_mem _ _)
    let δ : ℝ := min 1 δ₂ / 2
    have hδ_pos : 0 < δ := by positivity
    let m₂ := lastLeIdx hS z z₀
    have hright : (limitProfile hS z v j).rightLim x = v m₂ + ((q + 1 : ℤ) : ZMod m) * j := by
      refine (limitProfile hS z v j).rightLim_eq_of_eventually hδ_pos fun y hy1 hy2 ↦ ?_
      have hy_lo : z₀ < y - ((q + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hy_hi : y - ((q + 1 : ℤ) : ℝ) < z₀ + 1 := by
        have : δ ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        push_cast; linarith
      have hceil_y : Int.ceil (y - z₀) = Int.ceil (x - z₀) + 1 := by
        rw [Int.ceil_eq_iff]
        dsimp only [q] at hy_lo hy_hi
        push_cast at hy_lo hy_hi ⊢
        exact ⟨by linarith, by linarith⟩
      have hy_wrap : shiftWrap z₀ y = y - ((q + 1 : ℤ) : ℝ) := by
        simp only [shiftWrap, hceil_y, q]
        push_cast
        ring_nf
      have hiff : ∀ a : Fin S, z a < y - ((q + 1 : ℤ) : ℝ) ↔ z a ≤ z₀ := fun a ↦ by
        constructor
        · intro hlt
          by_contra hnot
          have hza : z₀ < z a := lt_of_not_ge hnot
          have hmem : z a - z₀ ∈ upperPts :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza⟩))
          have hle := Finset.min'_le _ _ hmem
          have : δ ≤ δ₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          push_cast at hlt
          linarith
        · intro hle
          linarith
      have hidx_y : lastLtIdx hS z (y - ((q + 1 : ℤ) : ℝ)) = m₂ := le_antisymm
        (le_lastLeIdx hS z le_rfl ((hiff _).mp (lastLtIdx_lt hS z hy_lo)))
        (le_lastLtIdx hS z hy_lo ((hiff _).mpr (lastLeIdx_le hS z le_rfl)))
      change v (lastLtIdx hS z (shiftWrap z₀ y)) + ((Int.ceil (y - z₀) - 1 : ℤ) : ZMod m) * j =
        v m₂ + ((q + 1 : ℤ) : ZMod m) * j
      rw [hy_wrap, hceil_y, hidx_y]
      have hq1 : Int.ceil (x - z₀) + 1 - 1 = q + 1 := by dsimp [q]; ring
      rw [hq1]
    let m₁ := lastLtIdx hS z x₀
    have hm₂_le : m₂ ≤ m₁ :=
      le_lastLtIdx hS z hx₀_Ioc.1 ((lastLeIdx_le hS z le_rfl).trans_lt hx₀_Ioc.1)
    rw [TwistedStepProfile.jumpSize_apply, hright, hrx]
    have hdiff_eq : v m₂ + ((q + 1 : ℤ) : ZMod m) * j - (v m₁ + (q : ZMod m) * j) =
        j - (v m₁ - v m₂) := by
      push_cast; ring
    rw [hdiff_eq, hv_sub hm₂_le, ← hj_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hza_lo : z₀ ≤ z a := hz_mono ⟨0, hS⟩ a (Fin.zero_le a)
    have hza_hi : z a ≤ z₀ + 1 := hz_bd a
    have hpw_iff : periodicWrap (z a) = x ↔ (z a = z₀ ∨ z a = z₀ + 1) := by
      constructor
      · intro hpw
        have hdiff_int : ∃ d : ℤ, z a - z₀ = (d : ℝ) := by
          refine ⟨(Int.ceil (z a) - 1) + q + 1, ?_⟩
          have hpw_z := (periodicWrap_def (z a)).symm.trans hpw
          push_cast at hpw_z ⊢
          linarith [hpw_z, hx_eq, hx₀_eq1]
        obtain ⟨d, hd⟩ := hdiff_int
        have hd_ge : 0 ≤ d := by exact_mod_cast (by linarith [hza_lo, hd] : (0 : ℝ) ≤ (d : ℝ))
        have hd_le : d ≤ 1 := by exact_mod_cast (by linarith [hza_hi, hd] : (d : ℝ) ≤ 1)
        rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
        · left; simp at hd; linarith
        · right; simp at hd; linarith
      · rintro (h0 | h1)
        · rw [h0, show z₀ = x - ((q + 1 : ℤ) : ℝ) by push_cast; linarith,
            show x - ((q + 1 : ℤ) : ℝ) = x + ((-(q + 1) : ℤ) : ℝ) by push_cast; ring,
            periodicWrap_add_int, periodicWrap_eq_self hx]
        · rw [h1, ← hx₀_eq1, hx₀_eq,
            show x - (q : ℝ) = x + ((-q : ℤ) : ℝ) by push_cast; ring,
            periodicWrap_add_int, periodicWrap_eq_self hx]
    have hidx_iff : ¬ (m₂ < a ∧ a ≤ m₁) ↔ periodicWrap (z a) = x := by
      rw [hpw_iff]
      constructor
      · intro hnot
        rcases le_or_gt a m₂ with ha2 | ha2
        · left; exact le_antisymm ((hz_mono a m₂ ha2).trans (lastLeIdx_le hS z le_rfl)) hza_lo
        · right
          have ha1 : m₁ < a := by omega
          exact le_antisymm hza_hi (hx₀_eq1 ▸ le_of_lastLtIdx_lt hS z hx₀_Ioc.1 ha1)
      · rintro (h0 | h1)
        · have ha2 : a ≤ m₂ := le_lastLeIdx hS z le_rfl h0.le
          omega
        · have hnot : ¬ (z a < x₀) := by rw [h1, hx₀_eq1]; exact lt_irrefl _
          have ha1 : m₁ < a := by
            by_contra hle
            exact hnot ((hz_mono a m₁ (le_of_not_gt hle)).trans_lt (lastLtIdx_lt hS z hx₀_Ioc.1))
          omega
    by_cases hcond : m₂ < a ∧ a ≤ m₁
    · have hp_not : periodicWrap (z a) ≠ x := fun hp ↦ (hidx_iff.mpr hp) hcond
      simp [hcond, hp_not]
    · have hp_eq : periodicWrap (z a) = x := hidx_iff.mp hcond
      simp [hcond, hp_eq]

private theorem segmentOffset_cast_eq {hStar : ℕ} :
    ∀ {defects : List (List ℕ)} {counts : List ℕ} (hlen : defects.length = counts.length),
      (∀ M ∈ counts, Even M) → ∀ {idx : ℕ} (hidx : idx ≤ defects.length),
      (segmentOffset hStar defects counts idx : ZMod (2 * hStar)) =
        ∑ m : Fin idx, ((defects[m.val]'(by omega)).sum : ZMod (2 * hStar))
  | [], [], _, _, 0, _ => by simp
  | [], [], _, _, _ + 1, hidx => by simp at hidx
  | D :: ds, M :: cs, hlen, hM, 0, _ => by simp
  | D :: ds, M :: cs, hlen, hM, k + 1, hidx => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [List.length_cons, Nat.succ_le_succ_iff] at hidx
    have hM0 : Even M := hM M (List.mem_cons_self ..)
    obtain ⟨q, hq⟩ := hM0
    have hMq : M * hStar = q * (2 * hStar) := by rw [hq]; ring
    have ih := segmentOffset_cast_eq (hStar := hStar) hlen
      (fun M' hM' ↦ hM M' (List.mem_cons_of_mem _ hM')) hidx
    rw [segmentOffset_succ, Nat.cast_add, Nat.cast_add, hMq, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, add_zero, ih, Fin.sum_univ_succ]
    simp
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

private theorem segmentOffset_mono {hStar : ℕ} :
    ∀ {defects : List (List ℕ)} {counts : List ℕ} {a b : ℕ},
      defects.length = counts.length → a ≤ b →
      segmentOffset hStar defects counts a ≤ segmentOffset hStar defects counts b
  | [], _, _, _, _, _ => by simp
  | _, [], _, _, _, _ => by simp
  | _ :: _, _ :: _, 0, _, _, _ => by simp
  | _ :: _, _ :: _, _ + 1, 0, _, hab => by omega
  | D :: ds, M :: cs, a + 1, b + 1, hlen, hab => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [segmentOffset_succ]
    exact Nat.add_le_add_left (segmentOffset_mono hlen (by omega)) _

private theorem limitProfile_converges {hStar : ℕ} [NeZero hStar] {j : ZMod (2 * hStar)}
    {N : ℕ → ℕ} [∀ k, NeZero (N k)] (hN_top : Tendsto N atTop atTop)
    (hN_mod : ∀ k, (N k : ZMod (2 * hStar)) = j)
    {σ : ∀ k, ZMod (N k) → Bool} {S D₀' : ℕ} (hS : 0 < S)
    {τ : ∀ k, ZMod (N k)} {defects : ℕ → List (List ℕ)} {counts : ℕ → List ℕ}
    (hlen : ∀ k, (defects k).length = S ∧ (counts k).length = S)
    (hD : ∀ k, ∀ D ∈ defects k, Even D.length ∧ ∀ b ∈ D, 0 < b)
    (hM : ∀ k, ∀ M ∈ counts k, Even M ∧ 2 ≤ M)
    (hdef_bd : ∀ k, ((defects k).map List.sum).sum ≤ D₀')
    (hsum : ∀ k, (modulatedBlocks hStar (defects k) (counts k)).sum = N k)
    (hrep : ∀ k (i : ZMod (N k)),
      σ k (i + τ k) = stateOfBlocks (modulatedBlocks hStar (defects k) (counts k)) (ZMod.cast i))
    {t₀ : ZMod (2 * hStar)} {j_seg : Fin S → ZMod (2 * hStar)}
    (ht₀ : ∀ k, ((τ k).val : ZMod (2 * hStar)) = t₀)
    (hj_seg : ∀ k (idx : Fin S),
      (((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum : ZMod (2 * hStar)) =
        j_seg idx)
    {z : Fin S → ℝ}
    (hz_tend : ∀ idx : Fin S,
      Tendsto (fun k ↦ (((τ k).val : ℝ) +
        (segmentOffset hStar (defects k) (counts k) idx.val : ℝ)) / (N k : ℝ))
        atTop (nhds (z idx)))
    (hz_mono : ∀ a b : Fin S, a ≤ b → z a ≤ z b) :
    let v : Fin S → ZMod (2 * hStar) := fun idx ↦ t₀ + ∑ a : Fin S, if a ≤ idx then j_seg a else 0
    ConvergesToPhaseProfile hN_mod σ (limitProfile hS z v j) := by
  intro v
  have : NeZero (2 * hStar) := ⟨by have := NeZero.ne hStar; omega⟩
  obtain ⟨hne, hpw, hmem, hpos, hlast⟩ := sort_points_props z
  let xs := (insert (1 : ℝ) (Finset.univ.image fun idx : Fin S ↦ periodicWrap (z idx))).sort
    (· ≤ ·)
  change xs ≠ [] at hne
  change xs.Pairwise (· < ·) at hpw
  change ∀ x ∈ xs, x ∈ Set.Ioc (0 : ℝ) 1 at hmem
  rw [convergesToPhaseProfile_def]
  refine ⟨xs, hne, hpw, hmem, fun k_int a b hlo hab hhi ↦ ?_⟩
  let last := xs[xs.length - 1]'(Nat.sub_lt hpos Nat.one_pos)
  have hlast1 : last = 1 := hlast
  let prev := if hk : k_int.val = 0 then last - 1 else xs[k_int.val - 1]'(by omega)
  have hprev_nn : 0 ≤ prev := by
    dsimp only [prev]
    split_ifs with hk0
    · linarith
    · exact (hmem _ (List.getElem_mem (by omega : k_int.val - 1 < xs.length))).1.le
  have hno_xs : ∀ p ∈ xs, p ∉ Set.Icc a b := fun p hp hmem_ab ↦ by
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hp
    rcases lt_or_ge m k_int.val with hlt | hge
    · have hk0 : k_int.val ≠ 0 := by omega
      have hprev_eq : prev = xs[k_int.val - 1]'(by omega) := by
        dsimp only [prev]; simp [hk0]
      have hle_prev : xs[m] ≤ prev := by
        rw [hprev_eq]
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hlt) with rfl | hmlt
        · rfl
        · exact (list_pairwise_getElem_lt hpw hmlt
            (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k_int.isLt)).le
      linarith [hmem_ab.1]
    · have hle_hi : xs[k_int.val] ≤ xs[m] := by
        rcases eq_or_lt_of_le hge with rfl | hgt
        · rfl
        · exact (list_pairwise_getElem_lt hpw hgt hm).le
      linarith [hmem_ab.2]
  have hno_z : ∀ (idx : Fin S) (q : ℤ), z idx + (q : ℝ) ∉ Set.Icc a b := by
    intro idx q hmem_ab
    have hIoc : z idx + (q : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
      have hx_le1 : xs[k_int.val] ≤ 1 := (hmem _ (List.getElem_mem k_int.isLt)).2
      exact ⟨hprev_nn.trans_lt (hlo.trans_le hmem_ab.1), hmem_ab.2.trans (hhi.le.trans hx_le1)⟩
    have hpw_eq : periodicWrap (z idx) = z idx + (q : ℝ) := by
      rw [← periodicWrap_add_int (z idx) q, periodicWrap_eq_self hIoc]
    have hpw_mem : periodicWrap (z idx) ∈ xs := by
      rw [Finset.mem_sort]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
    exact hno_xs _ hpw_mem (hpw_eq ▸ hmem_ab)
  let z₀ := z ⟨0, hS⟩
  let q : ℤ := Int.ceil (a - z₀) - 1
  have ha_lo : z₀ < a - (q : ℝ) := by
    have := Int.ceil_lt_add_one (a - z₀)
    dsimp only [q]; push_cast; linarith
  have hb_hi : b - (q : ℝ) < z₀ + 1 := by
    have hle : a - (q : ℝ) ≤ z₀ + 1 := by
      have := Int.le_ceil (a - z₀)
      dsimp only [q]; push_cast; linarith
    by_contra hnot
    have hge : z₀ + 1 ≤ b - (q : ℝ) := le_of_not_gt hnot
    exact hno_z ⟨0, hS⟩ (q + 1) ⟨by push_cast; dsimp [z₀] at hle ⊢; linarith,
      by push_cast; dsimp [z₀] at hge ⊢; linarith⟩
  let idx := lastLtIdx hS z (a - (q : ℝ))
  let zNext := if h : idx.val + 1 < S then z ⟨idx.val + 1, h⟩ else z₀ + 1
  have hidx_lo : z idx < a - (q : ℝ) := lastLtIdx_lt hS z ha_lo
  have hidx_hi : b - (q : ℝ) < zNext := by
    dsimp only [zNext]
    split_ifs with hnext
    · have hle : a - (q : ℝ) ≤ z ⟨idx.val + 1, hnext⟩ :=
        le_of_lastLtIdx_lt hS z ha_lo (show idx < ⟨idx.val + 1, hnext⟩ by simp [Fin.lt_def])
      by_contra hnot
      have hge : z ⟨idx.val + 1, hnext⟩ ≤ b - (q : ℝ) := le_of_not_gt hnot
      exact hno_z ⟨idx.val + 1, hnext⟩ q ⟨by linarith, by linarith⟩
    · exact hb_hi
  have hr_eq : ∀ y ∈ Set.Icc a b,
      (limitProfile hS z v j).toFun y = v idx + (q : ZMod (2 * hStar)) * j := fun y hy ↦ by
    have hy_lo : z₀ < y - (q : ℝ) := ha_lo.trans_le (sub_le_sub_right hy.1 (q : ℝ))
    have hy_hi : y - (q : ℝ) < z₀ + 1 := (sub_le_sub_right hy.2 (q : ℝ)).trans_lt hb_hi
    have hceil_y : Int.ceil (y - z₀) - 1 = q := by
      have : Int.ceil (y - z₀) = q + 1 := Int.ceil_eq_iff.mpr
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      omega
    have hwrap_y : shiftWrap z₀ y = y - (q : ℝ) := by
      simp only [shiftWrap, hceil_y]
    have hidx_y : lastLtIdx hS z (y - (q : ℝ)) = idx := by
      apply le_antisymm
      · by_contra hnot
        have hgt : idx < lastLtIdx hS z (y - (q : ℝ)) := lt_of_not_ge hnot
        have h1 : idx.val + 1 < S := by omega
        have hle_next : z ⟨idx.val + 1, h1⟩ ≤ z (lastLtIdx hS z (y - (q : ℝ))) :=
          hz_mono ⟨idx.val + 1, h1⟩ _
            (by change idx.val + 1 ≤ (lastLtIdx hS z (y - (q : ℝ))).val; omega)
        have hlt_y := lastLtIdx_lt hS z hy_lo
        have hnext_lt : z ⟨idx.val + 1, h1⟩ < b - (q : ℝ) :=
          hle_next.trans_lt (hlt_y.trans_le (sub_le_sub_right hy.2 (q : ℝ)))
        simp only [zNext, h1, ↓reduceDIte] at hidx_hi
        linarith
      · exact le_lastLtIdx hS z hy_lo (hidx_lo.trans_le (sub_le_sub_right hy.1 (q : ℝ)))
    change v (lastLtIdx hS z (shiftWrap z₀ y)) + ((Int.ceil (y - z₀) - 1 : ℤ) : ZMod (2 * hStar)) *
      j = _
    rw [hwrap_y, hceil_y, hidx_y]
  have hD_over_N_tend : Tendsto (fun k ↦ (D₀' : ℝ) / (N k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN_top)
  have hleft_tend : Tendsto (fun k ↦
      (((τ k).val : ℝ) + (segmentOffset hStar (defects k) (counts k) idx.val : ℝ)) / (N k : ℝ) +
        (D₀' : ℝ) / (N k : ℝ)) atTop (nhds (z idx + 0)) :=
    (hz_tend idx).add hD_over_N_tend
  rw [add_zero] at hleft_tend
  have hev_lo : ∀ᶠ k in atTop,
      ((((τ k).val : ℤ) + (segmentOffset hStar (defects k) (counts k) idx.val : ℤ) +
        (((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum : ℤ) : ℤ) : ℝ) /
        (N k : ℝ) < a - (q : ℝ) := by
    filter_upwards [hleft_tend.eventually (gt_mem_nhds hidx_lo)] with k hk
    have hD_le : ((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum ≤ D₀' :=
      (List.le_sum_of_mem (List.mem_map.mpr
        ⟨(defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt),
          List.getElem_mem _, rfl⟩)).trans (hdef_bd k)
    have hnum_le : ((((τ k).val : ℤ) +
        (segmentOffset hStar (defects k) (counts k) idx.val : ℤ) +
        (((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum : ℤ) : ℤ) : ℝ) ≤
        ((τ k).val : ℝ) + (segmentOffset hStar (defects k) (counts k) idx.val : ℝ) + (D₀' : ℝ) := by
      simp only [Int.cast_add, Int.cast_natCast]
      have : (((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum : ℝ) ≤ D₀' := by
        exact_mod_cast hD_le
      linarith
    have hN_pos : (0 : ℝ) < N k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (N k)))
    calc _ ≤ (((τ k).val : ℝ) + (segmentOffset hStar (defects k) (counts k) idx.val : ℝ) +
          (D₀' : ℝ)) / (N k : ℝ) := div_le_div_of_nonneg_right hnum_le hN_pos.le
      _ = (((τ k).val : ℝ) + (segmentOffset hStar (defects k) (counts k) idx.val : ℝ)) /
          (N k : ℝ) + (D₀' : ℝ) / (N k : ℝ) := by rw [add_div]
      _ < a - (q : ℝ) := hk
  have hright_tend : Tendsto (fun k ↦
      ((((τ k).val : ℤ) + (segmentOffset hStar (defects k) (counts k) idx.val : ℤ) +
        (((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum : ℤ) +
        (((counts k)[idx.val]'(by rw [(hlen k).2]; exact idx.isLt) * hStar : ℕ) : ℤ) : ℤ) : ℝ) /
        (N k : ℝ)) atTop (nhds zNext) := by
    by_cases hnext : idx.val + 1 < S
    · have hcongr : (fun k ↦ ((((τ k).val : ℤ) +
          (segmentOffset hStar (defects k) (counts k) idx.val : ℤ) +
          (((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum : ℤ) +
          (((counts k)[idx.val]'(by rw [(hlen k).2]; exact idx.isLt) * hStar : ℕ) : ℤ) : ℤ) : ℝ) /
          (N k : ℝ)) =
          fun k ↦ (((τ k).val : ℝ) +
            (segmentOffset hStar (defects k) (counts k) (idx.val + 1) : ℝ)) / (N k : ℝ) := by
        ext k
        have hlen_k : (defects k).length = (counts k).length := by
          rw [(hlen k).1, (hlen k).2]
        have htake1 := segmentOffset_eq_take_sum hStar hlen_k idx.val
          (by rw [(hlen k).1]; exact idx.isLt.le)
        have htake2 := segmentOffset_eq_take_sum hStar hlen_k (idx.val + 1)
          (by rw [(hlen k).1]; exact hnext.le)
        have hd_take : (defects k).take (idx.val + 1) =
            (defects k).take idx.val ++
              [(defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)] :=
          list_take_add_one_eq _ (by rw [(hlen k).1]; exact idx.isLt)
        have hc_take : (counts k).take (idx.val + 1) =
            (counts k).take idx.val ++
              [(counts k)[idx.val]'(by rw [(hlen k).2]; exact idx.isLt)] :=
          list_take_add_one_eq _ (by rw [(hlen k).2]; exact idx.isLt)
        have hlen_t : ((defects k).take idx.val).length = ((counts k).take idx.val).length := by
          simp [List.length_take, hlen_k]
        have hseg_eq : segmentOffset hStar (defects k) (counts k) (idx.val + 1) =
            segmentOffset hStar (defects k) (counts k) idx.val +
              ((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum +
              (counts k)[idx.val]'(by rw [(hlen k).2]; exact idx.isLt) * hStar := by
          rw [htake2, hd_take, hc_take, modulatedBlocks_append hStar hlen_t,
            modulatedBlocks_singleton, List.sum_append, List.sum_append, List.sum_replicate,
            smul_eq_mul, ← htake1]
          omega
        rw [hseg_eq]
        simp only [Int.cast_add, Int.cast_natCast, Nat.cast_add]
        ring
      rw [hcongr]
      simpa [zNext, hnext] using hz_tend ⟨idx.val + 1, hnext⟩
    · have hlast_idx : idx.val + 1 = S := by omega
      have hcongr : (fun k ↦ ((((τ k).val : ℤ) +
          (segmentOffset hStar (defects k) (counts k) idx.val : ℤ) +
          (((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum : ℤ) +
          (((counts k)[idx.val]'(by rw [(hlen k).2]; exact idx.isLt) * hStar : ℕ) : ℤ) : ℤ) : ℝ) /
          (N k : ℝ)) =
          fun k ↦ ((τ k).val : ℝ) / (N k : ℝ) + 1 := by
        ext k
        have hlen_k : (defects k).length = (counts k).length := by
          rw [(hlen k).1, (hlen k).2]
        have htake1 := segmentOffset_eq_take_sum hStar hlen_k idx.val
          (by rw [(hlen k).1]; exact idx.isLt.le)
        have hd_take : (defects k).take (idx.val + 1) = defects k :=
          List.take_of_length_le (by rw [(hlen k).1, hlast_idx])
        have hc_take : (counts k).take (idx.val + 1) = counts k :=
          List.take_of_length_le (by rw [(hlen k).2, hlast_idx])
        have htake_d1 : (defects k).take (idx.val + 1) =
            (defects k).take idx.val ++
              [(defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)] :=
          list_take_add_one_eq _ (by rw [(hlen k).1]; exact idx.isLt)
        have htake_c1 : (counts k).take (idx.val + 1) =
            (counts k).take idx.val ++
              [(counts k)[idx.val]'(by rw [(hlen k).2]; exact idx.isLt)] :=
          list_take_add_one_eq _ (by rw [(hlen k).2]; exact idx.isLt)
        have hlen_t : ((defects k).take idx.val).length = ((counts k).take idx.val).length := by
          simp [List.length_take, hlen_k]
        have htot : segmentOffset hStar (defects k) (counts k) idx.val +
            ((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum +
            (counts k)[idx.val]'(by rw [(hlen k).2]; exact idx.isLt) * hStar = N k := by
          rw [← hsum k]
          conv_rhs =>
            rw [← hc_take, ← hd_take, htake_d1, htake_c1,
              modulatedBlocks_append hStar hlen_t, modulatedBlocks_singleton,
              List.sum_append, List.sum_append, List.sum_replicate, smul_eq_mul, ← htake1]
          omega
        have hN_ne : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N k))
        calc ((((τ k).val : ℤ) +
              (segmentOffset hStar (defects k) (counts k) idx.val : ℤ) +
              (((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum : ℤ) +
              (((counts k)[idx.val]'(by rw [(hlen k).2]; exact idx.isLt) * hStar : ℕ) : ℤ) : ℤ) :
              ℝ) /
              (N k : ℝ)
            = (((τ k).val : ℝ) + (N k : ℝ)) / (N k : ℝ) := by
              congr 1
              exact_mod_cast (by omega :
                ((τ k).val : ℤ) + (segmentOffset hStar (defects k) (counts k) idx.val : ℤ) +
                (((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum : ℤ) +
                (((counts k)[idx.val]'(by rw [(hlen k).2]; exact idx.isLt) * hStar : ℕ) : ℤ) =
                ((τ k).val : ℤ) + (N k : ℤ))
          _ = ((τ k).val : ℝ) / (N k : ℝ) + 1 := by rw [add_div, div_self hN_ne]
      rw [hcongr]
      simpa [zNext, hnext, z₀] using (hz_tend ⟨0, hS⟩).add tendsto_const_nhds
  have hev_hi : ∀ᶠ k in atTop, b - (q : ℝ) <
      ((((τ k).val : ℤ) + (segmentOffset hStar (defects k) (counts k) idx.val : ℤ) +
        (((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum : ℤ) +
        (((counts k)[idx.val]'(by rw [(hlen k).2]; exact idx.isLt) * hStar : ℕ) : ℤ) : ℤ) : ℝ) /
        (N k : ℝ) :=
    hright_tend.eventually (lt_mem_nhds hidx_hi)
  filter_upwards [hev_lo, hev_hi] with k hk_lo hk_hi y hy
  let lo_k : ℝ := ((((τ k).val : ℤ) +
      (segmentOffset hStar (defects k) (counts k) idx.val : ℤ) +
      (((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum : ℤ) : ℤ) : ℝ) /
      (N k : ℝ)
  let hi_k : ℝ := ((((τ k).val : ℤ) +
      (segmentOffset hStar (defects k) (counts k) idx.val : ℤ) +
      (((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum : ℤ) +
      (((counts k)[idx.val]'(by rw [(hlen k).2]; exact idx.isLt) * hStar : ℕ) : ℤ) : ℤ) : ℝ) /
      (N k : ℝ)
  have hy_sub : y - (q : ℝ) ∈ Set.Ioc lo_k hi_k :=
    ⟨hk_lo.trans_le (sub_le_sub_right hy.1 (q : ℝ)),
      (sub_le_sub_right hy.2 (q : ℝ)).trans hk_hi.le⟩
  have hseg_eval := phaseProfile_eq_on_modulatedBlocks_segment (hStar := hStar)
    (by rw [(hlen k).1, (hlen k).2]) (hD k)
    (fun M hMk ↦ ⟨(hM k M hMk).1, by have := (hM k M hMk).2; omega⟩) (hsum k) (hrep k)
    (idx := idx.val) (by rw [(hlen k).1]; exact idx.isLt) hy_sub
  have hseg_v : ((((τ k).val : ℤ) + (segmentOffset hStar (defects k) (counts k) idx.val : ℤ) +
      (((defects k)[idx.val]'(by rw [(hlen k).1]; exact idx.isLt)).sum : ℤ) : ℤ) :
      ZMod (2 * hStar)) =
      v idx := by
    have hlen_k : (defects k).length = (counts k).length := by rw [(hlen k).1, (hlen k).2]
    have hseg_c := segmentOffset_cast_eq (hStar := hStar) hlen_k
      (fun M hMk ↦ (hM k M hMk).1) (idx := idx.val) (by rw [(hlen k).1]; exact idx.isLt.le)
    simp only [Int.cast_add, Int.cast_natCast]
    rw [ht₀ k, hseg_c, hj_seg k idx]
    dsimp only [v]
    have hsum_split : (∑ a : Fin S, if a ≤ idx then j_seg a else 0) =
        (∑ m : Fin idx.val,
          (((defects k)[m.val]'(by rw [(hlen k).1]; exact m.isLt.trans idx.isLt)).sum :
            ZMod (2 * hStar))) + j_seg idx := by
      have hsub_sum : (∑ m : Fin idx.val,
          (((defects k)[m.val]'(by rw [(hlen k).1]; exact m.isLt.trans idx.isLt)).sum :
            ZMod (2 * hStar))) = ∑ m : Fin idx.val, j_seg ⟨m.val, m.isLt.trans idx.isLt⟩ :=
        Finset.sum_congr rfl fun m _ ↦ hj_seg k ⟨m.val, m.isLt.trans idx.isLt⟩
      rw [hsub_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hsplit : (∑ a ∈ Finset.univ.filter (fun a : Fin S ↦ a ≤ idx), j_seg a) =
          (∑ a ∈ Finset.Iio idx, j_seg a) + j_seg idx := by
        have hflt : (Finset.univ.filter fun a : Fin S ↦ a ≤ idx) = insert idx (Finset.Iio idx) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_Iio]
          exact le_iff_eq_or_lt
        rw [hflt, Finset.sum_insert (by simp), add_comm]
      rw [hsplit]
      congr 1
      refine (Finset.sum_bij
        (fun (m : Fin idx.val) _ ↦ (⟨m.val, m.isLt.trans idx.isLt⟩ : Fin S))
        (fun m _ ↦ Finset.mem_Iio.mpr (by simp [Fin.lt_def]))
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b hb ↦ ⟨⟨b.val, Fin.lt_def.mp (Finset.mem_Iio.mp hb)⟩, Finset.mem_univ _,
          Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hsum_split]
    ring
  have hy_eq : y = (y - (q : ℝ)) + (q : ℝ) := by ring
  rw [TwistedStepProfile.castTwist_toFun_apply, hr_eq y hy, ← hseg_v]
  conv_lhs => rw [hy_eq]
  rw [(phaseProfile hStar (σ k)).twist_add_int (y - (q : ℝ)) q, hseg_eval, hN_mod k]

/-! ### Bolzano–Weierstrass compactness and Theorem 3.8 extraction -/

/-- Full modulated-block subsequence extraction: given an equibounded spin sequence `σ m` on
`ZMod (N m)` with `N m → ∞` and `(N m : ZMod (2 * hStar)) = j`, extracts a strictly monotone
subsequence `φ`, a limit twisted step profile `r`, and rotated/merged `modulatedBlocks`
presentations `(τ, defects, counts)` such that `σ (φ k)` converges to `r` in the sense of
`ConvergesToPhaseProfile`, every periodic run length diverges to `∞`, every defect block sum stays
below `D₀`, and each macroscopic jump `r.jumpSize x` on `(0, 1]` equals the sum of coalescing
microscopic defect residues. -/
theorem exists_subseq_modulatedBlocks_extraction {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j)
    (σ : ∀ m, ZMod (N m) → Bool) {C₁ : ℝ}
    (hE_bd : ∀ m, renormalizedEnergy (N m) p J hStar (σ m) ≤ C₁) :
    ∃ (φ : ℕ → ℕ) (r : TwistedStepProfile (2 * hStar) j)
      (S D₀ : ℕ) (defects : ℕ → List (List ℕ)) (counts : ℕ → List ℕ),
      0 < S ∧ StrictMono φ ∧
      ConvergesToPhaseProfile (fun k ↦ hN_mod (φ k)) (fun k ↦ σ (φ k)) r ∧
      (∀ k, (defects k).length = S ∧ (counts k).length = S) ∧
      (∀ k, ∀ D ∈ defects k, Even D.length ∧ ∀ b ∈ D, 0 < b) ∧
      (∀ k, ∀ M ∈ counts k, Even M ∧ 2 ≤ M) ∧
      (∀ k, ((defects k).map List.sum).sum ≤ D₀) ∧
      (∀ k, (modulatedBlocks hStar (defects k) (counts k)).sum = N (φ k)) ∧
      (∀ k, energy (N (φ k)) p J (σ (φ k)) =
        energy (modulatedBlocks hStar (defects k) (counts k)).sum p J
          (stateOfBlocks (modulatedBlocks hStar (defects k) (counts k)))) ∧
      (∀ idx : Fin S,
        Tendsto (fun k ↦ (counts k)[idx.val]?.elim 0 id) atTop atTop) ∧
      (∃ (x_lim : Fin S → ℝ) (j_seg : Fin S → ZMod (2 * hStar)),
        (∀ idx : Fin S, x_lim idx ∈ Set.Ioc (0 : ℝ) 1) ∧
        (∀ k (idx : Fin S),
          (((defects k)[idx.val]?.elim [] id).sum : ZMod (2 * hStar)) = j_seg idx) ∧
        (∀ x ∈ Set.Ioc (0 : ℝ) 1,
          r.jumpSize x = ∑ idx ∈ Finset.univ.filter (fun idx : Fin S ↦ x_lim idx = x), j_seg idx))
    := by
  have : NeZero (2 * hStar) := ⟨by have := NeZero.ne hStar; omega⟩
  obtain ⟨φ₀, S, D₀, τ₀, defs₀, cnts₀, hS_pos, hφ₀_mono, hlen₀, hD₀, hM₀, hdef_bd₀, hsum₀, hrep₀,
      hE₀, hcnt_top₀⟩ :=
    exists_subseq_merged_modulated_blocks hp hJ hregime huniq hN_top σ hE_bd
  let zSeq : ℕ → Fin S → ℝ := fun k idx ↦
    (((τ₀ k).val : ℝ) + (segmentOffset hStar (defs₀ k) (cnts₀ k) idx.val : ℝ)) / (N (φ₀ k) : ℝ)
  have hz_mem : ∀ k : ℕ, zSeq k ∈ Set.pi Set.univ fun _ : Fin S ↦ Set.Icc (0 : ℝ) 2 := by
    intro k idx _
    have hN_pos : (0 : ℝ) < N (φ₀ k) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have hτ_lt : (τ₀ k).val < N (φ₀ k) := ZMod.val_lt (τ₀ k)
    have hseg_le : segmentOffset hStar (defs₀ k) (cnts₀ k) idx.val ≤ N (φ₀ k) := by
      have hlen_k : (defs₀ k).length = (cnts₀ k).length := by rw [(hlen₀ k).1, (hlen₀ k).2]
      have hadd := segmentOffset_add_le_sum hStar hlen_k (by rw [(hlen₀ k).1]; exact idx.isLt)
      rw [hsum₀ k] at hadd
      omega
    have hsum_le : ((τ₀ k).val : ℝ) +
        (segmentOffset hStar (defs₀ k) (cnts₀ k) idx.val : ℝ) ≤ 2 * (N (φ₀ k) : ℝ) := by
      have h1 : ((τ₀ k).val : ℝ) ≤ N (φ₀ k) := (Nat.cast_lt.mpr hτ_lt).le
      have h2 : (segmentOffset hStar (defs₀ k) (cnts₀ k) idx.val : ℝ) ≤ N (φ₀ k) := by
        exact_mod_cast hseg_le
      linarith
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hN_pos.le, ?_⟩
    exact (div_le_iff₀ hN_pos).mpr hsum_le
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin S ↦ Set.Icc (0 : ℝ) 2) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨z₀, _, ψ₁, hψ₁_mono, hψ₁_tend⟩ := hcomp.tendsto_subseq hz_mem
  have hψ₁_coord : ∀ idx : Fin S, Tendsto (fun m ↦ zSeq (ψ₁ m) idx) atTop (nhds (z₀ idx)) :=
    tendsto_pi_nhds.mp hψ₁_tend
  have hz₀_mono : ∀ a b : Fin S, a ≤ b → z₀ a ≤ z₀ b := fun a b hab ↦ by
    refine le_of_tendsto_of_tendsto (hψ₁_coord a) (hψ₁_coord b) (Eventually.of_forall fun m ↦ ?_)
    have hN_pos : (0 : ℝ) < N (φ₀ (ψ₁ m)) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    have hseg := segmentOffset_mono (hStar := hStar)
      (by rw [(hlen₀ (ψ₁ m)).1, (hlen₀ (ψ₁ m)).2]) hab
    exact add_le_add_right (by exact_mod_cast hseg) _
  have hz₀_bd : ∀ a : Fin S, z₀ a ≤ z₀ ⟨0, hS_pos⟩ + 1 := fun a ↦ by
    refine le_of_tendsto_of_tendsto (hψ₁_coord a) ((hψ₁_coord ⟨0, hS_pos⟩).add tendsto_const_nhds)
      (Eventually.of_forall fun m ↦ ?_)
    have hN_pos : (0 : ℝ) < N (φ₀ (ψ₁ m)) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have hseg_le : segmentOffset hStar (defs₀ (ψ₁ m)) (cnts₀ (ψ₁ m)) a.val ≤
        N (φ₀ (ψ₁ m)) := by
      have hlen_k : (defs₀ (ψ₁ m)).length = (cnts₀ (ψ₁ m)).length := by
        rw [(hlen₀ (ψ₁ m)).1, (hlen₀ (ψ₁ m)).2]
      have hadd := segmentOffset_add_le_sum hStar hlen_k (by rw [(hlen₀ (ψ₁ m)).1]; exact a.isLt)
      rw [hsum₀ (ψ₁ m)] at hadd
      omega
    have h0_eq : zSeq (ψ₁ m) ⟨0, hS_pos⟩ = ((τ₀ (ψ₁ m)).val : ℝ) / (N (φ₀ (ψ₁ m)) : ℝ) := by
      simp [zSeq]
    dsimp only
    rw [h0_eq]
    dsimp only [zSeq]
    rw [add_div]
    refine add_le_add le_rfl ((div_le_one hN_pos).mpr ?_)
    exact_mod_cast hseg_le
  let modFn : ℕ → ZMod (2 * hStar) × (Fin S → ZMod (2 * hStar)) := fun m ↦
    (((τ₀ (ψ₁ m)).val : ZMod (2 * hStar)),
      fun idx ↦ (((defs₀ (ψ₁ m))[idx.val]'(by
        rw [(hlen₀ (ψ₁ m)).1]; exact idx.isLt)).sum : ZMod (2 * hStar)))
  obtain ⟨⟨t₀, j_seg⟩, hinf_mod⟩ := Finite.exists_infinite_fiber modFn
  obtain ⟨ψ₂, hψ₂_mono, hψ₂_eq⟩ := Nat.exists_strictMono_subsequence fun B ↦ by
    obtain ⟨m, hm_mem, hm_gt⟩ := (Set.infinite_coe_iff.mp hinf_mod).exists_gt B
    exact ⟨m, hm_gt, hm_mem⟩
  let φ : ℕ → ℕ := fun k ↦ φ₀ (ψ₁ (ψ₂ k))
  let τ : ∀ k, ZMod (N (φ k)) := fun k ↦ τ₀ (ψ₁ (ψ₂ k))
  let defects : ℕ → List (List ℕ) := fun k ↦ defs₀ (ψ₁ (ψ₂ k))
  let counts : ℕ → List ℕ := fun k ↦ cnts₀ (ψ₁ (ψ₂ k))
  have hφ_strict : StrictMono φ := hφ₀_mono.comp (hψ₁_mono.comp hψ₂_mono)
  have ht₀_eq : ∀ k, ((τ k).val : ZMod (2 * hStar)) = t₀ := fun k ↦
    congrArg Prod.fst (hψ₂_eq k)
  have hj_eq : ∀ k (idx : Fin S),
      (((defects k)[idx.val]'(by rw [(hlen₀ _).1]; exact idx.isLt)).sum : ZMod (2 * hStar)) =
        j_seg idx := fun k idx ↦
    congrFun (congrArg Prod.snd (hψ₂_eq k)) idx
  have hj_sum : (∑ a : Fin S, j_seg a) = j := by
    have hlen_0 : (defects 0).length = (counts 0).length := by rw [(hlen₀ _).1, (hlen₀ _).2]
    have htake : segmentOffset hStar (defects 0) (counts 0) (defects 0).length = N (φ 0) := by
      rw [segmentOffset_eq_take_sum hStar hlen_0 _ le_rfl, List.take_of_length_le le_rfl,
        List.take_of_length_le hlen_0.symm.le, hsum₀ (ψ₁ (ψ₂ 0))]
    have hcast := segmentOffset_cast_eq (hStar := hStar) hlen_0
      (fun M hMk ↦ (hM₀ (ψ₁ (ψ₂ 0)) M hMk).1) le_rfl
    rw [htake, hN_mod (φ 0)] at hcast
    have hsum_eq : (∑ m : Fin (defects 0).length,
        (((defects 0)[m.val]'m.isLt).sum : ZMod (2 * hStar))) = ∑ b : Fin S, j_seg b :=
      Finset.sum_bij
        (fun (m : Fin (defects 0).length) _ ↦
          (⟨m.val, (hlen₀ (ψ₁ (ψ₂ 0))).1 ▸ m.isLt⟩ : Fin S))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.val, (hlen₀ (ψ₁ (ψ₂ 0))).1.symm ▸ b.isLt⟩, Finset.mem_univ _,
          Fin.ext rfl⟩)
        (fun m _ ↦ hj_eq 0 ⟨m.val, (hlen₀ (ψ₁ (ψ₂ 0))).1 ▸ m.isLt⟩)
    exact hsum_eq.symm.trans hcast.symm
  let v : Fin S → ZMod (2 * hStar) := fun idx ↦ t₀ + ∑ a : Fin S, if a ≤ idx then j_seg a else 0
  let r : TwistedStepProfile (2 * hStar) j := limitProfile hS_pos z₀ v j
  have hN_sub_top : Tendsto (fun k ↦ N (φ k)) atTop atTop :=
    hN_top.comp hφ_strict.tendsto_atTop
  have hz_sub_tend : ∀ idx : Fin S,
      Tendsto (fun k ↦ (((τ k).val : ℝ) +
        (segmentOffset hStar (defects k) (counts k) idx.val : ℝ)) / (N (φ k) : ℝ))
        atTop (nhds (z₀ idx)) := fun idx ↦
    (hψ₁_coord idx).comp hψ₂_mono.tendsto_atTop
  have hconv : ConvergesToPhaseProfile (fun k ↦ hN_mod (φ k)) (fun k ↦ σ (φ k)) r :=
    limitProfile_converges hN_sub_top (fun k ↦ hN_mod (φ k)) hS_pos
      (fun k ↦ hlen₀ (ψ₁ (ψ₂ k))) (fun k ↦ hD₀ (ψ₁ (ψ₂ k))) (fun k ↦ hM₀ (ψ₁ (ψ₂ k)))
      (fun k ↦ hdef_bd₀ (ψ₁ (ψ₂ k))) (fun k ↦ hsum₀ (ψ₁ (ψ₂ k))) (fun k ↦ hrep₀ (ψ₁ (ψ₂ k)))
      ht₀_eq hj_eq hz_sub_tend hz₀_mono
  refine ⟨φ, r, S, D₀, defects, counts, hS_pos, hφ_strict, hconv,
    (fun k ↦ hlen₀ (ψ₁ (ψ₂ k))), (fun k ↦ hD₀ (ψ₁ (ψ₂ k))), (fun k ↦ hM₀ (ψ₁ (ψ₂ k))),
    (fun k ↦ hdef_bd₀ (ψ₁ (ψ₂ k))), (fun k ↦ hsum₀ (ψ₁ (ψ₂ k))), (fun k ↦ hE₀ (ψ₁ (ψ₂ k))),
    (fun idx ↦ (hcnt_top₀ idx).comp (hψ₁_mono.comp hψ₂_mono).tendsto_atTop), ?_⟩
  refine ⟨fun idx ↦ periodicWrap (z₀ idx), j_seg, fun idx ↦ periodicWrap_mem_Ioc _, ?_, ?_⟩
  · intro k idx
    have hlen_d : idx.val < (defects k).length := by rw [(hlen₀ _).1]; exact idx.isLt
    rw [List.getElem?_eq_getElem hlen_d, Option.elim_some, id_eq]
    exact hj_eq k idx
  · exact limitProfile_jumpSize_eq hS_pos hz₀_mono hz₀_bd t₀ j_seg hj_sum

/-- Bolzano–Weierstrass compactness corollary: every equibounded spin sequence `σ m` on
`ZMod (N m)` with `N m → ∞` and `(N m : ZMod (2 * hStar)) = j` admits a subsequence converging
to a `TwistedStepProfile (2 * hStar) j` both on compact subintervals (`ConvergesToPhaseProfile`)
and in the `L^1((0, 1])` metric (`TwistedStepProfile`). -/
theorem exists_subseq_convergesToPhaseProfile {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j)
    (σ : ∀ m, ZMod (N m) → Bool) {C₁ : ℝ}
    (hE_bd : ∀ m, renormalizedEnergy (N m) p J hStar (σ m) ≤ C₁) :
    ∃ (φ : ℕ → ℕ) (r : TwistedStepProfile (2 * hStar) j),
      StrictMono φ ∧
      ConvergesToPhaseProfile (fun k ↦ hN_mod (φ k)) (fun k ↦ σ (φ k)) r ∧
      Tendsto (fun k ↦ (phaseProfile hStar (σ (φ k))).castTwist (hN_mod (φ k)))
        atTop (𝓝 r) := by
  obtain ⟨φ, r, _, _, _, _, _, hφ, hconv, _⟩ :=
    exists_subseq_modulatedBlocks_extraction hp hJ hregime huniq hN_top hN_mod σ hE_bd
  exact ⟨φ, r, hφ, hconv, (tendsto_of_convergesToPhaseProfile hconv).1⟩

/-- Modulated-block subsequence extraction along a convergent spin sequence: given an equibounded
sequence `σ m` whose phase profiles converge in `TwistedStepProfile (2 * hStar) j` to `r`,
extracts a subsequence `φ` with rotated/merged `modulatedBlocks` presentations `(defects, counts)`
matching the target limit profile `r` and its jump sizes `r.jumpSize x`. -/
theorem exists_subseq_modulatedBlocks_of_tendsto {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j)
    (σ : ∀ m, ZMod (N m) → Bool) {r : TwistedStepProfile (2 * hStar) j}
    (hr : Tendsto (fun m ↦ (phaseProfile hStar (σ m)).castTwist (hN_mod m)) atTop (𝓝 r))
    {C₁ : ℝ} (hE_bd : ∀ m, renormalizedEnergy (N m) p J hStar (σ m) ≤ C₁) :
    ∃ (φ : ℕ → ℕ) (S D₀ : ℕ) (defects : ℕ → List (List ℕ)) (counts : ℕ → List ℕ),
      0 < S ∧ StrictMono φ ∧
      (∀ k, (defects k).length = S ∧ (counts k).length = S) ∧
      (∀ k, ∀ D ∈ defects k, Even D.length ∧ ∀ b ∈ D, 0 < b) ∧
      (∀ k, ∀ M ∈ counts k, Even M ∧ 2 ≤ M) ∧
      (∀ k, ((defects k).map List.sum).sum ≤ D₀) ∧
      (∀ k, (modulatedBlocks hStar (defects k) (counts k)).sum = N (φ k)) ∧
      (∀ k, energy (N (φ k)) p J (σ (φ k)) =
        energy (modulatedBlocks hStar (defects k) (counts k)).sum p J
          (stateOfBlocks (modulatedBlocks hStar (defects k) (counts k)))) ∧
      (∀ idx : Fin S,
        Tendsto (fun k ↦ (counts k)[idx.val]?.elim 0 id) atTop atTop) ∧
      (∃ (x_lim : Fin S → ℝ) (j_seg : Fin S → ZMod (2 * hStar)),
        (∀ idx : Fin S, x_lim idx ∈ Set.Ioc (0 : ℝ) 1) ∧
        (∀ k (idx : Fin S),
          (((defects k)[idx.val]?.elim [] id).sum : ZMod (2 * hStar)) = j_seg idx) ∧
        (∀ x ∈ Set.Ioc (0 : ℝ) 1,
          r.jumpSize x = ∑ idx ∈ Finset.univ.filter (fun idx : Fin S ↦ x_lim idx = x), j_seg idx))
    := by
  obtain ⟨φ, r_lim, S, D₀, defects, counts, hS_pos, hφ, hconv, hlen, hD, hM, hdef_bd,
      hsum, hE, hcnt_top, hlim⟩ :=
    exists_subseq_modulatedBlocks_extraction hp hJ hregime huniq hN_top hN_mod σ hE_bd
  have htend_lim : Tendsto (fun k ↦ (phaseProfile hStar (σ (φ k))).castTwist (hN_mod (φ k)))
      atTop (𝓝 r_lim) := (tendsto_of_convergesToPhaseProfile hconv).1
  have hr_sub : Tendsto (fun k ↦ (phaseProfile hStar (σ (φ k))).castTwist (hN_mod (φ k)))
      atTop (𝓝 r) := hr.comp hφ.tendsto_atTop
  have hreq : r_lim = r := tendsto_nhds_unique htend_lim hr_sub
  subst hreq
  exact ⟨φ, S, D₀, defects, counts, hS_pos, hφ, hlen, hD, hM, hdef_bd, hsum, hE, hcnt_top,
    hlim⟩

end Papers.arxiv_2503_16230

end
