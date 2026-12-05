module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Federico Corò, Giacomo
   Paesani, "The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs",
   arXiv:2504.04897, https://arxiv.org/abs/2504.04897. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04897.EternalVertexCover
public import Papers.arxiv_2504_04897.MelonGraph

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Reflection Symmetry and Small-`k` (`k = 1, 2`) Melon Graphs

This module provides:
1. The source/sink reflection automorphism `melonRevIso` of any `k`-melon graph, which preserves
   internal/external patterns on even paths and swaps `s`-paths with `t`-paths on odd paths.
2. Exact eternal vertex cover number of path graphs `P_{L+1}` (`evc = L`) and `1`-melon graphs
   (`oneMelon_evc_eq`).
3. Exact vertex cover and eternal vertex cover numbers of cycle graphs `C_N` (`N ≥ 3`,
   `evc = vc = (N + 1) / 2`) and `2`-melon graphs (`twoMelon_evc_eq_vc`).
-/

namespace Papers.arxiv_2504_04897

public section

section ReflectionSymmetry

/-- Vertex map reversing every path of a `k`-melon graph (swapping `source` and `sink`). -/
private def melonRevFun {k : ℕ} (len : Fin k → ℕ) : MelonVert len → MelonVert len
  | .source => .sink
  | .sink => .source
  | .inner i j => .inner i ⟨len i - 2 - j.1, by omega⟩

private lemma melonRevFun_involutive {k : ℕ} (len : Fin k → ℕ) (v : MelonVert len) :
    melonRevFun len (melonRevFun len v) = v := by
  cases v with
  | source => rfl
  | sink => rfl
  | inner i j =>
    dsimp [melonRevFun]
    exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))

private lemma melonRevFun_adj {k : ℕ} (len : Fin k → ℕ) {u v : MelonVert len}
    (h : (melonGraph len).Adj u v) :
    (melonGraph len).Adj (melonRevFun len u) (melonRevFun len v) := by
  cases u with
  | sink =>
    cases v with
    | sink => exact absurd h ((melonGraph len).loopless.irrefl _)
    | source =>
      exact ((melonGraph_adj_sink_source len).mpr ((melonGraph_adj_sink_source len).mp h)).symm
    | inner i j =>
      have hj0 := (melonGraph_adj_sink_inner len i j).mp h
      exact (melonGraph_adj_source_inner len i ⟨len i - 2 - j.1, by omega⟩).mpr
        (by dsimp; omega)
  | source =>
    cases v with
    | source => exact absurd h ((melonGraph len).loopless.irrefl _)
    | sink =>
      exact (melonGraph_adj_sink_source len).mpr ((melonGraph_adj_sink_source len).mp h.symm)
    | inner i j =>
      have hjL := (melonGraph_adj_source_inner len i j).mp h
      exact (melonGraph_adj_sink_inner len i ⟨len i - 2 - j.1, by omega⟩).mpr
        (by dsimp; omega)
  | inner i j =>
    cases v with
    | sink =>
      have hj0 := (melonGraph_adj_sink_inner len i j).mp h.symm
      exact ((melonGraph_adj_source_inner len i ⟨len i - 2 - j.1, by omega⟩).mpr
        (by dsimp; omega)).symm
    | source =>
      have hjL := (melonGraph_adj_source_inner len i j).mp h.symm
      exact ((melonGraph_adj_sink_inner len i ⟨len i - 2 - j.1, by omega⟩).mpr
        (by dsimp; omega)).symm
    | inner i' j' =>
      obtain ⟨rfl, hstep | hstep⟩ := (melonGraph_adj_inner_inner len i i' j j').mp h
      · exact (melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inr (by dsimp; omega)⟩
      · exact (melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl (by dsimp; omega)⟩

/-- The involutive graph automorphism of `melonGraph len` that swaps `source` and `sink` and
reverses each path `i`. -/
def melonRevIso {k : ℕ} (len : Fin k → ℕ) : melonGraph len ≃g melonGraph len where
  toFun := melonRevFun len
  invFun := melonRevFun len
  left_inv := melonRevFun_involutive len
  right_inv := melonRevFun_involutive len
  map_rel_iff' := by
    intro u v
    change (melonGraph len).Adj (melonRevFun len u) (melonRevFun len v) ↔ (melonGraph len).Adj u v
    constructor
    · intro h
      have := melonRevFun_adj len h
      rwa [melonRevFun_involutive, melonRevFun_involutive] at this
    · exact melonRevFun_adj len

@[simp]
theorem melonRevIso_source {k : ℕ} (len : Fin k → ℕ) :
    melonRevIso len .source = .sink := by rfl

@[simp]
theorem melonRevIso_sink {k : ℕ} (len : Fin k → ℕ) :
    melonRevIso len .sink = .source := by rfl

@[simp]
theorem melonRevIso_inner {k : ℕ} (len : Fin k → ℕ) (i : Fin k) (j : Fin (len i - 1)) :
    melonRevIso len (.inner i j) = .inner i ⟨len i - 2 - j.1, by omega⟩ := by rfl

@[simp]
theorem melonRevIso_involutive {k : ℕ} (len : Fin k → ℕ) (v : MelonVert len) :
    melonRevIso len (melonRevIso len v) = v :=
  melonRevFun_involutive len v

theorem melonRevIso_symm {k : ℕ} (len : Fin k → ℕ) :
    (melonRevIso len).symm = melonRevIso len := by
  ext v; rfl

end ReflectionSymmetry

section PathAndOneMelon

/-- Helper: a bijection `e : U ≃ U'` moving guards along edges yields `Defends`. -/
private lemma defends_of_equiv_small {V : Type*} {G : SimpleGraph V} {U U' : Set V} {v w : V}
    (hadj : G.Adj v w) (e : U ≃ U')
    (hmove : ∀ u : U, (e u).1 = u.1 ∨ G.Adj u.1 (e u).1)
    (hcross : ∃ u : U, (u.1 = v ∧ (e u).1 = w) ∨ (u.1 = w ∧ (e u).1 = v)) :
    Defends G U U' v w := by
  refine ⟨hadj, fun u ↦ (e u).1, ?_, ?_, hmove, hcross⟩
  · intro a b hab
    exact e.injective (Subtype.ext hab)
  · ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨u, rfl⟩; exact (e u).2
    · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp⟩

/-- The eternal vertex cover number of the path graph `P_{L+1}` (with `L ≥ 1` edges) is `L`. -/
theorem pathGraph_evc_eq (L : ℕ) (hL : 1 ≤ L) :
    eternalVertexCoverNum (SimpleGraph.pathGraph (L + 1)) = L := by
  classical
  apply le_antisymm
  · -- Upper bound: all `L`-element subsets `{h}ᶜ` form an eternal vertex cover class.
    let 𝒰 : Set (Set (Fin (L + 1))) := { U | ∃ h : Fin (L + 1), U = {h}ᶜ }
    have hcard : ∀ U ∈ 𝒰, U.encard = L := by
      rintro U ⟨h, rfl⟩
      rw [← (Set.toFinite _).cast_ncard_eq]
      congr 1
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_compl, Set.toFinset_singleton,
        Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
      omega
    have hne : 𝒰.Nonempty := ⟨{⟨0, by omega⟩}ᶜ, ⟨0, by omega⟩, rfl⟩
    have hclass : IsEternalVertexCoverClass (SimpleGraph.pathGraph (L + 1)) 𝒰 L := by
      refine ⟨hne, ?_, ?_⟩
      · rintro U hU
        refine ⟨?_, hcard U hU⟩
        obtain ⟨h, rfl⟩ := hU
        intro v w hadj
        by_cases hv : v = h
        · right; intro hw; exact hadj.ne (hv.trans hw.symm)
        · left; exact hv
      · rintro U ⟨h, rfl⟩ u v hadj
        by_cases hu : u = h
        · subst hu
          refine ⟨{v}ᶜ, ⟨v, rfl⟩, ?_⟩
          have hne_uv : u ≠ v := hadj.ne
          let f : ({u}ᶜ : Set (Fin (L + 1))) ≃ ({v}ᶜ : Set (Fin (L + 1))) :=
            { toFun := fun x ↦ ⟨if x.1 = v then u else x.1, by
                change (if x.1 = v then u else x.1) ≠ v
                split_ifs with hxv
                · exact hne_uv
                · exact hxv⟩
              invFun := fun y ↦ ⟨if y.1 = u then v else y.1, by
                change (if y.1 = u then v else y.1) ≠ u
                split_ifs with hyu
                · exact hne_uv.symm
                · exact hyu⟩
              left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
                dsimp only
                have hxu : x ≠ u := hx
                by_cases hxv : x = v
                · simp [hxv]
                · simp [hxv, hxu]
              right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
                dsimp only
                have hyv : y ≠ v := hy
                by_cases hyu : y = u
                · simp [hyu]
                · simp [hyu, hyv] }
          refine defends_of_equiv_small hadj f ?_ ?_
          · rintro ⟨x, hx⟩
            change (if x = v then u else x) = x ∨
              (SimpleGraph.pathGraph (L + 1)).Adj x (if x = v then u else x)
            split_ifs with hxv
            · subst hxv; exact Or.inr hadj.symm
            · exact Or.inl rfl
          · refine ⟨⟨v, hne_uv.symm⟩, Or.inr ⟨rfl, ?_⟩⟩
            change (if v = v then u else v) = u
            simp
        · by_cases hv : v = h
          · subst hv
            refine ⟨{u}ᶜ, ⟨u, rfl⟩, ?_⟩
            have hne_uv : u ≠ v := hadj.ne
            let f : ({v}ᶜ : Set (Fin (L + 1))) ≃ ({u}ᶜ : Set (Fin (L + 1))) :=
              { toFun := fun x ↦ ⟨if x.1 = u then v else x.1, by
                  change (if x.1 = u then v else x.1) ≠ u
                  split_ifs with hxu
                  · exact hne_uv.symm
                  · exact hxu⟩
                invFun := fun y ↦ ⟨if y.1 = v then u else y.1, by
                  change (if y.1 = v then u else y.1) ≠ v
                  split_ifs with hyv
                  · exact hne_uv
                  · exact hyv⟩
                left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
                  dsimp only
                  have hxv : x ≠ v := hx
                  by_cases hxu : x = u
                  · simp [hxu]
                  · simp [hxu, hxv]
                right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
                  dsimp only
                  have hyu : y ≠ u := hy
                  by_cases hyv : y = v
                  · simp [hyv]
                  · simp [hyv, hyu] }
            refine defends_of_equiv_small hadj f ?_ ?_
            · rintro ⟨x, hx⟩
              change (if x = u then v else x) = x ∨
                (SimpleGraph.pathGraph (L + 1)).Adj x (if x = u then v else x)
              split_ifs with hxu
              · subst hxu; exact Or.inr hadj
              · exact Or.inl rfl
            · refine ⟨⟨u, hne_uv⟩, Or.inl ⟨rfl, ?_⟩⟩
              change (if u = u then v else u) = v
              simp
          · exact ⟨{h}ᶜ, ⟨h, rfl⟩, defends_of_mem_both hadj hu hv⟩
    exact hclass.eternalVertexCoverNum_le
  · -- Lower bound: if an EVC class has size `< L`, minimizing the rightmost hole gives a
    -- contradiction.
    obtain ⟨𝒰, hne_𝒰, hcov_𝒰, hdef_𝒰⟩ :=
      eternalVertexCoverNum_exists (SimpleGraph.pathGraph (L + 1))
    by_contra hlt
    push Not at hlt
    set m := (eternalVertexCoverNum (SimpleGraph.pathGraph (L + 1))).toNat
    have hm_coe : (m : ℕ∞) = eternalVertexCoverNum (SimpleGraph.pathGraph (L + 1)) :=
      ENat.natCast_toNat (eternalVertexCoverNum_ne_top_of_finite _)
    have hm_lt : m < L := by
      rw [← hm_coe] at hlt
      exact_mod_cast hlt
    have hcard_eq : ∀ U ∈ 𝒰, U.ncard = m := by
      intro U hU
      have h := (hcov_𝒰 U hU).2
      rw [← (Set.toFinite U).cast_ncard_eq, ← hm_coe] at h
      exact_mod_cast h
    have holes_ge_two : ∀ U ∈ 𝒰, 2 ≤ (Uᶜ.toFinset).card := by
      intro U hU
      have h1 : U.toFinset.card = m := by
        rw [← Set.ncard_eq_toFinset_card']; exact hcard_eq U hU
      have h2 : (Uᶜ.toFinset).card = (L + 1) - U.toFinset.card := by
        rw [Set.toFinset_compl, Finset.card_compl, Fintype.card_fin]
      omega
    have holes_nonempty : ∀ U ∈ 𝒰, (Uᶜ.toFinset).Nonempty := fun U hU ↦
      Finset.card_pos.mp (by have := holes_ge_two U hU; omega)
    let S : Set ℕ := { r | ∃ U ∈ 𝒰, ∃ hne : (Uᶜ.toFinset).Nonempty,
      ((Uᶜ.toFinset).max' hne).1 = r }
    have hS_ne : S.Nonempty := by
      obtain ⟨U₀, hU₀⟩ := hne_𝒰
      exact ⟨_, U₀, hU₀, holes_nonempty U₀ hU₀, rfl⟩
    let r₀ := Nat.find hS_ne
    obtain ⟨U, hU, hneU, hr₀_eq⟩ := Nat.find_spec hS_ne
    have hr₀_min : ∀ U' ∈ 𝒰, ∀ hne' : (U'ᶜ.toFinset).Nonempty,
        r₀ ≤ ((U'ᶜ.toFinset).max' hne').1 := fun U' hU' hne' ↦
      Nat.find_min' hS_ne ⟨U', hU', hne', rfl⟩
    set r : Fin (L + 1) := (Uᶜ.toFinset).max' hneU
    have hr_notMem : r ∉ U := by
      have hmem : r ∈ Uᶜ.toFinset := Finset.max'_mem (Uᶜ.toFinset) hneU
      rwa [Set.mem_toFinset] at hmem
    have hr_max : ∀ x : Fin (L + 1), r.1 < x.1 → x ∈ U := by
      intro x hx
      by_contra hxn
      have hle : x ≤ r := Finset.le_max' (Uᶜ.toFinset) x (by simpa using hxn)
      exact Nat.not_le.mpr hx hle
    have hr_pos : 1 ≤ r.1 := by
      by_contra h0
      have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      have hsub : Uᶜ.toFinset ⊆ {r} := by
        intro x hx
        rw [Finset.mem_singleton]
        have hle : x ≤ r := Finset.le_max' (Uᶜ.toFinset) x hx
        exact Fin.ext (by rw [hr0] at hle ⊢; exact Nat.le_zero.mp hle)
      have hle1 : (Uᶜ.toFinset).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have := holes_ge_two U hU
      omega
    let prev : Fin (L + 1) := ⟨r.1 - 1, by omega⟩
    have hadj : (SimpleGraph.pathGraph (L + 1)).Adj prev r := by
      rw [SimpleGraph.pathGraph_adj]
      left; dsimp [prev]; omega
    obtain ⟨U', hU', _, φ, hφ_inj, hφ_range, hmove, hcross⟩ := hdef_𝒰 U hU prev r hadj
    have hprev_mem : prev ∈ U := by
      rcases (hcov_𝒰 U hU).1 hadj with h | h
      · exact h
      · exact absurd h hr_notMem
    have hφ_prev : φ ⟨prev, hprev_mem⟩ = r := by
      obtain ⟨x, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩ := hcross
      · have hxeq : x = ⟨prev, hprev_mem⟩ := Subtype.ext hx1
        rw [← hxeq]; exact hx2
      · exfalso; exact hr_notMem (hx1 ▸ x.2)
    let tail : Finset (Fin (L + 1)) := Finset.univ.filter (fun x ↦ r.1 < x.1)
    have htail_maps : ∀ x ∈ tail, ∃ hx : x ∈ U, φ ⟨x, hx⟩ ∈ tail := by
      intro x hx
      have hxgt : r.1 < x.1 := (Finset.mem_filter.mp hx).2
      have hxU : x ∈ U := hr_max x hxgt
      refine ⟨hxU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hne_r : φ ⟨x, hxU⟩ ≠ r := by
        intro heq
        have := hφ_inj (heq.trans hφ_prev.symm)
        have hv : x.1 = prev.1 := congrArg (fun z : U ↦ z.1.1) this
        dsimp [prev] at hv; omega
      rcases hmove ⟨x, hxU⟩ with heq | hstep
      · dsimp only at heq; rw [heq]; exact hxgt
      · dsimp only at hstep
        rw [SimpleGraph.pathGraph_adj] at hstep
        have : (φ ⟨x, hxU⟩).1 ≠ r.1 := fun h ↦ hne_r (Fin.ext h)
        omega
    have htail_sub : ∀ y ∈ tail, y ∈ U' := by
      let g : tail → tail := fun ⟨x, hx⟩ ↦
        ⟨φ ⟨x, (htail_maps x hx).1⟩, (htail_maps x hx).2⟩
      have hg_inj : Function.Injective g := by
        rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
        have h1 : φ ⟨x₁, (htail_maps x₁ hx₁).1⟩ = φ ⟨x₂, (htail_maps x₂ hx₂).1⟩ :=
          congrArg Subtype.val heq
        have h2 := hφ_inj h1
        exact Subtype.ext (Subtype.mk.inj h2)
      have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
      intro y hy
      obtain ⟨⟨x, hx⟩, hgx⟩ := hg_surj ⟨y, hy⟩
      have hy_eq : φ ⟨x, (htail_maps x hx).1⟩ = y := congrArg Subtype.val hgx
      rw [← hφ_range]
      exact ⟨⟨x, (htail_maps x hx).1⟩, hy_eq⟩
    have hr_mem' : r ∈ U' := hφ_range ▸ ⟨⟨prev, hprev_mem⟩, hφ_prev⟩
    have hneU' := holes_nonempty U' hU'
    set r' := (U'ᶜ.toFinset).max' hneU'
    have hr'_notMem : r' ∉ U' := by
      have hmem : r' ∈ U'ᶜ.toFinset := Finset.max'_mem (U'ᶜ.toFinset) hneU'
      rwa [Set.mem_toFinset] at hmem
    have hr'_lt : r'.1 < r.1 := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact hr'_notMem (Fin.ext heq ▸ hr_mem')
      · exact hr'_notMem (htail_sub r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
    have hmin := hr₀_min U' hU' hneU'
    omega

/-- **Base case `k = 1`**: the eternal vertex cover number of a `1`-melon graph of length `L ≥ 1`
equals `L`. -/
theorem oneMelon_evc_eq {len : Fin 1 → ℕ} (hpos : 1 ≤ len 0) :
    eternalVertexCoverNum (melonGraph len) = len 0 := by
  rw [eternalVertexCoverNum_congr (oneMelonIsoPathGraph len hpos)]
  exact pathGraph_evc_eq (len 0) hpos

end PathAndOneMelon

section CycleAndTwoMelon

/-- The cycle graph `C_N` on `Fin N` (`N ≥ 3`). -/
def cycleGraph (N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ ((u.1 + 1) % N = v.1 ∨ (v.1 + 1) % N = u.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Map from a `2`-melon graph with lengths `len` to `Fin (len 0 + len 1)`. -/
private def twoMelonToCycleFun {len : Fin 2 → ℕ} (hsimple : IsSimpleMelonLengths len) :
    MelonVert len → Fin (len 0 + len 1)
  | .sink => ⟨0, by have := hsimple.1 0; omega⟩
  | .source => ⟨len 0, by have := hsimple.1 1; omega⟩
  | .inner i j =>
    if hi : i = 0 then
      ⟨j.1 + 1, by subst hi; have := hsimple.1 1; omega⟩
    else
      ⟨len 0 + len 1 - 1 - j.1, by
        have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
        subst hi1; have := hsimple.1 0; omega⟩

/-- Inverse map from `Fin (len 0 + len 1)` to `MelonVert len`. -/
private def cycleToTwoMelonFun {len : Fin 2 → ℕ} :
    Fin (len 0 + len 1) → MelonVert len := fun x ↦
  if h0 : x.1 = 0 then .sink
  else if hlt : x.1 < len 0 then .inner 0 ⟨x.1 - 1, by omega⟩
  else if heq : x.1 = len 0 then .source
  else .inner 1 ⟨len 0 + len 1 - 1 - x.1, by omega⟩

private lemma twoMelonToCycle_left_inv {len : Fin 2 → ℕ} (hsimple : IsSimpleMelonLengths len)
    (v : MelonVert len) :
    cycleToTwoMelonFun (twoMelonToCycleFun hsimple v) = v := by
  have hpos0 : 1 ≤ len 0 := hsimple.1 0
  have hpos1 : 1 ≤ len 1 := hsimple.1 1
  cases v with
  | sink => simp [twoMelonToCycleFun, cycleToTwoMelonFun]
  | source =>
    have hne0 : len 0 ≠ 0 := by omega
    simp [twoMelonToCycleFun, cycleToTwoMelonFun, hne0]
  | inner i j =>
    by_cases hi : i = 0
    · subst hi
      have hne0 : j.1 + 1 ≠ 0 := Nat.succ_ne_zero _
      have hlt : j.1 + 1 < len 0 := by omega
      simp only [twoMelonToCycleFun, ↓reduceDIte, cycleToTwoMelonFun, hne0, hlt]
      exact congrArg (MelonVert.inner 0) (Fin.ext (by dsimp))
    · have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
      subst hi1
      have hne0 : len 0 + len 1 - 1 - j.1 ≠ 0 := by omega
      have hnlt : ¬ (len 0 + len 1 - 1 - j.1 < len 0) := by omega
      have hneL : len 0 + len 1 - 1 - j.1 ≠ len 0 := by omega
      simp only [twoMelonToCycleFun, hi, ↓reduceDIte, cycleToTwoMelonFun, hne0, hnlt, hneL]
      exact congrArg (MelonVert.inner 1) (Fin.ext (by dsimp; omega))

private lemma twoMelonToCycle_right_inv {len : Fin 2 → ℕ} (hsimple : IsSimpleMelonLengths len)
    (x : Fin (len 0 + len 1)) :
    twoMelonToCycleFun hsimple (cycleToTwoMelonFun x) = x := by
  have hpos0 : 1 ≤ len 0 := hsimple.1 0
  have hpos1 : 1 ≤ len 1 := hsimple.1 1
  dsimp [cycleToTwoMelonFun]
  split_ifs with h0 hlt heq
  · exact Fin.ext (by dsimp [twoMelonToCycleFun]; omega)
  · exact Fin.ext (by simp only [twoMelonToCycleFun, ↓reduceDIte]; omega)
  · exact Fin.ext (by dsimp [twoMelonToCycleFun]; omega)
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    exact Fin.ext (by simp only [twoMelonToCycleFun, h10, ↓reduceDIte]; omega)

private lemma twoMelonToCycle_pathVert0 {len : Fin 2 → ℕ} (hsimple : IsSimpleMelonLengths len)
    {r : ℕ} (hr : r ≤ len 0) :
    (twoMelonToCycleFun hsimple (pathVert len 0 r hr)).1 = r := by
  have hpos0 : 1 ≤ len 0 := hsimple.1 0
  by_cases h0 : r = 0
  · subst h0; rw [pathVert_zero]; rfl
  · by_cases hL : r = len 0
    · subst hL; rw [pathVert_last len 0 hpos0]; rfl
    · rw [pathVert_inner len 0 (by omega) (by omega)]
      simp only [twoMelonToCycleFun, ↓reduceDIte]
      omega

private lemma twoMelonToCycle_pathVert1 {len : Fin 2 → ℕ} (hsimple : IsSimpleMelonLengths len)
    {r : ℕ} (hr : r ≤ len 1) :
    (twoMelonToCycleFun hsimple (pathVert len 1 r hr)).1 =
      (len 0 + len 1 - r) % (len 0 + len 1) := by
  have hpos0 : 1 ≤ len 0 := hsimple.1 0
  have hpos1 : 1 ≤ len 1 := hsimple.1 1
  by_cases h0 : r = 0
  · subst h0; rw [pathVert_zero]; simp [twoMelonToCycleFun]
  · by_cases hL : r = len 1
    · subst hL; rw [pathVert_last len 1 hpos1]
      dsimp [twoMelonToCycleFun]
      have : len 0 + len 1 - len 1 = len 0 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · rw [pathVert_inner len 1 (by omega) (by omega)]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [twoMelonToCycleFun, h10, ↓reduceDIte]
      have h1 : len 0 + len 1 - 1 - (r - 1) = len 0 + len 1 - r := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]

/-- A simple `2`-melon graph with path lengths `len 0` and `len 1` is isomorphic to the cycle
graph `C_{len 0 + len 1}`. -/
def twoMelonIsoCycleGraph {len : Fin 2 → ℕ} (hsimple : IsSimpleMelonLengths len) :
    melonGraph len ≃g cycleGraph (len 0 + len 1) where
  toFun := twoMelonToCycleFun hsimple
  invFun := cycleToTwoMelonFun
  left_inv := twoMelonToCycle_left_inv hsimple
  right_inv := twoMelonToCycle_right_inv hsimple
  map_rel_iff' := by
    intro u v
    have hpos0 : 1 ≤ len 0 := hsimple.1 0
    have hpos1 : 1 ≤ len 1 := hsimple.1 1
    have hN3 : 3 ≤ len 0 + len 1 := by
      by_cases h0 : len 0 = 1
      · have h1 : len 1 ≠ 1 := fun h1 ↦ (by decide : (0 : Fin 2) ≠ 1) (hsimple.2 0 1 h0 h1)
        omega
      · omega
    have hinj : Function.Injective (twoMelonToCycleFun hsimple) :=
      Function.LeftInverse.injective (twoMelonToCycle_left_inv hsimple)
    change (cycleGraph (len 0 + len 1)).Adj (twoMelonToCycleFun hsimple u)
        (twoMelonToCycleFun hsimple v) ↔ (melonGraph len).Adj u v
    constructor
    · intro ⟨_, hstep⟩
      suffices hdir : ∀ a b : MelonVert len,
          ((twoMelonToCycleFun hsimple a).1 + 1) % (len 0 + len 1) =
            (twoMelonToCycleFun hsimple b).1 → (melonGraph len).Adj a b by
        rcases hstep with h | h
        · exact hdir u v h
        · exact (hdir v u h).symm
      intro a b hab
      set x := (twoMelonToCycleFun hsimple a).1
      have hxlt : x < len 0 + len 1 := (twoMelonToCycleFun hsimple a).isLt
      by_cases hx0 : x < len 0
      · have ha : a = pathVert len 0 x (by omega) :=
          hinj (Fin.ext (twoMelonToCycle_pathVert0 hsimple (by omega)).symm)
        have hbmod : (x + 1) % (len 0 + len 1) = x + 1 := Nat.mod_eq_of_lt (by omega)
        have hb : b = pathVert len 0 (x + 1) (by omega) :=
          hinj (Fin.ext (by rw [twoMelonToCycle_pathVert0 hsimple (by omega), ← hbmod, hab]))
        rw [ha, hb]
        exact melonGraph_adj_pathVert len 0 x hx0
      · let r := len 0 + len 1 - 1 - x
        have hrlt : r < len 1 := by omega
        have ha : a = pathVert len 1 (r + 1) (by omega) := by
          apply hinj; apply Fin.ext
          rw [twoMelonToCycle_pathVert1 hsimple (by omega)]
          have hsub : len 0 + len 1 - (r + 1) = x := by omega
          rw [hsub, Nat.mod_eq_of_lt hxlt]
        have hb : b = pathVert len 1 r (by omega) := by
          apply hinj; apply Fin.ext
          rw [twoMelonToCycle_pathVert1 hsimple (by omega)]
          have hsub : len 0 + len 1 - r = x + 1 := by omega
          rw [hsub, hab]
        rw [ha, hb]
        exact (melonGraph_adj_pathVert len 1 r hrlt).symm
    · intro h
      refine ⟨fun heq ↦ h.ne (hinj heq), ?_⟩
      -- Case-split on endpoints using the public `melonGraph_adj_*` characterizations.
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      cases u with
      | sink =>
        cases v with
        | sink => exact absurd h ((melonGraph len).loopless.irrefl _)
        | source =>
          obtain ⟨i, hi⟩ := (melonGraph_adj_sink_source len).mp h
          fin_cases i
          · dsimp at hi; left; dsimp [twoMelonToCycleFun]; rw [hi, Nat.mod_eq_of_lt (by omega)]
          · dsimp at hi; right; dsimp [twoMelonToCycleFun]; rw [hi, Nat.mod_self]
        | inner i j =>
          have hj0 := (melonGraph_adj_sink_inner len i j).mp h
          by_cases hi : i = 0
          · subst hi
            left; simp only [twoMelonToCycleFun, ↓reduceDIte]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
            subst hi1
            right; simp only [twoMelonToCycleFun, hi, ↓reduceDIte]
            have h1 : len 0 + len 1 - 1 - j.1 + 1 = len 0 + len 1 := by omega
            rw [h1, Nat.mod_self]
      | source =>
        cases v with
        | source => exact absurd h ((melonGraph len).loopless.irrefl _)
        | sink =>
          obtain ⟨i, hi⟩ := (melonGraph_adj_sink_source len).mp h.symm
          fin_cases i
          · dsimp at hi; right; dsimp [twoMelonToCycleFun]; rw [hi, Nat.mod_eq_of_lt (by omega)]
          · dsimp at hi; left; dsimp [twoMelonToCycleFun]; rw [hi, Nat.mod_self]
        | inner i j =>
          have hjL := (melonGraph_adj_source_inner len i j).mp h
          by_cases hi : i = 0
          · subst hi
            right; simp only [twoMelonToCycleFun, ↓reduceDIte]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
            subst hi1
            left; simp only [twoMelonToCycleFun, hi, ↓reduceDIte]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
      | inner i j =>
        cases v with
        | sink =>
          have hj0 := (melonGraph_adj_sink_inner len i j).mp h.symm
          by_cases hi : i = 0
          · subst hi
            right; simp only [twoMelonToCycleFun, ↓reduceDIte]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
            subst hi1
            left; simp only [twoMelonToCycleFun, hi, ↓reduceDIte]
            have h1 : len 0 + len 1 - 1 - j.1 + 1 = len 0 + len 1 := by omega
            rw [h1, Nat.mod_self]
        | source =>
          have hjL := (melonGraph_adj_source_inner len i j).mp h.symm
          by_cases hi : i = 0
          · subst hi
            left; simp only [twoMelonToCycleFun, ↓reduceDIte]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
            subst hi1
            right; simp only [twoMelonToCycleFun, hi, ↓reduceDIte]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
        | inner i' j' =>
          obtain ⟨rfl, hstep | hstep⟩ := (melonGraph_adj_inner_inner len i i' j j').mp h
          · by_cases hi : i = 0
            · subst hi
              left; simp only [twoMelonToCycleFun, ↓reduceDIte]
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
              subst hi1
              right; simp only [twoMelonToCycleFun, hi, ↓reduceDIte]
              rw [Nat.mod_eq_of_lt (by omega)]; omega
          · by_cases hi : i = 0
            · subst hi
              right; simp only [twoMelonToCycleFun, ↓reduceDIte]
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
              subst hi1
              left; simp only [twoMelonToCycleFun, hi, ↓reduceDIte]
              rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Canonical rotated vertex cover of `cycleGraph N` starting at `a : Fin N`. -/
private def cycleCover (N : ℕ) (a : Fin N) : Set (Fin N) :=
  { x | ∃ j : Fin ((N + 1) / 2), x.1 = (a.1 + 2 * j.1) % N }

private lemma cycleCover_card {N : ℕ} (hN : 3 ≤ N) (a : Fin N) :
    (cycleCover N a).ncard = (N + 1) / 2 := by
  let f : Fin ((N + 1) / 2) → Fin N := fun j ↦ ⟨(a.1 + 2 * j.1) % N, Nat.mod_lt _ (by omega)⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have hv : (a.1 + 2 * j₁.1) % N = (a.1 + 2 * j₂.1) % N := congrArg Fin.val heq
    have hlt1 : 2 * j₁.1 < N := by omega
    have hlt2 : 2 * j₂.1 < N := by omega
    have hmod : ∀ t, t < N → (a.1 + t) % N = if a.1 + t < N then a.1 + t else a.1 + t - N := by
      intro t ht
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod (2 * j₁.1) hlt1, hmod (2 * j₂.1) hlt2] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  have hrange : cycleCover N a = Set.range f := by
    ext x
    simp only [cycleCover, Set.mem_ofPred_eq, Set.mem_range, f, Fin.ext_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
  rw [hrange, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma cycleCover_isVertexCover {N : ℕ} (hN : 3 ≤ N) (a : Fin N) :
    (cycleGraph N).IsVertexCover (cycleCover N a) := by
  have hstep : ∀ x : Fin N, x ∈ cycleCover N a ∨
      (⟨(x.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) ∈ cycleCover N a := by
    intro x
    let d := (x.1 + N - a.1) % N
    have hd_lt : d < N := Nat.mod_lt _ (by omega)
    have hxd : (a.1 + d) % N = x.1 := by
      dsimp [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : a.1 + (x.1 + N - a.1) = x.1 + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    rcases Nat.even_or_odd d with ⟨q, hq⟩ | ⟨q, hq⟩
    · left
      refine ⟨⟨q, by omega⟩, ?_⟩
      dsimp
      rw [← hxd]; congr 2; omega
    · right
      by_cases hlast : 2 * q + 2 = N
      · refine ⟨⟨0, by omega⟩, ?_⟩
        dsimp
        rw [← hxd, Nat.mod_add_mod]
        have h1 : a.1 + d + 1 = a.1 + N := by omega
        rw [h1, Nat.add_mod_right]
      · refine ⟨⟨q + 1, by omega⟩, ?_⟩
        dsimp
        rw [← hxd, Nat.mod_add_mod]
        have h1 : a.1 + d + 1 = a.1 + 2 * (q + 1) := by omega
        rw [h1]
  intro u v hadj
  rcases hadj.2 with h | h
  · have hv : v = ⟨(u.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
    rw [hv]; exact hstep u
  · have hu : u = ⟨(v.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
    rw [hu]; exact (hstep v).symm

/-- Exact vertex cover number and eternal vertex cover number of the cycle graph `C_N` (`N ≥ 3`). -/
theorem cycleGraph_evc_eq_vc {N : ℕ} (hN : 3 ≤ N) :
    eternalVertexCoverNum (cycleGraph N) = (cycleGraph N).vertexCoverNum ∧
      (cycleGraph N).vertexCoverNum = (((N + 1) / 2 : ℕ) : ℕ∞) := by
  classical
  have hvc_ge : (((N + 1) / 2 : ℕ) : ℕ∞) ≤ (cycleGraph N).vertexCoverNum := by
    rw [SimpleGraph.vertexCoverNum]
    refine le_iInf₂ fun U hU ↦ ?_
    rw [← (Set.toFinite U).cast_ncard_eq, Set.ncard_eq_toFinset_card']
    norm_cast
    have hcov : ∀ i : Fin N,
        i ∈ U.toFinset ∨ (⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) ∈ U.toFinset := by
      intro i
      have hadj : (cycleGraph N).Adj i ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
        refine ⟨fun heq ↦ ?_, Or.inl rfl⟩
        have hv : i.1 = (i.1 + 1) % N := congrArg Fin.val heq
        by_cases hlt : i.1 + 1 < N
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hi : i.1 + 1 = N := by omega
          rw [hi, Nat.mod_self] at hv; omega
      simpa using hU hadj
    let shift : Fin N ≃ Fin N :=
      { toFun := fun i ↦ ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
        invFun := fun i ↦ ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i ↦ Fin.ext <| by
          dsimp
          by_cases hlt : i.1 + 1 < N
          · rw [Nat.mod_eq_of_lt hlt]
            rw [show i.1 + 1 + N - 1 = i.1 + N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt i.isLt]
          · have hi : i.1 + 1 = N := by omega
            rw [hi, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun i ↦ Fin.ext <| by
          dsimp
          by_cases h0 : i.1 = 0
          · rw [h0, Nat.zero_add, show (N - 1) % N = N - 1 from Nat.mod_eq_of_lt (by omega),
              show N - 1 + 1 = N by omega, Nat.mod_self]
          · rw [show i.1 + N - 1 = (i.1 - 1) + N by omega, Nat.add_mod_right,
              show (i.1 - 1) % N = i.1 - 1 from Nat.mod_eq_of_lt (by omega),
              show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.isLt] }
    have hunion : (Finset.univ : Finset (Fin N)) ⊆
        U.toFinset ∪ U.toFinset.map shift.symm.toEmbedding := by
      intro i _
      rw [Finset.mem_union, Finset.mem_map]
      rcases hcov i with h | h
      · exact Or.inl h
      · right; exact ⟨shift i, h, shift.symm_apply_apply i⟩
    have hcard_le : N ≤ 2 * U.toFinset.card := by
      calc N = (Finset.univ : Finset (Fin N)).card := by simp
        _ ≤ (U.toFinset ∪ U.toFinset.map shift.symm.toEmbedding).card := Finset.card_le_card hunion
        _ ≤ U.toFinset.card + (U.toFinset.map shift.symm.toEmbedding).card :=
          Finset.card_union_le _ _
        _ = 2 * U.toFinset.card := by rw [Finset.card_map]; omega
    omega
  have hevc_le : eternalVertexCoverNum (cycleGraph N) ≤ (((N + 1) / 2 : ℕ) : ℕ∞) := by
    let 𝒰 : Set (Set (Fin N)) := { U | ∃ a : Fin N, U = cycleCover N a }
    have hclass : IsEternalVertexCoverClass (cycleGraph N) 𝒰 (((N + 1) / 2 : ℕ) : ℕ∞) := by
      refine ⟨⟨cycleCover N ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩, ?_, ?_⟩
      · rintro _ ⟨a, rfl⟩
        refine ⟨cycleCover_isVertexCover hN a, ?_⟩
        rw [← (Set.toFinite _).cast_ncard_eq, cycleCover_card hN a]
      · rintro _ ⟨a, rfl⟩ u v hadj
        let aPlus : Fin N := ⟨(a.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
        let aMinus : Fin N := ⟨(a.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
        let fwd : Fin N ≃ Fin N :=
          { toFun := fun i ↦ ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
            invFun := fun i ↦ ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
            left_inv := fun i ↦ Fin.ext <| by
              dsimp
              by_cases hlt : i.1 + 1 < N
              · rw [Nat.mod_eq_of_lt hlt]
                rw [show i.1 + 1 + N - 1 = i.1 + N by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt i.isLt]
              · have hi : i.1 + 1 = N := by omega
                rw [hi, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            right_inv := fun i ↦ Fin.ext <| by
              dsimp
              by_cases h0 : i.1 = 0
              · rw [h0, Nat.zero_add, show (N - 1) % N = N - 1 from Nat.mod_eq_of_lt (by omega),
                  show N - 1 + 1 = N by omega, Nat.mod_self]
              · rw [show i.1 + N - 1 = (i.1 - 1) + N by omega, Nat.add_mod_right,
                  show (i.1 - 1) % N = i.1 - 1 from Nat.mod_eq_of_lt (by omega),
                  show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.isLt] }
        have hfwd_mem_gen : ∀ (b x : Fin N),
            x ∈ cycleCover N b ↔ fwd x ∈ cycleCover N (fwd b) := by
          intro b x
          constructor
          · rintro ⟨j, hj⟩
            refine ⟨j, ?_⟩
            dsimp [fwd]
            rw [hj, Nat.mod_add_mod, Nat.mod_add_mod]
            congr 1; omega
          · rintro ⟨j, hj⟩
            refine ⟨j, ?_⟩
            dsimp [fwd] at hj
            rw [Nat.mod_add_mod] at hj
            have h1 : (x.1 + 1) % N = ((b.1 + 2 * j.1) % N + 1) % N := by
              rw [Nat.mod_add_mod, show b.1 + 2 * j.1 + 1 = b.1 + 1 + 2 * j.1 by omega]
              exact hj
            have h2 := congrArg (fun z ↦ fwd.symm z)
              (Fin.ext h1 : fwd x = fwd ⟨(b.1 + 2 * j.1) % N, Nat.mod_lt _ (by omega)⟩)
            rw [fwd.symm_apply_apply, fwd.symm_apply_apply] at h2
            exact congrArg Fin.val h2
        have hfwd_mem : ∀ x, x ∈ cycleCover N a ↔ fwd x ∈ cycleCover N aPlus :=
          hfwd_mem_gen a
        have hbwd_mem : ∀ x, x ∈ cycleCover N a ↔ fwd.symm x ∈ cycleCover N aMinus := by
          intro x
          have h := hfwd_mem_gen aMinus (fwd.symm x)
          have ha1 : fwd aMinus = a := fwd.apply_symm_apply a
          have hx1 : fwd (fwd.symm x) = x := fwd.apply_symm_apply x
          rw [ha1, hx1] at h
          exact h.symm
        have hfwd_adj : ∀ x : Fin N, (cycleGraph N).Adj x (fwd x) := by
          intro x
          refine ⟨fun heq ↦ ?_, Or.inl rfl⟩
          have hv : x.1 = (x.1 + 1) % N := congrArg Fin.val heq
          by_cases hlt : x.1 + 1 < N
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hx : x.1 + 1 = N := by omega
            rw [hx, Nat.mod_self] at hv; omega
        have hbwd_adj : ∀ x : Fin N, (cycleGraph N).Adj x (fwd.symm x) := fun x ↦ by
          have := (hfwd_adj (fwd.symm x)).symm
          simpa using this
        have defend_fwd : ∀ p q : Fin N, fwd p = q → p ∈ cycleCover N a →
            Defends (cycleGraph N) (cycleCover N a) (cycleCover N aPlus) p q := by
          intro p q hpq hp
          let e : cycleCover N a ≃ cycleCover N aPlus :=
            { toFun := fun x ↦ ⟨fwd x.1, (hfwd_mem x.1).mp x.2⟩
              invFun := fun y ↦ ⟨fwd.symm y.1, (hfwd_mem (fwd.symm y.1)).mpr (by simp [y.2])⟩
              left_inv := fun x ↦ Subtype.ext (fwd.symm_apply_apply x.1)
              right_inv := fun y ↦ Subtype.ext (fwd.apply_symm_apply y.1) }
          exact defends_of_equiv_small (hpq ▸ hfwd_adj p) e (fun x ↦ Or.inr (hfwd_adj x.1))
            ⟨⟨p, hp⟩, Or.inl ⟨rfl, hpq⟩⟩
        have defend_bwd : ∀ p q : Fin N, fwd.symm p = q → p ∈ cycleCover N a →
            Defends (cycleGraph N) (cycleCover N a) (cycleCover N aMinus) p q := by
          intro p q hpq hp
          let e : cycleCover N a ≃ cycleCover N aMinus :=
            { toFun := fun x ↦ ⟨fwd.symm x.1, (hbwd_mem x.1).mp x.2⟩
              invFun := fun y ↦ ⟨fwd y.1, (hbwd_mem (fwd y.1)).mpr (by simp [y.2])⟩
              left_inv := fun x ↦ Subtype.ext (fwd.apply_symm_apply x.1)
              right_inv := fun y ↦ Subtype.ext (fwd.symm_apply_apply y.1) }
          exact defends_of_equiv_small (hpq ▸ hbwd_adj p) e (fun x ↦ Or.inr (hbwd_adj x.1))
            ⟨⟨p, hp⟩, Or.inl ⟨rfl, hpq⟩⟩
        rcases cycleCover_isVertexCover hN a hadj with hu | hv
        · rcases hadj.2 with h | h
          · exact ⟨cycleCover N aPlus, ⟨aPlus, rfl⟩, defend_fwd u v (Fin.ext h) hu⟩
          · have h' : fwd.symm u = v := by
              have : fwd v = u := Fin.ext h
              rw [← this, fwd.symm_apply_apply]
            exact ⟨cycleCover N aMinus, ⟨aMinus, rfl⟩, defend_bwd u v h' hu⟩
        · rcases hadj.2 with h | h
          · have h' : fwd.symm v = u := by
              have : fwd u = v := Fin.ext h
              rw [← this, fwd.symm_apply_apply]
            exact ⟨cycleCover N aMinus, ⟨aMinus, rfl⟩, (defend_bwd v u h' hv).symm⟩
          · exact ⟨cycleCover N aPlus, ⟨aPlus, rfl⟩, (defend_fwd v u (Fin.ext h) hv).symm⟩
    exact hclass.eternalVertexCoverNum_le
  have hle := vertexCoverNum_le_eternalVertexCoverNum (cycleGraph N)
  have hvc_eq : (cycleGraph N).vertexCoverNum = (((N + 1) / 2 : ℕ) : ℕ∞) :=
    le_antisymm (hle.trans hevc_le) hvc_ge
  have hevc_eq : eternalVertexCoverNum (cycleGraph N) = (((N + 1) / 2 : ℕ) : ℕ∞) :=
    le_antisymm hevc_le (hvc_ge.trans hle)
  exact ⟨hevc_eq.trans hvc_eq.symm, hvc_eq⟩

private lemma vertexCoverNum_le_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : H.vertexCoverNum ≤ G.vertexCoverNum := by
  rw [SimpleGraph.vertexCoverNum, SimpleGraph.vertexCoverNum]
  refine le_iInf₂ fun U hU ↦ ?_
  refine (iInf₂_le (f '' U) ?_).trans ?_
  · intro x y hxy
    have h := hU (f.symm.map_rel_iff.mpr hxy)
    rcases h with hx | hy
    · left; exact ⟨f.symm x, hx, f.apply_symm_apply x⟩
    · right; exact ⟨f.symm y, hy, f.apply_symm_apply y⟩
  · exact le_of_eq (Set.InjOn.encard_image f.injective.injOn)

private lemma vertexCoverNum_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.vertexCoverNum = H.vertexCoverNum :=
  le_antisymm (vertexCoverNum_le_of_iso e.symm) (vertexCoverNum_le_of_iso e)

/-- **Base case `k = 2`**: every simple `2`-melon graph is a cycle on `len 0 + len 1` vertices, so
`evc(G) = vc(G) = (len 0 + len 1 + 1) / 2`. -/
theorem twoMelon_evc_eq_vc {len : Fin 2 → ℕ} (hsimple : IsSimpleMelonLengths len) :
    eternalVertexCoverNum (melonGraph len) = (melonGraph len).vertexCoverNum ∧
      (melonGraph len).vertexCoverNum = (((len 0 + len 1 + 1) / 2 : ℕ) : ℕ∞) := by
  have hpos0 : 1 ≤ len 0 := hsimple.1 0
  have hpos1 : 1 ≤ len 1 := hsimple.1 1
  have hN3 : 3 ≤ len 0 + len 1 := by
    by_cases h0 : len 0 = 1
    · have h1 : len 1 ≠ 1 := fun h1 ↦ (by decide : (0 : Fin 2) ≠ 1) (hsimple.2 0 1 h0 h1)
      omega
    · omega
  let e := twoMelonIsoCycleGraph hsimple
  rw [eternalVertexCoverNum_congr e, vertexCoverNum_congr e]
  exact cycleGraph_evc_eq_vc hN3

end CycleAndTwoMelon

end

end Papers.arxiv_2504_04897
