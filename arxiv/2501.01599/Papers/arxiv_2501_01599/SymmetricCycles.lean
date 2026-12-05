module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.MainTheoremNonCyclic
public import Mathlib.Tactic.Ring

/-!
# Symmetric Cycles Special Case (`Fact 1.1` / `\label{fact:mainsym}`)

This helper module for `MainTheorem.lean` proves `fact_1_1_symmetric_cycles`
(`main.tex:147-155`): for reflexive symmetric cycles `C = *^m` and `D = *^n` with
`4 ≤ n ≤ m`, `Hom_w(C, D)` (`w : ℤ`) consists of:
1. a single cyclic component if `0 ≤ |w| < m / n`,
2. `n` isolated vertices if `0 < |w| = m / n`, and
3. empty if `m / n < |w|`,
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

private lemma maxRepeatR_sym {m n : ℕ} [NeZero n] :
    maxRepeatR (fun _ : ZMod m ↦ OrientationSym.sym) (fun _ : ZMod n ↦ OrientationSym.sym) = m := by
  let x : ZMod m → OrientationSym := fun _ ↦ .sym
  let y : ZMod n → OrientationSym := fun _ ↦ .sym
  have hp1 : primitivePeriod y = 1 := by
    rw [primitivePeriod_def, Nat.find_eq_iff]
    exact ⟨⟨by decide, fun _ ↦ rfl⟩, fun k hk _ ↦ by omega⟩
  rw [maxRepeatR_eq_with x y hp1, maxRepeatRWith_def]
  apply le_antisymm
  · refine Finset.sup_le fun R hR ↦ ?_
    rw [Finset.mem_range] at hR
    split_ifs <;> omega
  · refine Finset.le_sup_of_le (b := m) (Finset.mem_range.mpr (by omega)) ?_
    have hm_sub : SubwordStar (fun k : Fin (m * 1) ↦
        shiftStr (0 : ZMod 1) (fun j : ZMod 1 ↦ y (j.val : ZMod n)) (k.val : ZMod 1))
        (fun k : Fin m ↦ x (k.val : ZMod m)) :=
      ⟨OrderEmbedding.ofStrictMono (fun k : Fin (m * 1) ↦ ⟨k.val, by omega⟩)
        (fun _ _ hab ↦ Fin.lt_def.mpr hab), fun _ ↦ OrientationSym.sym_leStar _⟩
    rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd ⟨0, hm_sub⟩ hn')]

private lemma revStr_const_sym (m : ℕ) :
    revStr (fun _ : ZMod m ↦ OrientationSym.sym) = fun _ : ZMod m ↦ OrientationSym.sym := by
  ext i; rfl

/-- **Fact 1.1 (`\label{fact:mainsym}`, `main.tex:147-155`)**: For reflexive symmetric cycles
`C = *^m` and `D = *^n` with `4 ≤ n ≤ m` and `w : ℤ`:
1. if `|w| * n < m`, `Hom_w(C, D)` has a single cyclic component;
2. if `0 < |w|` and `|w| * n = m`, `Hom_w(C, D)` consists of `n` isolated vertices;
3. if `m < |w| * n`, `Hom_w(C, D)` is empty. -/
theorem fact_1_1_symmetric_cycles {m n : ℕ} [NeZero m] [NeZero n] (hn : 4 ≤ n) (hle : n ≤ m)
    (w : ℤ) :
    let x : ZMod m → OrientationSym := fun _ ↦ .sym
    let y : ZMod n → OrientationSym := fun _ ↦ .sym
    (w.natAbs * n < m →
      Nonempty (homWindSubgraph x y w).WCC ∧
      Subsingleton (homWindSubgraph x y w).WCC ∧
      IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w}) ∧
    (0 < w.natAbs → w.natAbs * n = m →
      Nat.card (homWindSubgraph x y w).WCC = n ∧
      ∀ φ ψ : {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) // homWind φ = w},
        (homWindSubgraph x y w).Adj φ ψ → φ = ψ) ∧
    (m < w.natAbs * n →
      IsEmpty {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) // homWind φ = w}) := by
  let x : ZMod m → OrientationSym := fun _ ↦ .sym
  let y : ZMod n → OrientationSym := fun _ ↦ .sym
  have hm3 : 3 ≤ m := by omega
  have hn3 : 3 ≤ n := by omega
  have hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))) := .inl hn
  have hnonexc : ¬ ((∀ j : ZMod n, y j = .sym) ∧
      ((∀ i : ZMod m, x i = .fwd) ∨ (∀ i : ZMod m, x i = .bwd))) := by
    rintro ⟨_, hf | hb⟩
    · cases hf 0
    · cases hb 0
  have hp1 : primitivePeriod y = 1 := by
    rw [primitivePeriod_def, Nat.find_eq_iff]
    exact ⟨⟨by decide, fun _ ↦ rfl⟩, fun k hk _ ↦ by omega⟩
  have hr_eq : n / primitivePeriod y = n := by rw [hp1, Nat.div_one]
  have hR : maxRepeatR x y = m := maxRepeatR_sym
  have h_pos_part : ∀ k : ℕ,
      (k * n < m → Nonempty (homWindSubgraph x y k).WCC ∧ Subsingleton (homWindSubgraph x y k).WCC ∧
        IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ =
          (k : ℤ)}) ∧
      (0 < k → k * n = m → Nat.card (homWindSubgraph x y k).WCC = n ∧
        ∀ φ ψ : {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) // homWind φ = (k : ℤ)},
          (homWindSubgraph x y k).Adj φ ψ → φ = ψ) ∧
      (m < k * n →
        IsEmpty {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) // homWind φ = (k : ℤ)}) := by
    intro k
    refine ⟨fun hlt ↦ ?_, fun hk0 heq ↦ ?_, fun hgt ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · obtain ⟨h1, h2, h3, _⟩ := theorem_1_3_wind_zero hm3 hn3 x y hnc
        exact ⟨h1, h2, h3⟩
      · exact theorem_1_3_cyclic_case hm3 hn3 x y hnc hk_pos
          (.inl (by rw [hr_eq, hR]; exact hlt))
    · have hnot_all : shiftExtendSet x y k (n / primitivePeriod y) ≠ Finset.univ := by
        intro huniv
        have h0 : (0 : ZMod (primitivePeriod y)) ∈ shiftExtendSet x y k (n / primitivePeriod y)
          := by
          rw [huniv]; exact Finset.mem_univ _
        change (0 : ZMod (primitivePeriod y)) ∈
          shiftExtendSetWith (s := primitivePeriod y) x y k (n / primitivePeriod y) at h0
        rw [mem_shiftExtendSetWith] at h0
        obtain ⟨γ, _⟩ := h0
        have hcard : k * (n / primitivePeriod y) * primitivePeriod y + 1 ≤ m := by
          simpa [Fintype.card_fin] using Fintype.card_le_of_injective γ γ.injective
        rw [hr_eq, hp1, mul_one] at hcard
        omega
      have hnc_res := theorem_1_3_noncyclic_case hm3 hn3 x y hnc hnonexc hk0
        (by rw [hr_eq, hR]; exact heq) hnot_all
      have hfilter1 : (Finset.univ.filter fun i : ZMod (primitivePeriod y) ↦
          SubwordStar (fun k_1 : Fin (k * (n / primitivePeriod y) * primitivePeriod y) ↦
            shiftStr i (fun j : ZMod (primitivePeriod y) ↦ y (j.val : ZMod n))
              (k_1.val : ZMod (primitivePeriod y)))
            (fun k_1 : Fin m ↦ x (k_1.val : ZMod m)) ∧
          i ∉ shiftExtendSet x y k (n / primitivePeriod y)).card = 1 := by
        have huniv1 : (Finset.univ.filter fun i : ZMod (primitivePeriod y) ↦
            SubwordStar (fun k_1 : Fin (k * (n / primitivePeriod y) * primitivePeriod y) ↦
              shiftStr i (fun j : ZMod (primitivePeriod y) ↦ y (j.val : ZMod n))
                (k_1.val : ZMod (primitivePeriod y)))
              (fun k_1 : Fin m ↦ x (k_1.val : ZMod m)) ∧
            i ∉ shiftExtendSet x y k (n / primitivePeriod y)) = Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          constructor
          · refine ⟨OrderEmbedding.ofStrictMono (fun t ↦ ⟨t.val, by
                have hlen : k * (n / primitivePeriod y) * primitivePeriod y = m := by
                  rw [hr_eq, hp1, mul_one, heq]
                exact hlen ▸ t.isLt⟩)
              (fun _ _ hab ↦ Fin.lt_def.mpr hab), fun _ ↦ OrientationSym.sym_leStar _⟩
          · intro hi
            change i ∈ shiftExtendSetWith (s :=
              primitivePeriod y) x y k (n / primitivePeriod y) at hi
            rw [mem_shiftExtendSetWith] at hi
            obtain ⟨γ, _⟩ := hi
            have hcard : k * (n / primitivePeriod y) * primitivePeriod y + 1 ≤ m := by
              simpa [Fintype.card_fin] using Fintype.card_le_of_injective γ γ.injective
            rw [hr_eq, hp1, mul_one] at hcard
            omega
        rw [huniv1, Finset.card_univ, ZMod.card, hp1]
      have hcard_n := hnc_res.1
      rw [hfilter1, mul_one, hr_eq] at hcard_n
      refine ⟨hcard_n, fun φ ψ hadj ↦ Subtype.ext ?_⟩
      exact no_adj_of_mul_eq_non_exc hn3 x y hnc hnonexc hk0 heq.symm φ.2
        (Digraph.induce_adj.mp hadj)
    · exact theorem_1_3_empty_case hm3 hn3 x y hnc k (by rw [hr_eq, hR]; exact hgt)
  rcases le_or_gt 0 w with hw0 | hwneg
  · have hweq : (w.natAbs : ℤ) = w := Int.natAbs_of_nonneg hw0
    have h1 := h_pos_part w.natAbs
    rw [hweq] at h1
    exact h1
  · have hweq : -(w.natAbs : ℤ) = w := by
      have := Int.ofNat_natAbs_of_nonpos (le_of_lt hwneg)
      omega
    have hneg_w : -w = (w.natAbs : ℤ) := by omega
    have hpos := h_pos_part w.natAbs
    have hrem := remark_1_4_reverse_wind hn3 x y w
    have hrev_x : revStr x = x := revStr_const_sym m
    have h_iso_helper : ∀ (x' : ZMod m → OrientationSym) (w' : ℤ),
        x' = revStr x → w' = -w →
        (homWindSubgraph x y w).Iso (homWindSubgraph (revStr x) y (-w)) →
        (homWindSubgraph x y w).Iso (homWindSubgraph x' y w') := by
      rintro x' w' rfl rfl i
      exact i
    have h_cyc_helper : ∀ (x' : ZMod m → OrientationSym) (w' : ℤ),
        revStr x = x' → -w = w' →
        IsCyclicSubgraph {ψ : (reflexiveCycle m x').Hom (reflexiveCycle n y) | homWind ψ = w'} →
        IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w} := by
      intro x' w' h1 h2 hc
      have h1' : x' = revStr x := h1.symm
      have h2' : w' = -w := h2.symm
      subst h1' h2'
      exact hrem.2.2.2.1.mpr hc
    let iso : (homWindSubgraph x y w).Iso (homWindSubgraph x y (w.natAbs : ℤ)) :=
      h_iso_helper x (w.natAbs : ℤ) hrev_x.symm hneg_w.symm (Classical.choice hrem.2.1)
    refine ⟨fun hlt ↦ ?_, fun hw0 heq ↦ ?_, fun hgt ↦ ?_⟩
    · obtain ⟨hne, hsub, hcyc⟩ := hpos.1 hlt
      have hcyc' : IsCyclicSubgraph
          {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w} :=
        h_cyc_helper x (w.natAbs : ℤ) hrev_x hneg_w hcyc
      have hne' : Nonempty (homWindSubgraph x y w).WCC := by
        obtain ⟨W⟩ := hne
        obtain ⟨⟨φ, hφ⟩, rfl⟩ := (homWindSubgraph x y (w.natAbs : ℤ)).toWCC_surjective W
        exact ⟨(homWindSubgraph x y w).toWCC (iso.symm ⟨φ, hφ⟩)⟩
      have hsub' : Subsingleton (homWindSubgraph x y w).WCC := by
        refine ⟨fun W₁ W₂ ↦ ?_⟩
        obtain ⟨a, rfl⟩ := (homWindSubgraph x y w).toWCC_surjective W₁
        obtain ⟨b, rfl⟩ := (homWindSubgraph x y w).toWCC_surjective W₂
        rw [Digraph.toWCC_eq_iff_reachable]
        have hr : (homWindSubgraph x y (w.natAbs : ℤ)).toSimpleGraphInclusive.Reachable
            (iso a) (iso b) := by
          rw [← Digraph.toWCC_eq_iff_reachable]
          exact hsub.elim _ _
        rcases hr with ⟨walk⟩
        rw [← iso.symm_apply_apply a, ← iso.symm_apply_apply b]
        refine ⟨walk.map ⟨fun u ↦ iso.symm u, fun {u v} huv ↦ ?_⟩⟩
        exact ⟨fun h ↦ huv.1 (iso.symm.injective h), huv.2.elim
          (fun h ↦ .inl (iso.symm.map_rel_iff.mpr h))
          (fun h ↦ .inr (iso.symm.map_rel_iff.mpr h))⟩
      exact ⟨hne', hsub', hcyc'⟩
    · obtain ⟨hcard, hisol⟩ := hpos.2.1 hw0 heq
      have hbij : (homWindSubgraph x y w).WCC ≃ (homWindSubgraph x y (w.natAbs : ℤ)).WCC := by
        refine
          { toFun := SimpleGraph.ConnectedComponent.lift
              (fun a ↦ (homWindSubgraph x y (w.natAbs : ℤ)).toWCC (iso a))
              (fun a b h _ ↦ ?_)
            invFun := SimpleGraph.ConnectedComponent.lift
              (fun a ↦ (homWindSubgraph x y w).toWCC (iso.symm a))
              (fun a b h _ ↦ ?_)
            left_inv := fun W ↦ by
              obtain ⟨a, rfl⟩ := (homWindSubgraph x y w).toWCC_surjective W
              change (homWindSubgraph x y w).toWCC (iso.symm (iso a)) =
                (homWindSubgraph x y w).toWCC a
              rw [iso.symm_apply_apply]
            right_inv := fun W ↦ by
              obtain ⟨a, rfl⟩ := (homWindSubgraph x y (w.natAbs : ℤ)).toWCC_surjective W
              change (homWindSubgraph x y (w.natAbs : ℤ)).toWCC (iso (iso.symm a)) =
                (homWindSubgraph x y (w.natAbs : ℤ)).toWCC a
              rw [iso.apply_symm_apply] }
        · rw [Digraph.toWCC_eq_iff_reachable]
          refine ⟨h.map ⟨fun u ↦ iso u, fun {u v} huv ↦ ?_⟩⟩
          exact ⟨fun hEq ↦ huv.1 (iso.injective hEq), huv.2.elim
            (fun ha ↦ .inl (iso.map_rel_iff.mpr ha))
            (fun ha ↦ .inr (iso.map_rel_iff.mpr ha))⟩
        · rw [Digraph.toWCC_eq_iff_reachable]
          refine ⟨h.map ⟨fun u ↦ iso.symm u, fun {u v} huv ↦ ?_⟩⟩
          exact ⟨fun hEq ↦ huv.1 (iso.symm.injective hEq), huv.2.elim
            (fun ha ↦ .inl (iso.symm.map_rel_iff.mpr ha))
            (fun ha ↦ .inr (iso.symm.map_rel_iff.mpr ha))⟩
      refine ⟨(Nat.card_congr hbij).trans hcard, fun φ ψ hadj ↦ ?_⟩
      exact iso.injective (hisol (iso φ) (iso ψ) (iso.map_rel_iff.mpr hadj))
    · have hemp := hpos.2.2 hgt
      exact ⟨fun φ ↦ hemp.false (iso φ)⟩

end Papers.arxiv_2501_01599
