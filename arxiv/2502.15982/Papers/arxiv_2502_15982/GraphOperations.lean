module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.Constructions

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Graph Operations and Hunting Number Bounds (`arXiv:2502.15982`)

Formalizes the non-decontamination lemma for restricted hunting numbers, exact formulas for the
bipartite double lift `B_G` and looped clique lift `C_G^p`, join inequalities for `D₁ ∇ D₂`,
and the clique-path sharpness witnesses `G(a, p)` showing both join bounds are tight.
-/

public section

namespace Papers.arxiv_2502_15982

/-! ### Non-Decontamination of Restricted Starting Sets -/

/-- If `k < restrictedHuntingNumber D S` on a finite symmetric digraph `D`, then no `k`-hunter
strategy can decontaminate `S` at any round `t` even when the rabbit starts anywhere in `V`. -/
theorem noDecontamination_of_lt_restrictedHuntingNumber {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsSymmetric) (S : Set V) {k : ℕ} (hk : k < restrictedHuntingNumber D S)
    (W : ℕ → Set V) (hW : StrategyUses W k) (t : ℕ) :
    (rabbitTerritory D Set.univ W t ∩ S).Nonempty := by
  let Wrev : ℕ → Set V := fun s ↦ if s ≤ t then W (t - s) else ∅
  have hWrev : StrategyUses Wrev k := strategyUses_iff.mpr fun s ↦ by
    by_cases hs : s ≤ t <;> simp [Wrev, hs, strategyUses_iff.mp hW (t - s)]
  have hnotwin : ¬ IsWinningStrategy D S Wrev := fun hwin ↦ by
    have hle := (restrictedHuntingNumber_le_iff D S k).mpr ⟨Wrev, hWrev, hwin⟩; omega
  have hne : (rabbitTerritory D S Wrev t).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hnotwin (isWinningStrategy_iff.mpr ⟨t, hemp⟩)
  obtain ⟨v, hv⟩ := (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk D S Wrev t).mp hne
  rw [isFiniteEscapeWalk_iff] at hv; rcases hv with ⟨hv0, hvW, hvA⟩
  let u : ℕ → V := fun s ↦ v (t - s)
  have hu : IsFiniteEscapeWalk D Set.univ W t u := by
    rw [isFiniteEscapeWalk_iff]
    refine ⟨Set.mem_univ _, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · simpa [u, Wrev, Nat.sub_le t s, Nat.sub_sub_self hs] using hvW (t - s) (Nat.sub_le t s)
    · have hadj := hvA (t - (s + 1)) (by omega)
      rw [show t - (s + 1) + 1 = t - s by omega] at hadj; exact hD hadj
  exact ⟨u t, (mem_rabbitTerritory_iff_exists_finiteEscapeWalk D Set.univ W t (u t)).mpr
    ⟨u, hu, rfl⟩, by simpa [u] using hv0⟩

/-! ### Bipartite Double Lift `B_G` -/

private lemma bipartiteLift_walk_parity {V : Type*} {D : Digraph V} {u : ℕ → V ⊕ V}
    {N : ℕ} (huA : ∀ s < N, (bipartiteLift D).toDigraph.Adj (u s) (u (s + 1))) :
    ∀ s ≤ N, (u s).isLeft = if s % 2 = 0 then (u 0).isLeft else !(u 0).isLeft := by
  intro s hs; induction s with
  | zero => simp
  | succ s ih =>
    have hadj := (SimpleGraph.toDigraph_adj _ _ _).mp (huA s (by omega))
    have hflip : (u (s + 1)).isLeft = !(u s).isLeft := by
      cases h0 : u s <;> cases h1 : u (s + 1) <;> rw [h0, h1] at hadj
      · exact False.elim (bipartiteLift_adj_inl_inl _ _ _ hadj)
      · rfl
      · rfl
      · exact False.elim (bipartiteLift_adj_inr_inr _ _ _ hadj)
    rw [hflip, ih (by omega)]
    by_cases hp : s % 2 = 0 <;> simp [hp, show (s + 1) % 2 = 0 ↔ ¬ s % 2 = 0 by omega]

/-- The hunting number of a finite symmetric digraph equals that of its bipartite lift `B_G`. -/
theorem huntingNumber_bipartiteLift {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsSymmetric) :
    huntingNumber (bipartiteLift D).toDigraph = huntingNumber D := by
  refine le_antisymm ?_ ?_
  · rw [huntingNumber_le_iff]
    obtain ⟨W, hW, hwin⟩ := (huntingNumber_le_iff D _).mp le_rfl
    obtain ⟨T, hT⟩ := isWinningStrategy_iff.mp hwin
    let WB : ℕ → Set (V ⊕ V) := fun t ↦
      if t ≤ T then (if t % 2 = 0 then Sum.inl else Sum.inr) '' W t
      else if t ≤ 2 * T + 1 then (if t % 2 = 0 then Sum.inr else Sum.inl) '' W (t - (T + 1))
      else ∅
    refine ⟨WB, strategyUses_iff.mpr fun t ↦ ?_, isWinningStrategy_iff.mpr ⟨2 * T + 1, ?_⟩⟩
    · have hWt := strategyUses_iff.mp hW
      by_cases ht1 : t ≤ T
      · simp only [WB, ht1, ↓reduceIte]
        exact ⟨(hWt t).1.image _, (Set.ncard_image_le (hWt t).1).trans (hWt t).2⟩
      · by_cases ht2 : t ≤ 2 * T + 1
        · simp only [WB, ht1, ↓reduceIte, ht2]
          exact ⟨(hWt _).1.image _, (Set.ncard_image_le (hWt _).1).trans (hWt _).2⟩
        · simp [WB, ht1, ht2]
    · by_contra hemp
      obtain ⟨u, hu⟩ := (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk _ _ _ _).mp
        (Set.nonempty_iff_ne_empty.mpr hemp)
      rw [isFiniteEscapeWalk_iff] at hu; rcases hu with ⟨_, huW, huA⟩
      let x : ℕ → V := fun s ↦ Sum.elim id id (u s)
      have hx_adj : ∀ s < 2 * T + 1, D.Adj (x s) (x (s + 1)) := fun s hs ↦ by
        have hadj := (SimpleGraph.toDigraph_adj _ _ _).mp (huA s hs)
        cases h0 : u s <;> cases h1 : u (s + 1) <;> rw [h0, h1] at hadj
        · exact False.elim (bipartiteLift_adj_inl_inl _ _ _ hadj)
        · simpa [x, h0, h1] using (bipartiteLift_adj_inl_inr _ _ _).mp hadj
        · simpa [x, h0, h1] using hD ((bipartiteLift_adj_inr_inl _ _ _).mp hadj)
        · exact False.elim (bipartiteLift_adj_inr_inr _ _ _ hadj)
      have hpar := bipartiteLift_walk_parity huA
      cases hu0 : u 0 with
      | inl v0 =>
        have hwalk : IsFiniteEscapeWalk D Set.univ W T x := by
          rw [isFiniteEscapeWalk_iff]
          refine ⟨Set.mem_univ _, fun s hs ↦ ?_, fun s hs ↦ hx_adj s (by omega)⟩
          have hnot := huW s (by omega); have hps := hpar s (by omega)
          rw [hu0, Sum.isLeft_inl] at hps
          by_cases hp : s % 2 = 0 <;> simp only [hp, ↓reduceIte] at hps <;> cases hus : u s
          all_goals first | simpa [WB, hs, hp, x, hus] using hnot | simp [hus] at hps
        have hmem := (mem_rabbitTerritory_iff_exists_finiteEscapeWalk D Set.univ W T (x T)).mpr
          ⟨x, hwalk, rfl⟩
        rwa [hT] at hmem
      | inr v0 =>
        let x' : ℕ → V := fun s ↦ x (T + 1 + s)
        have hwalk : IsFiniteEscapeWalk D Set.univ W T x' := by
          rw [isFiniteEscapeWalk_iff]
          refine ⟨Set.mem_univ _, fun s hs ↦ ?_,
            fun s hs ↦ by simpa [x', Nat.add_assoc] using hx_adj (T + 1 + s) (by omega)⟩
          have hnot := huW (T + 1 + s) (by omega); have hps := hpar (T + 1 + s) (by omega)
          rw [hu0, Sum.isLeft_inr] at hps
          by_cases hp : (T + 1 + s) % 2 = 0 <;> simp only [hp, ↓reduceIte] at hps <;>
            cases hus : u (T + 1 + s)
          all_goals first | simpa [WB, show ¬ T + 1 + s ≤ T by omega,
            show T + 1 + s ≤ 2 * T + 1 by omega, hp, show T + 1 + s - (T + 1) = s by omega,
            x', x, hus] using hnot | simp [hus] at hps
        have hmem := (mem_rabbitTerritory_iff_exists_finiteEscapeWalk D Set.univ W T (x' T)).mpr
          ⟨x', hwalk, rfl⟩
        rwa [hT] at hmem
  · rw [huntingNumber_le_iff]
    obtain ⟨WB, hWB, hwin⟩ := (huntingNumber_le_iff (bipartiteLift D).toDigraph _).mp le_rfl
    obtain ⟨T, hT⟩ := isWinningStrategy_iff.mp hwin
    let W : ℕ → Set V := fun t ↦ Sum.elim id id '' WB t
    refine ⟨W, strategyUses_iff.mpr fun t ↦ ?_, isWinningStrategy_iff.mpr ⟨T, ?_⟩⟩
    · have ht := strategyUses_iff.mp hWB t
      exact ⟨ht.1.image _, (Set.ncard_image_le ht.1).trans ht.2⟩
    · by_contra hemp
      obtain ⟨v, hv⟩ := (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk D Set.univ W T).mp
        (Set.nonempty_iff_ne_empty.mpr hemp)
      rw [isFiniteEscapeWalk_iff] at hv
      let u : ℕ → V ⊕ V := fun t ↦ if t % 2 = 0 then Sum.inl (v t) else Sum.inr (v t)
      have hu : IsFiniteEscapeWalk (bipartiteLift D).toDigraph Set.univ WB T u := by
        rw [isFiniteEscapeWalk_iff]
        refine ⟨Set.mem_univ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · by_cases hp : t % 2 = 0 <;> simp only [u, hp, ↓reduceIte] <;>
            exact fun h ↦ hv.2.1 t ht ⟨_, h, rfl⟩
        · rw [SimpleGraph.toDigraph_adj]
          by_cases hp : t % 2 = 0
          · simpa [u, hp, show (t + 1) % 2 ≠ 0 by omega] using hv.2.2 t ht
          · simpa [u, hp, show (t + 1) % 2 = 0 by omega] using hD (hv.2.2 t ht)
      have hmem := (mem_rabbitTerritory_iff_exists_finiteEscapeWalk _ Set.univ WB T (u T)).mpr
        ⟨u, hu, rfl⟩
      rwa [hT] at hmem

/-- For any finite simple graph `G`, `huntingNumber G.bipartiteDoubleCover.toDigraph` equals
`huntingNumber G.toDigraph`. -/
theorem huntingNumber_bipartiteDoubleCover {V : Type*} [Finite V] (G : SimpleGraph V) :
    huntingNumber G.bipartiteDoubleCover.toDigraph = huntingNumber G.toDigraph := by
  rw [← bipartiteLift_toDigraph_eq]; exact huntingNumber_bipartiteLift G.isSymmetric_toDigraph

/-! ### Looped Clique Lift `C_G^p` -/

/-- Hunting number of the tensor product `C_G^p = G ⊗ K^\circ_p` on finite vertex type `V`. -/
theorem huntingNumber_loopedCliqueLift {V : Type*} [Finite V] (D : Digraph V) (p : ℕ) :
    huntingNumber (loopedCliqueLift D p) = p * huntingNumber D := by
  refine le_antisymm ?_ ?_
  · rw [huntingNumber_le_iff]
    obtain ⟨W, hW, hwin⟩ := (huntingNumber_le_iff D _).mp le_rfl
    obtain ⟨T, hT⟩ := isWinningStrategy_iff.mp hwin
    let WC : ℕ → Set (V × Fin p) := fun t ↦ W t ×ˢ (Set.univ : Set (Fin p))
    refine ⟨WC, strategyUses_iff.mpr fun t ↦ ?_, isWinningStrategy_iff.mpr ⟨T, ?_⟩⟩
    · have ht := strategyUses_iff.mp hW t
      refine ⟨ht.1.prod (Set.toFinite _), ?_⟩
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin, mul_comm]
      exact Nat.mul_le_mul_left p ht.2
    · by_contra hemp
      obtain ⟨u, hu⟩ := (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk _ _ _ _).mp
        (Set.nonempty_iff_ne_empty.mpr hemp)
      rw [isFiniteEscapeWalk_iff] at hu
      have hv : IsFiniteEscapeWalk D Set.univ W T (fun s ↦ (u s).1) := by
        rw [isFiniteEscapeWalk_iff]
        exact ⟨Set.mem_univ _, fun s hs hmem ↦ hu.2.1 s hs ⟨hmem, Set.mem_univ _⟩,
          fun s hs ↦ (loopedCliqueLift_adj D p _ _).mp (hu.2.2 s hs)⟩
      have hmem := (mem_rabbitTerritory_iff_exists_finiteEscapeWalk D Set.univ W T (u T).1).mpr
        ⟨_, hv, rfl⟩
      rwa [hT] at hmem
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · by_contra hlt; push Not at hlt
      obtain ⟨WC, hWC, hwin⟩ := (huntingNumber_le_iff (loopedCliqueLift D p) _).mp le_rfl
      let slice : ℕ → Fin p → Set V := fun t i ↦ {v : V | (v, i) ∈ WC t}
      have hex : ∀ t : ℕ, ∃ i : Fin p, (slice t i).ncard < huntingNumber D := fun t ↦ by
        by_contra hnone; push Not at hnone
        have ht := strategyUses_iff.mp hWC t; let F : Finset (V × Fin p) := ht.1.toFinset
        have hslice_card : ∀ i : Fin p,
            (slice t i).ncard = (F.filter fun x ↦ x.2 = i).card := fun i ↦ by
          have himg : ((F.filter fun x ↦ x.2 = i) : Set (V × Fin p)) =
              (fun v : V ↦ (v, i)) '' slice t i := by
            ext ⟨v, j⟩
            simp only [F, slice, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
              Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨v, h2 ▸ h1, rfl, h2.symm⟩,
              fun ⟨a, ha, h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ ha, h2.symm⟩⟩
          rw [← Set.ncard_coe_finset, himg,
            Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1)]
        have hsum : p * huntingNumber D ≤ (WC t).ncard := by
          calc p * huntingNumber D = ∑ _i : Fin p, huntingNumber D := by simp
            _ ≤ ∑ i : Fin p, (F.filter fun x ↦ x.2 = i).card :=
                Finset.sum_le_sum fun i _ ↦ hslice_card i ▸ hnone i
            _ = F.card := (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := F)
                (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
            _ = (WC t).ncard := by rw [← Set.ncard_coe_finset]; simp [F]
        have hle := ht.2; omega
      choose idx hidx using hex; let W : ℕ → Set V := fun t ↦ slice t (idx t)
      have hW : StrategyUses W (huntingNumber D - 1) := strategyUses_iff.mpr fun t ↦
        ⟨Set.toFinite _, by have ht := hidx t; dsimp [W]; omega⟩
      have hnotwin : ¬ IsWinningStrategy D Set.univ W := fun hwinD ↦ by
        have hle := (huntingNumber_le_iff D _).mpr ⟨W, hW, hwinD⟩; have ht0 := hidx 0; omega
      obtain ⟨v, hv⟩ := (not_isWinningStrategy_iff_exists_escapeWalk D Set.univ W).mp hnotwin
      rw [isEscapeWalk_iff] at hv
      have hu : IsEscapeWalk (loopedCliqueLift D p) Set.univ WC (fun t ↦ (v t, idx t)) := by
        rw [isEscapeWalk_iff]
        exact ⟨Set.mem_univ _, fun t hmem ↦ hv.2.1 t hmem,
          fun t ↦ (loopedCliqueLift_adj D p _ _).mpr (hv.2.2 t)⟩
      exact (not_isWinningStrategy_iff_exists_escapeWalk _ _ _).mpr ⟨_, hu⟩ hwin

/-- For any finite simple graph `G`, `huntingNumber (simpleCliqueLift G p).toDigraph` equals
`p * huntingNumber G.toDigraph`. -/
theorem huntingNumber_simpleCliqueLift {V : Type*} [Finite V] (G : SimpleGraph V) (p : ℕ) :
    huntingNumber (simpleCliqueLift G p).toDigraph = p * huntingNumber G.toDigraph := by
  rw [simpleCliqueLift_toDigraph]; exact huntingNumber_loopedCliqueLift G.toDigraph p

/-! ### Graph Joins `D₁ ∇ D₂` -/

private lemma ncard_sum_eq {V W : Type*} [Finite V] [Finite W] (S : Set (V ⊕ W)) :
    S.ncard = (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard := by
  have hU : S = (Sum.inl '' (Sum.inl ⁻¹' S)) ∪ (Sum.inr '' (Sum.inr ⁻¹' S)) := by
    ext x; cases x <;> simp
  have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S)) (Sum.inr '' (Sum.inr ⁻¹' S)) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ by cases h1.trans h2.symm
  conv_lhs => rw [hU, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private def digraphJoinSwapIso {V W : Type*} (D₁ : Digraph V) (D₂ : Digraph W) :
    (digraphJoin D₁ D₂).Iso (digraphJoin D₂ D₁) where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := fun {x y} ↦ by cases x <;> cases y <;> simp

private lemma digraphJoin_upper_left {V W : Type*} [Finite V] [Finite W]
    (D₁ : Digraph V) (D₂ : Digraph W) :
    huntingNumber (digraphJoin D₁ D₂) ≤ huntingNumber D₁ + Nat.card W := by
  rw [huntingNumber_le_iff]
  obtain ⟨f₁, hf₁, hwin⟩ := (huntingNumber_le_iff D₁ _).mp le_rfl
  obtain ⟨T, hT⟩ := isWinningStrategy_iff.mp hwin
  let F : ℕ → Set (V ⊕ W) := fun t ↦ (Sum.inl '' f₁ t) ∪ (Sum.inr '' Set.univ)
  refine ⟨F, strategyUses_iff.mpr fun t ↦ ⟨Set.toFinite _, ?_⟩, isWinningStrategy_iff.mpr ⟨T, ?_⟩⟩
  · have hle := Set.ncard_union_le (Sum.inl '' f₁ t) (Sum.inr '' (Set.univ : Set W))
    rw [Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ] at hle
    exact hle.trans (Nat.add_le_add_right (strategyUses_iff.mp hf₁ t).2 _)
  · by_contra hemp
    obtain ⟨u, hu⟩ := (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk _ _ _ _).mp
      (Set.nonempty_iff_ne_empty.mpr hemp)
    rw [isFiniteEscapeWalk_iff] at hu
    have hleft : ∀ s ≤ T, ∃ v : V, u s = Sum.inl v ∧ v ∉ f₁ s := fun s hs ↦ by
      have hnot := hu.2.1 s hs
      cases hus : u s with
      | inl v => exact ⟨v, rfl, fun hmem ↦ hnot (Or.inl ⟨v, hmem, hus.symm⟩)⟩
      | inr w => exact False.elim (hnot (Or.inr ⟨w, Set.mem_univ _, hus.symm⟩))
    choose v hv_eq hv_not using hleft
    let v' : ℕ → V := fun s ↦ if hs : s ≤ T then v s hs else v 0 (Nat.zero_le T)
    have hwalk : IsFiniteEscapeWalk D₁ Set.univ f₁ T v' := by
      rw [isFiniteEscapeWalk_iff]
      refine ⟨Set.mem_univ _, fun s hs ↦ by simp [v', hs, hv_not s hs], fun s hs ↦ ?_⟩
      have hadj := hu.2.2 s hs
      rw [hv_eq s (by omega), hv_eq (s + 1) (by omega), digraphJoin_adj_inl] at hadj
      simpa [v', show s ≤ T by omega, show s + 1 ≤ T by omega] using hadj
    have hmem := (mem_rabbitTerritory_iff_exists_finiteEscapeWalk D₁ Set.univ f₁ T (v' T)).mpr
      ⟨v', hwalk, rfl⟩
    rwa [hT] at hmem

private lemma longestConstPrefix (P : ℕ → Bool) (n a : ℕ) :
    ∃ m ≤ n, (∀ s ≤ m, P (a + s) = P a) ∧ (m < n → P (a + (m + 1)) = !(P a)) := by
  let A : Finset ℕ := (Finset.range (n + 1)).filter fun m ↦ ∀ s ≤ m, P (a + s) = P a
  have hA_ne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n),
    fun s hs ↦ by obtain rfl : s = 0 := Nat.le_zero.mp hs; simp⟩⟩
  let m : ℕ := A.max' hA_ne; have hm_mem := Finset.max'_mem A hA_ne
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hm_side : ∀ s ≤ m, P (a + s) = P a := (Finset.mem_filter.mp hm_mem).2
  refine ⟨m, hm_le, hm_side, fun hm_lt ↦ ?_⟩
  have hm1_not : m + 1 ∉ A := fun hmem ↦ absurd (Finset.le_max' A (m + 1) hmem) (by omega)
  by_contra hne
  have heq : P (a + (m + 1)) = P a := by
    cases h0 : P a <;> cases h1 : P (a + (m + 1)) <;> simp_all
  refine hm1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun s hs ↦ ?_⟩)
  by_cases hsm : s ≤ m
  · exact hm_side s hsm
  · exact (show s = m + 1 by omega) ▸ heq

private lemma exists_escapeRun_of_lt {V : Type*} [Finite V] (D : Digraph V)
    (S : ℕ → Set V) (m : ℕ) (hS : ∀ s ≤ m, (S s).ncard < huntingNumber D) :
    ∃ v : ℕ → V, (∀ s ≤ m, v s ∉ S s) ∧ (∀ s < m, D.Adj (v s) (v (s + 1))) := by
  have hD_pos : 0 < huntingNumber D := Nat.zero_lt_of_lt (hS 0 (Nat.zero_le m))
  let W : ℕ → Set V := fun s ↦ if s ≤ m then S s else ∅
  have hW : StrategyUses W (huntingNumber D - 1) := strategyUses_iff.mpr fun s ↦ by
    by_cases hs : s ≤ m
    · have hlt := hS s hs; refine ⟨Set.toFinite _, by simp [W, hs]; omega⟩
    · simp [W, hs]
  have hne : (rabbitTerritory D Set.univ W m).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle := (huntingNumber_le_iff D _).mpr ⟨W, hW, isWinningStrategy_iff.mpr ⟨m, hemp⟩⟩; omega
  obtain ⟨v, hv⟩ := (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk D Set.univ W m).mp hne
  rw [isFiniteEscapeWalk_iff] at hv
  exact ⟨v, fun s hs ↦ by simpa [W, hs] using hv.2.1 s hs, hv.2.2⟩

private lemma digraphJoin_glue {V W : Type*} (D₁ : Digraph V) (D₂ : Digraph W)
    {F : ℕ → Set (V ⊕ W)} {a m n : ℕ} (hm : m < n) {u₁ u₂ : ℕ → V ⊕ W}
    (h1W : ∀ s ≤ m, u₁ s ∉ F (a + s))
    (h1A : ∀ s < m, (digraphJoin D₁ D₂).Adj (u₁ s) (u₁ (s + 1)))
    (h2W : ∀ s ≤ n - (m + 1), u₂ s ∉ F (a + (m + 1) + s))
    (h2A : ∀ s < n - (m + 1), (digraphJoin D₁ D₂).Adj (u₂ s) (u₂ (s + 1)))
    (hcross : (digraphJoin D₁ D₂).Adj (u₁ m) (u₂ 0)) :
    ∃ u : ℕ → V ⊕ W, u 0 = u₁ 0 ∧ (∀ s ≤ n, u s ∉ F (a + s)) ∧
      (∀ s < n, (digraphJoin D₁ D₂).Adj (u s) (u (s + 1))) := by
  let u : ℕ → V ⊕ W := fun s ↦ if s ≤ m then u₁ s else u₂ (s - (m + 1))
  refine ⟨u, by simp [u], fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · by_cases hsm : s ≤ m
    · simpa [u, hsm] using h1W s hsm
    · have h := h2W (s - (m + 1)) (by omega)
      rw [show a + (m + 1) + (s - (m + 1)) = a + s by omega] at h; simpa [u, hsm] using h
  · by_cases hsm1 : s + 1 ≤ m
    · simpa [u, show s ≤ m by omega, hsm1] using h1A s (by omega)
    · by_cases hsm : s ≤ m
      · rw [show s = m by omega]; simpa [u, show ¬ m + 1 ≤ m by omega] using hcross
      · have hs1 : ¬ s + 1 ≤ m := by omega
        have h := h2A (s - (m + 1)) (by omega)
        simpa [u, hsm, hs1, show s + 1 - (m + 1) = s - (m + 1) + 1 by omega] using h

private lemma digraphJoin_escape_aux {V W : Type*} [Finite V] [Finite W]
    (D₁ : Digraph V) (D₂ : Digraph W) {F : ℕ → Set (V ⊕ W)}
    (hF : ∀ t, (F t).ncard < huntingNumber D₁ + huntingNumber D₂) :
    ∀ n a : ℕ, ∃ u : ℕ → V ⊕ W,
      (u 0).isLeft = decide ((Sum.inl ⁻¹' F a).ncard < huntingNumber D₁) ∧
      (∀ s ≤ n, u s ∉ F (a + s)) ∧
      (∀ s < n, (digraphJoin D₁ D₂).Adj (u s) (u (s + 1))) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a
    let side : ℕ → Bool := fun t ↦ decide ((Sum.inl ⁻¹' F t).ncard < huntingNumber D₁)
    obtain ⟨m, hm_le, hm_side, hm_switch⟩ := longestConstPrefix side n a
    by_cases ha : side a = true
    · obtain ⟨v, hvW, hvA⟩ := exists_escapeRun_of_lt D₁ (fun s ↦ Sum.inl ⁻¹' F (a + s)) m
        fun s hs ↦ by
          have h0 := hm_side s hs; simp only [ha, side, decide_eq_true_eq] at h0; exact h0
      by_cases hmn : m = n
      · refine ⟨fun s ↦ Sum.inl (v s), by simpa [side] using ha.symm,
          fun s hs ↦ hvW s (hmn ▸ hs),
          fun s hs ↦ (digraphJoin_adj_inl _ _ _ _).mpr (hvA s (hmn ▸ hs))⟩
      · have hm_lt : m < n := lt_of_le_of_ne hm_le hmn
        have hm1_side : side (a + (m + 1)) = false := by simpa [ha] using hm_switch hm_lt
        obtain ⟨u', hu'0, hu'W, hu'A⟩ := ih (n - (m + 1)) (by omega) (a + (m + 1))
        have hu'0' : (u' 0).isLeft = false := by simpa [side, hm1_side] using hu'0
        have hcross : (digraphJoin D₁ D₂).Adj (Sum.inl (v m)) (u' 0) := by
          cases h0 : u' 0 with
          | inl _ => simp [h0] at hu'0'
          | inr w0 => exact digraphJoin_adj_inl_inr D₁ D₂ (v m) w0
        obtain ⟨u, hu0, huW, huA⟩ := digraphJoin_glue D₁ D₂ hm_lt hvW
          (fun s hs ↦ (digraphJoin_adj_inl _ _ _ _).mpr (hvA s hs)) hu'W hu'A hcross
        exact ⟨u, by simpa [hu0, side] using ha.symm, huW, huA⟩
    · have ha_false : side a = false := Bool.eq_false_iff.mpr ha
      have hside_false : ∀ t, side t = false → (Sum.inr ⁻¹' F t).ncard < huntingNumber D₂ :=
        fun t ht ↦ by
          have h1 : huntingNumber D₁ ≤ (Sum.inl ⁻¹' F t).ncard := by simpa [side] using ht
          have hsum := ncard_sum_eq (F t); have hlt := hF t; omega
      obtain ⟨w, hwW, hwA⟩ := exists_escapeRun_of_lt D₂ (fun s ↦ Sum.inr ⁻¹' F (a + s)) m
        fun s hs ↦ hside_false (a + s) (by simpa [ha_false] using hm_side s hs)
      by_cases hmn : m = n
      · refine ⟨fun s ↦ Sum.inr (w s), by simpa [side] using ha_false.symm,
          fun s hs ↦ hwW s (hmn ▸ hs),
          fun s hs ↦ (digraphJoin_adj_inr _ _ _ _).mpr (hwA s (hmn ▸ hs))⟩
      · have hm_lt : m < n := lt_of_le_of_ne hm_le hmn
        have hm1_side : side (a + (m + 1)) = true := by simpa [ha_false] using hm_switch hm_lt
        obtain ⟨u', hu'0, hu'W, hu'A⟩ := ih (n - (m + 1)) (by omega) (a + (m + 1))
        have hu'0' : (u' 0).isLeft = true := by simpa [side, hm1_side] using hu'0
        have hcross : (digraphJoin D₁ D₂).Adj (Sum.inr (w m)) (u' 0) := by
          cases h0 : u' 0 with
          | inl v0 => exact digraphJoin_adj_inr_inl D₁ D₂ (w m) v0
          | inr _ => simp [h0] at hu'0'
        obtain ⟨u, hu0, huW, huA⟩ := digraphJoin_glue D₁ D₂ hm_lt hwW
          (fun s hs ↦ (digraphJoin_adj_inr _ _ _ _).mpr (hwA s hs)) hu'W hu'A hcross
        exact ⟨u, by simpa [hu0, side] using ha_false.symm, huW, huA⟩

/-- Superadditivity lower bound and vertex-cover upper bound for the hunting number of a digraph
join `digraphJoin D₁ D₂`. -/
theorem huntingNumber_digraphJoin_bounds {V W : Type*} [Finite V] [Finite W]
    (D₁ : Digraph V) (D₂ : Digraph W) :
    huntingNumber D₁ + huntingNumber D₂ ≤ huntingNumber (digraphJoin D₁ D₂) ∧
      huntingNumber (digraphJoin D₁ D₂) ≤
        min (huntingNumber D₁ + Nat.card W) (huntingNumber D₂ + Nat.card V) := by
  refine ⟨?_, le_min (digraphJoin_upper_left D₁ D₂) ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨F, hF, hwin⟩ := (huntingNumber_le_iff (digraphJoin D₁ D₂) _).mp le_rfl
    obtain ⟨T, hT⟩ := isWinningStrategy_iff.mp hwin
    obtain ⟨u, _, huW, huA⟩ := digraphJoin_escape_aux D₁ D₂
      (fun t ↦ lt_of_le_of_lt (strategyUses_iff.mp hF t).2 hlt) T 0
    have hwalk : IsFiniteEscapeWalk (digraphJoin D₁ D₂) Set.univ F T u := by
      rw [isFiniteEscapeWalk_iff]; exact ⟨Set.mem_univ _, fun s hs ↦ by simpa using huW s hs, huA⟩
    have hmem :=
      (mem_rabbitTerritory_iff_exists_finiteEscapeWalk (digraphJoin D₁ D₂) Set.univ F T (u T)).mpr
        ⟨u, hwalk, rfl⟩
    rwa [hT] at hmem
  · rw [← huntingNumber_congr_iso (digraphJoinSwapIso D₁ D₂)]
    exact digraphJoin_upper_left D₂ D₁

/-- Superadditivity lower bound and vertex-cover upper bound for the hunting number of a simple
graph join `(G.join H).toDigraph`. -/
theorem huntingNumber_simpleGraphJoin_bounds {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    huntingNumber G.toDigraph + huntingNumber H.toDigraph ≤ huntingNumber (G.join H).toDigraph ∧
      huntingNumber (G.join H).toDigraph ≤
        min (huntingNumber G.toDigraph + Nat.card W)
          (huntingNumber H.toDigraph + Nat.card V) := by
  rw [simpleGraphJoin_toDigraph]; exact huntingNumber_digraphJoin_bounds G.toDigraph H.toDigraph

/-! ### Sharpness Corollaries and Clique-Path Graphs `G(a, p)` -/

/-- Exact hunting number of the join of a digraph `D` with looped complete graph `K^\circ_k`. -/
theorem huntingNumber_digraphJoin_completeLooped {V : Type*} [Finite V]
    (D : Digraph V) (k : ℕ) :
    huntingNumber (digraphJoin D (⊤ : Digraph (Fin k))) = huntingNumber D + k := by
  have hb := huntingNumber_digraphJoin_bounds D (⊤ : Digraph (Fin k))
  rw [huntingNumber_completeLoopedGraph, Nat.card_fin] at hb; omega

/-- Bounds on the hunting number of the join of a digraph `D` with the loopless complete graph
`K_k` for `2 ≤ k`. -/
theorem huntingNumber_digraphJoin_completeGraph {V : Type*} [Finite V]
    (D : Digraph V) {k : ℕ} (hk : 2 ≤ k) :
    huntingNumber D + k - 1 ≤
        huntingNumber (digraphJoin D (⊤ : SimpleGraph (Fin k)).toDigraph) ∧
      huntingNumber (digraphJoin D (⊤ : SimpleGraph (Fin k)).toDigraph) ≤
        huntingNumber D + k := by
  have hb := huntingNumber_digraphJoin_bounds D (⊤ : SimpleGraph (Fin k)).toDigraph
  rw [huntingNumber_completeGraph hk, Nat.card_fin] at hb; omega

/-- Exact hunting number of `K_k ∇ K_k` for `1 ≤ k`, showing sharpness of the join upper bound. -/
theorem huntingNumber_completeGraph_join_self {k : ℕ} (hk : 1 ≤ k) :
    huntingNumber ((⊤ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin k))).toDigraph =
      2 * k - 1 := by
  let φ : ((⊤ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin k))).toDigraph.Iso
      (⊤ : SimpleGraph (Fin (2 * k))).toDigraph :=
    { toEquiv := finSumFinEquiv.trans (finCongr (by omega))
      map_rel_iff' := fun {x y} ↦ by
        simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, ne_eq, Equiv.apply_eq_iff_eq]
        cases x <;> cases y <;> simp [SimpleGraph.join_adj_inl, SimpleGraph.join_adj_inr,
          SimpleGraph.join_adj_inl_inr, SimpleGraph.join_adj_inr_inl] }
  rw [← huntingNumber_congr_iso φ]; exact huntingNumber_completeGraph (by omega)

/-- Graph `G(a, p)` on `Fin (a + p)`: the union of the looped complete graph `K^\circ_{a+1}` on
`{0, ..., a}` and the path `0 - (a + 1) - ... - (a + p - 1)`. -/
def cliquePathGraph (a p : ℕ) : Digraph (Fin (a + p)) where
  Adj u v :=
    (u.1 ≤ a ∧ v.1 ≤ a) ∨ (u.1 = 0 ∧ v.1 = a + 1) ∨ (u.1 = a + 1 ∧ v.1 = 0) ∨
    (a + 1 ≤ u.1 ∧ u.1 + 1 = v.1) ∨ (a + 1 ≤ v.1 ∧ v.1 + 1 = u.1)

@[simp]
lemma cliquePathGraph_adj (a p : ℕ) (u v : Fin (a + p)) :
    (cliquePathGraph a p).Adj u v ↔
      (u.1 ≤ a ∧ v.1 ≤ a) ∨ (u.1 = 0 ∧ v.1 = a + 1) ∨ (u.1 = a + 1 ∧ v.1 = 0) ∨
      (a + 1 ≤ u.1 ∧ u.1 + 1 = v.1) ∨ (a + 1 ≤ v.1 ∧ v.1 + 1 = u.1) := by rfl

/-- `cliquePathGraph a p` is symmetric for all `a` and `p`. -/
lemma cliquePathGraph_isSymmetric (a p : ℕ) : (cliquePathGraph a p).IsSymmetric := by
  intro u v h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [cliquePathGraph_adj, h1, h2]

private lemma cliqueSet_ncard (a p : ℕ) (hp : 1 ≤ p) :
    ({v : Fin (a + p) | v.1 ≤ a}).ncard = a + 1 := by
  have hK_eq : ({v : Fin (a + p) | v.1 ≤ a}) =
      (fun i : Fin (a + 1) ↦ (⟨i.1, by omega⟩ : Fin (a + p))) '' Set.univ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun hv ↦ ⟨⟨v.1, by omega⟩, Fin.ext rfl⟩,
      fun ⟨i, hi⟩ ↦ by have := i.2; rw [← hi]; dsimp; omega⟩
  rw [hK_eq, Set.ncard_image_of_injective _ (fun i j h ↦ Fin.ext (Fin.mk.inj h)),
    Set.ncard_univ, Nat.card_fin]

private def pathSweep (n t : ℕ) : Set (Fin n) :=
  if h1 : t < n then {⟨t, h1⟩}
  else if h2 : t < 2 * n then {⟨2 * n - 1 - t, by omega⟩}
  else ∅

private lemma pathSweep_ncard_le_one (n t : ℕ) : (pathSweep n t).ncard ≤ 1 := by
  by_cases h1 : t < n
  · simp [pathSweep, h1]
  · by_cases h2 : t < 2 * n <;> simp [pathSweep, h1, h2]

private lemma not_isFiniteEscapeWalk_pathSweep (n : ℕ) (v : ℕ → Fin n) :
    ¬ IsFiniteEscapeWalk (SimpleGraph.pathGraph n).toDigraph
        Set.univ (pathSweep n) (2 * n - 1) v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fun _ ↦ Fin.elim0 (v 0)
  intro hv; rw [isFiniteEscapeWalk_iff] at hv; rcases hv with ⟨_, hvW, hvA⟩
  have hadj : ∀ t < 2 * n - 1,
      ((v t).1 + 1 = (v (t + 1)).1 ∨ (v (t + 1)).1 + 1 = (v t).1) := fun t ht ↦ by
    have h := hvA t ht; rwa [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj] at h
  have hpar : ∀ t ≤ 2 * n - 1, (v t).1 % 2 = ((v 0).1 + t) % 2 := fun t ht ↦ by
    induction t with
    | zero => simp
    | succ t ih => have := hadj t (by omega); have := ih (by omega); omega
  by_cases hp0 : (v 0).1 % 2 = 0
  · have hbound : ∀ t < n, t + 2 ≤ (v t).1 := fun t ht ↦ by
      induction t with
      | zero =>
        have hnot := hvW 0 (by omega)
        simp only [pathSweep, hn, ↓reduceDIte, Set.mem_singleton_iff] at hnot
        have hne : (v 0).1 ≠ 0 := fun heq ↦ hnot (Fin.ext (by simpa using heq)); omega
      | succ t ih =>
        have := ih (by omega); have := hadj t (by omega); have := hpar (t + 1) (by omega)
        have hnot := hvW (t + 1) (by omega)
        simp only [pathSweep, ht, ↓reduceDIte, Set.mem_singleton_iff] at hnot
        have hne : (v (t + 1)).1 ≠ t + 1 := fun heq ↦ hnot (Fin.ext (by simpa using heq)); omega
    have := hbound (n - 1) (by omega); have := (v (n - 1)).2; omega
  · have hp0' : (v 0).1 % 2 = 1 := by omega
    have hbound : ∀ s < n, (v (n + s)).1 + 2 ≤ n - 1 - s := fun s hs ↦ by
      induction s with
      | zero =>
        have hnot := hvW n (by omega)
        simp only [pathSweep, lt_irrefl n, ↓reduceDIte, show n < 2 * n by omega,
          Set.mem_singleton_iff] at hnot
        have hne : (v n).1 ≠ 2 * n - 1 - n := fun heq ↦ hnot (Fin.ext (by simpa using heq))
        have := hpar n (by omega); have hmod := show ((v 0).1 + n) % 2 = (1 + n) % 2 by omega
        have := (v n).2; change (v n).1 + 2 ≤ n - 1 - 0; omega
      | succ s ih =>
        have := ih (by omega); have h1 := hadj (n + s) (by omega); rw [Nat.add_assoc] at h1
        have := hpar (n + (s + 1)) (by omega); have hnot := hvW (n + (s + 1)) (by omega)
        simp only [pathSweep, show ¬ n + (s + 1) < n by omega, ↓reduceDIte,
          show n + (s + 1) < 2 * n by omega, Set.mem_singleton_iff] at hnot
        have hne : (v (n + (s + 1))).1 ≠ 2 * n - 1 - (n + (s + 1)) :=
          fun heq ↦ hnot (Fin.ext (by simpa using heq))
        have hmod := show ((v 0).1 + (n + (s + 1))) % 2 = (1 + (n + (s + 1))) % 2 by omega
        omega
    have := hbound (n - 1) (by omega); omega

private lemma huntingNumber_cliquePathGraph_zero {p : ℕ} (hp : 2 ≤ p) :
    huntingNumber (cliquePathGraph 0 p) ≤ 1 := by
  rw [← huntingNumber_bipartiteLift (cliquePathGraph_isSymmetric 0 p), huntingNumber_le_iff]
  let f : Fin (0 + p) ⊕ Fin (0 + p) → Fin (2 * p) := fun x ↦ match x with
    | .inl d => if d.1 % 2 = 0 then ⟨p - 1 - d.1, by omega⟩ else ⟨p + d.1, by omega⟩
    | .inr d => if d.1 % 2 = 0 then ⟨p + d.1, by omega⟩ else ⟨p - 1 - d.1, by omega⟩
  have hf_inj : Function.Injective f := by
    rintro (u | u) (v | v) h <;> dsimp [f] at h <;> split_ifs at h <;>
      simp only [Fin.ext_iff] at h
    all_goals first | exact congrArg Sum.inl (Fin.ext (by omega)) |
      exact congrArg Sum.inr (Fin.ext (by omega)) | (have := u.2; have := v.2; omega)
  have hf_adj : ∀ x y : Fin (0 + p) ⊕ Fin (0 + p),
      (bipartiteLift (cliquePathGraph 0 p)).Adj x y →
        (SimpleGraph.pathGraph (2 * p)).Adj (f x) (f y) := fun x y hadj ↦ by
    rw [SimpleGraph.pathGraph_adj]
    cases x <;> cases y <;>
      simp only [bipartiteLift_adj_inl_inl, bipartiteLift_adj_inl_inr,
        bipartiteLift_adj_inr_inl, bipartiteLift_adj_inr_inr,
        cliquePathGraph_adj, Nat.le_zero, zero_add] at hadj
    all_goals
      dsimp [f]
      rcases hadj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        split_ifs <;> dsimp <;> omega
  let WB : ℕ → Set (Fin (0 + p) ⊕ Fin (0 + p)) := fun t ↦ f ⁻¹' pathSweep (2 * p) t
  refine ⟨WB, strategyUses_iff.mpr fun t ↦ ⟨Set.toFinite _, ?_⟩,
      isWinningStrategy_iff.mpr ⟨2 * (2 * p) - 1, ?_⟩⟩
  · have hsub : (pathSweep (2 * p) t).Subsingleton := by
      by_cases h1 : t < 2 * p
      · simp [pathSweep, h1]
      · by_cases h2 : t < 2 * (2 * p) <;> simp [pathSweep, h1, h2]
    exact Set.ncard_le_one_iff_subsingleton.mpr fun a ha b hb ↦ hf_inj (hsub ha hb)
  · by_contra hemp
    obtain ⟨u, hu⟩ := (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk _ _ _ _).mp
      (Set.nonempty_iff_ne_empty.mpr hemp)
    rw [isFiniteEscapeWalk_iff] at hu
    have hv : IsFiniteEscapeWalk (SimpleGraph.pathGraph (2 * p)).toDigraph Set.univ
        (pathSweep (2 * p)) (2 * (2 * p) - 1) (fun t ↦ f (u t)) := by
      rw [isFiniteEscapeWalk_iff]
      exact ⟨Set.mem_univ _, fun s hs hmem ↦ hu.2.1 s hs hmem, fun s hs ↦
        (SimpleGraph.toDigraph_adj _ _ _).mpr (hf_adj _ _ ((SimpleGraph.toDigraph_adj _ _ _).mp
          (hu.2.2 s hs)))⟩
    exact not_isFiniteEscapeWalk_pathSweep (2 * p) _ hv

private def pathEmbed (a p : ℕ) (i : Fin (p - 1)) : Fin (a + p) := ⟨a + 1 + i.1, by omega⟩

private lemma pathEmbed_inj (a p : ℕ) : Function.Injective (pathEmbed a p) := fun _ _ h ↦
  Fin.ext (by have := Fin.mk.inj h; omega)

private lemma cliquePathGraph_adj_of_ge {a p : ℕ} {u v : Fin (a + p)}
    (hu : a + 1 ≤ u.1) (hv0 : v.1 ≠ 0) (hadj : (cliquePathGraph a p).Adj u v) :
    a + 1 ≤ v.1 ∧
      ((u.1 - (a + 1)) + 1 = v.1 - (a + 1) ∨ (v.1 - (a + 1)) + 1 = u.1 - (a + 1)) := by
  rw [cliquePathGraph_adj] at hadj
  rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, huv⟩ | ⟨hv, hvu⟩ <;> omega

private lemma pathEmbed_escape_false {a p : ℕ} (hp : 2 ≤ p) {w : ℕ → Fin (a + p)}
    (hw_ge : ∀ s ≤ 2 * (p - 1) - 1, a + 1 ≤ (w s).1)
    (hw_not : ∀ s ≤ 2 * (p - 1) - 1, w s ∉ pathEmbed a p '' pathSweep (p - 1) s)
    (hw_ne0 : ∀ s ≤ 2 * (p - 1) - 1, (w s).1 ≠ 0)
    (hw_adj : ∀ s < 2 * (p - 1) - 1, (cliquePathGraph a p).Adj (w s) (w (s + 1))) : False := by
  let v : ℕ → Fin (p - 1) := fun s ↦
    if hs : s ≤ 2 * (p - 1) - 1 then ⟨(w s).1 - (a + 1), by have := (w s).2; omega⟩
    else ⟨0, by omega⟩
  have hv : IsFiniteEscapeWalk (SimpleGraph.pathGraph (p - 1)).toDigraph Set.univ
      (pathSweep (p - 1)) (2 * (p - 1) - 1) v := by
    rw [isFiniteEscapeWalk_iff]
    refine ⟨Set.mem_univ _, fun s hs hmem ↦ ?_, fun s hs ↦ ?_⟩
    · apply hw_not s hs; refine ⟨v s, hmem, Fin.ext ?_⟩
      have := hw_ge s hs; dsimp [pathEmbed, v]; split_ifs; dsimp; omega
    · rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj]
      have hadj := cliquePathGraph_adj_of_ge (hw_ge s (by omega))
        (hw_ne0 (s + 1) (by omega)) (hw_adj s hs)
      dsimp [v]; split_ifs <;> first | exact hadj.2 | omega
  exact not_isFiniteEscapeWalk_pathSweep (p - 1) v hv

private lemma huntingNumber_cliquePathGraph_pos {a p : ℕ} (ha : 1 ≤ a) (hp : 2 ≤ p) :
    huntingNumber (cliquePathGraph a p) ≤ a + 1 := by
  rw [huntingNumber_le_iff]; have hK_card := cliqueSet_ncard a p (by omega)
  let W : ℕ → Set (Fin (a + p)) := fun t ↦ match t with
    | 0 => {v : Fin (a + p) | v.1 ≤ a}
    | s + 1 => insert ⟨0, by omega⟩ (pathEmbed a p '' pathSweep (p - 1) s)
  refine ⟨W, strategyUses_iff.mpr fun t ↦ ⟨Set.toFinite _, ?_⟩,
      isWinningStrategy_iff.mpr ⟨2 * (p - 1), ?_⟩⟩
  · cases t with
    | zero => simp [W, hK_card]
    | succ s =>
      have hle := Set.ncard_insert_le ⟨0, by omega⟩ (pathEmbed a p '' pathSweep (p - 1) s)
      rw [Set.ncard_image_of_injective _ (pathEmbed_inj a p)] at hle
      have hs := pathSweep_ncard_le_one (p - 1) s; dsimp [W]; omega
  · by_contra hemp
    obtain ⟨w, hw⟩ := (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk _ _ _ _).mp
      (Set.nonempty_iff_ne_empty.mpr hemp)
    rw [isFiniteEscapeWalk_iff] at hw; rcases hw with ⟨_, hwW, hwA⟩
    have hw_ge : ∀ t ≤ 2 * (p - 1), a + 1 ≤ (w t).1 := fun t ht ↦ by
      induction t with
      | zero => have h0 := hwW 0 (Nat.zero_le _); simp only [W, Set.mem_ofPred_eq] at h0; omega
      | succ t ih =>
        have hne0 : (w (t + 1)).1 ≠ 0 := fun heq ↦ hwW (t + 1) ht (Or.inl (Fin.ext heq))
        exact (cliquePathGraph_adj_of_ge (ih (by omega)) hne0 (hwA t (by omega))).1
    exact pathEmbed_escape_false hp (w := fun s ↦ w (s + 1))
      (fun s hs ↦ hw_ge (s + 1) (by omega))
      (fun s hs hmem ↦ hwW (s + 1) (by omega) (Or.inr hmem))
      (fun s hs heq ↦ hwW (s + 1) (by omega) (Or.inl (Fin.ext heq)))
      (fun s hs ↦ hwA (s + 1) (by omega))

/-- Exact hunting number `h(G(a, p)) = a + 1` for `2 ≤ p`. -/
theorem huntingNumber_cliquePathGraph (a : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    huntingNumber (cliquePathGraph a p) = a + 1 := by
  refine le_antisymm ?_ ?_
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact huntingNumber_cliquePathGraph_zero hp
    · exact huntingNumber_cliquePathGraph_pos ha hp
  · refine le_huntingNumber_of_exists_escapeWalk (cliquePathGraph a p) fun W hW ↦ ?_
    have hex : ∀ t : ℕ, ∃ v : Fin (a + p), v.1 ≤ a ∧ v ∉ W t := fun t ↦ by
      by_contra hnone; push Not at hnone
      have hK_card := cliqueSet_ncard a p (by omega); have ht := strategyUses_iff.mp hW t
      have hsub : ({v : Fin (a + p) | v.1 ≤ a}) ⊆ W t := fun v hv ↦ hnone v hv
      have hle := (Set.ncard_le_ncard hsub ht.1).trans ht.2; omega
    choose v hv_le hvW using hex
    refine ⟨v, isEscapeWalk_iff.mpr
      ⟨Set.mem_univ _, hvW, fun t ↦ Or.inl ⟨hv_le t, hv_le (t + 1)⟩⟩⟩

/-- Upper bound `h(G(a, p) ∇ G(a, p)) ≤ max (2 * (a + 1)) (a + p + 2)` for `2 ≤ p`. -/
theorem huntingNumber_cliquePathGraph_join_self_le {a p : ℕ} (hp : 2 ≤ p) :
    huntingNumber (digraphJoin (cliquePathGraph a p) (cliquePathGraph a p)) ≤
      max (2 * (a + 1)) (a + p + 2) := by
  rw [huntingNumber_le_iff]
  let T₁ : ℕ := 2 * (p - 1) - 1
  let K : Set (Fin (a + p)) := {v : Fin (a + p) | v.1 ≤ a}
  have hK_card : K.ncard = a + 1 := cliqueSet_ncard a p (by omega)
  let guard : ℕ → Set (Fin (a + p)) := fun s ↦
    insert ⟨0, by omega⟩ (pathEmbed a p '' pathSweep (p - 1) s)
  have hguard : ∀ s, (guard s).ncard ≤ 2 := fun s ↦
    (Set.ncard_insert_le _ _).trans <| by
      rw [Set.ncard_image_of_injective _ (pathEmbed_inj a p)]
      exact Nat.add_le_add_right (pathSweep_ncard_le_one (p - 1) s) 1
  let F : ℕ → Set (Fin (a + p) ⊕ Fin (a + p)) := fun t ↦
    if t ≤ T₁ then (Sum.inr '' Set.univ) ∪ (Sum.inl '' guard t)
    else if t = T₁ + 1 then (Sum.inl '' K) ∪ (Sum.inr '' K)
    else (Sum.inl '' Set.univ) ∪ (Sum.inr '' guard (t - (T₁ + 2)))
  refine ⟨F, strategyUses_iff.mpr fun t ↦ ⟨Set.toFinite _, ?_⟩,
      isWinningStrategy_iff.mpr ⟨2 * T₁ + 2, ?_⟩⟩
  · have hmax1 : 2 * (a + 1) ≤ max (2 * (a + 1)) (a + p + 2) := le_max_left _ _
    have hmax2 : a + p + 2 ≤ max (2 * (a + 1)) (a + p + 2) := le_max_right _ _
    have hcard_sum : ∀ (f g : Fin (a + p) → Fin (a + p) ⊕ Fin (a + p))
        (A B : Set (Fin (a + p))), (f '' A ∪ g '' B).ncard ≤ A.ncard + B.ncard :=
      fun f g A B ↦ (Set.ncard_union_le _ _).trans
        (add_le_add (Set.ncard_image_le (Set.toFinite A)) (Set.ncard_image_le (Set.toFinite B)))
    by_cases ht1 : t ≤ T₁
    · simp only [F, ht1, ↓reduceIte]
      have h1 := hcard_sum Sum.inr Sum.inl Set.univ (guard t); have hg := hguard t
      simp only [Set.ncard_univ, Nat.card_fin] at h1; omega
    · by_cases ht2 : t = T₁ + 1
      · simp only [F, ht2, show ¬ T₁ + 1 ≤ T₁ by omega, ↓reduceIte]
        have h1 := hcard_sum Sum.inl Sum.inr K K; rw [hK_card] at h1; omega
      · simp only [F, ht1, ↓reduceIte, ht2]
        have h1 := hcard_sum Sum.inl Sum.inr Set.univ (guard (t - (T₁ + 2)))
        have hg := hguard (t - (T₁ + 2)); simp only [Set.ncard_univ, Nat.card_fin] at h1; omega
  · by_contra hemp
    obtain ⟨u, hu⟩ := (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk _ _ _ _).mp
      (Set.nonempty_iff_ne_empty.mpr hemp)
    rw [isFiniteEscapeWalk_iff] at hu; rcases hu with ⟨_, huW, huA⟩
    have hphase1 : ∀ t : ℕ, ∃ x : Fin (a + p), t ≤ T₁ →
        u t = Sum.inl x ∧ x.1 ≠ 0 ∧ x ∉ pathEmbed a p '' pathSweep (p - 1) t := fun t ↦ by
      by_cases ht : t ≤ T₁
      · have hnot := huW t (by omega); simp only [F, ht, ↓reduceIte] at hnot
        cases hut : u t with
        | inl x => exact ⟨x, fun _ ↦ ⟨rfl,
            fun h ↦ hnot (Or.inr ⟨x, Or.inl (Fin.ext h), hut.symm⟩),
            fun h ↦ hnot (Or.inr ⟨x, Or.inr h, hut.symm⟩)⟩⟩
        | inr x => exact False.elim (hnot (Or.inl ⟨x, Set.mem_univ _, hut.symm⟩))
      · exact ⟨⟨0, by omega⟩, fun ht' ↦ absurd ht' ht⟩
    choose x hx using hphase1
    have hx_adj : ∀ t < T₁, (cliquePathGraph a p).Adj (x t) (x (t + 1)) := fun t ht ↦ by
      have hadj := huA t (by omega)
      rwa [(hx t (by omega)).1, (hx (t + 1) (by omega)).1, digraphJoin_adj_inl] at hadj
    have hxT_le : (x T₁).1 ≤ a := by
      by_contra hgt; push Not at hgt
      have hge_all : ∀ k ≤ T₁, a + 1 ≤ (x (T₁ - k)).1 := fun k hk ↦ by
        induction k with
        | zero => simpa using hgt
        | succ k ih =>
          have hadj := hx_adj (T₁ - (k + 1)) (by omega)
          rw [show T₁ - (k + 1) + 1 = T₁ - k by omega] at hadj
          exact (cliquePathGraph_adj_of_ge (ih (by omega)) (hx (T₁ - (k + 1)) (by omega)).2.1
            (cliquePathGraph_isSymmetric a p hadj)).1
      exact pathEmbed_escape_false hp (w := x)
        (fun t ht ↦ by
          have hval := hge_all (T₁ - t) (Nat.sub_le T₁ t); rwa [Nat.sub_sub_self ht] at hval)
        (fun t ht ↦ (hx t ht).2.2) (fun t ht ↦ (hx t ht).2.1) hx_adj
    have hphase2 : ∃ y : Fin (a + p), u (T₁ + 1) = Sum.inr y ∧ a + 1 ≤ y.1 := by
      have hnot := huW (T₁ + 1) (by omega)
      simp only [F, show ¬ T₁ + 1 ≤ T₁ by omega, ↓reduceIte] at hnot
      cases hut : u (T₁ + 1) with
      | inl y =>
        exfalso; have hadj := huA T₁ (by omega)
        rw [(hx T₁ le_rfl).1, hut, digraphJoin_adj_inl, cliquePathGraph_adj] at hadj
        have hne0 := (hx T₁ le_rfl).2.1
        exact hnot (Or.inl ⟨y, by rcases hadj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
          omega, hut.symm⟩)
      | inr y => exact ⟨y, rfl, by
          by_contra hle; push Not at hle
          exact hnot (Or.inr ⟨y, show y.1 ≤ a by omega, hut.symm⟩)⟩
    obtain ⟨y, hy_eq, hy_ge⟩ := hphase2
    have hphase3 : ∀ s : ℕ, ∃ z : Fin (a + p), s ≤ T₁ →
        u (T₁ + 2 + s) = Sum.inr z ∧ z.1 ≠ 0 ∧ z ∉ pathEmbed a p '' pathSweep (p - 1) s :=
      fun s ↦ by
        by_cases hs : s ≤ T₁
        · have hnot := huW (T₁ + 2 + s) (by omega)
          simp only [F, show ¬ T₁ + 2 + s ≤ T₁ by omega, ↓reduceIte,
            show T₁ + 2 + s ≠ T₁ + 1 by omega, show T₁ + 2 + s - (T₁ + 2) = s by omega] at hnot
          cases hut : u (T₁ + 2 + s) with
          | inl z => exact False.elim (hnot (Or.inl ⟨z, Set.mem_univ _, hut.symm⟩))
          | inr z => exact ⟨z, fun _ ↦ ⟨rfl,
              fun h ↦ hnot (Or.inr ⟨z, Or.inl (Fin.ext h), hut.symm⟩),
              fun h ↦ hnot (Or.inr ⟨z, Or.inr h, hut.symm⟩)⟩⟩
        · exact ⟨⟨0, by omega⟩, fun hs' ↦ absurd hs' hs⟩
    choose z hz using hphase3
    have hz_adj : ∀ s < T₁, (cliquePathGraph a p).Adj (z s) (z (s + 1)) := fun s hs ↦ by
      have hadj := huA (T₁ + 2 + s) (by omega)
      rwa [show T₁ + 2 + s + 1 = T₁ + 2 + (s + 1) by omega,
        (hz s (by omega)).1, (hz (s + 1) (by omega)).1, digraphJoin_adj_inr] at hadj
    have hz_ge : ∀ s ≤ T₁, a + 1 ≤ (z s).1 := fun s hs ↦ by
      induction s with
      | zero =>
        have hadj := huA (T₁ + 1) (by omega)
        rw [hy_eq, (hz 0 (Nat.zero_le T₁)).1, digraphJoin_adj_inr] at hadj
        exact (cliquePathGraph_adj_of_ge hy_ge (hz 0 (Nat.zero_le T₁)).2.1 hadj).1
      | succ s ih =>
        exact (cliquePathGraph_adj_of_ge (ih (by omega)) (hz (s + 1) hs).2.1
          (hz_adj s (by omega))).1
    exact pathEmbed_escape_false hp (w := z) hz_ge (fun s hs ↦ (hz s hs).2.2)
      (fun s hs ↦ (hz s hs).2.1) hz_adj

/-- Exact hunting number `h(G(a, p) ∇ G(a, p)) = 2 * (a + 1)` when `2 ≤ p ≤ a`, showing sharpness
of the join lower bound. -/
theorem huntingNumber_cliquePathGraph_join_self {a p : ℕ} (hp : 2 ≤ p) (hpa : p ≤ a) :
    huntingNumber (digraphJoin (cliquePathGraph a p) (cliquePathGraph a p)) = 2 * (a + 1) := by
  have hle := huntingNumber_cliquePathGraph_join_self_le (a := a) (p := p) hp
  have hb := (huntingNumber_digraphJoin_bounds (cliquePathGraph a p) (cliquePathGraph a p)).1
  rw [huntingNumber_cliquePathGraph a hp] at hb; omega

end Papers.arxiv_2502_15982
