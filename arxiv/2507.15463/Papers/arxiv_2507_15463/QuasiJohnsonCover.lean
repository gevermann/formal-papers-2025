module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinhao Liu, Huazhong Lü, "Paired
   many-to-many 2-disjoint path cover of Johnson graphs", arXiv:2507.15463v1,
   https://arxiv.org/abs/2507.15463v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15463.QuasiJohnsonLocal
public import Papers.arxiv_2507_15463.QuasiJohnsonThree

/-!
# Paired 2-Disjoint Path Covers of Quasi-Johnson Graphs

This module completes Section 2 of `arXiv:2507.15463v1` under standard Lean axioms, proving the
strengthened and order-repaired intermediate-level paired 2-coverability lemma, the unconditional
top-level extension lemma, and the main theorem characterizing paired 2-coverability of
quasi-Johnson graphs `quasiJohnsonGraph V A`:

1. **Strengthened and repaired intermediate-level paired 2-coverability (`A ⊆ [1, card V - 1]`)**:
   combining single-level Johnson `P2C` covers (`isPairedTwoCoverable_johnsonGraph`), multi-level
   local `P2C` covers (`hasBoundaryP2C_of_min_lt_max`), and `EP2C` global extension
   (`exists_isP2CPaths_ep2c_level_quasiJohnsonGraph`, `exists_isP2CPaths_ep2c_lt_quasiJohnsonGraph`)
   yields `P2C` paths on `quasiJohnsonGraph V A` traversing an intra-level edge at `A.max'`
   (`exists_isP2CPaths_hasStepIn_max_quasiJohnsonGraph`) and, dually, at `A.min'`
   (`exists_isP2CPaths_hasStepIn_min_quasiJohnsonGraph`). Combining `4 ≤ Fintype.card V` with the
   `Fintype.card V ≤ 3` analysis from `QuasiJohnsonThree` yields both the repaired sufficient
   theorem `isPairedTwoCoverable_quasiJohnsonGraph_of_lt` and the sharp necessary-and-sufficient
   characterization `isPairedTwoCoverable_quasiJohnsonGraph_of_lt_iff` across all finite ground
   types `V`.
2. **Unconditional top-level insertion (`insert (Fintype.card V) A`)**:
   `isPairedTwoCoverable_quasiJohnsonGraph_insert_card` shows unconditionally on `Fintype.card V`
   that if `A ⊆ [1, Fintype.card V - 1]` is nonempty and `quasiJohnsonGraph V A` is paired
   2-coverable, then `quasiJohnsonGraph V (insert (Fintype.card V) A)` is paired 2-coverable
   (using `exists_isP2CPaths_hasStepIn_max_quasiJohnsonGraph` to splice the unique top vertex when
   it is not a terminal, `hasP2C_bridge_one` when it is a terminal, and `QuasiJohnsonThree` when
   `Fintype.card V ≤ 3`).
3. **Main paired 2-coverability theorem and complete characterization**:
   `isPairedTwoCoverable_quasiJohnsonGraph` proves paired 2-coverability of `quasiJohnsonGraph V A`
   whenever `4 ≤ Fintype.card V`, `A ⊆ [1, Fintype.card V]` is nonempty, and
   `4 ≤ Fintype.card (QuasiJohnsonVertex V A)`. Unifying `4 ≤ Fintype.card V` with the small-order
   classification yields `isPairedTwoCoverable_quasiJohnsonGraph_iff` across all finite ground sets
   `V` with no lower bound on `Fintype.card V`, together with `Fin n` specializations, multi-level
   corollaries, intended-domain witnesses, and sharpness counterexamples.

## Main declarations

- `Papers.arxiv_2507_15463.exists_isP2CPaths_hasStepIn_max_quasiJohnsonGraph`,
  `Papers.arxiv_2507_15463.exists_isP2CPaths_hasStepIn_min_quasiJohnsonGraph`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_of_lt`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_fin_of_lt`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_of_lt_iff`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_fin_of_lt_iff`
- `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_insert_card`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_fin_insert`,
  `Papers.arxiv_2507_15463.exists_counterexample_converse_insert_card`
- `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_fin`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_iff`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_fin_iff`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_of_three_le_of_two_le_card`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_Icc_one`

## Source correspondence

- Section 2, Lemma 8 (`arXiv:2507.15463v1`, line 173, repaired with `4 ≤ n` and sharp `iff`):
  `exists_isP2CPaths_hasStepIn_max_quasiJohnsonGraph`,
  `isPairedTwoCoverable_quasiJohnsonGraph_of_lt`,
  `isPairedTwoCoverable_quasiJohnsonGraph_fin_of_lt`,
  `isPairedTwoCoverable_quasiJohnsonGraph_of_lt_iff`,
  `isPairedTwoCoverable_quasiJohnsonGraph_fin_of_lt_iff`.
- Section 2, Lemma 7 (`arXiv:2507.15463v1`, line 166):
  `isPairedTwoCoverable_quasiJohnsonGraph_insert_card`,
  `isPairedTwoCoverable_quasiJohnsonGraph_fin_insert`.
- Section 2, Theorem 9 (`arXiv:2507.15463v1`, line 286):
  `isPairedTwoCoverable_quasiJohnsonGraph`,
  `isPairedTwoCoverable_quasiJohnsonGraph_fin`,
  `isPairedTwoCoverable_quasiJohnsonGraph_iff`,
  `isPairedTwoCoverable_quasiJohnsonGraph_fin_iff`.

## Formalization Notes

- Lemma 8 (`arXiv:2507.15463v1`, line 173) omits the order assumption `n ≥ 4` (which is present in
  Lemmas 5–6 and Theorem 9); see `exists_counterexample_lemma_eight` in `QuasiJohnsonThree` and the
  exact necessary-and-sufficient characterization `isPairedTwoCoverable_quasiJohnsonGraph_of_lt_iff`
  showing that `QJ(n, A)` with `∅ ≠ A ⊆ [1, n - 1]` is paired 2-coverable if and only if
  `4 ≤ n` or `(n = 3 ∧ A = {1, 2})`.
- Lemma 7 (`arXiv:2507.15463v1`, line 166) has a slightly loose Case 2 justification when `n = 3`
  (since `J(3, a_m)` has only `3` vertices, matching `v, x, y`), though the statement itself holds
  unconditionally across all `n` via `isPairedTwoCoverable_quasiJohnsonGraph_insert_card`.
-/

@[expose] public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2507_15463

/-! ### 1. Cardinality Helpers and Strengthened Intermediate-Level `P2C` Covers -/

section IntermediateLevels

private lemma le_choose_of_pos_of_lt :
    ∀ {m r : ℕ}, 1 ≤ r → r < m → m ≤ m.choose r
  | _, 0, hr, _ => absurd hr (by omega)
  | m, 1, _, _ => by simp
  | 0, _ + 2, _, hrm => absurd hrm (by omega)
  | m + 1, r + 2, _, hrm => by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hrm) with rfl | hlt
    · rw [Nat.choose_succ_self_right]
    · rw [Nat.choose_succ_succ]
      have h1 : 1 ≤ m.choose (r + 1) := Nat.choose_pos (by omega)
      have h2 : m ≤ m.choose ((r + 1).succ) := le_choose_of_pos_of_lt (by omega) hlt
      omega

private lemma four_le_card_quasiJohnsonVertex {V : Type*} [Fintype V] {A : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1) :
    4 ≤ Fintype.card (QuasiJohnsonVertex V A) := by
  obtain ⟨a₀, ha₀⟩ := hA_ne
  have ha₀_bounds := hA a₀ ha₀
  rw [card_quasiJohnsonVertex]
  have h1 : Fintype.card V ≤ (Fintype.card V).choose a₀ :=
    le_choose_of_pos_of_lt ha₀_bounds.1 (by omega)
  have h2 : (Fintype.card V).choose a₀ ≤ ∑ a ∈ A, (Fintype.card V).choose a :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha₀
  omega

private lemma exists_level_ne_three {V : Type*} [Fintype V] {A : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) {k : ℕ} (hkA : k ∈ A) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ Fintype.card V - 1) (s₁ s₂ s₃ : QuasiJohnsonVertex V A) :
    ∃ a : QuasiJohnsonVertex V A, a.1.card = k ∧ a ≠ s₁ ∧ a ≠ s₂ ∧ a ≠ s₃ := by
  classical
  let emb := quasiJohnsonLevelEmb V hkA
  let S : Finset (QuasiJohnsonVertex V A) := Finset.univ.image emb
  have hS_card : 4 ≤ S.card := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ,
      SimpleGraph.card_finset_card_eq]
    exact le_trans hn (le_choose_of_pos_of_lt hk₁ (by omega))
  let T := ((S.erase s₁).erase s₂).erase s₃
  have h1 := Finset.pred_card_le_card_erase (s := S) (a := s₁)
  have h2 := Finset.pred_card_le_card_erase (s := S.erase s₁) (a := s₂)
  have h3 := Finset.pred_card_le_card_erase (s := (S.erase s₁).erase s₂) (a := s₃)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by dsimp only [T]; omega : 0 < T.card)
  obtain ⟨ha₃, ha'⟩ := Finset.mem_erase.mp ha
  obtain ⟨ha₂, ha''⟩ := Finset.mem_erase.mp ha'
  obtain ⟨ha₁, haS⟩ := Finset.mem_erase.mp ha''
  obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp haS
  exact ⟨emb a₀, a₀.2, ha₁, ha₂, ha₃⟩

private lemma max'_image_sub_eq {n : ℕ} {B : Finset ℕ} (hB_ne : B.Nonempty) :
    (B.image (n - ·)).max' (hB_ne.image _) = n - B.min' hB_ne := by
  refine le_antisymm (Finset.max'_le _ _ _ fun c hc ↦ ?_)
    (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨_, B.min'_mem hB_ne, rfl⟩))
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
  have hmin_le := B.min'_le b hb
  omega

private lemma compl_bounds_of_bounds {n : ℕ} {B : Finset ℕ}
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ n - 1) :
    ∀ b' ∈ B.image (n - ·), 1 ≤ b' ∧ b' ≤ n - 1 := by
  intro b' hb'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
  have hbb := hB b hb
  omega

/-- Strengthened intermediate-level paired 2-coverability: for `4 ≤ Fintype.card V` and nonempty
`A ⊆ [1, Fintype.card V - 1]`, every disjoint terminal quadruple `(u, v, x, y)` in
`quasiJohnsonGraph V A` admits `P2C` paths `(p, q)` such that at least one of `p` or `q` traverses
an intra-level edge at the maximum level `A.max' hA_ne`. -/
theorem exists_isP2CPaths_hasStepIn_max_quasiJohnsonGraph
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V A} (hq : IsDisjointTerminalQuadruple u v x y) :
    ∃ (p : (quasiJohnsonGraph V A).Walk u v) (q : (quasiJohnsonGraph V A).Walk x y),
      IsP2CPaths p q ∧
      (HasStepIn {w | w.1.card = A.max' hA_ne} p ∨
        HasStepIn {w | w.1.card = A.max' hA_ne} q) := by
  let lo := min (min u.1.card v.1.card) (min x.1.card y.1.card)
  let hi := max (max u.1.card v.1.card) (max x.1.card y.1.card)
  have hlo_cases : lo = u.1.card ∨ lo = v.1.card ∨ lo = x.1.card ∨ lo = y.1.card := by
    dsimp only [lo]
    omega
  have hhi_cases : hi = u.1.card ∨ hi = v.1.card ∨ hi = x.1.card ∨ hi = y.1.card := by
    dsimp only [hi]
    omega
  have hlo_mem : lo ∈ A := by
    rcases hlo_cases with h | h | h | h <;> rw [h]
    exacts [u.2, v.2, x.2, y.2]
  have hhi_mem : hi ∈ A := by
    rcases hhi_cases with h | h | h | h <;> rw [h]
    exacts [u.2, v.2, x.2, y.2]
  have hlo_le_hi : lo ≤ hi := by
    dsimp only [lo, hi]
    omega
  rcases eq_or_lt_of_le hlo_le_hi with h_eq | h_lt
  · have hu_card : u.1.card = lo := by dsimp only [lo, hi] at *; omega
    have hv_card : v.1.card = lo := by dsimp only [lo, hi] at *; omega
    have hx_card : x.1.card = lo := by dsimp only [lo, hi] at *; omega
    have hy_card : y.1.card = lo := by dsimp only [lo, hi] at *; omega
    let emb := quasiJohnsonLevelEmb V hlo_mem
    let u₀ : {s : Finset V // s.card = lo} := ⟨u.1, hu_card⟩
    let v₀ : {s : Finset V // s.card = lo} := ⟨v.1, hv_card⟩
    let x₀ : {s : Finset V // s.card = lo} := ⟨x.1, hx_card⟩
    let y₀ : {s : Finset V // s.card = lo} := ⟨y.1, hy_card⟩
    have hq₀ : IsDisjointTerminalQuadruple u₀ v₀ x₀ y₀ :=
      ⟨fun h ↦ hq.1 (congrArg emb h), fun h ↦ hq.2.1 (congrArg emb h),
        fun h ↦ hq.2.2.1 (congrArg emb h), fun h ↦ hq.2.2.2.1 (congrArg emb h),
        fun h ↦ hq.2.2.2.2.1 (congrArg emb h), fun h ↦ hq.2.2.2.2.2 (congrArg emb h)⟩
    have hlo_bounds := hA lo hlo_mem
    obtain ⟨p₀, q₀, hpq₀⟩ :=
      (isPairedTwoCoverable_johnsonGraph hn hlo_bounds.1 (by omega)).2 hq₀
    exact exists_isP2CPaths_ep2c_level_quasiJohnsonGraph (by omega) hA_ne hA hlo_mem
      hq₀.1 hq₀.2.2.2.2.2 hpq₀
  · let B := A ∩ Finset.Icc lo hi
    have hlo_B : lo ∈ B := Finset.mem_inter.mpr ⟨hlo_mem, Finset.mem_Icc.mpr ⟨le_rfl, h_lt.le⟩⟩
    have hhi_B : hi ∈ B := Finset.mem_inter.mpr ⟨hhi_mem, Finset.mem_Icc.mpr ⟨h_lt.le, le_rfl⟩⟩
    have hB_ne : B.Nonempty := ⟨lo, hlo_B⟩
    have hB_bounds : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1 :=
      fun b hb ↦ hA b (Finset.inter_subset_left hb)
    have hB_min : B.min' hB_ne = lo :=
      le_antisymm (B.min'_le lo hlo_B)
        (Finset.le_min' _ _ _ fun c hc ↦ (Finset.mem_Icc.mp (Finset.mem_inter.mp hc).2).1)
    have hB_max : B.max' hB_ne = hi :=
      le_antisymm
        (Finset.max'_le _ _ _ fun c hc ↦ (Finset.mem_Icc.mp (Finset.mem_inter.mp hc).2).2)
        (B.le_max' hi hhi_B)
    let emb := quasiJohnsonGraphIccEmb V A lo hi
    let u₀ : QuasiJohnsonVertex V B :=
      ⟨u.1, Finset.mem_inter.mpr ⟨u.2, Finset.mem_Icc.mpr ⟨by dsimp only [lo]; omega,
        by dsimp only [hi]; omega⟩⟩⟩
    let v₀ : QuasiJohnsonVertex V B :=
      ⟨v.1, Finset.mem_inter.mpr ⟨v.2, Finset.mem_Icc.mpr ⟨by dsimp only [lo]; omega,
        by dsimp only [hi]; omega⟩⟩⟩
    let x₀ : QuasiJohnsonVertex V B :=
      ⟨x.1, Finset.mem_inter.mpr ⟨x.2, Finset.mem_Icc.mpr ⟨by dsimp only [lo]; omega,
        by dsimp only [hi]; omega⟩⟩⟩
    let y₀ : QuasiJohnsonVertex V B :=
      ⟨y.1, Finset.mem_inter.mpr ⟨y.2, Finset.mem_Icc.mpr ⟨by dsimp only [lo]; omega,
        by dsimp only [hi]; omega⟩⟩⟩
    have hq₀ : IsDisjointTerminalQuadruple u₀ v₀ x₀ y₀ :=
      ⟨fun h ↦ hq.1 (congrArg emb h), fun h ↦ hq.2.1 (congrArg emb h),
        fun h ↦ hq.2.2.1 (congrArg emb h), fun h ↦ hq.2.2.2.1 (congrArg emb h),
        fun h ↦ hq.2.2.2.2.1 (congrArg emb h), fun h ↦ hq.2.2.2.2.2 (congrArg emb h)⟩
    have hmin_eq : min (min u₀.1.card v₀.1.card) (min x₀.1.card y₀.1.card) = B.min' hB_ne := by
      rw [hB_min]
    have hmax_eq : max (max u₀.1.card v₀.1.card) (max x₀.1.card y₀.1.card) = B.max' hB_ne := by
      rw [hB_max]
    have hB_lt : B.min' hB_ne < B.max' hB_ne := by
      rw [hB_min, hB_max]
      exact h_lt
    obtain ⟨p₀, q₀, hpq₀, hlo_step, hhi_step⟩ :=
      hasBoundaryP2C_of_min_lt_max hn hB_ne hB_bounds hq₀ hmin_eq hmax_eq hB_lt
    rw [hB_min] at hlo_step
    rw [hB_max] at hhi_step
    exact exists_isP2CPaths_ep2c_lt_quasiJohnsonGraph (by omega) hA_ne hA h_lt hpq₀ hlo_step
      hhi_step

/-- Dual strengthened intermediate-level paired 2-coverability: for `4 ≤ Fintype.card V` and
nonempty `A ⊆ [1, Fintype.card V - 1]`, every disjoint terminal quadruple `(u, v, x, y)` in
`quasiJohnsonGraph V A` admits `P2C` paths `(p, q)` such that at least one of `p` or `q` traverses
an intra-level edge at the minimum level `A.min' hA_ne`. -/
theorem exists_isP2CPaths_hasStepIn_min_quasiJohnsonGraph
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V A} (hq : IsDisjointTerminalQuadruple u v x y) :
    ∃ (p : (quasiJohnsonGraph V A).Walk u v) (q : (quasiJohnsonGraph V A).Walk x y),
      IsP2CPaths p q ∧
      (HasStepIn {w | w.1.card = A.min' hA_ne} p ∨
        HasStepIn {w | w.1.card = A.min' hA_ne} q) := by
  have hA_le : ∀ a ∈ A, a ≤ Fintype.card V :=
    fun a ha ↦ le_trans (hA a ha).2 (Nat.sub_le (Fintype.card V) 1)
  let e := quasiJohnsonGraphComplIso hA_le
  let A' := A.image (Fintype.card V - ·)
  have hA'_ne : A'.Nonempty := hA_ne.image _
  have hq' : IsDisjointTerminalQuadruple (e u) (e v) (e x) (e y) := by
    simp only [isDisjointTerminalQuadruple_iff, e.injective.ne_iff]
    exact hq
  obtain ⟨p₀, q₀, hpq₀, hstep₀⟩ :=
    exists_isP2CPaths_hasStepIn_max_quasiJohnsonGraph hn hA'_ne (compl_bounds_of_bounds hA) hq'
  have hmax' : A'.max' hA'_ne = Fintype.card V - A.min' hA_ne := max'_image_sub_eq hA_ne
  rw [hmax'] at hstep₀
  have hmin_le : A.min' hA_ne ≤ Fintype.card V := hA_le _ (A.min'_mem hA_ne)
  have hstep_back {z₁ z₂ : QuasiJohnsonVertex V A'}
      {r : (quasiJohnsonGraph V A').Walk z₁ z₂}
      (hr : HasStepIn {w | w.1.card = Fintype.card V - A.min' hA_ne} r) :
      HasStepIn {w | w.1.card = A.min' hA_ne} (r.map e.symm.toHom) :=
    hr.map e.symm.toHom fun z hz ↦ by
      change (e.symm z).1.card = A.min' hA_ne
      have hz' : z.1.card = Fintype.card V - A.min' hA_ne := hz
      rw [quasiJohnsonGraphComplIso_symm_apply_val, Finset.card_compl, hz']
      omega
  have hcopy_step {z₁ z₂ z₁' z₂' : QuasiJohnsonVertex V A}
      {r : (quasiJohnsonGraph V A).Walk z₁ z₂} (h₁ : z₁ = z₁') (h₂ : z₂ = z₂')
      (hr : HasStepIn {w | w.1.card = A.min' hA_ne} r) :
      HasStepIn {w | w.1.card = A.min' hA_ne} (r.copy h₁ h₂) := by
    subst h₁; subst h₂; exact hr
  obtain ⟨hp_path, hq_path, hdisj, hcov⟩ := hpq₀.map e.symm.toHom e.symm.bijective
  let p := (p₀.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
  let q := (q₀.map e.symm.toHom).copy (e.symm_apply_apply x) (e.symm_apply_apply y)
  refine ⟨p, q, ⟨by simpa [p] using hp_path, by simpa [q] using hq_path,
    by simpa [p, q] using hdisj, fun w ↦ by simpa [p, q] using hcov w⟩, ?_⟩
  rcases hstep₀ with hp₀ | hq₀
  · exact Or.inl (hcopy_step _ _ (hstep_back hp₀))
  · exact Or.inr (hcopy_step _ _ (hstep_back hq₀))

/-- For `4 ≤ Fintype.card V` and any nonempty `A ⊆ [1, Fintype.card V - 1]`, the quasi-Johnson
graph `quasiJohnsonGraph V A` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_of_lt
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1) :
    IsPairedTwoCoverable (quasiJohnsonGraph V A) := by
  refine isPairedTwoCoverable_iff_card.mpr
    ⟨four_le_card_quasiJohnsonVertex hn hA_ne hA, fun u v x y hq ↦ ?_⟩
  obtain ⟨p, q, hpq, -⟩ := exists_isP2CPaths_hasStepIn_max_quasiJohnsonGraph hn hA_ne hA hq
  exact ⟨p, q, hpq⟩

/-- Specialization to `Fin n`: for `4 ≤ n` and any nonempty `A ⊆ [1, n - 1]`,
`quasiJohnsonGraph (Fin n) A` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_of_lt
    {n : ℕ} {A : Finset ℕ} (hn : 4 ≤ n) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n - 1) :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin n) A) :=
  isPairedTwoCoverable_quasiJohnsonGraph_of_lt (by simpa using hn) hA_ne (by simpa using hA)

/-- Sharp necessary-and-sufficient characterization of paired 2-coverability for intermediate-level
quasi-Johnson graphs `quasiJohnsonGraph V A` (`∅ ≠ A ⊆ [1, Fintype.card V - 1]`) across all finite
ground types `V`: `quasiJohnsonGraph V A` is paired 2-coverable if and only if
`4 ≤ Fintype.card V` or `(Fintype.card V = 3 ∧ A = {1, 2})`. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_of_lt_iff
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1) :
    IsPairedTwoCoverable (quasiJohnsonGraph V A) ↔
      4 ≤ Fintype.card V ∨ (Fintype.card V = 3 ∧ A = {1, 2}) := by
  constructor
  · intro hcov
    rcases (by omega :
        Fintype.card V ≤ 2 ∨ Fintype.card V = 3 ∨ 4 ≤ Fintype.card V) with hn2 | hn3 | hn4
    · have hA' : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V :=
        fun a ha ↦ ⟨(hA a ha).1, le_trans (hA a ha).2 (Nat.sub_le _ 1)⟩
      exact (not_isPairedTwoCoverable_quasiJohnsonGraph_of_card_le_two hn2 hA' hcov).elim
    · have hA3 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 3 := fun a ha ↦ by
        have := hA a ha
        omega
      have h3not : 3 ∉ A := fun h3 ↦ by
        have := hA 3 h3
        omega
      have hdisj :=
        (isPairedTwoCoverable_quasiJohnsonGraph_of_card_eq_three_iff hn3 hA_ne hA3).mp hcov
      rcases hdisj with rfl | rfl | rfl | rfl
      · exact Or.inr ⟨hn3, rfl⟩
      · exact (h3not (by decide)).elim
      · exact (h3not (by decide)).elim
      · exact (h3not (by decide)).elim
    · exact Or.inl hn4
  · rintro (hn4 | ⟨hn3, rfl⟩)
    · exact isPairedTwoCoverable_quasiJohnsonGraph_of_lt hn4 hA_ne hA
    · exact isPairedTwoCoverable_quasiJohnsonGraph_one_two_of_card_eq_three hn3

/-- Specialization to `Fin n`: for nonempty `A ⊆ [1, n - 1]`, `quasiJohnsonGraph (Fin n) A` is
paired 2-coverable if and only if `4 ≤ n` or `(n = 3 ∧ A = {1, 2})`. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_of_lt_iff
    {n : ℕ} {A : Finset ℕ} (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n - 1) :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin n) A) ↔
      4 ≤ n ∨ (n = 3 ∧ A = {1, 2}) := by
  simpa using isPairedTwoCoverable_quasiJohnsonGraph_of_lt_iff (V := Fin n) hA_ne
    (by simpa using hA)

/-- Complement symmetry of paired 2-coverability for intermediate-level quasi-Johnson graphs
`A ⊆ [1, Fintype.card V - 1]`. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_compl_iff_of_lt
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1) :
    IsPairedTwoCoverable (quasiJohnsonGraph V (A.image (Fintype.card V - ·))) ↔
      IsPairedTwoCoverable (quasiJohnsonGraph V A) := by
  have hA_le : ∀ a ∈ A, a ≤ Fintype.card V :=
    fun a ha ↦ le_trans (hA a ha).2 (Nat.sub_le (Fintype.card V) 1)
  exact (isPairedTwoCoverable_iff_of_iso (quasiJohnsonGraphComplIso hA_le)).symm

end IntermediateLevels

/-! ### 2. Unconditional Top-Level Insertion -/

section TopLevelInsertion

private lemma consecutiveIn_max_insert_card {n : ℕ} {A : Finset ℕ}
    (hn : 4 ≤ n) (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n - 1) :
    ConsecutiveIn (insert n A) (A.max' hA_ne) n := by
  have hmax_mem : A.max' hA_ne ∈ A := A.max'_mem hA_ne
  have hmax_le : A.max' hA_ne ≤ n - 1 := (hA _ hmax_mem).2
  rw [consecutiveIn_iff]
  refine ⟨Finset.mem_insert_of_mem hmax_mem, Finset.mem_insert_self n A, by omega,
    fun d hd ⟨hd₁, hd₂⟩ ↦ ?_⟩
  rcases Finset.mem_insert.mp hd with rfl | hdA
  · exact Nat.lt_irrefl d hd₂
  · exact absurd (lt_of_lt_of_le hd₁ (A.le_max' d hdA)) (Nat.lt_irrefl _)

private lemma isPairedTwoCoverable_quasiJohnsonGraph_insert_card_of_four_le
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1)
    (hcov : IsPairedTwoCoverable (quasiJohnsonGraph V A)) :
    IsPairedTwoCoverable (quasiJohnsonGraph V (insert (Fintype.card V) A)) := by
  let n := Fintype.card V
  let A_top := insert n A
  have hcard : 4 ≤ Fintype.card (QuasiJohnsonVertex V A_top) := by
    have hcard_A : 4 ≤ Fintype.card (QuasiJohnsonVertex V A) :=
      (isPairedTwoCoverable_iff_card.mp hcov).1
    rw [card_quasiJohnsonVertex] at hcard_A ⊢
    exact le_trans hcard_A (Finset.sum_le_sum_of_subset (Finset.subset_insert n A))
  refine isPairedTwoCoverable_iff_card.mpr ⟨hcard, fun u v x y hq ↦ ?_⟩
  let f₁ : quasiJohnsonGraph V A ↪g quasiJohnsonGraph V A_top :=
    quasiJohnsonGraphConvexEmb V (Finset.subset_insert n A) fun _ _ y' hy c hc _ hcy ↦ by
      rcases Finset.mem_insert.mp hc with rfl | hcA
      · have := (hA y' hy).2
        omega
      · exact hcA
  let f₂ := quasiJohnsonLevelEmb V (A := A_top) (a := n) (Finset.mem_insert_self n A)
  have hdisj : Disjoint (Set.range f₁) (Set.range f₂) := by
    rw [range_quasiJohnsonGraphConvexEmb, range_quasiJohnsonLevelEmb, Set.disjoint_left]
    intro w hw₁ hw₂
    change w.1.card ∈ A at hw₁
    change w.1.card = n at hw₂
    have := (hA w.1.card hw₁).2
    omega
  have hcov_part : ∀ w : QuasiJohnsonVertex V A_top,
      w ∈ Set.range f₁ ∨ w ∈ Set.range f₂ := by
    intro w
    rw [range_quasiJohnsonGraphConvexEmb, range_quasiJohnsonLevelEmb]
    rcases Finset.mem_insert.mp w.2 with hw_n | hw_A
    · exact Or.inr hw_n
    · exact Or.inl hw_A
  let c₀ : {s : Finset V // s.card = n} := ⟨Finset.univ, Finset.card_univ⟩
  let c : QuasiJohnsonVertex V A_top := f₂ c₀
  have hr_nil :
      (SimpleGraph.Walk.nil : (SimpleGraph.johnsonGraph V n).Walk c₀ c₀).IsHamiltonian := by
    rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
    refine ⟨SimpleGraph.Walk.IsPath.nil, fun s ↦ ?_⟩
    have hs : s = c₀ :=
      Subtype.ext (Finset.eq_univ_of_card s.1 (s.2.trans Finset.card_univ.symm))
    simp [hs]
  have hmem₁ {w : QuasiJohnsonVertex V A_top} (hne : w ≠ c) : w ∈ Set.range f₁ := by
    rcases hcov_part w with hw₁ | hw₂
    · exact hw₁
    · rw [range_quasiJohnsonLevelEmb] at hw₂
      exact (hne (Subtype.ext (Finset.eq_univ_of_card w.1 hw₂))).elim
  have hcons : ConsecutiveIn A_top (A.max' hA_ne) n :=
    consecutiveIn_max_insert_card hn hA_ne hA
  have hadj_top {a : QuasiJohnsonVertex V A} (ha : a.1.card = A.max' hA_ne) :
      (quasiJohnsonGraph V A_top).Adj (f₁ a) c := by
    rw [quasiJohnsonGraph_adj_of_consecutiveIn (ha.symm ▸ hcons)]
    exact Finset.subset_univ a.1
  have top_left {w₁ w₂ w₃ w₄ : QuasiJohnsonVertex V A_top}
      (hqw : IsDisjointTerminalQuadruple w₁ w₂ w₃ w₄) (hw₁ : w₁ = c) :
      HasP2C (quasiJohnsonGraph V A_top) w₁ w₂ w₃ w₄ := by
    obtain ⟨w₂', hw₂'⟩ := hmem₁ (hw₁ ▸ hqw.1.symm)
    obtain ⟨w₃', hw₃'⟩ := hmem₁ (hw₁ ▸ hqw.2.1.symm)
    obtain ⟨w₄', hw₄'⟩ := hmem₁ (hw₁ ▸ hqw.2.2.1.symm)
    let m := A.max' hA_ne
    have hm_mem : m ∈ A := A.max'_mem hA_ne
    have hm_bounds := hA m hm_mem
    obtain ⟨c', hc'_card, hc'₂, hc'₃, hc'₄⟩ :=
      exists_level_ne_three hn hm_mem hm_bounds.1 hm_bounds.2 w₂' w₃' w₄'
    have hq' : IsDisjointTerminalQuadruple c' w₂' w₃' w₄' :=
      ⟨hc'₂, hc'₃, hc'₄, f₁.injective.ne_iff.mp (hw₂'.symm ▸ hw₃'.symm ▸ hqw.2.2.2.1),
        f₁.injective.ne_iff.mp (hw₂'.symm ▸ hw₄'.symm ▸ hqw.2.2.2.2.1),
        f₁.injective.ne_iff.mp (hw₃'.symm ▸ hw₄'.symm ▸ hqw.2.2.2.2.2)⟩
    have hadj_c : (quasiJohnsonGraph V A_top).Adj (f₂ c₀) (f₁ c') := (hadj_top hc'_card).symm
    rw [hw₁, ← hw₂', ← hw₃', ← hw₄']
    exact hasP2C_bridge_one f₁.toHom f₂.toHom f₁.injective f₂.injective hdisj hcov_part
      (hcov.2 hq') hr_nil hadj_c
  by_cases huc : u = c
  · exact top_left hq huc
  · by_cases hvc : v = c
    · exact (top_left hq.symm_left hvc).symm_left
    · by_cases hxc : x = c
      · exact (top_left hq.swap hxc).swap
      · by_cases hyc : y = c
        · exact (top_left hq.swap.symm_left hyc).symm_left.swap
        · obtain ⟨u', rfl⟩ := hmem₁ huc
          obtain ⟨v', rfl⟩ := hmem₁ hvc
          obtain ⟨x', rfl⟩ := hmem₁ hxc
          obtain ⟨y', rfl⟩ := hmem₁ hyc
          have hq' : IsDisjointTerminalQuadruple u' v' x' y' := by
            simp only [isDisjointTerminalQuadruple_iff, f₁.injective.ne_iff] at hq
            exact hq
          obtain ⟨p, q, hpq, hstep⟩ :=
            exists_isP2CPaths_hasStepIn_max_quasiJohnsonGraph hn hA_ne hA hq'
          rcases hstep with hp_step | hq_step
          · obtain ⟨a, b, hab, p₁, p₂, ha_card, hb_card, rfl⟩ := hp_step
            exact hasP2C_splice_hamiltonian f₁.toHom f₂.toHom f₁.injective f₂.injective
              hdisj hcov_part hpq hr_nil (hadj_top ha_card) (hadj_top hb_card).symm
          · obtain ⟨a, b, hab, q₁, q₂, ha_card, hb_card, rfl⟩ := hq_step
            exact (hasP2C_splice_hamiltonian f₁.toHom f₂.toHom f₁.injective f₂.injective
              hdisj hcov_part hpq.swap hr_nil (hadj_top ha_card) (hadj_top hb_card).symm).swap

/-- Top-level insertion lemma, unconditional on `Fintype.card V`: if `A ⊆ [1, Fintype.card V - 1]`
is nonempty and `quasiJohnsonGraph V A` is paired 2-coverable, then
`quasiJohnsonGraph V (insert (Fintype.card V) A)` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_insert_card
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1)
    (hcov : IsPairedTwoCoverable (quasiJohnsonGraph V A)) :
    IsPairedTwoCoverable (quasiJohnsonGraph V (insert (Fintype.card V) A)) := by
  rcases (by omega :
      Fintype.card V ≤ 2 ∨ Fintype.card V = 3 ∨ 4 ≤ Fintype.card V) with hn2 | hn3 | hn4
  · have hA' : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V :=
      fun a ha ↦ ⟨(hA a ha).1, le_trans (hA a ha).2 (Nat.sub_le _ 1)⟩
    exact (not_isPairedTwoCoverable_quasiJohnsonGraph_of_card_le_two hn2 hA' hcov).elim
  · have hA3 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 2 := fun a ha ↦ by
      have := hA a ha
      omega
    have h_eq : insert (Fintype.card V) A = insert 3 A := by rw [hn3]
    rw [h_eq]
    exact isPairedTwoCoverable_quasiJohnsonGraph_insert_three_of_card_eq_three hn3 hA3 hcov
  · exact isPairedTwoCoverable_quasiJohnsonGraph_insert_card_of_four_le hn4 hA_ne hA hcov

/-- Specialization to `Fin n`: if `A ⊆ [1, n - 1]` is nonempty and `quasiJohnsonGraph (Fin n) A`
is paired 2-coverable, then `quasiJohnsonGraph (Fin n) (insert n A)` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_insert
    {n : ℕ} {A : Finset ℕ} (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n - 1)
    (hcov : IsPairedTwoCoverable (quasiJohnsonGraph (Fin n) A)) :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin n) (insert n A)) := by
  have h_eq : insert n A = insert (Fintype.card (Fin n)) A := by rw [Fintype.card_fin]
  rw [h_eq]
  exact isPairedTwoCoverable_quasiJohnsonGraph_insert_card hA_ne (by simpa using hA) hcov

/-- Sharpness check for top-level insertion: the converse implication fails at `n = 3` and
`A = {1}`, where `quasiJohnsonGraph (Fin 3) {1, 3}` (`≅ K_4`) is paired 2-coverable while
`quasiJohnsonGraph (Fin 3) {1}` (`≅ K_3`) is not. -/
theorem exists_counterexample_converse_insert_card :
    ∃ (n : ℕ) (A : Finset ℕ),
      1 ≤ n ∧ A.Nonempty ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ n - 1) ∧
      IsPairedTwoCoverable (quasiJohnsonGraph (Fin n) (insert n A)) ∧
      ¬ IsPairedTwoCoverable (quasiJohnsonGraph (Fin n) A) :=
  ⟨3, {1}, by decide, Finset.singleton_nonempty 1, by decide,
    by
      have h : insert 3 ({1} : Finset ℕ) = {1, 3} := by decide
      rw [h]
      exact isPairedTwoCoverable_quasiJohnsonGraph_fin_three_one_three,
    not_isPairedTwoCoverable_quasiJohnsonGraph_fin_three_singleton_one⟩

end TopLevelInsertion

/-! ### 3. Main Theorem, Complete Characterization, Corollaries, and Witnesses -/

section MainTheorems

/-- Main paired 2-coverability theorem for quasi-Johnson graphs: if `4 ≤ Fintype.card V`,
`A ⊆ [1, Fintype.card V]` is nonempty, and `quasiJohnsonGraph V A` has at least `4` vertices, then
`quasiJohnsonGraph V A` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V)
    (hcard : 4 ≤ Fintype.card (QuasiJohnsonVertex V A)) :
    IsPairedTwoCoverable (quasiJohnsonGraph V A) := by
  by_cases hn_mem : Fintype.card V ∈ A
  · let A' := A.erase (Fintype.card V)
    have hA'_ne : A'.Nonempty := by
      by_contra h_emp
      rw [Finset.not_nonempty_iff_eq_empty] at h_emp
      have hA_eq : A = {Fintype.card V} := by
        dsimp only [A'] at h_emp
        rw [← Finset.insert_erase hn_mem, h_emp]
        rfl
      rw [hA_eq, card_quasiJohnsonVertex, Finset.sum_singleton, Nat.choose_self] at hcard
      omega
    have hA' : ∀ a ∈ A', 1 ≤ a ∧ a ≤ Fintype.card V - 1 := fun a ha ↦ by
      obtain ⟨hne, haA⟩ := Finset.mem_erase.mp ha
      have ha_bounds := hA a haA
      exact ⟨ha_bounds.1, by omega⟩
    have hcov' := isPairedTwoCoverable_quasiJohnsonGraph_of_lt hn hA'_ne hA'
    have hcov := isPairedTwoCoverable_quasiJohnsonGraph_insert_card hA'_ne hA' hcov'
    rwa [Finset.insert_erase hn_mem] at hcov
  · have hA' : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V - 1 := fun a ha ↦ by
      have ha_bounds := hA a ha
      have hne : a ≠ Fintype.card V := fun h ↦ hn_mem (h ▸ ha)
      exact ⟨ha_bounds.1, by omega⟩
    exact isPairedTwoCoverable_quasiJohnsonGraph_of_lt hn hA_ne hA'

/-- Specialization to `Fin n`: for `4 ≤ n`, nonempty `A ⊆ [1, n]`, and
`4 ≤ Fintype.card (QuasiJohnsonVertex (Fin n) A)`, `quasiJohnsonGraph (Fin n) A` is paired
2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin
    {n : ℕ} {A : Finset ℕ} (hn : 4 ≤ n) (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hcard : 4 ≤ Fintype.card (QuasiJohnsonVertex (Fin n) A)) :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin n) A) :=
  isPairedTwoCoverable_quasiJohnsonGraph (by simpa using hn) hA_ne (by simpa using hA) hcard

/-- Complete necessary-and-sufficient characterization of paired 2-coverability for quasi-Johnson
graphs across all finite ground types `V` (requiring no lower bound on `Fintype.card V`): for any
nonempty `A ⊆ [1, Fintype.card V]`, `quasiJohnsonGraph V A` is paired 2-coverable if and only if
`4 ≤ Fintype.card (QuasiJohnsonVertex V A)`. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_iff
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V) :
    IsPairedTwoCoverable (quasiJohnsonGraph V A) ↔
      4 ≤ Fintype.card (QuasiJohnsonVertex V A) := by
  refine ⟨fun h ↦ (isPairedTwoCoverable_iff_card.mp h).1, fun hcard ↦ ?_⟩
  rcases (by omega :
      Fintype.card V ≤ 2 ∨ Fintype.card V = 3 ∨ 4 ≤ Fintype.card V) with hn2 | hn3 | hn4
  · have hle := card_quasiJohnsonVertex_le_three_of_card_le_two hn2 hA
    omega
  · have hA3 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 3 := fun a ha ↦ by
      have := hA a ha
      omega
    have hsub : A ⊆ ({1, 2, 3} : Finset ℕ) := fun a ha ↦ by
      obtain ⟨h1, h2⟩ := hA3 a ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hmem : A ∈ (({1, 2, 3} : Finset ℕ).powerset).erase ∅ :=
      Finset.mem_erase.mpr ⟨hA_ne.ne_empty, Finset.mem_powerset.mpr hsub⟩
    have henum : ∀ B ∈ (({1, 2, 3} : Finset ℕ).powerset).erase ∅,
        B = {1} ∨ B = {2} ∨ B = {3} ∨ B = {1, 2} ∨ B = {1, 3} ∨ B = {2, 3} ∨ B = {1, 2, 3} := by
      decide
    refine (isPairedTwoCoverable_quasiJohnsonGraph_of_card_eq_three_iff hn3 hA_ne hA3).mpr ?_
    rcases henum A hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hle := card_quasiJohnsonVertex_singleton_le_three_of_card_eq_three hn3 1
      omega
    · have hle := card_quasiJohnsonVertex_singleton_le_three_of_card_eq_three hn3 2
      omega
    · have hle := card_quasiJohnsonVertex_singleton_le_three_of_card_eq_three hn3 3
      omega
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · exact isPairedTwoCoverable_quasiJohnsonGraph hn4 hA_ne hA hcard

/-- Specialization to `Fin n`: for any nonempty `A ⊆ [1, n]`, `quasiJohnsonGraph (Fin n) A` is
paired 2-coverable if and only if `4 ≤ Fintype.card (QuasiJohnsonVertex (Fin n) A)`. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_iff
    {n : ℕ} {A : Finset ℕ} (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin n) A) ↔
      4 ≤ Fintype.card (QuasiJohnsonVertex (Fin n) A) :=
  isPairedTwoCoverable_quasiJohnsonGraph_iff hA_ne (by simpa using hA)

/-- Multi-level sufficiency without an explicit vertex-count assumption: whenever
`3 ≤ Fintype.card V`, `2 ≤ A.card`, and `A ⊆ [1, Fintype.card V]`, `quasiJohnsonGraph V A` is
paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_of_three_le_of_two_le_card
    {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hn : 3 ≤ Fintype.card V) (hA_card : 2 ≤ A.card)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V) :
    IsPairedTwoCoverable (quasiJohnsonGraph V A) := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hcard_erase : 1 ≤ (A.erase (Fintype.card V)).card := by
    have h := Finset.pred_card_le_card_erase (s := A) (a := Fintype.card V)
    omega
  obtain ⟨a₀, ha₀_erase⟩ := Finset.card_pos.mp hcard_erase
  obtain ⟨ha₀_ne, ha₀_A⟩ := Finset.mem_erase.mp ha₀_erase
  have ha₀_bounds := hA a₀ ha₀_A
  have hcard : 4 ≤ Fintype.card (QuasiJohnsonVertex V A) := by
    rw [card_quasiJohnsonVertex]
    have h_other : ∃ b₀ ∈ A, b₀ ≠ a₀ := by
      have hpos : 0 < (A.erase a₀).card := by
        rw [Finset.card_erase_of_mem ha₀_A]
        omega
      obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hpos
      exact ⟨b₀, (Finset.mem_erase.mp hb₀).2, (Finset.mem_erase.mp hb₀).1⟩
    obtain ⟨b₀, hb₀_A, hb₀_ne⟩ := h_other
    have hle1 : Fintype.card V ≤ (Fintype.card V).choose a₀ :=
      le_choose_of_pos_of_lt ha₀_bounds.1 (by omega)
    have hpos2 : 1 ≤ (Fintype.card V).choose b₀ := Nat.choose_pos (hA b₀ hb₀_A).2
    have hsum_pair : (Fintype.card V).choose a₀ + (Fintype.card V).choose b₀ ≤
        ∑ a ∈ A, (Fintype.card V).choose a := by
      have hsub : ({a₀, b₀} : Finset ℕ) ⊆ A := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha₀_A
        · exact (Finset.mem_singleton.mp hx') ▸ hb₀_A
      have hle : ∑ a ∈ ({a₀, b₀} : Finset ℕ), (Fintype.card V).choose a ≤
          ∑ a ∈ A, (Fintype.card V).choose a := Finset.sum_le_sum_of_subset hsub
      rwa [Finset.sum_pair hb₀_ne.symm] at hle
    omega
  exact (isPairedTwoCoverable_quasiJohnsonGraph_iff hA_ne hA).mpr hcard

/-- For every finite type `V` with `3 ≤ Fintype.card V`, the full positive-subset quasi-Johnson
graph `quasiJohnsonGraph V (Finset.Icc 1 (Fintype.card V))` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_Icc_one
    {V : Type*} [Fintype V] [DecidableEq V] (hn : 3 ≤ Fintype.card V) :
    IsPairedTwoCoverable (quasiJohnsonGraph V (Finset.Icc 1 (Fintype.card V))) := by
  refine isPairedTwoCoverable_quasiJohnsonGraph_of_three_le_of_two_le_card hn ?_ ?_
  · rw [Nat.card_Icc]
    omega
  · intro a ha
    exact Finset.mem_Icc.mp ha

/-- Specialization to `Fin n`: for `3 ≤ n`, `quasiJohnsonGraph (Fin n) (Finset.Icc 1 n)` is
paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_Icc_one {n : ℕ} (hn : 3 ≤ n) :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin n) (Finset.Icc 1 n)) := by
  have h_eq : Finset.Icc 1 n = Finset.Icc 1 (Fintype.card (Fin n)) := by rw [Fintype.card_fin]
  rw [h_eq]
  exact isPairedTwoCoverable_quasiJohnsonGraph_Icc_one (V := Fin n) (by simpa using hn)

/-- Concrete intended-domain witness with non-consecutive levels:
`quasiJohnsonGraph (Fin 5) {1, 2, 4}` (on 20 vertices) is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_five_one_two_four :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin 5) {1, 2, 4}) :=
  isPairedTwoCoverable_quasiJohnsonGraph_fin_of_lt (by decide) (by decide) (by decide)

/-- Concrete intended-domain witness including the top singleton level:
`quasiJohnsonGraph (Fin 4) {1, 2, 3, 4}` (on 15 vertices) is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_four_all :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin 4) {1, 2, 3, 4}) :=
  isPairedTwoCoverable_quasiJohnsonGraph_fin (by decide) (by decide) (by decide)
    (by rw [card_quasiJohnsonVertex]; decide)

/-- Concrete intended-domain witness with `n = 4` and a single sub-top level alongside the top
level: `quasiJohnsonGraph (Fin 4) {1, 4}` (on 5 vertices) is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_four_one_four :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin 4) {1, 4}) :=
  isPairedTwoCoverable_quasiJohnsonGraph_fin (by decide) (by decide) (by decide)
    (by rw [card_quasiJohnsonVertex]; decide)

/-- Concrete intended-domain witness with non-consecutive alternating levels on `Fin 6`:
`quasiJohnsonGraph (Fin 6) {1, 3, 5}` (on 32 vertices) is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_six_one_three_five :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin 6) {1, 3, 5}) :=
  isPairedTwoCoverable_quasiJohnsonGraph_fin_of_lt (by decide) (by decide) (by decide)

/-- Sharpness check for the vertex-count hypothesis `4 ≤ Fintype.card (QuasiJohnsonVertex V A)`:
`quasiJohnsonGraph (Fin 4) {4}` has `1` vertex and is not paired 2-coverable. -/
theorem not_isPairedTwoCoverable_quasiJohnsonGraph_fin_four_singleton_four :
    ¬ IsPairedTwoCoverable (quasiJohnsonGraph (Fin 4) {4}) := by
  intro h
  have hge : 4 ≤ Fintype.card (QuasiJohnsonVertex (Fin 4) {4}) :=
    (isPairedTwoCoverable_iff_card.mp h).1
  rw [card_quasiJohnsonVertex] at hge
  exact absurd hge (by decide)

end MainTheorems

end Papers.arxiv_2507_15463
