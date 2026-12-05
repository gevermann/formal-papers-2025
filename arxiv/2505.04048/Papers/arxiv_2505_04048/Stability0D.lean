module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Munch, Elena Xinyi Wang, Carola
   Wenk, "The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic
   Data", arXiv:2505.04048, https://arxiv.org/abs/2505.04048. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04048.Persistence0D

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 0-Dimensional Bottleneck Stability Theorem

This module proves the unconditional 0-dimensional Bottleneck Stability Theorem
(Cohen-Steiner–Edelsbrunner–Harer 2007, for `H₀`) under standard Lean axioms, via two-sided
box interleaving and linear-interpolation supremum bootstrapping:

- `dgm0Finite_bottleneckDist_le`: `d_B(Dgm_0^fin(G, f), Dgm_0^fin(G, g)) ≤ sup_v |f v - g v|`,
- `abs_minHeight_sub_le`: stability of the essential feature `(min f, ∞)`,
- `fullDgm0BottleneckDist_le`: full 0-dimensional bottleneck stability (with the essential class).
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph


/-- Closed `ε`-box count around a point `p ∈ ℝ²`. -/
private noncomputable def countClosedBall (L : List (ℝ × ℝ)) (p : ℝ × ℝ) (ε : ℝ) : ℕ :=
  let _ : DecidablePred (fun q : ℝ × ℝ => linfDist p q ≤ ε) := Classical.decPred _
  (L.filter (fun q => decide (linfDist p q ≤ ε))).length

private theorem countClosedBall_eq_length_filter (L : List (ℝ × ℝ)) (p : ℝ × ℝ) (ε : ℝ)
    [DecidablePred (fun q : ℝ × ℝ => linfDist p q ≤ ε)] :
    countClosedBall L p ε = (L.filter (fun q => decide (linfDist p q ≤ ε))).length := by
  unfold countClosedBall
  dsimp only
  congr 1
  exact List.filter_congr fun q _ => decide_eq_decide.mpr Iff.rfl

/-- Small-`ε` bottleneck stability from two-sided box interleaving. -/
private theorem listBottleneckDist_le_of_box_interleaving_small
    {X Y : List (ℝ × ℝ)} {ε : ℝ} (hε : 0 ≤ ε)
    (hY : ∀ q ∈ Y, q.1 < q.2)
    (hXY : ∀ {a₁ a₂ b₁ b₂ : ℝ}, a₁ ≤ a₂ → a₂ + ε ≤ b₁ - ε → b₁ ≤ b₂ →
      countBox X a₁ a₂ b₁ b₂ ≤ countBox Y (a₁ - ε) (a₂ + ε) (b₁ - ε) (b₂ + ε))
    (hYX : ∀ {a₁ a₂ b₁ b₂ : ℝ}, a₁ ≤ a₂ → a₂ + ε ≤ b₁ - ε → b₁ ≤ b₂ →
      countBox Y a₁ a₂ b₁ b₂ ≤ countBox X (a₁ - ε) (a₂ + ε) (b₁ - ε) (b₂ + ε))
    (hsep : ∀ p ∈ X, ∀ p' ∈ X, p ≠ p' → 4 * ε < linfDist p p')
    (hpers : ∀ p ∈ X, 4 * ε < p.2 - p.1) :
    listBottleneckDist X Y ≤ ε := by
  classical
  -- Helper: any closed box `[p₁ - r, p₁ + r] × [p₂ - r, p₂ + r]` equals `countBox L` on a
  -- slightly nudged half-open box `(p₁ - r - δ, p₁ + r] × (p₂ - r - δ, p₂ + r]`.
  have hclosed_eq_box : ∀ (L : List (ℝ × ℝ)) (p : ℝ × ℝ) (r : ℝ),
      ∃ δ > 0, ∀ δ' > 0, δ' ≤ δ →
        countClosedBall L p r = countBox L (p.1 - r - δ') (p.1 + r) (p.2 - r - δ') (p.2 + r) := by
    intro L p r
    let gaps : Finset ℝ :=
      (L.filter fun q => decide (r < linfDist p q)).toFinset.image (fun q => linfDist p q - r)
    let δ : ℝ := if h : gaps.Nonempty then (gaps.min' h) / 2 else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with h
      · obtain ⟨q, hq, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem gaps h)
        have hlt : r < linfDist p q :=
          of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hq)).2
        linarith
      · norm_num
    refine ⟨δ, hδ_pos, fun δ' hδ'_pos hδ'_le => ?_⟩
    rw [countClosedBall_eq_length_filter, countBox_eq_length_filter]
    congr 1
    refine List.filter_congr fun q hq => ?_
    by_cases hle : linfDist p q ≤ r
    · have h12 := linfDist_le_iff.mp hle
      have ha1 := abs_le.mp h12.1
      have ha2 := abs_le.mp h12.2
      have hcond : p.1 - r - δ' < q.1 ∧ q.1 ≤ p.1 + r ∧ p.2 - r - δ' < q.2 ∧ q.2 ≤ p.2 + r :=
        ⟨by linarith, by linarith, by linarith, by linarith⟩
      simp [hle, hcond]
    · push Not at hle
      have hmem : linfDist p q - r ∈ gaps :=
        Finset.mem_image_of_mem _ (List.mem_toFinset.mpr
          (List.mem_filter.mpr ⟨hq, decide_eq_true hle⟩))
      have hne : gaps.Nonempty := ⟨_, hmem⟩
      have hgap : δ' < linfDist p q - r := by
        have h1 : gaps.min' hne ≤ linfDist p q - r := Finset.min'_le _ _ hmem
        have h2 : δ = gaps.min' hne / 2 := by dsimp only [δ]; simp only [hne, ↓reduceDIte]
        linarith
      have hnot : ¬(p.1 - r - δ' < q.1 ∧ q.1 ≤ p.1 + r ∧ p.2 - r - δ' < q.2 ∧ q.2 ≤ p.2 + r) := by
        rintro ⟨h1, h2, h3, h4⟩
        have hlt' : linfDist p q < r + δ' :=
          linfDist_lt_iff.mpr ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
            abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        linarith
      simp [not_le.mpr hle, hnot]
  -- Step 1: For every `p ∈ X`, `X.count p = countClosedBall Y p ε`!
  have hcard_ball : ∀ p ∈ X, X.count p = countClosedBall Y p ε := by
    intro p hp
    have hp_pers : 4 * ε < p.2 - p.1 := hpers p hp
    -- Lower bound: `X.count p ≤ countClosedBall Y p ε`
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hclosed_eq_box X p 0
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hclosed_eq_box Y p ε
    let δ := min (min δ₁ δ₂) ((p.2 - p.1 - 4 * ε) / 4)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (by linarith)
    have hcount_eq_ball0 : X.count p = countClosedBall X p 0 := by
      rw [countClosedBall_eq_length_filter, List.count_eq_length_filter]
      congr 1
      refine List.filter_congr fun q _ => ?_
      have : linfDist p q ≤ 0 ↔ q = p := by
        constructor
        · intro h
          exact (linfDist_eq_zero_iff.mp (le_antisymm h (linfDist_nonneg p q))).symm
        · rintro rfl; simp [linfDist_self]
      by_cases hqp : q = p
      · subst hqp; simp [this]
      · simp [this, hqp]
    have hle1 : X.count p ≤ countClosedBall Y p ε := by
      rw [hcount_eq_ball0, hδ₁ δ hδ_pos ((min_le_left _ _).trans (min_le_left _ _)),
        hδ₂ δ hδ_pos ((min_le_left _ _).trans (min_le_right _ _))]
      have hsub : p.1 + 0 + ε ≤ p.2 - 0 - δ - ε := by
        have := min_le_right (min δ₁ δ₂) ((p.2 - p.1 - 4 * ε) / 4)
        linarith
      have hbox := hXY (a₁ := p.1 - 0 - δ) (a₂ := p.1 + 0) (b₁ := p.2 - 0 - δ) (b₂ := p.2 + 0)
        (by linarith) hsub (by linarith)
      have heq1 : p.1 - 0 - δ - ε = p.1 - ε - δ := by ring
      have heq2 : p.1 + 0 + ε = p.1 + ε := by ring
      have heq3 : p.2 - 0 - δ - ε = p.2 - ε - δ := by ring
      have heq4 : p.2 + 0 + ε = p.2 + ε := by ring
      rwa [heq1, heq2, heq3, heq4] at hbox
    -- Upper bound: `countClosedBall Y p ε ≤ countClosedBall X p (2 * ε) = X.count p`
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := hclosed_eq_box X p (2 * ε)
    let δ' := min (min δ₂ δ₃) ((p.2 - p.1 - 4 * ε) / 4)
    have hδ'_pos : 0 < δ' := lt_min (lt_min hδ₂_pos hδ₃_pos) (by linarith)
    have hball2_eq : countClosedBall X p (2 * ε) = X.count p := by
      rw [hcount_eq_ball0, countClosedBall_eq_length_filter, countClosedBall_eq_length_filter]
      congr 1
      refine List.filter_congr fun q hq => ?_
      by_cases hqp : p = q
      · subst hqp; simp [linfDist_self, hε]
      · have hgt : 4 * ε < linfDist p q := hsep p hp q hq hqp
        have h1 : ¬linfDist p q ≤ 2 * ε := by linarith
        have h2 : ¬linfDist p q ≤ 0 := by linarith
        simp [h1, h2]
    have hle2 : countClosedBall Y p ε ≤ X.count p := by
      rw [← hball2_eq, hδ₂ δ' hδ'_pos ((min_le_left _ _).trans (min_le_left _ _)),
        hδ₃ δ' hδ'_pos ((min_le_left _ _).trans (min_le_right _ _))]
      have hsub : p.1 + ε + ε ≤ p.2 - ε - δ' - ε := by
        have := min_le_right (min δ₂ δ₃) ((p.2 - p.1 - 4 * ε) / 4)
        linarith
      have hbox := hYX (a₁ := p.1 - ε - δ') (a₂ := p.1 + ε) (b₁ := p.2 - ε - δ') (b₂ := p.2 + ε)
        (by linarith) hsub (by linarith)
      have heq1 : p.1 - ε - δ' - ε = p.1 - 2 * ε - δ' := by ring
      have heq2 : p.1 + ε + ε = p.1 + 2 * ε := by ring
      have heq3 : p.2 - ε - δ' - ε = p.2 - 2 * ε - δ' := by ring
      have heq4 : p.2 + ε + ε = p.2 + 2 * ε := by ring
      rwa [heq1, heq2, heq3, heq4] at hbox
    exact le_antisymm hle1 hle2
  -- Step 2: Every `q ∈ Y` with `q.2 - q.1 > 2 * ε` lies in `B_ε(p)` for some `p ∈ X`.
  have hY_far_near_X : ∀ q ∈ Y, 2 * ε < q.2 - q.1 → ∃ p ∈ X, linfDist p q ≤ ε := by
    intro q hq hpers_q
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hclosed_eq_box Y q 0
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hclosed_eq_box X q ε
    let δ := min (min δ₁ δ₂) ((q.2 - q.1 - 2 * ε) / 4)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (by linarith)
    have hpos_Y : 1 ≤ countClosedBall Y q 0 := by
      unfold countClosedBall
      have hmem : q ∈ Y.filter (fun r => decide (linfDist q r ≤ 0)) :=
        List.mem_filter.mpr ⟨hq, decide_eq_true (by simp [linfDist_self])⟩
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
    have hle : countClosedBall Y q 0 ≤ countClosedBall X q ε := by
      rw [hδ₁ δ hδ_pos ((min_le_left _ _).trans (min_le_left _ _)),
        hδ₂ δ hδ_pos ((min_le_left _ _).trans (min_le_right _ _))]
      have hsub : q.1 + 0 + ε ≤ q.2 - 0 - δ - ε := by
        have := min_le_right (min δ₁ δ₂) ((q.2 - q.1 - 2 * ε) / 4)
        linarith
      have hbox := hYX (a₁ := q.1 - 0 - δ) (a₂ := q.1 + 0) (b₁ := q.2 - 0 - δ) (b₂ := q.2 + 0)
        (by linarith) hsub (by linarith)
      have heq1 : q.1 - 0 - δ - ε = q.1 - ε - δ := by ring
      have heq2 : q.1 + 0 + ε = q.1 + ε := by ring
      have heq3 : q.2 - 0 - δ - ε = q.2 - ε - δ := by ring
      have heq4 : q.2 + 0 + ε = q.2 + ε := by ring
      rwa [heq1, heq2, heq3, heq4] at hbox
    have hpos_X : 0 < countClosedBall X q ε := lt_of_lt_of_le (by omega) hle
    rw [countClosedBall_eq_length_filter] at hpos_X
    obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos hpos_X
    rw [List.mem_filter, decide_eq_true_eq] at hp
    exact ⟨p, hp.1, by rw [linfDist_comm]; exact hp.2⟩
  -- Step 3: Build the partial matching `η : Fin X.length ⇌ Fin Y.length` matching each fiber
  -- `I_p = {i | X[i] = p}` bijectively onto `J_p = {j | linfDist p Y[j] ≤ ε}`!
  let I : (ℝ × ℝ) → Finset (Fin X.length) := fun p => Finset.univ.filter fun i => X[i] = p
  let J : (ℝ × ℝ) → Finset (Fin Y.length) :=
    fun p => Finset.univ.filter fun j => linfDist p Y[j] ≤ ε
  have hI_card : ∀ p, (I p).card = X.count p := by
    intro p
    rw [List.count_eq_length_filter]
    have hbij : (I p).card =
        (List.finRange X.length |>.filter fun i => decide (X[i] = p)).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp [I]
    rw [hbij]
    have hmap : X = (List.finRange X.length).map fun i => X[i] := (List.map_getElem_finRange X).symm
    conv_rhs => rw [hmap, List.filter_map, List.length_map]
    congr 1
  have hJ_card : ∀ p, (J p).card = countClosedBall Y p ε := by
    intro p
    rw [countClosedBall_eq_length_filter]
    have hbij : (J p).card =
        (List.finRange Y.length |>.filter fun j => decide (linfDist p Y[j] ≤ ε)).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext j; simp [J]
    rw [hbij]
    have hmap : Y = (List.finRange Y.length).map fun j => Y[j] := (List.map_getElem_finRange Y).symm
    conv_rhs => rw [hmap, List.filter_map, List.length_map]
    rfl
  have hcard_eq : ∀ p ∈ X, (I p).card = (J p).card := fun p hp => by
    rw [hI_card, hJ_card]; exact hcard_ball p hp
  have hJ_disj : ∀ {p₁ p₂}, p₁ ∈ X → p₂ ∈ X → p₁ ≠ p₂ → Disjoint (J p₁) (J p₂) := by
    intro p₁ p₂ h1 h2 hne
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have d1 : linfDist p₁ Y[j] ≤ ε := (Finset.mem_filter.mp hj1).2
    have d2 : linfDist p₂ Y[j] ≤ ε := (Finset.mem_filter.mp hj2).2
    have htri : linfDist p₁ p₂ ≤ 2 * ε := by
      calc
        linfDist p₁ p₂ ≤ linfDist p₁ Y[j] + linfDist Y[j] p₂ := linfDist_triangle _ _ _
        _ = linfDist p₁ Y[j] + linfDist p₂ Y[j] := by rw [linfDist_comm Y[j] p₂]
        _ ≤ ε + ε := add_le_add d1 d2
        _ = 2 * ε := by ring
    linarith [hsep p₁ h1 p₂ h2 hne]
  -- Pick a bijection `e p : I p ≃ J p` for every `p ∈ X`.
  have hex_equiv : ∀ p : {p // p ∈ X}, Nonempty (I p.1 ≃ J p.1) := fun p =>
    ⟨Fintype.equivOfCardEq (by simp [hcard_eq p.1 p.2])⟩
  let e : ∀ p : {p // p ∈ X}, I p.1 ≃ J p.1 := fun p => (hex_equiv p).some
  have he_congr : ∀ {p q : {p // p ∈ X}} (hpq : p = q) (a : I p.1) (b : I q.1),
      a.1 = b.1 → (e p a).1 = (e q b).1 := by
    rintro p _ rfl a b hab
    exact congrArg (fun x => (e p x).1) (Subtype.ext hab)
  let f_match : Fin X.length → Option (Fin Y.length) := fun i =>
    some (e ⟨X[i], List.getElem_mem i.2⟩ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
  have hf_inj : ∀ {i₁ i₂ j}, f_match i₁ = some j → f_match i₂ = some j → i₁ = i₂ := by
    intro i₁ i₂ j h1 h2
    have hj1 := Option.some.inj h1
    have hj2 := Option.some.inj h2
    have hj_mem1 : j ∈ J X[i₁] := hj1 ▸ (e ⟨X[i₁], List.getElem_mem i₁.2⟩ _).2
    have hj_mem2 : j ∈ J X[i₂] := hj2 ▸ (e ⟨X[i₂], List.getElem_mem i₂.2⟩ _).2
    have hp_eq : X[i₁] = X[i₂] := by
      by_contra hne
      exact Finset.disjoint_left.mp (hJ_disj (List.getElem_mem i₁.2) (List.getElem_mem i₂.2) hne)
        hj_mem1 hj_mem2
    have hsub : (⟨X[i₁], List.getElem_mem i₁.2⟩ : {p // p ∈ X}) =
        ⟨X[i₂], List.getElem_mem i₂.2⟩ := Subtype.ext hp_eq
    have heq : (e ⟨X[i₁], List.getElem_mem i₁.2⟩
        ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 =
        (e ⟨X[i₁], List.getElem_mem i₁.2⟩
        ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_eq.symm⟩⟩).1 := by
      rw [hj1, ← hj2]
      exact (he_congr hsub _ _ rfl).symm
    have heq' := (e ⟨X[i₁], List.getElem_mem i₁.2⟩).injective (Subtype.ext heq)
    exact congrArg Subtype.val heq'
  rw [listBottleneckDist_le_iff]
  refine ⟨⟨f_match, hf_inj⟩, PartialMatching.hasCostLe_of hε ?_ ?_ ?_⟩
  · intro i j hij
    have hj := Option.some.inj hij
    have hj_mem : j ∈ J X[i] := hj ▸ (e ⟨X[i], List.getElem_mem i.2⟩ _).2
    exact (Finset.mem_filter.mp hj_mem).2
  · intro i hi; cases hi
  · intro j hj
    -- If `Y[j]` had persistence `> 2 * ε`, it would lie in `J p` for some `p ∈ X`, hence match.
    have hle2 : Y[j].2 - Y[j].1 ≤ 2 * ε := by
      by_contra hgt
      push Not at hgt
      obtain ⟨p, hpX, hdist⟩ := hY_far_near_X Y[j] (List.getElem_mem j.2) hgt
      let j_in : J p := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩⟩
      let i_in : I p := (e ⟨p, hpX⟩).symm j_in
      have hi_eq : X[i_in.1] = p := (Finset.mem_filter.mp i_in.2).2
      have hfm : f_match i_in.1 = some j := by
        dsimp only [f_match]
        congr 1
        have hsub : (⟨X[i_in.1], List.getElem_mem i_in.1.2⟩ : {p // p ∈ X}) = ⟨p, hpX⟩ :=
          Subtype.ext hi_eq
        rw [he_congr hsub _ i_in rfl]
        simp [i_in, j_in]
      exact hj i_in.1 hfm
    have hlt := hY Y[j] (List.getElem_mem j.2)
    rw [diagDist_of_le (le_of_lt hlt)]
    linarith

/-- **0-Dimensional Bottleneck Stability Theorem** (Cohen-Steiner–Edelsbrunner–Harer 2007, for
`H₀`): for any finite graph `G` and vertex functions `f, g : V → ℝ`,
`d_B(Dgm_0^fin(G, f), Dgm_0^fin(G, g)) ≤ sup_{v ∈ V} |f v - g v|`. -/
theorem dgm0Finite_bottleneckDist_le {V : Type*} [Finite V] (G : SimpleGraph V)
    {f g : V → ℝ} {M : ℝ} (hM : 0 ≤ M) (hfg : ∀ v, |f v - g v| ≤ M) :
    listBottleneckDist (dgm0Finite G f) (dgm0Finite G g) ≤ M := by
  classical
  by_cases hM0 : M = 0
  · subst hM0
    have heq : f = g := funext fun v => by
      have := hfg v
      have h0 : |f v - g v| = 0 := le_antisymm this (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    rw [heq, listBottleneckDist_self]
  have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  -- Linear interpolation `f_t = (1 - t) • f + t • g` for `t ∈ [0, 1]`.
  let ft : ℝ → V → ℝ := fun t v => (1 - t) * f v + t * g v
  have hft_lip : ∀ s t v, |ft s v - ft t v| ≤ |s - t| * M := by
    intro s t v
    have heq : ft s v - ft t v = (s - t) * (g v - f v) := by dsimp [ft]; ring
    rw [heq, abs_mul, abs_sub_comm (g v) (f v)]
    exact mul_le_mul_of_nonneg_left (hfg v) (abs_nonneg _)
  -- At every `t ∈ [0, 1]`, there exists `δ > 0` such that `|s - t| ≤ δ` implies
  -- `listBottleneckDist (dgm0Finite G (ft t)) (dgm0Finite G (ft s)) ≤ |s - t| * M`.
  have hlocal : ∀ t : ℝ, ∃ δ > 0, ∀ s : ℝ, |s - t| ≤ δ →
      listBottleneckDist (dgm0Finite G (ft t)) (dgm0Finite G (ft s)) ≤ |s - t| * M := by
    intro t
    let X := dgm0Finite G (ft t)
    -- Minimum separation & persistence in `X`.
    let seps : Finset ℝ :=
      ((X.product X).filter fun pq => decide (pq.1 ≠ pq.2)).toFinset.image
        (fun pq => linfDist pq.1 pq.2) ∪
      X.toFinset.image (fun p => p.2 - p.1)
    let gap : ℝ := if h : seps.Nonempty then seps.min' h else 1
    have hgap_pos : 0 < gap := by
      dsimp only [gap]
      split_ifs with h
      · have hm := Finset.min'_mem seps h
        rw [Finset.mem_union] at hm
        rcases hm with hm1 | hm2
        · obtain ⟨pq, hpq, heq⟩ := Finset.mem_image.mp hm1
          rw [← heq]
          have hne : pq.1 ≠ pq.2 :=
            of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hpq)).2
          exact lt_of_le_of_ne (linfDist_nonneg _ _)
            (fun h0 => hne (linfDist_eq_zero_iff.mp h0.symm))
        · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hm2
          rw [← heq]
          exact sub_pos.mpr (dgm0Finite_lt G (ft t) (List.mem_toFinset.mp hp))
      · norm_num
    refine ⟨gap / (5 * M), by positivity, fun s hs => ?_⟩
    let ε := |s - t| * M
    have hε_nn : 0 ≤ ε := mul_nonneg (abs_nonneg _) hM
    have h4ε : 4 * ε < gap := by
      have : |s - t| * M ≤ gap / (5 * M) * M := mul_le_mul_of_nonneg_right hs hM
      have hdiv : gap / (5 * M) * M = gap / 5 := by field_simp
      linarith
    have hbox_XY : ∀ {a₁ a₂ b₁ b₂ : ℝ}, a₁ ≤ a₂ → a₂ + ε ≤ b₁ - ε → b₁ ≤ b₂ →
        countBox (dgm0Finite G (ft t)) a₁ a₂ b₁ b₂ ≤
        countBox (dgm0Finite G (ft s)) (a₁ - ε) (a₂ + ε) (b₁ - ε) (b₂ + ε) := by
      intro a₁ a₂ b₁ b₂ ha hab hb
      have h1 := boxMult0_eq_countBox_dgm0Finite G (ft t) ha (by linarith) hb
      have h2 := boxMult0_eq_countBox_dgm0Finite G (ft s)
        (a₁ := a₁ - ε) (a₂ := a₂ + ε) (b₁ := b₁ - ε) (b₂ := b₂ + ε)
        (by linarith) hab (by linarith)
      have h3 := boxMult0_le_of_interleaved G hε_nn
        (fun v => by rw [abs_sub_comm]; exact hft_lip s t v) ha hab hb
      have hint : (countBox (dgm0Finite G (ft t)) a₁ a₂ b₁ b₂ : ℤ) ≤
          (countBox (dgm0Finite G (ft s)) (a₁ - ε) (a₂ + ε) (b₁ - ε) (b₂ + ε) : ℤ) := by
        rw [← h1, ← h2]; exact h3
      exact Int.ofNat_le.mp hint
    have hbox_YX : ∀ {a₁ a₂ b₁ b₂ : ℝ}, a₁ ≤ a₂ → a₂ + ε ≤ b₁ - ε → b₁ ≤ b₂ →
        countBox (dgm0Finite G (ft s)) a₁ a₂ b₁ b₂ ≤
        countBox (dgm0Finite G (ft t)) (a₁ - ε) (a₂ + ε) (b₁ - ε) (b₂ + ε) := by
      intro a₁ a₂ b₁ b₂ ha hab hb
      have h1 := boxMult0_eq_countBox_dgm0Finite G (ft s) ha (by linarith) hb
      have h2 := boxMult0_eq_countBox_dgm0Finite G (ft t)
        (a₁ := a₁ - ε) (a₂ := a₂ + ε) (b₁ := b₁ - ε) (b₂ := b₂ + ε)
        (by linarith) hab (by linarith)
      have h3 := boxMult0_le_of_interleaved G hε_nn (fun v => hft_lip s t v) ha hab hb
      have hint : (countBox (dgm0Finite G (ft s)) a₁ a₂ b₁ b₂ : ℤ) ≤
          (countBox (dgm0Finite G (ft t)) (a₁ - ε) (a₂ + ε) (b₁ - ε) (b₂ + ε) : ℤ) := by
        rw [← h1, ← h2]; exact h3
      exact Int.ofNat_le.mp hint
    refine listBottleneckDist_le_of_box_interleaving_small hε_nn
      (fun _ hq => dgm0Finite_lt G (ft s) hq)
      hbox_XY hbox_YX ?_ ?_
    · intro p hp p' hp' hne
      have hmem : linfDist p p' ∈ seps :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr
          (List.mem_filter.mpr ⟨List.mem_product.mpr ⟨hp, hp'⟩, decide_eq_true hne⟩)))
      have hne_s : seps.Nonempty := ⟨_, hmem⟩
      have hle_g : gap ≤ linfDist p p' := by
        dsimp only [gap]; simp only [hne_s, ↓reduceDIte]; exact Finset.min'_le _ _ hmem
      linarith
    · intro p hp
      have hmem : p.2 - p.1 ∈ seps :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp))
      have hne_s : seps.Nonempty := ⟨_, hmem⟩
      have hle_g : gap ≤ p.2 - p.1 := by
        dsimp only [gap]; simp only [hne_s, ↓reduceDIte]; exact Finset.min'_le _ _ hmem
      linarith
  -- Supremum bootstrap on `S = {t ∈ [0, 1] | d_B(Dgm(f_0), Dgm(f_t)) ≤ t * M}`!
  let S : Set ℝ :=
    {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ listBottleneckDist (dgm0Finite G (ft 0)) (dgm0Finite G (ft t)) ≤ t * M}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one, by simp [listBottleneckDist_self]⟩
  have hSbdd : BddAbove S := ⟨1, fun _ h => h.2.1⟩
  let T : ℝ := sSup S
  have hT0 : 0 ≤ T := le_csSup hSbdd h0S
  have hT1 : T ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ h => h.2.1
  obtain ⟨δ, hδ_pos, hδ⟩ := hlocal T
  -- First show `T ∈ S`.
  have hTS : T ∈ S := by
    refine ⟨hT0, hT1, ?_⟩
    have hex : ∃ s ∈ S, T - δ < s := exists_lt_of_lt_csSup ⟨0, h0S⟩ (by linarith)
    obtain ⟨s, hsS, hs_gt⟩ := hex
    have hs_le : s ≤ T := le_csSup hSbdd hsS
    have hstep := hδ s (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_nonpos (sub_nonpos.mpr hs_le), neg_sub] at hstep
    calc
      listBottleneckDist (dgm0Finite G (ft 0)) (dgm0Finite G (ft T))
        ≤ listBottleneckDist (dgm0Finite G (ft 0)) (dgm0Finite G (ft s)) +
          listBottleneckDist (dgm0Finite G (ft s)) (dgm0Finite G (ft T)) :=
        listBottleneckDist_triangle _ _ _
      _ = listBottleneckDist (dgm0Finite G (ft 0)) (dgm0Finite G (ft s)) +
          listBottleneckDist (dgm0Finite G (ft T)) (dgm0Finite G (ft s)) := by
        rw [listBottleneckDist_symm (dgm0Finite G (ft s))]
      _ ≤ s * M + (T - s) * M := add_le_add hsS.2.2 hstep
      _ = T * M := by ring
  -- Now `T = 1`, else we could advance past `T` by `min (1 - T) δ`.
  have hT_eq : T = 1 := by
    by_contra hne
    have hlt : T < 1 := lt_of_le_of_ne hT1 hne
    let u := min 1 (T + δ)
    have hu_gt : T < u := lt_min hlt (by linarith)
    have hu_le : u ≤ 1 := min_le_left _ _
    have hstep := hδ u (abs_le.mpr ⟨by linarith, by linarith [min_le_right 1 (T + δ)]⟩)
    rw [abs_of_pos (sub_pos.mpr hu_gt)] at hstep
    have huS : u ∈ S := by
      refine ⟨by linarith, hu_le, ?_⟩
      calc
        listBottleneckDist (dgm0Finite G (ft 0)) (dgm0Finite G (ft u))
          ≤ listBottleneckDist (dgm0Finite G (ft 0)) (dgm0Finite G (ft T)) +
            listBottleneckDist (dgm0Finite G (ft T)) (dgm0Finite G (ft u)) :=
          listBottleneckDist_triangle _ _ _
        _ ≤ T * M + (u - T) * M := add_le_add hTS.2.2 hstep
        _ = u * M := by ring
    exact not_lt_of_ge (le_csSup hSbdd huS) hu_gt
  have h0eq : ft 0 = f := funext fun v => by simp [ft]
  have h1eq : ft 1 = g := funext fun v => by simp [ft]
  have hres := hTS.2.2
  rw [hT_eq, one_mul, h0eq, h1eq] at hres
  exact hres

/-- The minimum vertex height `min_{v ∈ V} f v` (birth time of the unique essential 0-dimensional
class on a finite nonempty connected graph). -/
noncomputable def minHeight {V : Type*} [Finite V] [Nonempty V] (f : V → ℝ) : ℝ :=
  let _ := Fintype.ofFinite V
  (Finset.univ.image f).min' (Finset.univ_nonempty.image f)

/-- Stability of the essential (infinite) 0-dimensional feature's birth time:
`|minHeight f - minHeight g| ≤ M` whenever `∀ v, |f v - g v| ≤ M`. -/
theorem abs_minHeight_sub_le {V : Type*} [Finite V] [Nonempty V]
    {f g : V → ℝ} {M : ℝ} (hfg : ∀ v, |f v - g v| ≤ M) :
    |minHeight f - minHeight g| ≤ M := by
  classical
  let _ := Fintype.ofFinite V
  have hle : ∀ (a b : V → ℝ), (∀ v, |a v - b v| ≤ M) → minHeight a - minHeight b ≤ M := by
    intro a b hab
    unfold minHeight
    dsimp only
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image b)
      (Finset.univ_nonempty.image b))
    have ha_le : (Finset.univ.image a).min' (Finset.univ_nonempty.image a) ≤ a v :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem a (Finset.mem_univ v))
    have hdiff : a v - b v ≤ M := (abs_le.mp (hab v)).2
    have hbv : b v = (Finset.univ.image b).min' (Finset.univ_nonempty.image b) := hv
    linarith
  exact abs_le.mpr ⟨by linarith [hle g f fun v => by rw [abs_sub_comm]; exact hfg v],
    hle f g hfg⟩

/-- `minHeight f` is at most `f v` for every vertex `v`. -/
theorem minHeight_le {V : Type*} [Finite V] [Nonempty V] (f : V → ℝ) (v : V) :
    minHeight f ≤ f v := by
  classical
  let _ := Fintype.ofFinite V
  unfold minHeight
  dsimp only
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ v))

/-- `minHeight f` is attained at some vertex `v : V`. -/
theorem exists_minHeight_eq {V : Type*} [Finite V] [Nonempty V] (f : V → ℝ) :
    ∃ v : V, f v = minHeight f := by
  classical
  let _ := Fintype.ofFinite V
  unfold minHeight
  dsimp only
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image f)
    (Finset.univ_nonempty.image f))
  exact ⟨v, hv⟩

/-- `minHeight` is invariant under bijections compatible with the filter functions. -/
theorem minHeight_congr_equiv {V₁ V₂ : Type*} [Finite V₁] [Nonempty V₁] [Finite V₂] [Nonempty V₂]
    (e : V₁ ≃ V₂) {f₁ : V₁ → ℝ} {f₂ : V₂ → ℝ} (hf : ∀ v, f₂ (e v) = f₁ v) :
    minHeight f₁ = minHeight f₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v₂, hv₂⟩ := exists_minHeight_eq f₂
    rw [← hv₂, ← e.apply_symm_apply v₂, hf]
    exact minHeight_le f₁ (e.symm v₂)
  · obtain ⟨v₁, hv₁⟩ := exists_minHeight_eq f₁
    rw [← hv₁, ← hf v₁]
    exact minHeight_le f₂ (e v₁)

/-- `dgm0Finite` bottleneck distance vanishes under graph isomorphism compatible with filter
functions. -/
theorem dgm0Finite_bottleneckDist_congr_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {f₁ : V₁ → ℝ} {f₂ : V₂ → ℝ} (hf : ∀ v, f₂ (e v) = f₁ v) :
    listBottleneckDist (dgm0Finite G₁ f₁) (dgm0Finite G₂ f₂) = 0 := by
  refine le_antisymm ?_ (listBottleneckDist_nonneg _ _)
  refine listBottleneckDist_le_of_box_interleaving_small le_rfl
    (fun _ hq => dgm0Finite_lt G₂ f₂ hq) ?_ ?_ ?_ ?_
  · intro a₁ a₂ b₁ b₂ ha hab hb
    simp only [sub_zero, add_zero] at hab ⊢
    have h1 := boxMult0_eq_countBox_dgm0Finite G₁ f₁ ha hab hb
    have h2 := boxMult0_eq_countBox_dgm0Finite G₂ f₂ ha hab hb
    have h3 := boxMult0_congr_iso e hf ha hab hb
    omega
  · intro a₁ a₂ b₁ b₂ ha hab hb
    simp only [sub_zero, add_zero] at hab ⊢
    have h1 := boxMult0_eq_countBox_dgm0Finite G₁ f₁ ha hab hb
    have h2 := boxMult0_eq_countBox_dgm0Finite G₂ f₂ ha hab hb
    have h3 := boxMult0_congr_iso e hf ha hab hb
    omega
  · intro p _ p' _ hne
    rw [mul_zero]
    exact lt_of_le_of_ne (linfDist_nonneg p p') (fun h => hne (linfDist_eq_zero_iff.mp h.symm))
  · intro p hp
    rw [mul_zero]
    linarith [dgm0Finite_lt G₁ f₁ hp]

/-- Bottleneck stability across isomorphic filtered graphs `e : G₁ ≃g G₂`. -/
theorem dgm0Finite_bottleneckDist_le_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {f₁ : V₁ → ℝ} {f₂ : V₂ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hfg : ∀ v, |f₁ v - f₂ (e v)| ≤ M) :
    listBottleneckDist (dgm0Finite G₁ f₁) (dgm0Finite G₂ f₂) ≤ M := by
  calc
    listBottleneckDist (dgm0Finite G₁ f₁) (dgm0Finite G₂ f₂)
      ≤ listBottleneckDist (dgm0Finite G₁ f₁) (dgm0Finite G₁ (f₂ ∘ e)) +
        listBottleneckDist (dgm0Finite G₁ (f₂ ∘ e)) (dgm0Finite G₂ f₂) :=
      listBottleneckDist_triangle _ _ _
    _ = listBottleneckDist (dgm0Finite G₁ f₁) (dgm0Finite G₁ (f₂ ∘ e)) := by
      rw [dgm0Finite_bottleneckDist_congr_iso e (f₁ := f₂ ∘ e) (fun _ => rfl), add_zero]
    _ ≤ M := dgm0Finite_bottleneckDist_le G₁ hM hfg

/-- Full 0-dimensional bottleneck distance between two finite nonempty connected filtered graphs,
combining the finite persistence points and the unique essential feature `(minHeight, ∞)`. -/
noncomputable def fullDgm0BottleneckDist {V₁ V₂ : Type*} [Finite V₁] [Nonempty V₁]
    [Finite V₂] [Nonempty V₂] (G₁ : SimpleGraph V₁) (f₁ : V₁ → ℝ)
    (G₂ : SimpleGraph V₂) (f₂ : V₂ → ℝ) : ℝ :=
  max (listBottleneckDist (dgm0Finite G₁ f₁) (dgm0Finite G₂ f₂))
    |minHeight f₁ - minHeight f₂|

theorem fullDgm0BottleneckDist_nonneg {V₁ V₂ : Type*} [Finite V₁] [Nonempty V₁]
    [Finite V₂] [Nonempty V₂] (G₁ : SimpleGraph V₁) (f₁ : V₁ → ℝ)
    (G₂ : SimpleGraph V₂) (f₂ : V₂ → ℝ) :
    0 ≤ fullDgm0BottleneckDist G₁ f₁ G₂ f₂ :=
  le_max_of_le_left (listBottleneckDist_nonneg _ _)

theorem fullDgm0BottleneckDist_symm {V₁ V₂ : Type*} [Finite V₁] [Nonempty V₁]
    [Finite V₂] [Nonempty V₂] (G₁ : SimpleGraph V₁) (f₁ : V₁ → ℝ)
    (G₂ : SimpleGraph V₂) (f₂ : V₂ → ℝ) :
    fullDgm0BottleneckDist G₁ f₁ G₂ f₂ = fullDgm0BottleneckDist G₂ f₂ G₁ f₁ := by
  unfold fullDgm0BottleneckDist
  rw [listBottleneckDist_symm, abs_sub_comm]

theorem fullDgm0BottleneckDist_triangle {V₁ V₂ V₃ : Type*} [Finite V₁] [Nonempty V₁]
    [Finite V₂] [Nonempty V₂] [Finite V₃] [Nonempty V₃]
    (G₁ : SimpleGraph V₁) (f₁ : V₁ → ℝ) (G₂ : SimpleGraph V₂) (f₂ : V₂ → ℝ)
    (G₃ : SimpleGraph V₃) (f₃ : V₃ → ℝ) :
    fullDgm0BottleneckDist G₁ f₁ G₃ f₃ ≤
      fullDgm0BottleneckDist G₁ f₁ G₂ f₂ + fullDgm0BottleneckDist G₂ f₂ G₃ f₃ := by
  unfold fullDgm0BottleneckDist
  refine max_le ?_ ?_
  · exact (listBottleneckDist_triangle _ (dgm0Finite G₂ f₂) _).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (abs_sub_le (minHeight f₁) (minHeight f₂) (minHeight f₃)).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Full 0-dimensional bottleneck stability (including the essential feature). -/
theorem fullDgm0BottleneckDist_le {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    {f g : V → ℝ} {M : ℝ} (hM : 0 ≤ M) (hfg : ∀ v, |f v - g v| ≤ M) :
    fullDgm0BottleneckDist G f G g ≤ M :=
  max_le (dgm0Finite_bottleneckDist_le G hM hfg) (abs_minHeight_sub_le hfg)

/-- Full 0-dimensional bottleneck stability across isomorphic filtered graphs `e : G₁ ≃g G₂`. -/
theorem fullDgm0BottleneckDist_le_iso {V₁ V₂ : Type*} [Finite V₁] [Nonempty V₁]
    [Finite V₂] [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {f₁ : V₁ → ℝ} {f₂ : V₂ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hfg : ∀ v, |f₁ v - f₂ (e v)| ≤ M) :
    fullDgm0BottleneckDist G₁ f₁ G₂ f₂ ≤ M := by
  unfold fullDgm0BottleneckDist
  refine max_le (dgm0Finite_bottleneckDist_le_iso e hM hfg) ?_
  rw [← minHeight_congr_equiv e.toEquiv (f₁ := f₂ ∘ e) (fun _ => rfl)]
  exact abs_minHeight_sub_le hfg

end Papers.arxiv_2505_04048
