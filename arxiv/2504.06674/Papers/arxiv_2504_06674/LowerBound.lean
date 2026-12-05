module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Shen, "The row left rank of a
   quaternion unit gain graph in terms of maximum degree", arXiv:2504.06674,
   https://arxiv.org/abs/2504.06674. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_06674/README.md.
-/

public import Papers.arxiv_2504_06674.FullRankSubgraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# General Lower Bound on Row Left Rank and Extremal Characterization

Formalization of Section 3 of Yong Lu and Qi Shen, *"The row left rank of a quaternion unit gain
graph in terms of maximum degree"* (`arXiv:2504.06674`):

- `Papers.arxiv_2504_06674.lemma_3_1`: characterization of rank-`2` quaternion unit gain
  complete bipartite graphs `K_{a,b}^φ` (`2 ≤ a`, `2 ≤ b`) via Type 1 `4`-cycles (`le:3.1`).
- `Papers.arxiv_2504_06674.theorem_3_2`: for any quaternion unit gain graph `Φ` on `n` vertices
  with no isolated vertices and maximum degree `Δ`, `(r(Φ) : ℚ) ≥ n / Δ` (equivalently
  `n ≤ Φ.rowLeftRank * Δ`) (`th:3.2`).
- `Papers.arxiv_2504_06674.theorem_3_3`: equality `r(Φ) = n / Δ` holds if and only if every
  connected component of `Φ` is isomorphic to a `K_{Δ,Δ}^φ` in which every `4`-cycle (if `Δ ≥ 2`)
  is of Type 1 (`th:3.3`).
-/

@[expose] public section

namespace Papers.arxiv_2504_06674

open scoped Matrix Quaternion

section CompleteBipartiteRank

/-- **Lemma 3.1 (`le:3.1`)**: Let `Φ` be a quaternion unit gain complete bipartite graph
`K_{a,b}^φ` on `Fin a ⊕ Fin b` with `2 ≤ a` and `2 ≤ b`. Then `r(Φ) = 2` if and only if every
`4`-cycle in `Φ` is of Type 1. -/
theorem lemma_3_1 {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (Φ : QuatUnitGainGraph (Fin a ⊕ Fin b))
    (hgraph : Φ.graph = completeBipartiteGraph (Fin a) (Fin b)) :
    Φ.rowLeftRank = 2 ↔ Φ.AllFourCyclesType1 := by
  classical
  have hadj_lr : ∀ (u : Fin a) (v : Fin b), Φ.graph.Adj (Sum.inl u) (Sum.inr v) := fun u v ↦ by
    rw [hgraph]; simp
  have hadj_rl : ∀ (v : Fin b) (u : Fin a), Φ.graph.Adj (Sum.inr v) (Sum.inl u) := fun v u ↦ by
    rw [hgraph]; simp
  let A₁ : Matrix (Fin a) (Fin b) ℍ :=
    Matrix.of fun u v ↦ Φ.gain (Sum.inl u) (Sum.inr v)
  have hA₁_conj : A₁ᴴ = Matrix.of fun v u ↦ Φ.gain (Sum.inr v) (Sum.inl u) := by
    refine Matrix.ext fun v u ↦ ?_
    simp only [A₁, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact (Φ.gain_symm (hadj_lr u v)).symm
  have hblocks : Φ.adjMatrix = Matrix.fromBlocks (0 : Matrix (Fin a) (Fin a) ℍ) A₁ A₁ᴴ 0 := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with u | v <;> rcases j with u' | v'
    · have hna : ¬ Φ.graph.Adj (Sum.inl u) (Sum.inl u') := by rw [hgraph]; simp
      simp [Φ.gain_nonadj hna]
    · simp [A₁]
    · rw [hA₁_conj]; simp
    · have hna : ¬ Φ.graph.Adj (Sum.inr v) (Sum.inr v') := by rw [hgraph]; simp
      simp [Φ.gain_nonadj hna]
  have hrank_split : Φ.rowLeftRank = 2 * A₁.divRingRank := by
    rw [QuatUnitGainGraph.rowLeftRank_def, hblocks, Matrix.divRingRank_fromBlocks_antiDiag,
      Matrix.divRingRank_conjTranspose, two_mul]
  have hrank_iff_one : Φ.rowLeftRank = 2 ↔ A₁.divRingRank = 1 := by omega
  rw [hrank_iff_one]
  let u₀ : Fin a := ⟨0, by omega⟩
  let v₀ : Fin b := ⟨0, by omega⟩
  have hrow0_ne : A₁.row u₀ ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 v₀
    exact Φ.gain_ne_zero (hadj_lr u₀ v₀) h
  constructor
  · intro hA₁_rank u₁ v₁ u₂ v₂ _ _ h₁ h₂ h₃ h₄
    have hleft_row : Module.finrank ℍ A₁.leftRowSpace = 1 := by
      rw [← Matrix.divRingRank_eq_finrank_leftRowSpace, hA₁_rank]
    have hsp0 : Submodule.span ℍ {A₁.row u₀} = A₁.leftRowSpace := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le, Set.singleton_subset_iff]; exact A₁.row_mem_leftRowSpace u₀
      · rw [finrank_span_singleton hrow0_ne, hleft_row]
    have hrow_scale : ∀ u : Fin a, ∃ k : ℍ, A₁.row u = k • A₁.row u₀ := fun u ↦ by
      have hmem : A₁.row u ∈ Submodule.span ℍ {A₁.row u₀} := hsp0 ▸ A₁.row_mem_leftRowSpace u
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem
      exact ⟨k, hk.symm⟩
    -- Express the gains along `(u₁, v₁, u₂, v₂)` using the left-row scaling on `Fin a`.
    have hadj_all : ∀ x y : Fin a ⊕ Fin b, Φ.graph.Adj x y →
        (∃ a' : Fin a, ∃ b' : Fin b, x = Sum.inl a' ∧ y = Sum.inr b') ∨
        (∃ b' : Fin b, ∃ a' : Fin a, x = Sum.inr b' ∧ y = Sum.inl a') := by
      intro x y hxy
      rw [hgraph] at hxy
      cases x with
      | inl a' =>
        cases y with
        | inl a'' => simp at hxy
        | inr b'' => exact Or.inl ⟨a', b'', rfl, rfl⟩
      | inr b' =>
        cases y with
        | inl a'' => exact Or.inr ⟨b', a'', rfl, rfl⟩
        | inr b'' => simp at hxy
    have hfour_calc : ∀ (a₁ a₂ : Fin a) (b₁ b₂ : Fin b),
        Φ.fourCycleGain (Sum.inl a₁) (Sum.inr b₁) (Sum.inl a₂) (Sum.inr b₂) = 1 := by
      intro a₁ a₂ b₁ b₂
      obtain ⟨k₁, hk₁⟩ := hrow_scale a₁
      obtain ⟨k₂, hk₂⟩ := hrow_scale a₂
      have ha₁b₁ : Φ.gain (Sum.inl a₁) (Sum.inr b₁) = k₁ * A₁ u₀ b₁ := by
        simpa [A₁] using congrFun hk₁ b₁
      have ha₁b₂ : Φ.gain (Sum.inl a₁) (Sum.inr b₂) = k₁ * A₁ u₀ b₂ := by
        simpa [A₁] using congrFun hk₁ b₂
      have ha₂b₁ : Φ.gain (Sum.inl a₂) (Sum.inr b₁) = k₂ * A₁ u₀ b₁ := by
        simpa [A₁] using congrFun hk₂ b₁
      have ha₂b₂ : Φ.gain (Sum.inl a₂) (Sum.inr b₂) = k₂ * A₁ u₀ b₂ := by
        simpa [A₁] using congrFun hk₂ b₂
      have hne_u₀b₁ : A₁ u₀ b₁ ≠ 0 := Φ.gain_ne_zero (hadj_lr u₀ b₁)
      have hne_u₀b₂ : A₁ u₀ b₂ ≠ 0 := Φ.gain_ne_zero (hadj_lr u₀ b₂)
      have hk₁_ne0 : k₁ ≠ 0 := fun h ↦ by
        rw [h, zero_mul] at ha₁b₁; exact Φ.gain_ne_zero (hadj_lr a₁ b₁) ha₁b₁
      have hk₂_ne0 : k₂ ≠ 0 := fun h ↦ by
        rw [h, zero_mul] at ha₂b₁; exact Φ.gain_ne_zero (hadj_lr a₂ b₁) ha₂b₁
      rw [QuatUnitGainGraph.fourCycleGain_def]
      rw [Φ.gain_symm_eq_inv (hadj_lr a₂ b₁), Φ.gain_symm_eq_inv (hadj_lr a₁ b₂),
        ha₁b₁, ha₂b₁, ha₂b₂, ha₁b₂, mul_inv_rev, mul_inv_rev]
      calc
        k₁ * A₁ u₀ b₁ * ((A₁ u₀ b₁)⁻¹ * k₂⁻¹) * (k₂ * A₁ u₀ b₂) * ((A₁ u₀ b₂)⁻¹ * k₁⁻¹)
            = k₁ * (A₁ u₀ b₁ * (A₁ u₀ b₁)⁻¹) * (k₂⁻¹ * k₂) * (A₁ u₀ b₂ * (A₁ u₀ b₂)⁻¹) *
                k₁⁻¹ := by simp only [mul_assoc]
        _ = k₁ * 1 * 1 * 1 * k₁⁻¹ := by
              rw [mul_inv_cancel₀ hne_u₀b₁, inv_mul_cancel₀ hk₂_ne0, mul_inv_cancel₀ hne_u₀b₂]
        _ = 1 := by simp [mul_inv_cancel₀ hk₁_ne0]
    cases hadj_all u₁ v₁ h₁ with
    | inl h =>
      rcases h with ⟨a₁, b₁, rfl, rfl⟩
      cases hadj_all (Sum.inr b₁) u₂ h₂ with
      | inl h => rcases h with ⟨_, _, habs, _⟩; exact (Sum.inl_ne_inr habs.symm).elim
      | inr h =>
        rcases h with ⟨b₁', a₂, h1, rfl⟩
        cases h1
        cases hadj_all (Sum.inl a₂) v₂ h₃ with
        | inl h =>
          rcases h with ⟨a₂', b₂, h2, rfl⟩
          cases h2
          exact hfour_calc a₁ a₂ b₁ b₂
        | inr h => rcases h with ⟨_, _, habs, _⟩; exact (Sum.inl_ne_inr habs).elim
    | inr h =>
      rcases h with ⟨b₁, a₁, rfl, rfl⟩
      cases hadj_all (Sum.inl a₁) u₂ h₂ with
      | inl h =>
        rcases h with ⟨a₁', b₂, h1, rfl⟩
        cases h1
        cases hadj_all (Sum.inr b₂) v₂ h₃ with
        | inl h => rcases h with ⟨_, _, habs, _⟩; exact (Sum.inl_ne_inr habs.symm).elim
        | inr h =>
          rcases h with ⟨b₂', a₂, h2, rfl⟩
          cases h2
          have hfour := hfour_calc a₁ a₂ b₂ b₁
          have hwalk_eq :
              Φ.fourCycleGain (Sum.inr b₁) (Sum.inl a₁) (Sum.inr b₂) (Sum.inl a₂) =
                star (Φ.gain (Sum.inl a₁) (Sum.inr b₁)) *
                  Φ.fourCycleGain (Sum.inl a₁) (Sum.inr b₂) (Sum.inl a₂) (Sum.inr b₁) *
                  Φ.gain (Sum.inl a₁) (Sum.inr b₁) := by
            rw [QuatUnitGainGraph.fourCycleGain_def, QuatUnitGainGraph.fourCycleGain_def,
              Φ.gain_symm (hadj_lr a₁ b₁)]
            simp only [mul_assoc, star_mul_eq_one_of_norm_eq_one (Φ.gain_unit (hadj_lr a₁ b₁)),
              mul_one]
          rw [QuatUnitGainGraph.isType1FourCycle_def, hwalk_eq, hfour, mul_one,
            star_mul_eq_one_of_norm_eq_one (Φ.gain_unit (hadj_lr a₁ b₁))]
      | inr h => rcases h with ⟨_, _, habs, _⟩; exact (Sum.inl_ne_inr habs).elim
  · intro hall
    have hrow_scale : ∀ u : Fin a,
        A₁.row u =
          (Φ.gain (Sum.inl u) (Sum.inr v₀) * Φ.gain (Sum.inr v₀) (Sum.inl u₀)) •
            A₁.row u₀ := by
      intro u
      refine funext fun v ↦ ?_
      change Φ.gain (Sum.inl u) (Sum.inr v) =
        (Φ.gain (Sum.inl u) (Sum.inr v₀) * Φ.gain (Sum.inr v₀) (Sum.inl u₀)) *
          Φ.gain (Sum.inl u₀) (Sum.inr v)
      by_cases hu : u = u₀
      · subst hu
        rw [Φ.gain_mul_gain_symm (hadj_lr u₀ v₀), one_mul]
      · by_cases hv : v = v₀
        · subst hv
          rw [mul_assoc, Φ.gain_symm_mul_gain (hadj_lr u₀ v₀), mul_one]
        · have htype1 :
              Φ.fourCycleGain (Sum.inl u) (Sum.inr v₀) (Sum.inl u₀) (Sum.inr v) = 1 :=
            hall (Sum.inl u) (Sum.inr v₀) (Sum.inl u₀) (Sum.inr v)
              (fun h ↦ hu (Sum.inl.inj h)) (fun h ↦ hv (Sum.inr.inj h).symm)
              (hadj_lr u v₀) (hadj_rl v₀ u₀) (hadj_lr u₀ v) (hadj_rl v u)
          rw [QuatUnitGainGraph.fourCycleGain_def] at htype1
          calc
            Φ.gain (Sum.inl u) (Sum.inr v)
                = 1 * Φ.gain (Sum.inl u) (Sum.inr v) := (one_mul _).symm
            _ = (Φ.gain (Sum.inl u) (Sum.inr v₀) * Φ.gain (Sum.inr v₀) (Sum.inl u₀) *
                  Φ.gain (Sum.inl u₀) (Sum.inr v) * Φ.gain (Sum.inr v) (Sum.inl u)) *
                  Φ.gain (Sum.inl u) (Sum.inr v) := by rw [htype1]
            _ = (Φ.gain (Sum.inl u) (Sum.inr v₀) * Φ.gain (Sum.inr v₀) (Sum.inl u₀)) *
                  Φ.gain (Sum.inl u₀) (Sum.inr v) *
                  (Φ.gain (Sum.inr v) (Sum.inl u) * Φ.gain (Sum.inl u) (Sum.inr v)) := by
                simp only [mul_assoc]
            _ = (Φ.gain (Sum.inl u) (Sum.inr v₀) * Φ.gain (Sum.inr v₀) (Sum.inl u₀)) *
                  Φ.gain (Sum.inl u₀) (Sum.inr v) := by
                rw [Φ.gain_symm_mul_gain (hadj_lr u v), mul_one]
    have hsp : A₁.leftRowSpace = Submodule.span ℍ {A₁.row u₀} := by
      rw [Matrix.leftRowSpace_eq_span_rows]
      refine le_antisymm (Submodule.span_le.mpr ?_)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨u₀, rfl⟩)))
      rintro _ ⟨u, rfl⟩
      rw [hrow_scale u]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rw [Matrix.divRingRank_eq_finrank_leftRowSpace, hsp, finrank_span_singleton hrow0_ne]

end CompleteBipartiteRank

section GeneralLowerBound

private lemma rowLeftRank_eq_of_induce_equiv {V W : Type*} [Fintype V] [Fintype W]
    (Φ₁ : QuatUnitGainGraph V) (Φ₂ : QuatUnitGainGraph W) (e : V ≃ W)
    (hadj : ∀ u v : V, Φ₂.graph.Adj (e u) (e v) ↔ Φ₁.graph.Adj u v)
    (hgain : ∀ u v : V, Φ₂.gain (e u) (e v) = Φ₁.gain u v) :
    Φ₁.rowLeftRank = Φ₂.rowLeftRank :=
  QuatUnitGainGraph.Iso.rowLeftRank_eq
    { toEquiv := e, map_adj_iff' := hadj _ _, map_gain' := hgain }

/-- **Adjacent-to-full-rank-subgraph lemma (Section 3, eq. (1))**: if `Φ` has no isolated vertices
and `s : Finset V` satisfies `(Φ.induce (s : Set V)).rowLeftRank = Φ.rowLeftRank`, then every
vertex `x ∉ s` has at least one neighbor inside `s`. -/
theorem exists_mem_adj_of_fullRank_induce {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V)
    (hno_iso : ∀ v : V, ¬ Φ.graph.IsIsolated v)
    {s : Finset V} (hs_rank : (Φ.induce (s : Set V)).rowLeftRank = Φ.rowLeftRank) :
    ∀ x : V, x ∉ s → ∃ u ∈ s, Φ.graph.Adj x u := by
  classical
  intro x hxs
  by_contra hnone
  push Not at hnone
  obtain ⟨y, hxy⟩ := (SimpleGraph.exists_adj_iff_not_isIsolated).mpr (hno_iso x)
  have hys : y ∉ s := fun hy ↦ hnone y hy hxy
  let s' : Finset V := insert x (insert y s)
  let Φ₃ := Φ.induce (s' : Set V)
  have hx_s' : x ∈ (s' : Set V) := Finset.mem_insert_self x _
  have hy_s' : y ∈ (s' : Set V) := Finset.mem_insert_of_mem (Finset.mem_insert_self y _)
  let x' : (s' : Set V) := ⟨x, hx_s'⟩
  let y' : (s' : Set V) := ⟨y, hy_s'⟩
  have hx_pend : Φ₃.graph.IsPendant x' := by
    rw [SimpleGraph.isPendant_iff, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨y', hxy, fun z hz ↦ ?_⟩
    have hz_mem : z.1 = x ∨ z.1 = y ∨ z.1 ∈ s := by simpa [s'] using z.2
    rcases hz_mem with hzx | hzy | hzs
    · exact (hz.ne (Subtype.ext hzx.symm)).elim
    · exact Subtype.ext hzy
    · exact (hnone z.1 hzs hz).elim
  have hle : Φ₃.rowLeftRank ≤ Φ.rowLeftRank := lemma_2_3_induce Φ (s' : Set V)
  have hdel := lemma_2_5 Φ₃ hx_pend (show Φ₃.graph.Adj x' y' from hxy)
  let e : (s : Set V) ≃ ({x', y'}ᶜ : Set (s' : Set V)) :=
    { toFun := fun u ↦
        ⟨⟨u.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)⟩, by
          rintro (h1 | h2)
          · have hux : u.1 = x := congrArg Subtype.val h1
            exact hxs (hux ▸ u.2)
          · have huy : u.1 = y := congrArg Subtype.val h2
            exact hys (huy ▸ u.2)⟩
      invFun := fun u ↦ ⟨u.1.1, by
        have hm : u.1.1 = x ∨ u.1.1 = y ∨ u.1.1 ∈ s := by simpa [s'] using u.1.2
        rcases hm with hx' | hy' | hs'
        · exact (u.2 (Or.inl (Subtype.ext hx'))).elim
        · exact (u.2 (Or.inr (Subtype.ext hy'))).elim
        · exact hs'⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hiso_del : (Φ.induce (s : Set V)).rowLeftRank = (Φ₃.deleteVerts {x', y'}).rowLeftRank :=
    rowLeftRank_eq_of_induce_equiv (Φ.induce (s : Set V)) (Φ₃.deleteVerts {x', y'}) e
      (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
  rw [← hiso_del, hs_rank] at hdel
  omega

/-- Every vertex inside a full-rank induced subgraph `Φ[s]` (`s.card = r(Φ)`) is non-isolated
inside `Φ[s]` (i.e. has degree `≥ 1` in `Φ[s]`). -/
theorem degree_induce_pos_of_fullRank_induce {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V)
    [DecidableRel Φ.graph.Adj] {s : Finset V} (hs_card : s.card = Φ.rowLeftRank)
    (hs_rank : (Φ.induce (s : Set V)).rowLeftRank = Φ.rowLeftRank) (u : (s : Set V)) :
    1 ≤ (Φ.graph.induce (s : Set V)).degree u := by
  classical
  by_contra hlt
  have hu0 : (Φ.graph.induce (s : Set V)).degree u = 0 := by omega
  have hu0' : (Φ.induce (s : Set V)).graph.degree u = 0 := by
    convert hu0
    exact QuatUnitGainGraph.induce_graph Φ (s : Set V)
  have hdel := rowLeftRank_deleteVert_of_degree_eq_zero (Φ.induce (s : Set V)) hu0'
  have hcard_lt : Fintype.card ({u}ᶜ : Set (s : Set V)) < s.card := by
    have hlt' : Fintype.card ({u}ᶜ : Set (s : Set V)) < Fintype.card (s : Set V) :=
      Fintype.card_subtype_lt (fun h : u ∈ ({u}ᶜ : Set (s : Set V)) ↦ h rfl)
    simpa [Fintype.card_coe] using hlt'
  have hr_le_card : ((Φ.induce (s : Set V)).deleteVert u).rowLeftRank ≤
      Fintype.card ({u}ᶜ : Set (s : Set V)) := by
    rw [QuatUnitGainGraph.rowLeftRank_def]
    exact Matrix.divRingRank_le_card_rows _
  omega

private lemma card_crossEdges_eq_sum_degree_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    (Finset.univ.filter fun p : V × V ↦ p.1 ∈ s ∧ p.2 ∉ s ∧ G.Adj p.1 p.2).card =
      ∑ u : (s : Set V), (G.degree u.1 - (G.induce (s : Set V)).degree u) := by
  classical
  let E₁ : Finset (V × V) :=
    Finset.univ.filter fun p : V × V ↦ p.1 ∈ s ∧ p.2 ∉ s ∧ G.Adj p.1 p.2
  let outNbr : s → Finset V := fun u ↦ (G.neighborFinset u.1).filter (· ∉ s)
  let inNbr : s → Finset V := fun u ↦ (G.neighborFinset u.1).filter (· ∈ s)
  have hE₁_eq : E₁.card = ∑ u : (s : Set V), (outNbr u).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p hp ↦ ⟨⟨p.1, (Finset.mem_filter.mp hp).2.1⟩, p.2⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hp1, hp2, hadj⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G p.1 p.2).mpr hadj, hp2⟩⟩
    · intro p₁ _ p₂ _ h
      have h1 : p₁.1 = p₂.1 := congrArg (fun q : Σ _u : (s : Set V), V ↦ q.1.1) h
      have h2 : p₁.2 = p₂.2 := congrArg (fun q : Σ _u : (s : Set V), V ↦ q.2) h
      exact Prod.ext h1 h2
    · rintro ⟨⟨u, hu⟩, v⟩ hmem
      rw [Finset.mem_sigma] at hmem
      obtain ⟨hv_nbr, hv_not⟩ := Finset.mem_filter.mp hmem.2
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv_not,
        (SimpleGraph.mem_neighborFinset G u v).mp hv_nbr⟩, rfl⟩
  rw [hE₁_eq]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hin_eq : (inNbr u).card = (G.induce (s : Set V)).degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.mem_neighborFinset G u.1 v).mp (Finset.mem_filter.mp hv).1)
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro w hw
      exact ⟨w.1, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u.1 w.1).mpr
        ((SimpleGraph.mem_neighborFinset _ u w).mp hw), w.2⟩, rfl⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u.1) (p := (· ∈ s))
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hsum
  have hout : outNbr u = (G.neighborFinset u.1).filter fun a ↦ ¬ a ∈ s := rfl
  have hin : inNbr u = (G.neighborFinset u.1).filter (· ∈ s) := rfl
  rw [← hin, ← hout, hin_eq] at hsum
  omega

private lemma le_card_crossEdges_of_fullRank_induce {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : QuatUnitGainGraph V) [DecidableRel Φ.graph.Adj]
    (hno_iso : ∀ v : V, ¬ Φ.graph.IsIsolated v)
    {s : Finset V} (hs_rank : (Φ.induce (s : Set V)).rowLeftRank = Φ.rowLeftRank) :
    Fintype.card V - s.card ≤
      (Finset.univ.filter fun p : V × V ↦ p.1 ∈ s ∧ p.2 ∉ s ∧ Φ.graph.Adj p.1 p.2).card := by
  let E₁ : Finset (V × V) :=
    Finset.univ.filter fun p : V × V ↦ p.1 ∈ s ∧ p.2 ∉ s ∧ Φ.graph.Adj p.1 p.2
  have hsub : Finset.univ.filter (· ∉ s) ⊆ E₁.image Prod.snd := by
    intro x hx
    have hxs : x ∉ s := (Finset.mem_filter.mp hx).2
    obtain ⟨u, hus, hxu⟩ := exists_mem_adj_of_fullRank_induce Φ hno_iso hs_rank x hxs
    exact Finset.mem_image.mpr
      ⟨(u, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hus, hxs, hxu.symm⟩, rfl⟩
  have hcard_compl : (Finset.univ.filter (· ∉ s)).card = Fintype.card V - s.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (p := (· ∈ s))
    have hin : (Finset.univ.filter (· ∈ s)).card = s.card := by
      congr 1; ext x; simp
    rw [Finset.card_univ, hin] at h
    omega
  rw [← hcard_compl]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Theorem 3.2 (`th:3.2`, natural-number form)**: Let `Φ` be a quaternion unit gain graph on
`n` vertices with no isolated vertices and maximum degree `Δ`. Then `n ≤ r(Φ) * Δ`. -/
theorem theorem_3_2_mul {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V)
    [DecidableRel Φ.graph.Adj] (hno_iso : ∀ v : V, ¬ Φ.graph.IsIsolated v) :
    Fintype.card V ≤ Φ.rowLeftRank * Φ.graph.maxDegree := by
  classical
  by_cases hEmpty : IsEmpty V
  · simp [Fintype.card_eq_zero]
  · rw [not_isEmpty_iff] at hEmpty
    obtain ⟨s, hs_card, hs_rank⟩ := lemma_2_8_general Φ
    have hlow := le_card_crossEdges_of_fullRank_induce Φ hno_iso hs_rank
    have hcross := card_crossEdges_eq_sum_degree_sub Φ.graph s
    have hupp : ∑ u : (s : Set V), (Φ.graph.degree u.1 - (Φ.graph.induce (s : Set V)).degree u) ≤
        Φ.rowLeftRank * (Φ.graph.maxDegree - 1) := by
      calc
        ∑ u : (s : Set V), (Φ.graph.degree u.1 - (Φ.graph.induce (s : Set V)).degree u)
            ≤ ∑ _u : (s : Set V), (Φ.graph.maxDegree - 1) := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              have hdeg : Φ.graph.degree u.1 ≤ Φ.graph.maxDegree :=
                Φ.graph.degree_le_maxDegree u.1
              have hpos := degree_induce_pos_of_fullRank_induce Φ hs_card hs_rank u
              omega
        _ = Φ.rowLeftRank * (Φ.graph.maxDegree - 1) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hs_card]
              simp
    have hΔ_pos : 1 ≤ Φ.graph.maxDegree := by
      let v₀ : V := Classical.arbitrary V
      have hdeg_pos : 1 ≤ Φ.graph.degree v₀ := by
        obtain ⟨w, hvw⟩ := (SimpleGraph.exists_adj_iff_not_isIsolated).mpr (hno_iso v₀)
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw⟩
      exact hdeg_pos.trans (Φ.graph.degree_le_maxDegree v₀)
    have hr_le_card : Φ.rowLeftRank ≤ Fintype.card V := by
      rw [← hs_card]; exact s.card_le_univ
    rw [hs_card] at hlow
    have hcomb : Fintype.card V - Φ.rowLeftRank ≤ Φ.rowLeftRank * (Φ.graph.maxDegree - 1) :=
      hlow.trans (hcross ▸ hupp)
    have hmul_sub : Φ.rowLeftRank * (Φ.graph.maxDegree - 1) + Φ.rowLeftRank =
        Φ.rowLeftRank * Φ.graph.maxDegree := by
      calc
        Φ.rowLeftRank * (Φ.graph.maxDegree - 1) + Φ.rowLeftRank
            = Φ.rowLeftRank * (Φ.graph.maxDegree - 1) + Φ.rowLeftRank * 1 := by rw [mul_one]
        _ = Φ.rowLeftRank * ((Φ.graph.maxDegree - 1) + 1) := (mul_add _ _ _).symm
        _ = Φ.rowLeftRank * Φ.graph.maxDegree := by rw [Nat.sub_add_cancel hΔ_pos]
    omega

/-- **Theorem 3.2 (`th:3.2`)**: Let `Φ` be a nonempty quaternion unit gain graph on `n` vertices
with no isolated vertices and maximum degree `Δ`. Then `r(Φ) ≥ n / Δ`. -/
theorem theorem_3_2 {V : Type*} [Fintype V] [Nonempty V] (Φ : QuatUnitGainGraph V)
    [DecidableRel Φ.graph.Adj] (hno_iso : ∀ v : V, ¬ Φ.graph.IsIsolated v) :
    (Fintype.card V : ℚ) / (Φ.graph.maxDegree : ℚ) ≤ Φ.rowLeftRank := by
  let v₀ : V := Classical.arbitrary V
  have hΔ_pos : 0 < Φ.graph.maxDegree := by
    obtain ⟨w, hvw⟩ := (SimpleGraph.exists_adj_iff_not_isIsolated).mpr (hno_iso v₀)
    have h1 : 0 < Φ.graph.degree v₀ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw⟩
    exact lt_of_lt_of_le h1 (Φ.graph.degree_le_maxDegree v₀)
  have hΔ_pos_q : (0 : ℚ) < Φ.graph.maxDegree := Nat.cast_pos.mpr hΔ_pos
  rw [div_le_iff₀ hΔ_pos_q]
  exact_mod_cast theorem_3_2_mul Φ hno_iso

private lemma rank_kdd_component {V : Type*} (Φ : QuatUnitGainGraph V)
    (Δ : ℕ) (C : Φ.graph.ConnectedComponent) [Fintype C.supp]
    (hiso : Nonempty ((Φ.graph.induce C.supp) ≃g completeBipartiteGraph (Fin Δ) (Fin Δ)))
    (h4 : (Φ.induce C.supp).AllFourCyclesType1) :
    (Φ.induce C.supp).rowLeftRank = 2 := by
  classical
  obtain ⟨e⟩ := hiso
  let Φc : QuatUnitGainGraph (Fin Δ ⊕ Fin Δ) := (Φ.induce C.supp).comap e.symm.toEquiv
  let eIso := (Φ.induce C.supp).comapIso e.symm.toEquiv
  have he_rank : Φc.rowLeftRank = (Φ.induce C.supp).rowLeftRank := eIso.rowLeftRank_eq
  have hgraph_c : Φc.graph = completeBipartiteGraph (Fin Δ) (Fin Δ) := by
    ext x y; exact e.symm.map_adj_iff (v := x) (w := y)
  have hΔ_ne0 : Δ ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := C.exists_rep
    exact Fin.elim0 (match e ⟨v, hv⟩ with | Sum.inl x => x | Sum.inr x => x)
  by_cases hΔ1 : Δ = 1
  · subst hΔ1
    let ep : completeBipartiteGraph (Fin 1) (Fin 1) ≃g SimpleGraph.pathGraph 2 :=
      { toFun := fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr _ => 1
        invFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
        left_inv := fun x ↦ by
          rcases x with x | x <;> fin_cases x <;> simp
        right_inv := fun i ↦ by fin_cases i <;> rfl
        map_rel_iff' := by
          intro x y
          rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
            simp [SimpleGraph.pathGraph_adj] }
    have hpath : Nonempty ((Φ.induce C.supp).graph ≃g SimpleGraph.pathGraph 2) :=
      ⟨e.trans ep⟩
    have hr := lemma_2_9 (Φ.induce C.supp) hpath
    rw [hr]
    simp [show Even 2 by decide]
  · have hΔ2 : 2 ≤ Δ := by omega
    have hall_c : Φc.AllFourCyclesType1 := by
      intro u₁ v₁ u₂ v₂ hu hv h₁ h₂ h₃ h₄
      have h' := h4 (e.symm u₁) (e.symm v₁) (e.symm u₂) (e.symm v₂)
        (fun h ↦ hu (e.symm.injective h)) (fun h ↦ hv (e.symm.injective h))
        ((eIso.map_adj_iff').mp h₁) ((eIso.map_adj_iff').mp h₂)
        ((eIso.map_adj_iff').mp h₃) ((eIso.map_adj_iff').mp h₄)
      have hgain_eq : ∀ a b : Fin Δ ⊕ Fin Δ,
          Φc.gain a b = (Φ.induce C.supp).gain (e.symm a) (e.symm b) := fun a b ↦ by
        exact (eIso.map_gain' a b).symm
      simpa only [QuatUnitGainGraph.isType1FourCycle_def, QuatUnitGainGraph.fourCycleGain_def,
        hgain_eq] using h'
    rw [← he_rank]
    exact (lemma_3_1 hΔ2 hΔ2 Φc hgraph_c).mpr hall_c

private lemma component_iso_k11_of_regular_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = 1) (C : G.ConnectedComponent) :
    Nonempty ((G.induce C.supp) ≃g completeBipartiteGraph (Fin 1) (Fin 1)) := by
  classical
  obtain ⟨u, hu⟩ := C.exists_rep
  have hpu : G.IsPendant u := hdeg u
  obtain ⟨v, huv, hv_uniq⟩ := hpu.existsUnique_adj
  have hvC : v ∈ C.supp := by
    rw [← hu]; exact (SimpleGraph.ConnectedComponent.eq.mpr huv.reachable).symm
  have hpv : G.IsPendant v := hdeg v
  have huv_uniq : ∀ w : V, G.Adj v w → w = u := fun w hw ↦
    hpv.existsUnique_adj.unique hw huv.symm
  have hsupp_eq : ∀ z : V, z ∈ C.supp → z = u ∨ z = v := by
    intro z hz
    have hreach : G.Reachable u z := by
      rw [← hu] at hz; exact SimpleGraph.ConnectedComponent.exact hz.symm
    obtain ⟨p⟩ := hreach
    suffices ∀ {a b : V} (q : G.Walk a b), (a = u ∨ a = v) → (b = u ∨ b = v) from
      this p (Or.inl rfl)
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b' _ hab' _ ih =>
      intro ha; apply ih
      rcases ha with rfl | rfl
      · exact Or.inr (hv_uniq b' hab')
      · exact Or.inl (huv_uniq b' hab')
  have hne : u ≠ v := huv.ne
  refine ⟨{
    toFun := fun z ↦ if z.1 = u then Sum.inl 0 else Sum.inr 0
    invFun := fun x ↦ match x with | Sum.inl _ => ⟨u, hu⟩ | Sum.inr _ => ⟨v, hvC⟩
    left_inv := fun z ↦ by
      rcases hsupp_eq z.1 z.2 with hzu | hzv
      · exact Subtype.ext (by simp [hzu])
      · exact Subtype.ext (by simp [hzv, hne.symm])
    right_inv := fun x ↦ by
      rcases x with x | x <;> fin_cases x <;> simp [hne.symm]
    map_rel_iff' := by
      intro x y
      rcases hsupp_eq x.1 x.2 with hxu | hxv <;> rcases hsupp_eq y.1 y.2 with hyu | hyv
      · simp [hxu, hyu]
      · simp [hxu, hyv, hne.symm, huv]
      · simp [hxv, hyu, hne.symm, huv.symm]
      · simp [hxv, hyv, hne.symm] }⟩

private lemma exists_unique_adj_in_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : Finset V}
    (h1 : ∀ x ∉ s, ∃ u ∈ s, G.Adj x u)
    (hcard : (Finset.univ.filter fun p : V × V ↦ p.1 ∈ s ∧ p.2 ∉ s ∧ G.Adj p.1 p.2).card =
      Fintype.card V - s.card) :
    ∀ x ∉ s, ∃! u ∈ s, G.Adj x u := by
  let E₁ : Finset (V × V) :=
    Finset.univ.filter fun p : V × V ↦ p.1 ∈ s ∧ p.2 ∉ s ∧ G.Adj p.1 p.2
  let degIn : V → ℕ := fun x ↦ (s.filter (G.Adj x ·)).card
  have hE₁_sum : E₁.card = ∑ x ∈ Finset.univ.filter (· ∉ s), degIn x := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hp1, hp2, hadj⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩,
        Finset.mem_filter.mpr ⟨hp1, hadj.symm⟩⟩
    · intro p₁ _ p₂ _ h
      have h1' : p₁.2 = p₂.2 := congrArg Sigma.fst h
      have h2' : p₁.1 = p₂.1 := congrArg Sigma.snd h
      exact Prod.ext h2' h1'
    · rintro ⟨x, u⟩ hmem
      rw [Finset.mem_sigma] at hmem
      have hx_not : x ∉ s := (Finset.mem_filter.mp hmem.1).2
      have hu_s : u ∈ s := (Finset.mem_filter.mp hmem.2).1
      have hxu : G.Adj x u := (Finset.mem_filter.mp hmem.2).2
      exact ⟨(u, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_s, hx_not, hxu.symm⟩, rfl⟩
  have hcompl_card : (Finset.univ.filter (· ∉ s)).card = Fintype.card V - s.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (p := (· ∈ s))
    have hin : (Finset.univ.filter (· ∈ s)).card = s.card := by
      congr 1; ext x; simp
    rw [Finset.card_univ, hin] at h
    omega
  have hall_pos : ∀ x ∈ Finset.univ.filter (· ∉ s), 1 ≤ degIn x := by
    intro x hx
    obtain ⟨u, hus, hxu⟩ := h1 x (Finset.mem_filter.mp hx).2
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hus, hxu⟩⟩
  have hsum_eq : ∑ x ∈ Finset.univ.filter (· ∉ s), degIn x =
      ∑ _x ∈ Finset.univ.filter (· ∉ s), 1 := by
    rw [← hE₁_sum, hcard, ← hcompl_card, Finset.sum_const, smul_eq_mul, mul_one]
  have hall_one : ∀ x ∈ Finset.univ.filter (· ∉ s), degIn x = 1 := by
    intro x hx
    have hsub : ∑ y ∈ (Finset.univ.filter (· ∉ s)).erase x, 1 ≤
        ∑ y ∈ (Finset.univ.filter (· ∉ s)).erase x, degIn y :=
      Finset.sum_le_sum fun y hy ↦ hall_pos y (Finset.mem_erase.mp hy).2
    rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hx] at hsum_eq
    have hx1 := hall_pos x hx
    omega
  intro x hxs
  have hcard1 : (s.filter (G.Adj x ·)).card = 1 :=
    hall_one x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs⟩)
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
  have hu_mem : u ∈ s.filter (G.Adj x ·) := by simp [hu]
  obtain ⟨hus, hxu⟩ := Finset.mem_filter.mp hu_mem
  refine ⟨u, ⟨hus, hxu⟩, fun w ⟨hws, hxw⟩ ↦ ?_⟩
  have hw_mem : w ∈ s.filter (G.Adj x ·) := Finset.mem_filter.mpr ⟨hws, hxw⟩
  simpa [hu] using hw_mem

private lemma sum_cc_fintype_congr {V : Type*} (G : SimpleGraph V)
    (inst₁ inst₂ : Fintype G.ConnectedComponent) (f g : G.ConnectedComponent → ℕ)
    (h : ∀ C, f C = g C) :
    @Finset.sum _ ℕ _ (@Finset.univ _ inst₁) f =
      @Finset.sum _ ℕ _ (@Finset.univ _ inst₂) g := by
  cases Subsingleton.elim inst₁ inst₂
  exact Finset.sum_congr rfl fun C _ ↦ h C

private lemma rowLeftRank_fintype_congr {V : Type*} (Φ : QuatUnitGainGraph V)
    (inst₁ inst₂ : Fintype V) :
    @QuatUnitGainGraph.rowLeftRank V inst₁ Φ = @QuatUnitGainGraph.rowLeftRank V inst₂ Φ := by
  cases Subsingleton.elim inst₁ inst₂
  rfl

/-- **Theorem 3.3 (`th:3.3`, natural-number form)**: Let `Φ` be a quaternion unit gain graph on `n`
vertices with no isolated vertices and maximum degree `Δ`. Then `r(Φ) * Δ = n` if and only if
every connected component of `Φ` has underlying graph isomorphic to `K_{Δ,Δ}` and every `4`-cycle
(if `Δ ≥ 2`) is of Type 1. -/
theorem theorem_3_3_mul {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V)
    [DecidableRel Φ.graph.Adj] (hno_iso : ∀ v : V, ¬ Φ.graph.IsIsolated v) :
    Φ.rowLeftRank * Φ.graph.maxDegree = Fintype.card V ↔
      ∀ C : Φ.graph.ConnectedComponent,
        Nonempty ((Φ.graph.induce C.supp) ≃g
          completeBipartiteGraph (Fin Φ.graph.maxDegree) (Fin Φ.graph.maxDegree)) ∧
          (Φ.induce C.supp).AllFourCyclesType1 := by
  classical
  constructor
  · intro heq
    by_cases hEmpty : IsEmpty V
    · intro C; exact (IsEmpty.false C).elim
    rw [not_isEmpty_iff] at hEmpty
    let Δ := Φ.graph.maxDegree
    have hΔ_pos : 1 ≤ Δ := by
      let v₀ : V := Classical.arbitrary V
      obtain ⟨w, hvw⟩ := (SimpleGraph.exists_adj_iff_not_isIsolated).mpr (hno_iso v₀)
      have h1 : 1 ≤ Φ.graph.degree v₀ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw⟩
      exact h1.trans (Φ.graph.degree_le_maxDegree v₀)
    by_cases hΔ1 : Δ = 1
    · have hreg : ∀ v : V, Φ.graph.degree v = 1 := fun v ↦ by
        obtain ⟨w, hvw⟩ := (SimpleGraph.exists_adj_iff_not_isIsolated).mpr (hno_iso v)
        have h1 : 1 ≤ Φ.graph.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw⟩
        have h2 : Φ.graph.degree v ≤ 1 := hΔ1 ▸ Φ.graph.degree_le_maxDegree v
        omega
      intro C
      have hiso1 := component_iso_k11_of_regular_one Φ.graph hreg C
      have hiso : Nonempty ((Φ.graph.induce C.supp) ≃g completeBipartiteGraph (Fin Δ) (Fin Δ)) :=
        hΔ1 ▸ hiso1
      refine ⟨hiso, fun u₁ v₁ u₂ v₂ hu _ h₁ h₂ _ _ ↦ ?_⟩
      obtain ⟨e⟩ := hiso1
      exfalso
      have h1' := e.map_adj_iff.mpr h₁
      have h2' := e.map_adj_iff.mpr h₂
      rcases hx1 : e u₁ with a₁ | a₁ <;> rcases hy1 : e v₁ with b₁ | b₁ <;>
        rcases hx2 : e u₂ with a₂ | a₂
      · rw [hx1, hy1] at h1'; simp at h1'
      · rw [hx1, hy1] at h1'; simp at h1'
      · fin_cases a₁; fin_cases a₂; exact hu (e.injective (hx1.trans hx2.symm))
      · rw [hy1, hx2] at h2'; simp at h2'
      · rw [hy1, hx2] at h2'; simp at h2'
      · fin_cases a₁; fin_cases a₂; exact hu (e.injective (hx1.trans hx2.symm))
      · rw [hx1, hy1] at h1'; simp at h1'
      · rw [hx1, hy1] at h1'; simp at h1'
    · have hΔ2 : 2 ≤ Δ := by omega
      obtain ⟨s, hs_card, hs_rank⟩ := lemma_2_8_general Φ
      let E₁ : Finset (V × V) :=
        Finset.univ.filter fun p : V × V ↦ p.1 ∈ s ∧ p.2 ∉ s ∧ Φ.graph.Adj p.1 p.2
      have hlow : Fintype.card V - s.card ≤ E₁.card :=
        le_card_crossEdges_of_fullRank_induce Φ hno_iso hs_rank
      have hcross : E₁.card =
          ∑ u : (s : Set V), (Φ.graph.degree u.1 - (Φ.graph.induce (s : Set V)).degree u) :=
        card_crossEdges_eq_sum_degree_sub Φ.graph s
      have hterm_le : ∀ u : (s : Set V),
          Φ.graph.degree u.1 - (Φ.graph.induce (s : Set V)).degree u ≤ Δ - 1 := fun u ↦ by
        have hdeg := Φ.graph.degree_le_maxDegree u.1
        have hpos := degree_induce_pos_of_fullRank_induce Φ hs_card hs_rank u
        omega
      have hcard_s : (Finset.univ : Finset (s : Set V)).card = Φ.rowLeftRank := by
        rw [← hs_card]
        simp [Finset.card_attach]
      have hsum_le :
          ∑ u : (s : Set V), (Φ.graph.degree u.1 - (Φ.graph.induce (s : Set V)).degree u) ≤
            Φ.rowLeftRank * (Δ - 1) := by
        calc
          ∑ u : (s : Set V), (Φ.graph.degree u.1 - (Φ.graph.induce (s : Set V)).degree u)
              ≤ ∑ _u : (s : Set V), (Δ - 1) := Finset.sum_le_sum fun u _ ↦ hterm_le u
          _ = Φ.rowLeftRank * (Δ - 1) := by
                rw [Finset.sum_const, smul_eq_mul, hcard_s]
      have hmul_sub : Φ.rowLeftRank * (Δ - 1) + Φ.rowLeftRank = Fintype.card V := by
        calc
          Φ.rowLeftRank * (Δ - 1) + Φ.rowLeftRank
              = Φ.rowLeftRank * ((Δ - 1) + 1) := by rw [mul_add, mul_one]
          _ = Φ.rowLeftRank * Δ := by rw [Nat.sub_add_cancel hΔ_pos]
          _ = Fintype.card V := heq
      have hr_le_card : Φ.rowLeftRank ≤ Fintype.card V := hs_card ▸ s.card_le_univ
      have hE₁_eq_compl : E₁.card = Fintype.card V - s.card := by omega
      have hsum_eq :
          ∑ u : (s : Set V), (Φ.graph.degree u.1 - (Φ.graph.induce (s : Set V)).degree u) =
            ∑ _u : (s : Set V), (Δ - 1) := by
        rw [← hcross, hE₁_eq_compl, hs_card, Finset.sum_const, smul_eq_mul, hcard_s]
        omega
      have hdeg_eq : ∀ u : (s : Set V),
          Φ.graph.degree u.1 = Δ ∧ (Φ.graph.induce (s : Set V)).degree u = 1 := by
        intro u
        have h1 : Φ.graph.degree u.1 - (Φ.graph.induce (s : Set V)).degree u = Δ - 1 := by
          have hsub : ∑ v ∈ Finset.univ.erase u,
              (Φ.graph.degree v.1 - (Φ.graph.induce (s : Set V)).degree v) ≤
              ∑ _v ∈ Finset.univ.erase u, (Δ - 1) :=
            Finset.sum_le_sum fun v _ ↦ hterm_le v
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hsum_eq
          have hle := hterm_le u
          omega
        have hdeg := Φ.graph.degree_le_maxDegree u.1
        have hpos := degree_induce_pos_of_fullRank_induce Φ hs_card hs_rank u
        omega
      have huniq_out := exists_unique_adj_in_subset Φ.graph
        (exists_mem_adj_of_fullRank_induce Φ hno_iso hs_rank) hE₁_eq_compl
      have hcomp_kdd : ∀ C : Φ.graph.ConnectedComponent,
          Nonempty ((Φ.graph.induce C.supp) ≃g completeBipartiteGraph (Fin Δ) (Fin Δ)) := by
        intro C
        have hex_in_s : ∃ u ∈ s, u ∈ C.supp := by
          obtain ⟨x, hxC⟩ := C.exists_rep
          by_cases hxs : x ∈ s
          · exact ⟨x, hxs, hxC⟩
          · obtain ⟨u, hus, hxu⟩ := exists_mem_adj_of_fullRank_induce Φ hno_iso hs_rank x hxs
            refine ⟨u, hus, ?_⟩
            rw [← hxC]
            exact (SimpleGraph.ConnectedComponent.eq.mpr hxu.reachable).symm
        obtain ⟨u₁_val, hu₁_s, hu₁_C⟩ := hex_in_s
        let u₁ : (s : Set V) := ⟨u₁_val, hu₁_s⟩
        have hpend₁ : (Φ.graph.induce (s : Set V)).IsPendant u₁ := (hdeg_eq u₁).2
        obtain ⟨u₂, hu₁₂, hu₁_uniq⟩ := hpend₁.existsUnique_adj
        let N₁ : Finset V := Finset.univ.filter fun z : V ↦ z ∉ s ∧ Φ.graph.Adj u₁.1 z
        let N₂ : Finset V := Finset.univ.filter fun z : V ↦ z ∉ s ∧ Φ.graph.Adj u₂.1 z
        have hN_card : ∀ u : (s : Set V),
            (Finset.univ.filter fun z : V ↦ z ∉ s ∧ Φ.graph.Adj u.1 z).card = Δ - 1 := by
          intro u
          have hsplit := Finset.card_filter_add_card_filter_not
            (s := Φ.graph.neighborFinset u.1) (p := (· ∈ s))
          have hin_eq : ((Φ.graph.neighborFinset u.1).filter (· ∈ s)).card = 1 := by
            rw [← (hdeg_eq u).2, ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun z hz ↦ ⟨z, (Finset.mem_filter.mp hz).2⟩) ?_ ?_ ?_
            · intro z hz
              simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
              exact (SimpleGraph.mem_neighborFinset Φ.graph u.1 z).mp
                (Finset.mem_filter.mp hz).1
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro w hw
              simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hw
              exact ⟨w.1, Finset.mem_filter.mpr
                ⟨(SimpleGraph.mem_neighborFinset Φ.graph u.1 w.1).mpr hw, w.2⟩, rfl⟩
          have hout_eq : (Φ.graph.neighborFinset u.1).filter (fun a ↦ ¬ a ∈ s) =
              Finset.univ.filter fun z : V ↦ z ∉ s ∧ Φ.graph.Adj u.1 z := by
            ext z; simp [SimpleGraph.mem_neighborFinset, and_comm]
          rw [SimpleGraph.card_neighborFinset_eq_degree, (hdeg_eq u).1, hin_eq, hout_eq] at hsplit
          omega
        have hN₁_card : N₁.card = Δ - 1 := hN_card u₁
        have hN₂_card : N₂.card = Δ - 1 := hN_card u₂
        have hcross_adj : ∀ v ∈ N₁, ∀ w ∈ N₂, Φ.graph.Adj v w := by
          intro v hv w hw
          by_contra hnadj
          have hv_not : v ∉ s := (Finset.mem_filter.mp hv).2.1
          have hvu₁ : Φ.graph.Adj v u₁.1 := (Finset.mem_filter.mp hv).2.2.symm
          have hw_not : w ∉ s := (Finset.mem_filter.mp hw).2.1
          have hwu₂ : Φ.graph.Adj w u₂.1 := (Finset.mem_filter.mp hw).2.2.symm
          let s' : Finset V := insert v (insert w s)
          let Φ₄ := Φ.induce (s' : Set V)
          have hvw_ne : v ≠ w := fun h ↦ by
            have hu_eq : u₁.1 = u₂.1 :=
              (huniq_out v hv_not).unique ⟨u₁.2, hvu₁⟩ ⟨u₂.2, h ▸ hwu₂⟩
            exact hu₁₂.ne (Subtype.ext hu_eq)
          let v' : (s' : Set V) := ⟨v, Finset.mem_insert_self v _⟩
          let w' : (s' : Set V) := ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_self w _)⟩
          let u₁' : (s' : Set V) :=
            ⟨u₁.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u₁.2)⟩
          have hv_pend : Φ₄.graph.IsPendant v' := by
            rw [SimpleGraph.isPendant_iff, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
            refine ⟨u₁', hvu₁, fun z hz ↦ ?_⟩
            have hz_mem : z.1 = v ∨ z.1 = w ∨ z.1 ∈ s := by simpa [s'] using z.2
            rcases hz_mem with hzv | hzw | hzs
            · exact (hz.ne (Subtype.ext hzv.symm)).elim
            · exact (hnadj (hzw ▸ hz)).elim
            · exact Subtype.ext ((huniq_out v hv_not).unique ⟨hzs, hz⟩ ⟨u₁.2, hvu₁⟩)
          have hdel₁ := lemma_2_5 Φ₄ hv_pend (show Φ₄.graph.Adj v' u₁' from hvu₁)
          let s₁' : Finset V := insert w (s.erase u₁.1)
          let s₂' : Finset V := (s.erase u₁.1).erase u₂.1
          have hs₁_mem_iff : ∀ z : V, z ∈ s₁' ↔ z = w ∨ (z ∈ s ∧ z ≠ u₁.1) := fun z ↦ by
            simp [s₁', Finset.mem_insert, Finset.mem_erase, and_comm]
          have hs₂_mem_iff : ∀ z : V, z ∈ s₂' ↔ z ∈ s ∧ z ≠ u₁.1 ∧ z ≠ u₂.1 := fun z ↦ by
            simp only [s₂', Finset.mem_erase, ne_eq]
            tauto
          have hiso₁ : (Φ₄.deleteVerts {v', u₁'}).rowLeftRank =
              (Φ.induce (s₁' : Set V)).rowLeftRank := by
            refine rowLeftRank_eq_of_induce_equiv _ _
              { toFun := fun z ↦ ⟨z.1.1, by
                  have hz_mem : z.1.1 = v ∨ z.1.1 = w ∨ z.1.1 ∈ s := by simpa [s'] using z.1.2
                  rw [Finset.mem_coe, hs₁_mem_iff]
                  rcases hz_mem with hzv | hzw | hzs
                  · exact (z.2 (Or.inl (Subtype.ext hzv))).elim
                  · exact Or.inl hzw
                  · exact Or.inr ⟨hzs, fun hzu₁ ↦ z.2 (Or.inr (Subtype.ext hzu₁))⟩⟩
                invFun := fun z ↦ ⟨⟨z.1, by
                  have hz_mem := (hs₁_mem_iff z.1).mp z.2
                  rcases hz_mem with hzw | ⟨hzs, _⟩
                  · rw [hzw]
                    exact Finset.mem_insert_of_mem (Finset.mem_insert_self w _)
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzs)⟩, by
                  have hz_mem := (hs₁_mem_iff z.1).mp z.2
                  rintro (h1 | h2)
                  · have hzv : z.1 = v := congrArg Subtype.val h1
                    rcases hz_mem with hzw | ⟨hzs, _⟩
                    · exact hvw_ne (hzv.symm.trans hzw)
                    · exact hv_not (hzv ▸ hzs)
                  · have hzu₁ : z.1 = u₁.1 := congrArg Subtype.val h2
                    rcases hz_mem with hzw | ⟨_, hne⟩
                    · exact hw_not ((hzw.symm.trans hzu₁) ▸ u₁.2)
                    · exact hne hzu₁⟩
                left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
                right_inv := fun _ ↦ Subtype.ext rfl }
              (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
          let Φ₁' := Φ.induce (s₁' : Set V)
          let w₁' : (s₁' : Set V) := ⟨w, Finset.mem_insert_self w _⟩
          let u₂₁' : (s₁' : Set V) :=
            ⟨u₂.1, (hs₁_mem_iff u₂.1).mpr (Or.inr ⟨u₂.2, fun h ↦ hu₁₂.ne (Subtype.ext h.symm)⟩)⟩
          have hw_pend : Φ₁'.graph.IsPendant w₁' := by
            rw [SimpleGraph.isPendant_iff, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
            refine ⟨u₂₁', hwu₂, fun z hz ↦ ?_⟩
            rcases (hs₁_mem_iff z.1).mp z.2 with hzw | ⟨hzs, _⟩
            · exact (hz.ne (Subtype.ext hzw.symm)).elim
            · exact Subtype.ext ((huniq_out w hw_not).unique ⟨hzs, hz⟩ ⟨u₂.2, hwu₂⟩)
          have hdel₂ := lemma_2_5 Φ₁' hw_pend (show Φ₁'.graph.Adj w₁' u₂₁' from hwu₂)
          have hiso₂ : (Φ₁'.deleteVerts {w₁', u₂₁'}).rowLeftRank =
              (Φ.induce (s₂' : Set V)).rowLeftRank := by
            refine rowLeftRank_eq_of_induce_equiv _ _
              { toFun := fun z ↦ ⟨z.1.1, by
                  rw [Finset.mem_coe, hs₂_mem_iff]
                  rcases (hs₁_mem_iff z.1.1).mp z.1.2 with hzw | ⟨hzs, h1⟩
                  · exact (z.2 (Or.inl (Subtype.ext hzw))).elim
                  · exact ⟨hzs, h1, fun h2 ↦ z.2 (Or.inr (Subtype.ext h2))⟩⟩
                invFun := fun z ↦ ⟨⟨z.1, by
                  obtain ⟨hzs, h1, _⟩ := (hs₂_mem_iff z.1).mp z.2
                  exact (hs₁_mem_iff z.1).mpr (Or.inr ⟨hzs, h1⟩)⟩, by
                  obtain ⟨hzs, _, h2⟩ := (hs₂_mem_iff z.1).mp z.2
                  rintro (h1' | h2')
                  · have hzw : z.1 = w := congrArg Subtype.val h1'
                    exact hw_not (hzw ▸ hzs)
                  · exact h2 (congrArg Subtype.val h2')⟩
                left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
                right_inv := fun _ ↦ Subtype.ext rfl }
              (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
          have hdel_H : (Φ.induce (s : Set V)).rowLeftRank =
              ((Φ.induce (s : Set V)).deleteVerts {u₁, u₂}).rowLeftRank + 2 := by
            let Φs := Φ.induce (s : Set V)
            have hpend_s : Φs.graph.IsPendant u₁ := by
              convert hpend₁
              exact QuatUnitGainGraph.induce_graph Φ (s : Set V)
            exact lemma_2_5 Φs hpend_s hu₁₂
          have hiso_H : ((Φ.induce (s : Set V)).deleteVerts {u₁, u₂}).rowLeftRank =
              (Φ.induce (s₂' : Set V)).rowLeftRank := by
            refine rowLeftRank_eq_of_induce_equiv _ _
              { toFun := fun z ↦ ⟨z.1.1, by
                  rw [Finset.mem_coe, hs₂_mem_iff]
                  exact ⟨z.1.2, fun h1 ↦ z.2 (Or.inl (Subtype.ext h1)),
                    fun h2 ↦ z.2 (Or.inr (Subtype.ext h2))⟩⟩
                invFun := fun z ↦ ⟨⟨z.1, ((hs₂_mem_iff z.1).mp z.2).1⟩, by
                  obtain ⟨_, h1, h2⟩ := (hs₂_mem_iff z.1).mp z.2
                  rintro (h1' | h2')
                  · exact h1 (congrArg Subtype.val h1')
                  · exact h2 (congrArg Subtype.val h2')⟩
                left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
                right_inv := fun _ ↦ Subtype.ext rfl }
              (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
          have hle₄ : Φ₄.rowLeftRank ≤ Φ.rowLeftRank := lemma_2_3_induce Φ (s' : Set V)
          have hrank₁ : (Φ₄.deleteVerts {v', u₁'}).rowLeftRank =
              (Φ.induce (s₂' : Set V)).rowLeftRank + 2 := by
            rw [hiso₁]; exact hdel₂.trans (congrArg (· + 2) hiso₂)
          have hrank_H : Φ.rowLeftRank = (Φ.induce (s₂' : Set V)).rowLeftRank + 2 := by
            rw [← hs_rank, hdel_H, hiso_H]
          have hle_eq : Φ₄.rowLeftRank = Φ.rowLeftRank + 2 := by
            calc
              Φ₄.rowLeftRank = (Φ₄.deleteVerts {v', u₁'}).rowLeftRank + 2 := hdel₁
              _ = ((Φ.induce (s₂' : Set V)).rowLeftRank + 2) + 2 := by rw [hrank₁]
              _ = Φ.rowLeftRank + 2 := by rw [hrank_H]
          omega
        let A : Finset V := insert u₁.1 N₂
        let B : Finset V := insert u₂.1 N₁
        have hu₁_not_N₂ : u₁.1 ∉ N₂ := fun h ↦ (Finset.mem_filter.mp h).2.1 u₁.2
        have hu₂_not_N₁ : u₂.1 ∉ N₁ := fun h ↦ (Finset.mem_filter.mp h).2.1 u₂.2
        have hA_card : A.card = Δ := by
          rw [Finset.card_insert_of_notMem hu₁_not_N₂, hN₂_card]
          omega
        have hB_card : B.card = Δ := by
          rw [Finset.card_insert_of_notMem hu₂_not_N₁, hN₁_card]
          omega
        have hAB_adj : ∀ a ∈ A, ∀ b ∈ B, Φ.graph.Adj a b := by
          intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl | haN₂ <;>
            rcases Finset.mem_insert.mp hb with rfl | hbN₁
          · exact hu₁₂
          · exact (Finset.mem_filter.mp hbN₁).2.2
          · exact (Finset.mem_filter.mp haN₂).2.2.symm
          · exact (hcross_adj b hbN₁ a haN₂).symm
        have hnbr_A : ∀ a ∈ A, Φ.graph.neighborFinset a = B := fun a ha ↦ by
          refine (Finset.eq_of_subset_of_card_le (fun b hb ↦ ?_) ?_).symm
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hAB_adj a ha b hb)
          · rw [SimpleGraph.card_neighborFinset_eq_degree, hB_card]
            exact Φ.graph.degree_le_maxDegree a
        have hnbr_B : ∀ b ∈ B, Φ.graph.neighborFinset b = A := fun b hb ↦ by
          refine (Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) ?_).symm
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hAB_adj a ha b hb).symm
          · rw [SimpleGraph.card_neighborFinset_eq_degree, hA_card]
            exact Φ.graph.degree_le_maxDegree b
        have hAB_disj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro x hxA hxB
          rcases Finset.mem_insert.mp hxA with rfl | hxN₂
          · rcases Finset.mem_insert.mp hxB with hx12 | hxN₁
            · exact hu₁₂.ne (Subtype.ext hx12)
            · exact (Finset.mem_filter.mp hxN₁).2.1 u₁.2
          · rcases Finset.mem_insert.mp hxB with rfl | hxN₁
            · exact (Finset.mem_filter.mp hxN₂).2.1 u₂.2
            · have hu_eq : u₁.1 = u₂.1 :=
                (huniq_out x (Finset.mem_filter.mp hxN₁).2.1).unique
                  ⟨u₁.2, (Finset.mem_filter.mp hxN₁).2.2.symm⟩
                  ⟨u₂.2, (Finset.mem_filter.mp hxN₂).2.2.symm⟩
              exact hu₁₂.ne (Subtype.ext hu_eq)
        have hC_eq : ∀ z : V, z ∈ C.supp ↔ z ∈ A ∨ z ∈ B := by
          intro z
          constructor
          · intro hzC
            have hreach : Φ.graph.Reachable u₁.1 z := by
              rw [← hu₁_C] at hzC
              exact SimpleGraph.ConnectedComponent.exact hzC.symm
            obtain ⟨p⟩ := hreach
            suffices ∀ {a b : V} (q : Φ.graph.Walk a b), (a ∈ A ∨ a ∈ B) → (b ∈ A ∨ b ∈ B) from
              this p (Or.inl (Finset.mem_insert_self _ _))
            intro a b q
            induction q with
            | nil => exact id
            | @cons a b' _ hab' _ ih =>
              intro ha; apply ih
              rcases ha with haA | haB
              · right; rw [← hnbr_A a haA, SimpleGraph.mem_neighborFinset]; exact hab'
              · left; rw [← hnbr_B a haB, SimpleGraph.mem_neighborFinset]; exact hab'
          · rintro (hzA | hzB)
            · have hreach : Φ.graph.Reachable u₁.1 z := by
                have h1 : Φ.graph.Adj u₁.1 u₂.1 := hu₁₂
                have h2 : Φ.graph.Adj u₂.1 z :=
                  (hAB_adj z hzA u₂.1 (Finset.mem_insert_self _ _)).symm
                exact h1.reachable.trans h2.reachable
              rw [← hu₁_C]
              exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
            · have hreach : Φ.graph.Reachable u₁.1 z :=
                (hAB_adj u₁.1 (Finset.mem_insert_self _ _) z hzB).reachable
              rw [← hu₁_C]
              exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
        let eA : A ≃ Fin Δ := Fintype.equivFinOfCardEq (by simp [hA_card])
        let eB : B ≃ Fin Δ := Fintype.equivFinOfCardEq (by simp [hB_card])
        let eC : C.supp ≃ Fin Δ ⊕ Fin Δ :=
          { toFun := fun z ↦
              if hz : z.1 ∈ A then Sum.inl (eA ⟨z.1, hz⟩)
              else Sum.inr (eB ⟨z.1, (hC_eq z.1).mp z.2 |>.resolve_left hz⟩)
            invFun := fun x ↦ match x with
              | Sum.inl i => ⟨(eA.symm i).1, (hC_eq _).mpr (Or.inl (eA.symm i).2)⟩
              | Sum.inr j => ⟨(eB.symm j).1, (hC_eq _).mpr (Or.inr (eB.symm j).2)⟩
            left_inv := fun z ↦ by
              by_cases hz : z.1 ∈ A
              · simp [hz]
              · simp [hz]
            right_inv := fun x ↦ by
              rcases x with i | j
              · simp [(eA.symm i).2]
              · have hnot : (eB.symm j).1 ∉ A := fun hA ↦
                  Finset.disjoint_left.mp hAB_disj hA (eB.symm j).2
                simp [hnot] }
        refine ⟨{
          toEquiv := eC
          map_rel_iff' := by
            intro x y
            by_cases hx : x.1 ∈ A <;> by_cases hy : y.1 ∈ A
            · have hnadj : ¬ Φ.graph.Adj x.1 y.1 := by
                intro h
                have hyB : y.1 ∈ B := by
                  rw [← hnbr_A x.1 hx, SimpleGraph.mem_neighborFinset]; exact h
                exact Finset.disjoint_left.mp hAB_disj hy hyB
              simpa [eC, hx, hy] using hnadj
            · have hyB : y.1 ∈ B := ((hC_eq y.1).mp y.2).resolve_left hy
              simpa [eC, hx, hy] using hAB_adj x.1 hx y.1 hyB
            · have hxB : x.1 ∈ B := ((hC_eq x.1).mp x.2).resolve_left hx
              simpa [eC, hx, hy] using (hAB_adj y.1 hy x.1 hxB).symm
            · have hxB : x.1 ∈ B := ((hC_eq x.1).mp x.2).resolve_left hx
              have hnadj : ¬ Φ.graph.Adj x.1 y.1 := by
                intro h
                have hyA : y.1 ∈ A := by
                  rw [← hnbr_B x.1 hxB, SimpleGraph.mem_neighborFinset]; exact h
                exact hy hyA
              simpa [eC, hx, hy] using hnadj }⟩
      have hcard_c : ∀ C : Φ.graph.ConnectedComponent, Fintype.card C.supp = 2 * Δ := fun C ↦ by
        obtain ⟨e⟩ := hcomp_kdd C
        rw [Fintype.card_congr e.toEquiv, Fintype.card_sum, Fintype.card_fin, two_mul]
      have hcard_total : Fintype.card V = Fintype.card Φ.graph.ConnectedComponent * (2 * Δ) := by
        let eV : V ≃ (Σ C : Φ.graph.ConnectedComponent, C.supp) :=
          { toFun := fun v ↦ ⟨Φ.graph.connectedComponentMk v, ⟨v, rfl⟩⟩
            invFun := fun p ↦ p.2.1
            left_inv := fun _ ↦ rfl
            right_inv := by rintro ⟨C, v, hv⟩; subst hv; rfl }
        rw [Fintype.card_congr eV, Fintype.card_sigma]
        simp_rw [hcard_c]
        simp
      have hrank_comp_ge : ∀ C : Φ.graph.ConnectedComponent, 2 ≤ (Φ.induce C.supp).rowLeftRank := by
        intro C
        have hno_iso_C : ∀ v : C.supp, ¬ (Φ.induce C.supp).graph.IsIsolated v := by
          intro v hv
          obtain ⟨e⟩ := hcomp_kdd C
          rcases hwe : e v with a | b
          · have hadj : (completeBipartiteGraph (Fin Δ) (Fin Δ)).Adj (e v)
                (Sum.inr ⟨0, by omega⟩) := by rw [hwe]; simp
            have hadj' : (Φ.induce C.supp).graph.Adj v (e.symm (Sum.inr ⟨0, by omega⟩)) := by
              rw [QuatUnitGainGraph.induce_graph, ← e.map_adj_iff]
              simpa using hadj
            exact hv _ hadj'
          · have hadj : (completeBipartiteGraph (Fin Δ) (Fin Δ)).Adj (e v)
                (Sum.inl ⟨0, by omega⟩) := by rw [hwe]; simp
            have hadj' : (Φ.induce C.supp).graph.Adj v (e.symm (Sum.inl ⟨0, by omega⟩)) := by
              rw [QuatUnitGainGraph.induce_graph, ← e.map_adj_iff]
              simpa using hadj
            exact hv _ hadj'
        have h32 := theorem_3_2_mul (Φ.induce C.supp) hno_iso_C
        have hmax_C : (Φ.induce C.supp).graph.maxDegree = Δ := by
          obtain ⟨e⟩ := hcomp_kdd C
          have hiso_g : (Φ.induce C.supp).graph ≃g completeBipartiteGraph (Fin Δ) (Fin Δ) := by
            rw [QuatUnitGainGraph.induce_graph]; exact e
          have : Nonempty (Fin Δ ⊕ Fin Δ) := ⟨Sum.inl ⟨0, by omega⟩⟩
          rw [hiso_g.maxDegree_eq]
          have hregK : (completeBipartiteGraph (Fin Δ) (Fin Δ)).IsRegularOfDegree Δ := fun x ↦ by
            rcases x with a | b
            · have hnf : (completeBipartiteGraph (Fin Δ) (Fin Δ)).neighborFinset (Sum.inl a) =
                  Finset.univ.image Sum.inr := by
                ext y; rcases y with c | c <;> simp [SimpleGraph.mem_neighborFinset]
              rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
                Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
                Fintype.card_fin]
            · have hnf : (completeBipartiteGraph (Fin Δ) (Fin Δ)).neighborFinset (Sum.inr b) =
                  Finset.univ.image Sum.inl := by
                ext y; rcases y with c | c <;> simp [SimpleGraph.mem_neighborFinset]
              rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
                Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
                Fintype.card_fin]
          exact hregK.maxDegree_eq
        rw [hcard_c C, hmax_C] at h32
        nlinarith
      have hadd := lemma_2_6_a Φ
      have hsum_comp : ∑ C : Φ.graph.ConnectedComponent, (Φ.induce C.supp).rowLeftRank =
          Fintype.card Φ.graph.ConnectedComponent * 2 := by
        have hsum_congr :
            Φ.rowLeftRank = ∑ C : Φ.graph.ConnectedComponent, (Φ.induce C.supp).rowLeftRank := by
          rw [hadd]
          exact sum_cc_fintype_congr Φ.graph _ _ _ _ fun C ↦ rowLeftRank_fintype_congr _ _ _
        have hmul : (∑ C : Φ.graph.ConnectedComponent, (Φ.induce C.supp).rowLeftRank) * Δ =
            (Fintype.card Φ.graph.ConnectedComponent * 2) * Δ := by
          calc
            (∑ C : Φ.graph.ConnectedComponent, (Φ.induce C.supp).rowLeftRank) * Δ
                = Φ.rowLeftRank * Δ := by rw [← hsum_congr]
            _ = Fintype.card V := heq
            _ = Fintype.card Φ.graph.ConnectedComponent * (2 * Δ) := hcard_total
            _ = (Fintype.card Φ.graph.ConnectedComponent * 2) * Δ := by ring
        exact Nat.eq_of_mul_eq_mul_right hΔ_pos hmul
      have hrank_comp_eq : ∀ C : Φ.graph.ConnectedComponent, (Φ.induce C.supp).rowLeftRank = 2 := by
        intro C
        have hsub : ∑ C' ∈ Finset.univ.erase C, 2 ≤
            ∑ C' ∈ Finset.univ.erase C, (Φ.induce C'.supp).rowLeftRank :=
          Finset.sum_le_sum fun C' _ ↦ hrank_comp_ge C'
        have hsum_2 : ∑ _C' : Φ.graph.ConnectedComponent, 2 =
            Fintype.card Φ.graph.ConnectedComponent * 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C)] at hsum_comp hsum_2
        have hge := hrank_comp_ge C
        omega
      intro C
      refine ⟨hcomp_kdd C, ?_⟩
      obtain ⟨e⟩ := hcomp_kdd C
      let Φc : QuatUnitGainGraph (Fin Δ ⊕ Fin Δ) := (Φ.induce C.supp).comap e.symm.toEquiv
      let eIso := (Φ.induce C.supp).comapIso e.symm.toEquiv
      have hgraph_c : Φc.graph = completeBipartiteGraph (Fin Δ) (Fin Δ) := by
        ext x y; exact e.symm.map_adj_iff (v := x) (w := y)
      have hr_c : Φc.rowLeftRank = 2 := eIso.rowLeftRank_eq.trans (hrank_comp_eq C)
      have hall_c := (lemma_3_1 hΔ2 hΔ2 Φc hgraph_c).mp hr_c
      intro u₁ v₁ u₂ v₂ hu hv h₁ h₂ h₃ h₄
      have hadj : ∀ {a b : C.supp},
          (Φ.induce C.supp).graph.Adj a b → Φc.graph.Adj (e a) (e b) := by
        intro a b h
        rw [hgraph_c]
        exact e.map_adj_iff.mpr h
      have h' := hall_c (e u₁) (e v₁) (e u₂) (e v₂)
        (fun h ↦ hu (e.injective h)) (fun h ↦ hv (e.injective h))
        (hadj h₁) (hadj h₂) (hadj h₃) (hadj h₄)
      have hgain_eq : ∀ a b : C.supp, Φc.gain (e a) (e b) = (Φ.induce C.supp).gain a b := by
        intro a b
        have heq_ab : Φc.gain (e a) (e b) =
            (Φ.induce C.supp).gain (e.symm (e a)) (e.symm (e b)) :=
          (eIso.map_gain' (e a) (e b)).symm
        simpa using heq_ab
      simpa only [QuatUnitGainGraph.isType1FourCycle_def, QuatUnitGainGraph.fourCycleGain_def,
        hgain_eq] using h'
  · intro hall
    have hadd := lemma_2_6_a Φ
    have hcard_c : ∀ C : Φ.graph.ConnectedComponent,
        Fintype.card C.supp = 2 * Φ.graph.maxDegree := fun C ↦ by
      obtain ⟨⟨e⟩, _⟩ := hall C
      rw [Fintype.card_congr e.toEquiv, Fintype.card_sum, Fintype.card_fin, two_mul]
    have hcard_total : Fintype.card V = ∑ C : Φ.graph.ConnectedComponent, Fintype.card C.supp := by
      let eV : V ≃ (Σ C : Φ.graph.ConnectedComponent, C.supp) :=
        { toFun := fun v ↦ ⟨Φ.graph.connectedComponentMk v, ⟨v, rfl⟩⟩
          invFun := fun p ↦ p.2.1
          left_inv := fun _ ↦ rfl
          right_inv := by rintro ⟨C, v, hv⟩; subst hv; rfl }
      rw [Fintype.card_congr eV, Fintype.card_sigma]
    rw [hadd, Finset.sum_mul, hcard_total]
    refine sum_cc_fintype_congr Φ.graph _ _ _ _ fun C ↦ ?_
    obtain ⟨hiso, h4⟩ := hall C
    rw [rowLeftRank_fintype_congr _ _ _, rank_kdd_component Φ Φ.graph.maxDegree C hiso h4,
      hcard_c C]

/-- **Theorem 3.3 (`th:3.3`)**: Let `Φ` be a nonempty quaternion unit gain graph on `n` vertices
with no isolated vertices and maximum degree `Δ`. Then `r(Φ) = n / Δ` if and only if every
connected component of `Φ` has underlying graph isomorphic to `K_{Δ,Δ}` and every `4`-cycle
(if `Δ ≥ 2`) is of Type 1. -/
theorem theorem_3_3 {V : Type*} [Fintype V] [Nonempty V] (Φ : QuatUnitGainGraph V)
    [DecidableRel Φ.graph.Adj] (hno_iso : ∀ v : V, ¬ Φ.graph.IsIsolated v) :
    (Φ.rowLeftRank : ℚ) = (Fintype.card V : ℚ) / (Φ.graph.maxDegree : ℚ) ↔
      ∀ C : Φ.graph.ConnectedComponent,
        Nonempty ((Φ.graph.induce C.supp) ≃g
          completeBipartiteGraph (Fin Φ.graph.maxDegree) (Fin Φ.graph.maxDegree)) ∧
          (Φ.induce C.supp).AllFourCyclesType1 := by
  let v₀ : V := Classical.arbitrary V
  have hΔ_pos : 0 < Φ.graph.maxDegree := by
    obtain ⟨w, hvw⟩ := (SimpleGraph.exists_adj_iff_not_isIsolated).mpr (hno_iso v₀)
    have h1 : 0 < Φ.graph.degree v₀ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw⟩
    exact lt_of_lt_of_le h1 (Φ.graph.degree_le_maxDegree v₀)
  have hΔ_ne0_q : (Φ.graph.maxDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hΔ_pos.ne'
  rw [eq_div_iff hΔ_ne0_q]
  have hcast : ((Φ.rowLeftRank : ℚ) * (Φ.graph.maxDegree : ℚ) = (Fintype.card V : ℚ)) ↔
      Φ.rowLeftRank * Φ.graph.maxDegree = Fintype.card V := by
    exact_mod_cast Iff.rfl
  exact hcast.trans (theorem_3_3_mul Φ hno_iso)

end GeneralLowerBound

end Papers.arxiv_2504_06674
