module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Huszár, Clément Maria, "On Sparse
   Representations of 3-Manifolds", arXiv:2512.05779 (v2), https://arxiv.org/abs/2512.05779,
   DOI: https://doi.org/10.4230/LIPIcs.SoCG.2026.58. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2512_05779.SpineFace

/-!
# 1-Skeleton of a Triangulated Spine 2-Face and Degree Bounds (Proposition 7)

This module formalizes the $1$-skeleton simple graph `spineFaceGraph k` of the triangulated $k$-gon
$2$-face $F$ of the dual spine $S(\mathcal{T})$, its wheel-regime vertex degrees for
$3 \le k \le 9$, and Proposition 7 (`\label{prop:maxdeg}`, `retriangulate.tex`, lines 37 and
42–46) in Kristóf Huszár and Clément Maria, *On Sparse Representations of 3-Manifolds*
(`arXiv:2512.05779v2`), under standard Lean axioms:

1. **Wheel-regime $1$-skeleton degrees (`spineFaceGraph_wheel_degrees`, $3 \le k \le 9$)**:
   $k$ triangles, central degree $\deg(w) = k$, boundary degrees $\deg(u_i) = 3$, and maximum
   degree $\max\{k, 3\} = k \le 9$.
2. **Annulus-wheel $1$-skeleton degrees and Proposition 7 (`\label{prop:maxdeg}`, $k > 9$)**:
   - $k + 2 m_F$ triangles (`card_spineFaceTri` from `SpineFace`),
   - central vertex degree $\deg(w) = m_F$ (`spineFaceGraph_degree_center`),
   - boundary vertex degrees $\deg(u_i) \in \{3, 4\}$ (`spineFaceGraph_degree_bdry`),
   - inner-ring vertex degrees $\deg(v_\ell) = \mathrm{spineSectorLen}\ \ell + 4 \le d_F + 3$
     (`spineFaceGraph_degree_ring`, `spineFaceGraph_degree_ring_le`), attained at $v_0$
     (`spineFaceGraph_degree_ring_zero`),
   - maximum degree $\Delta(\mathrm{spineFaceGraph}\ k) = \max\{m_F, d_F + 3\}$
     (`spineFaceGraph_maxDegree`, `spineFaceGraph_prop_maxdeg`).

## Main declarations

* `Papers.arxiv_2512_05779.spineFaceGraph`,
  `Papers.arxiv_2512_05779.spineFaceGraph_adj_iff`:
  the $1$-skeleton `SimpleGraph (SpineFaceVert k)` of the triangulated $k$-gon spine $2$-face.
* `Papers.arxiv_2512_05779.spineFaceGraph_wheel_degrees`:
  exact vertex degrees and maximum degree in the wheel regime $3 \le k \le 9$.
* `Papers.arxiv_2512_05779.spineFaceGraph_degree_center`,
  `Papers.arxiv_2512_05779.spineFaceGraph_degree_bdry`,
  `Papers.arxiv_2512_05779.spineFaceGraph_degree_ring`,
  `Papers.arxiv_2512_05779.spineFaceGraph_degree_ring_le`,
  `Papers.arxiv_2512_05779.spineFaceGraph_degree_ring_zero`,
  `Papers.arxiv_2512_05779.spineFaceGraph_maxDegree`,
  `Papers.arxiv_2512_05779.spineFaceGraph_prop_maxdeg`:
  Proposition 7.

## Source correspondence

* `retriangulate.tex`, lines 37 and 42–46:
  - Wheel triangulation for $k \le 9$ (line 37): `spineFaceGraph_wheel_degrees`.
  - `\label{prop:maxdeg}` (lines 42–46): `spineFaceGraph`, `spineFaceGraph_degree_center`,
    `spineFaceGraph_degree_bdry`, `spineFaceGraph_degree_ring`, `spineFaceGraph_degree_ring_le`,
    `spineFaceGraph_degree_ring_zero`, `spineFaceGraph_maxDegree`, `spineFaceGraph_prop_maxdeg`.
-/

public section

namespace Papers.arxiv_2512_05779

/-! ### 1. The 1-Skeleton Simple Graph and Wheel-Regime Degrees ($3 \le k \le 9$) -/

/-- The $1$-skeleton simple graph of the triangulated $k$-gon spine $2$-face $F$: two distinct
vertices are adjacent iff they belong to a common triangle of `SpineFaceTri k`. -/
def spineFaceGraph (k : ℕ) : SimpleGraph (SpineFaceVert k) where
  Adj x y := x ≠ y ∧ ∃ t : SpineFaceTri k, x ∈ Set.range t.verts ∧ y ∈ Set.range t.verts
  symm := ⟨fun _ _ ⟨hne, t, hx, hy⟩ ↦ ⟨hne.symm, t, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem spineFaceGraph_adj_iff {k : ℕ} (x y : SpineFaceVert k) :
    (spineFaceGraph k).Adj x y ↔
      x ≠ y ∧ ∃ t : SpineFaceTri k, x ∈ Set.range t.verts ∧ y ∈ Set.range t.verts :=
  Iff.rfl

instance instDecidableRelSpineFaceGraphAdj (k : ℕ) : DecidableRel (spineFaceGraph k).Adj :=
  fun x y ↦ decidable_of_iff
    (x ≠ y ∧ ∃ t : SpineFaceTri k, (∃ c : Fin 3, t.verts c = x) ∧ (∃ c : Fin 3, t.verts c = y))
    (by simp [Set.mem_range])

/-- **Wheel-regime $1$-skeleton degrees ($3 \le k \le 9$, `retriangulate.tex` line 37)**:
`Fintype.card (SpineFaceTri k) = k`, degree of `.center` is $k$, degree of every `.bdry i` is $3$,
and maximum degree is $\max\{k, 3\} = k \le 9$. -/
theorem spineFaceGraph_wheel_degrees {k : ℕ} (hk3 : 3 ≤ k) (hk9 : k ≤ 9) :
    Fintype.card (SpineFaceTri k) = k ∧
      (spineFaceGraph k).degree .center = k ∧
      (∀ i : Fin k, (spineFaceGraph k).degree (.bdry i) = 3) ∧
      (spineFaceGraph k).maxDegree = max k 3 := by
  have : NeZero k := ⟨by omega⟩
  have htri : Fintype.card (SpineFaceTri k) = k := by simp [hk9]
  have hcenter : (spineFaceGraph k).degree .center = k := by
    have hnb : (spineFaceGraph k).neighborFinset .center =
        Finset.univ.map ⟨SpineFaceVert.bdry, fun _ _ h ↦ SpineFaceVert.bdry.inj h⟩ := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, spineFaceGraph_adj_iff, Finset.mem_map,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, t, _, hy⟩
        cases t with
        | bdryTri j =>
          rw [SpineFaceTri.mem_range_verts_bdryTri] at hy
          rcases hy with hy | rfl | rfl
          · simp [hk9] at hy; exact absurd hy.symm hne
          · exact ⟨j, rfl⟩
          · exact ⟨spineNextFin j, rfl⟩
        | transTri l => exact absurd (nine_lt_of_spineRingCount_pos l.pos) (by omega)
        | wheelTri l => exact absurd (nine_lt_of_spineRingCount_pos l.pos) (by omega)
      · rintro ⟨i, rfl⟩
        exact ⟨(fun h ↦ nomatch h), .bdryTri i, ⟨0, by simp [hk9]⟩, ⟨1, by simp; rfl⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_fin]
  have hbdry : ∀ i : Fin k, (spineFaceGraph k).degree (.bdry i) = 3 := by
    intro i
    have hnb : (spineFaceGraph k).neighborFinset (.bdry i) =
        {.center, .bdry (spineNextFin i), .bdry (spinePrevFin i)} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, spineFaceGraph_adj_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hne, t, hi, hy⟩
        cases t with
        | bdryTri j =>
          simp only [SpineFaceTri.mem_range_verts_bdryTri, hk9, ↓reduceDIte] at hi hy
          rcases hi with hi | hj | hj
          · cases hi
          · injection hj with hj'; subst hj'
            rcases hy with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd rfl hne
            · exact Or.inr (Or.inl rfl)
          · injection hj with hj'
            have hj_eq : j = spinePrevFin i := (spineNextFin_eq_iff j i).mp hj'.symm
            subst hj_eq
            rcases hy with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)
            · rw [spineNextFin_spinePrevFin] at hne; exact absurd rfl hne
        | transTri l => exact absurd (nine_lt_of_spineRingCount_pos l.pos) (by omega)
        | wheelTri l => exact absurd (nine_lt_of_spineRingCount_pos l.pos) (by omega)
      · rintro (rfl | rfl | rfl)
        · exact ⟨(fun h ↦ nomatch h), .bdryTri i, ⟨1, by simp⟩, ⟨0, by simp [hk9]⟩⟩
        · exact ⟨fun h ↦ spineNextFin_ne_self (by omega) i (SpineFaceVert.bdry.inj h).symm,
            .bdryTri i, ⟨1, by simp⟩, ⟨2, by simp⟩⟩
        · exact ⟨fun h ↦ spinePrevFin_ne_self (by omega) i (SpineFaceVert.bdry.inj h).symm,
            .bdryTri (spinePrevFin i), ⟨2, by simp⟩, ⟨1, by simp⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [spineNextFin_ne_spinePrevFin hk3 i]
    · simp
  have hmax : (spineFaceGraph k).maxDegree = max k 3 := by
    apply le_antisymm
    · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
      cases v with
      | center => rw [hcenter]; exact le_max_left _ _
      | bdry i => rw [hbdry i]; exact le_max_right _ _
      | ring l => exact absurd (nine_lt_of_spineRingCount_pos l.pos) (by omega)
    · rw [max_eq_left hk3]
      exact hcenter.symm.trans_le ((spineFaceGraph k).degree_le_maxDegree SpineFaceVert.center)
  exact ⟨htri, hcenter, hbdry, hmax⟩

/-! ### 2. Annulus-Wheel Degrees and Proposition 7 (`\label{prop:maxdeg}`, $k > 9$) -/

/-- For $k > 9$, the central vertex $w$ has degree $m_F$ in `spineFaceGraph k`
(`retriangulate.tex`, Proposition 7, line 43). -/
theorem spineFaceGraph_degree_center {k : ℕ} (hk : 9 < k) :
    (spineFaceGraph k).degree .center = spineRingCount k := by
  have hk9 : ¬ k ≤ 9 := by omega
  have hnb : (spineFaceGraph k).neighborFinset .center =
      Finset.univ.map ⟨SpineFaceVert.ring, fun _ _ h ↦ SpineFaceVert.ring.inj h⟩ := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, spineFaceGraph_adj_iff, Finset.mem_map,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, t, hc, hy⟩
      cases t with
      | bdryTri j => rw [SpineFaceTri.mem_range_verts_bdryTri] at hc; simp [hk9] at hc
      | transTri l => rw [SpineFaceTri.mem_range_verts_transTri] at hc; simp at hc
      | wheelTri l =>
        rw [SpineFaceTri.mem_range_verts_wheelTri] at hy
        rcases hy with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact ⟨l, rfl⟩
        · exact ⟨spineNextFin l, rfl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨(fun h ↦ nomatch h), .wheelTri l, ⟨0, by simp⟩, ⟨1, by simp; rfl⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_fin]

/-- For $k > 9$, every boundary vertex $u_i$ has degree $3$ or $4$ in `spineFaceGraph k`
(`retriangulate.tex`, Proposition 7, line 43). -/
theorem spineFaceGraph_degree_bdry {k : ℕ} (hk : 9 < k) (i : Fin k) :
    (spineFaceGraph k).degree (.bdry i) = 3 ∨ (spineFaceGraph k).degree (.bdry i) = 4 := by
  have : NeZero k := ⟨by omega⟩
  have hk9 : ¬ k ≤ 9 := by omega
  have hnb : (spineFaceGraph k).neighborFinset (.bdry i) =
      {.bdry (spineNextFin i), .bdry (spinePrevFin i),
        .ring (spineSectorOf hk i), .ring (spineSectorOf hk (spinePrevFin i))} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, spineFaceGraph_adj_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hne, t, hi, hy⟩
      cases t with
      | bdryTri j =>
        simp only [SpineFaceTri.mem_range_verts_bdryTri, hk9, ↓reduceDIte] at hi hy
        rcases hi with hi | hj | hj
        · cases hi
        · injection hj with hj'; subst hj'
          rcases hy with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd rfl hne
          · exact Or.inl rfl
        · injection hj with hj'
          have hj_eq : j = spinePrevFin i := (spineNextFin_eq_iff j i).mp hj'.symm
          subst hj_eq
          rcases hy with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inl rfl)
          · rw [spineNextFin_spinePrevFin] at hne; exact absurd rfl hne
      | transTri l =>
        simp only [SpineFaceTri.mem_range_verts_transTri] at hi hy
        rcases hi with hi | hb | hi
        · cases hi
        · injection hb with hb'
          have hl : l = spineSectorOf hk (spinePrevFin i) := by
            rw [hb', spineSectorOf_prev_spineTransBdryIdx]
          have hnext_l : spineNextFin l = spineSectorOf hk i := by
            rw [hb', spineSectorOf_spineTransBdryIdx]
          rcases hy with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (congrArg SpineFaceVert.ring hl)))
          · exact absurd (congrArg SpineFaceVert.bdry hb') hne
          · exact Or.inr (Or.inr (Or.inl (congrArg SpineFaceVert.ring hnext_l)))
        · cases hi
      | wheelTri l => rw [SpineFaceTri.mem_range_verts_wheelTri] at hi; simp at hi
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨fun h ↦ spineNextFin_ne_self (by omega) i (SpineFaceVert.bdry.inj h).symm,
          .bdryTri i, ⟨1, by simp⟩, ⟨2, by simp⟩⟩
      · exact ⟨fun h ↦ spinePrevFin_ne_self (by omega) i (SpineFaceVert.bdry.inj h).symm,
          .bdryTri (spinePrevFin i), ⟨2, by simp⟩, ⟨1, by simp⟩⟩
      · exact ⟨(fun h ↦ nomatch h), .bdryTri i, ⟨1, by simp⟩, ⟨0, by simp [hk9]⟩⟩
      · exact ⟨(fun h ↦ nomatch h), .bdryTri (spinePrevFin i), ⟨2, by simp⟩, ⟨0, by simp [hk9]⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem]
  · by_cases hsec : spineSectorOf hk i = spineSectorOf hk (spinePrevFin i)
    · rw [hsec, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
      exact Or.inl rfl
    · rw [Finset.card_insert_of_notMem (by simp [hsec]), Finset.card_singleton]
      exact Or.inr rfl
  · simp
  · simp [spineNextFin_ne_spinePrevFin (by omega) i]

private def ringNeighborFun {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k))
    (r : Fin (spineSectorLen hk l + 4)) : SpineFaceVert k :=
  if h0 : r.1 = 0 then .center
  else if h1 : r.1 = 1 then .ring (spineNextFin l)
  else if h2 : r.1 = 2 then .ring (spinePrevFin l)
  else if h3 : r.1 = 3 then .bdry (spineTransBdryIdx hk l)
  else .bdry ⟨l.1 * Nat.sqrt k + (r.1 - 4), add_lt_of_lt_spineSectorLen hk l (by omega)⟩

private def ringNeighborEmb {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) :
    Fin (spineSectorLen hk l + 4) ↪ SpineFaceVert k where
  toFun := ringNeighborFun hk l
  inj' r₁ r₂ h := by
    have hm4 : 4 ≤ spineRingCount k := four_le_spineRingCount hk
    have hs3 : 3 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
    have hlen_le := (spineSectorLen_pos_and_le hk l).2
    have htrans_ne : ∀ {q : ℕ}, q < spineSectorLen hk l →
        (spineTransBdryIdx hk l).1 ≠ l.1 * Nat.sqrt k + q := fun {q} hq heq ↦ by
      by_cases hl : l.1 + 1 < spineRingCount k
      · rw [val_spineTransBdryIdx_of_lt hk hl, add_one_mul] at heq; omega
      · rw [val_spineTransBdryIdx_of_not_lt hk hl] at heq
        have hl3 : 3 ≤ l.1 := by omega
        nlinarith
    ext; dsimp only [ringNeighborFun] at h
    split_ifs at h <;> first
      | omega
      | cases h
      | exact absurd (SpineFaceVert.ring.inj h) (spineNextFin_ne_spinePrevFin (by omega) l)
      | exact absurd (SpineFaceVert.ring.inj h).symm (spineNextFin_ne_spinePrevFin (by omega) l)
      | exact absurd (congrArg Fin.val (SpineFaceVert.bdry.inj h)) (htrans_ne (by omega))
      | exact absurd (congrArg Fin.val (SpineFaceVert.bdry.inj h)).symm (htrans_ne (by omega))
      | (have hv := congrArg Fin.val (SpineFaceVert.bdry.inj h); dsimp only at hv; omega)

@[simp]
private lemma ringNeighborEmb_apply {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k))
    (r : Fin (spineSectorLen hk l + 4)) :
    ringNeighborEmb hk l r = ringNeighborFun hk l r := rfl

/-- Exact degree `spineSectorLen hk l + 4` of each inner-ring vertex `.ring l` ($k > 9$). -/
theorem spineFaceGraph_degree_ring {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) :
    (spineFaceGraph k).degree (.ring l) = spineSectorLen hk l + 4 := by
  have : NeZero k := ⟨by omega⟩
  have hk9 : ¬ k ≤ 9 := by omega
  have hm2 : 2 ≤ spineRingCount k := by linarith [four_le_spineRingCount hk]
  have hlen_pos := (spineSectorLen_pos_and_le hk l).1
  have hnb : (spineFaceGraph k).neighborFinset (.ring l) =
      Finset.univ.map (ringNeighborEmb hk l) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, spineFaceGraph_adj_iff, Finset.mem_map,
      Finset.mem_univ, true_and, ringNeighborEmb_apply]
    constructor
    · rintro ⟨hne, t, hl, hy⟩
      cases t with
      | wheelTri l' =>
        simp only [SpineFaceTri.mem_range_verts_wheelTri] at hl hy
        rcases hl with hl | hl | hl
        · cases hl
        · injection hl with hl'; subst hl'
          rcases hy with rfl | rfl | rfl
          · exact ⟨⟨0, by omega⟩, rfl⟩
          · exact absurd rfl hne
          · exact ⟨⟨1, by omega⟩, rfl⟩
        · injection hl with hl'
          have hl_eq : l' = spinePrevFin l := (spineNextFin_eq_iff l' l).mp hl'.symm
          subst hl_eq
          rcases hy with rfl | rfl | rfl
          · exact ⟨⟨0, by omega⟩, rfl⟩
          · exact ⟨⟨2, by omega⟩, rfl⟩
          · rw [spineNextFin_spinePrevFin] at hne; exact absurd rfl hne
      | transTri l' =>
        simp only [SpineFaceTri.mem_range_verts_transTri] at hl hy
        rcases hl with hl | hl | hl
        · injection hl with hl'; subst hl'
          rcases hy with rfl | rfl | rfl
          · exact absurd rfl hne
          · exact ⟨⟨3, by omega⟩, rfl⟩
          · exact ⟨⟨1, by omega⟩, rfl⟩
        · cases hl
        · injection hl with hl'
          have hl_eq : l' = spinePrevFin l := (spineNextFin_eq_iff l' l).mp hl'.symm
          subst hl_eq
          rcases hy with rfl | rfl | rfl
          · exact ⟨⟨2, by omega⟩, rfl⟩
          · refine ⟨⟨4, by omega⟩, ?_⟩
            dsimp [ringNeighborFun]
            exact congrArg SpineFaceVert.bdry
              (Fin.ext (by dsimp only; simp [val_spineTransBdryIdx_prev hk l]))
          · rw [spineNextFin_spinePrevFin] at hne; exact absurd rfl hne
      | bdryTri j =>
        simp only [SpineFaceTri.mem_range_verts_bdryTri, hk9, ↓reduceDIte] at hl hy
        rcases hl with hl | hl | hl
        · injection hl with hl'
          rcases (spineSectorOf_eq_iff hk j l).mp hl'.symm with ⟨hlow, hhigh⟩
          let q := j.1 - l.1 * Nat.sqrt k
          have hq : q < spineSectorLen hk l := by omega
          have hj_eq : j = ⟨l.1 * Nat.sqrt k + q, add_lt_of_lt_spineSectorLen hk l hq⟩ := by
            ext; dsimp only; omega
          rcases hy with rfl | rfl | rfl
          · exact absurd (congrArg SpineFaceVert.ring hl') hne
          · refine ⟨⟨q + 4, by omega⟩, ?_⟩
            dsimp [ringNeighborFun]
            exact congrArg SpineFaceVert.bdry (by ext; dsimp only; omega)
          · by_cases hlast : q + 1 = spineSectorLen hk l
            · have hlast_eq : spineNextFin j = spineTransBdryIdx hk l := by
                rw [hj_eq]; exact spineNextFin_sector_last hk l hlast
              exact ⟨⟨3, by omega⟩, by dsimp [ringNeighborFun]; rw [hlast_eq]⟩
            · have hq1 : q + 1 < spineSectorLen hk l := by omega
              have hnext_eq : spineNextFin j =
                  ⟨l.1 * Nat.sqrt k + (q + 1), add_lt_of_lt_spineSectorLen hk l hq1⟩ := by
                rw [hj_eq]; exact (spineNextFin_sector_of_lt hk l hq1).1
              refine ⟨⟨q + 5, by omega⟩, ?_⟩
              dsimp [ringNeighborFun]
              exact congrArg SpineFaceVert.bdry (by rw [hnext_eq]; ext; dsimp only; omega)
        · cases hl
        · cases hl
    · rintro ⟨r, rfl⟩
      dsimp [ringNeighborFun]
      split_ifs with h0 h1 h2 h3
      · exact ⟨(fun h ↦ nomatch h), .wheelTri l, ⟨1, by simp⟩, ⟨0, by simp⟩⟩
      · exact ⟨fun h ↦ spineNextFin_ne_self hm2 l (SpineFaceVert.ring.inj h).symm,
          .wheelTri l, ⟨1, by simp⟩, ⟨2, by simp⟩⟩
      · exact ⟨fun h ↦ spinePrevFin_ne_self hm2 l (SpineFaceVert.ring.inj h).symm,
          .wheelTri (spinePrevFin l), ⟨2, by simp⟩, ⟨1, by simp⟩⟩
      · exact ⟨(fun h ↦ nomatch h), .transTri l, ⟨0, by simp⟩, ⟨1, by simp⟩⟩
      · let idx : Fin k :=
          ⟨l.1 * Nat.sqrt k + (r.1 - 4), add_lt_of_lt_spineSectorLen hk l (by omega)⟩
        have hsec : spineSectorOf hk idx = l :=
          (spineSectorOf_eq_iff hk idx l).mpr
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _⟩
        exact ⟨(fun h ↦ nomatch h), .bdryTri idx, ⟨0, by simp [hk9, hsec]⟩, ⟨1, by simp [idx]⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_fin]

/-- For $k > 9$, every inner-ring vertex $v_\ell$ has degree at most $d_F + 3$ in
`spineFaceGraph k` (`retriangulate.tex`, Proposition 7, line 43). -/
theorem spineFaceGraph_degree_ring_le {k : ℕ} (hk : 9 < k) (l : Fin (spineRingCount k)) :
    (spineFaceGraph k).degree (.ring l) ≤ spineDegreeParam k + 3 := by
  rw [spineFaceGraph_degree_ring hk l, spineDegreeParam_def]
  have := (spineSectorLen_pos_and_le hk l).2; omega

lemma spineSectorLen_zero {k : ℕ} (hk : 9 < k) :
    spineSectorLen hk ⟨0, by linarith [four_le_spineRingCount hk]⟩ = Nat.sqrt k := by
  have hm : 4 ≤ spineRingCount k := four_le_spineRingCount hk
  have hb := (annulus_bounds_of_gt_nine hk).1
  rw [show spineDegreeParam k - 1 = Nat.sqrt k by rw [spineDegreeParam_def]; omega] at hb
  have hs_lt : Nat.sqrt k < k := by
    have := Nat.mul_le_mul_right (Nat.sqrt k) (show 1 ≤ spineRingCount k - 1 by omega); omega
  rw [spineSectorLen_def]; simp [min_eq_left hs_lt.le]

/-- Attainment of the sector-degree bound $d_F + 3$ at the first inner-ring vertex $v_0$
($k > 9$). -/
theorem spineFaceGraph_degree_ring_zero {k : ℕ} (hk : 9 < k) :
    (spineFaceGraph k).degree (.ring ⟨0, by linarith [four_le_spineRingCount hk]⟩) =
      spineDegreeParam k + 3 := by
  rw [spineFaceGraph_degree_ring hk ⟨0, by linarith [four_le_spineRingCount hk]⟩,
    spineSectorLen_zero hk, spineDegreeParam_def]

/-- For $k > 9$, the maximum degree of `spineFaceGraph k` is $\max\{m_F, d_F + 3\}$
(`retriangulate.tex`, Proposition 7, line 44). -/
theorem spineFaceGraph_maxDegree {k : ℕ} (hk : 9 < k) :
    (spineFaceGraph k).maxDegree = max (spineRingCount k) (spineDegreeParam k + 3) := by
  have hm : 4 ≤ spineRingCount k := four_le_spineRingCount hk
  apply le_antisymm
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
    cases v with
    | center => rw [spineFaceGraph_degree_center hk]; exact le_max_left _ _
    | bdry i => rcases spineFaceGraph_degree_bdry hk i with h3 | h4 <;> omega
    | ring l => exact (spineFaceGraph_degree_ring_le hk l).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [← spineFaceGraph_degree_center hk]
      exact (spineFaceGraph k).degree_le_maxDegree .center
    · rw [← spineFaceGraph_degree_ring_zero hk]
      exact (spineFaceGraph k).degree_le_maxDegree (.ring ⟨0, by omega⟩)

/-- **Proposition 7 (`\label{prop:maxdeg}`, `retriangulate.tex` lines 42–46)**:
for a $k$-gon spine $2$-face with $k > 9$, the triangulation has $k + 2 m_F$ triangles, boundary
vertices have degree $3$ or $4$, inner-ring vertices have degree at most $d_F + 3$ (attained at
$v_0$), the central vertex has degree $m_F$, and the $1$-skeleton maximum degree is
$\max\{m_F, d_F + 3\}$. -/
theorem spineFaceGraph_prop_maxdeg {k : ℕ} (hk : 9 < k) :
    Fintype.card (SpineFaceTri k) = k + 2 * spineRingCount k ∧
      (spineFaceGraph k).degree .center = spineRingCount k ∧
      (∀ i : Fin k, (spineFaceGraph k).degree (.bdry i) = 3 ∨
        (spineFaceGraph k).degree (.bdry i) = 4) ∧
      (∀ l : Fin (spineRingCount k),
        (spineFaceGraph k).degree (.ring l) ≤ spineDegreeParam k + 3) ∧
      (spineFaceGraph k).maxDegree = max (spineRingCount k) (spineDegreeParam k + 3) :=
  ⟨card_spineFaceTri k, spineFaceGraph_degree_center hk, spineFaceGraph_degree_bdry hk,
    spineFaceGraph_degree_ring_le hk, spineFaceGraph_maxDegree hk⟩

end Papers.arxiv_2512_05779
