/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Gupta, Gargi Lather, R. Balaji,
   "Trees with extremal Laplacian eigenvalue multiplicity", arXiv:2507.15472v1,
   https://arxiv.org/abs/2507.15472, DOI: https://doi.org/10.1016/j.disc.2026.115314.
   Original paper copyright (c) 2025 Vinayak Gupta, Gargi Lather, R. Balaji, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2507_15472.PathDistance

/-!
# Sufficiency of Pendant-Distance Congruences for Extremal Eigenvalue Multiplicity

This module proves the sufficiency direction of the Gupta–Lather–Balaji characterization of finite
non-path trees admitting a Laplacian eigenvalue of multiplicity `T.leaves.card - 1`:

1. **Multi-major sufficiency**
   (`Papers.«arxiv-2507.15472».exists_linearIndependent_laplacianEigenspace_of_leaves_dist_modEq`):
   if `T` is a finite tree with at least one major vertex (`T.majorVertices.Nonempty`) whose
   distinct leaves satisfy `(T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]`, then for every integer
   `0 ≤ b < q`, `μ = 2 * (1 - Real.cos (((2 * b + 1) / (2 * q + 1)) * Real.pi))` belongs to
   `T.laplacianSpectrum` and admits `T.leaves.card - 1` linearly independent `μ`-eigenvectors
   vanishing on all major vertices and on all vertices whose distance to some major vertex is
   divisible by `2 * q + 1`.
2. **Single-major specialization** —
`Papers.«arxiv-2507.15472».exists_linearIndependent_laplacianEigenspace_of_majorVertices_singleton`
   the corresponding linearly independent eigenvector construction when `T.majorVertices = {v}`.
3. **Exact multiplicity**
   (`Papers.«arxiv-2507.15472».laplacianMultiplicity_eq_card_leaves_sub_one_of_leaves_dist_modEq`):
   combining the `T.leaves.card - 1` linearly independent eigenvectors with the Grone–Merris–Sunder
   upper bound yields `T.laplacianMultiplicity μ = T.leaves.card - 1`.

## Main declarations

- `Papers.«arxiv-2507.15472».exists_linearIndependent_laplacianEigenspace_of_leaves_dist_modEq`:
  constructs `T.leaves.card - 1` linearly independent Laplacian `μ`-eigenvectors vanishing at major
  vertices and at distance `0 mod (2 * q + 1)` from major vertices.
- Single-major-vertex specialization (`T.majorVertices = {v}`):
`Papers.«arxiv-2507.15472».exists_linearIndependent_laplacianEigenspace_of_majorVertices_singleton`
- `Papers.«arxiv-2507.15472».laplacianMultiplicity_eq_card_leaves_sub_one_of_leaves_dist_modEq`:
  establishes `μ ∈ T.laplacianSpectrum ∧ T.laplacianMultiplicity μ = T.leaves.card - 1`.

## Source correspondence

Corresponds to `journal_submission.tex` (`arXiv:2507.15472v1`):
- `\label{lem6base}` —
`Papers.«arxiv-2507.15472».exists_linearIndependent_laplacianEigenspace_of_majorVertices_singleton`
- `\label{sufficient}`:
  `Papers.«arxiv-2507.15472».exists_linearIndependent_laplacianEigenspace_of_leaves_dist_modEq`
  (with exact multiplicity consequence
  `Papers.«arxiv-2507.15472».laplacianMultiplicity_eq_card_leaves_sub_one_of_leaves_dist_modEq`).
-/

public section

namespace Papers.arxiv_2507_15472

open SimpleGraph
open scoped Matrix

section SufficiencyHelpers

private lemma adj_mem_uniquePath_of_mem_leaves_left {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u w z : V} (hu : u ∈ T.leaves) (huw : u ≠ w)
    (hadj : T.Adj u z) :
    z ∈ (hT.uniquePath u w).support := by
  have hpos : 1 ≤ (hT.uniquePath u w).length := by
    rw [hT.uniquePath_length_eq_dist]
    exact hT.connected.pos_dist_of_ne huw
  have hadj₁ : T.Adj u ((hT.uniquePath u w).getVert 1) := by
    simpa using (hT.uniquePath u w).adj_getVert_succ (i := 0) (by omega)
  obtain ⟨_, -, huniq⟩ := mem_leaves_iff_isTerminalVertex.mp hu
  have hz : z = (hT.uniquePath u w).getVert 1 := (huniq z hadj).trans (huniq _ hadj₁).symm
  rw [hz]
  exact (hT.uniquePath u w).getVert_mem_support 1

private lemma exists_two_neighbors_mem_uniquePath_of_ne_endpoints {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u w a : V} (ha : a ∈ (hT.uniquePath u w).support) (hau : a ≠ u)
    (haw : a ≠ w) :
    ∃ n₁ n₂ : V, n₁ ∈ (hT.uniquePath u w).support ∧ n₂ ∈ (hT.uniquePath u w).support ∧
      n₁ ≠ n₂ ∧ T.Adj a n₁ ∧ T.Adj a n₂ := by
  let p := hT.uniquePath u w
  have hlen : p.length = T.dist u w := hT.uniquePath_length_eq_dist u w
  have hk_le : T.dist u a ≤ T.dist u w := by
    have := (hT.mem_uniquePath_iff_dist_add_dist_eq u w a).mp ha
    omega
  have hak : p.getVert (T.dist u a) = a := hT.getVert_dist_uniquePath ha
  have hk_pos : 0 < T.dist u a := by
    by_contra hk0
    have h0 : T.dist u a = 0 := by omega
    rw [h0, Walk.getVert_zero] at hak
    exact hau hak.symm
  have hk_lt : T.dist u a < T.dist u w := by
    by_contra hge
    have heq : T.dist u a = T.dist u w := by omega
    rw [heq, ← hlen, Walk.getVert_length] at hak
    exact haw hak.symm
  let n₁ := p.getVert (T.dist u a - 1)
  let n₂ := p.getVert (T.dist u a + 1)
  have hadj₁ : T.Adj a n₁ := by
    have hsucc : T.dist u a - 1 + 1 = T.dist u a := by omega
    have h := p.adj_getVert_succ (i := T.dist u a - 1) (by omega)
    rw [hsucc, hak] at h
    exact h.symm
  have hadj₂ : T.Adj a n₂ := by
    have h := p.adj_getVert_succ (i := T.dist u a) (by omega)
    rwa [hak] at h
  have hne : n₁ ≠ n₂ := by
    intro heq
    have hd₁ := hT.dist_left_getVert_uniquePath u w (k := T.dist u a - 1) (by omega)
    have hd₂ := hT.dist_left_getVert_uniquePath u w (k := T.dist u a + 1) (by omega)
    change T.dist u n₁ = T.dist u a - 1 at hd₁
    change T.dist u n₂ = T.dist u a + 1 at hd₂
    rw [heq] at hd₁
    omega
  exact ⟨n₁, n₂, p.getVert_mem_support _, p.getVert_mem_support _, hne, hadj₁, hadj₂⟩

private lemma notMem_uniquePath_of_mem_leaves_ne {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u w u' : V} (hu' : u' ∈ T.leaves) (hu'u : u' ≠ u)
    (hu'w : u' ≠ w) :
    u' ∉ (hT.uniquePath u w).support := by
  intro hu'P
  obtain ⟨n₁, n₂, -, -, hne, hadj₁, hadj₂⟩ :=
    exists_two_neighbors_mem_uniquePath_of_ne_endpoints hT hu'P hu'u hu'w
  obtain ⟨_, -, huniq⟩ := mem_leaves_iff_isTerminalVertex.mp hu'
  exact hne ((huniq n₁ hadj₁).trans (huniq n₂ hadj₂).symm)

private lemma mem_majorVertices_of_mem_uniquePath_of_adj_outside {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u w a z : V}
    (hu : u ∈ T.leaves) (hw : w ∈ T.leaves) (huw : u ≠ w)
    (ha : a ∈ (hT.uniquePath u w).support) (hz : z ∉ (hT.uniquePath u w).support)
    (hadj : T.Adj a z) :
    a ∈ T.majorVertices := by
  classical
  have hau : a ≠ u := fun h ↦
    hz (adj_mem_uniquePath_of_mem_leaves_left hT hu huw (h ▸ hadj))
  have haw : a ≠ w := fun h ↦ by
    have hz_wu : z ∈ (hT.uniquePath w u).support :=
      adj_mem_uniquePath_of_mem_leaves_left hT hw huw.symm (h ▸ hadj)
    rw [← hT.uniquePath_reverse u w, Walk.support_reverse, List.mem_reverse] at hz_wu
    exact hz hz_wu
  obtain ⟨n₁, n₂, hn₁, hn₂, h₁₂, hadj₁, hadj₂⟩ :=
    exists_two_neighbors_mem_uniquePath_of_ne_endpoints hT ha hau haw
  have h₁z : n₁ ≠ z := fun h ↦ hz (h ▸ hn₁)
  have h₂z : n₂ ≠ z := fun h ↦ hz (h ▸ hn₂)
  have hcard3 : ({n₁, n₂, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₁z]), Finset.card_pair h₂z]
  have hsub : ({n₁, n₂, z} : Finset V) ⊆ T.neighborFinset a := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact (T.mem_neighborFinset a _).mpr hadj₁
    · exact (T.mem_neighborFinset a _).mpr hadj₂
    · exact (T.mem_neighborFinset a _).mpr hadj
  rw [mem_majorVertices_iff, ← T.card_neighborFinset_eq_degree a, ← hcard3]
  exact Finset.card_le_card hsub

private lemma extend_zero_mem_laplacianEigenspace_of_adj_outside_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {μ : ℝ} (S : Set V)
    [DecidablePred (· ∈ S)] {y : S → ℝ} (hy : y ∈ (G.induce S).laplacianEigenspace μ)
    (hvan : ∀ (a : V) (ha : a ∈ S) (b : V), b ∉ S → G.Adj a b → y ⟨a, ha⟩ = 0) :
    (fun w : V ↦ if hw : w ∈ S then y ⟨w, hw⟩ else 0) ∈ G.laplacianEigenspace μ := by
  let z : V → ℝ := fun w ↦ if hw : w ∈ S then y ⟨w, hw⟩ else 0
  rw [mem_laplacianEigenspace_iff]
  ext a
  rw [G.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul]
  by_cases ha : a ∈ S
  · have hfilter : ∑ b ∈ G.neighborFinset a, (z a - z b) =
        ∑ b ∈ (G.neighborFinset a).filter (· ∈ S), (z a - z b) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot ↦ ?_).symm
      have hbS : b ∉ S := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hb, h⟩)
      have hadj : G.Adj a b := (G.mem_neighborFinset a b).mp hb
      have hya : y ⟨a, ha⟩ = 0 := hvan a ha b hbS hadj
      simp [z, ha, hbS, hya]
    have hbij : ∑ b' ∈ (G.induce S).neighborFinset ⟨a, ha⟩, (y ⟨a, ha⟩ - y b') =
        ∑ b ∈ (G.neighborFinset a).filter (· ∈ S), (z a - z b) := by
      refine Finset.sum_bij (fun b' _ ↦ b'.1) ?_ ?_ ?_ ?_
      · intro b' hb'
        exact Finset.mem_filter.mpr
          ⟨(G.mem_neighborFinset a b'.1).mpr (((G.induce S).mem_neighborFinset ⟨a, ha⟩ b').mp hb'),
            b'.2⟩
      · intro _ _ _ _ h
        exact Subtype.ext h
      · intro b hb
        obtain ⟨hbn, hbS⟩ := Finset.mem_filter.mp hb
        exact ⟨⟨b, hbS⟩,
          ((G.induce S).mem_neighborFinset ⟨a, ha⟩ ⟨b, hbS⟩).mpr
            ((G.mem_neighborFinset a b).mp hbn), rfl⟩
      · intro b' _
        simp [z, ha, b'.2]
    rw [hfilter, ← hbij, ← (G.induce S).lapMatrix_mulVec_apply', mem_laplacianEigenspace_iff.mp hy,
      Pi.smul_apply, smul_eq_mul]
    simp [ha]
  · simp only [ha, ↓reduceDIte, mul_zero]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hadj : G.Adj b a := ((G.mem_neighborFinset a b).mp hb).symm
    by_cases hbS : b ∈ S
    · have hyb : y ⟨b, hbS⟩ = 0 := hvan b hbS a ha hadj
      simp [hbS, hyb]
    · simp [hbS]

private lemma exists_branch_eigenvector_of_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hm : T.majorVertices.Nonempty)
    {q : ℤ} (hdist : ∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β →
      (T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)])
    {b : ℤ} (hb₀ : 0 ≤ b) (hbq : b < q) {u u₀ : V} (hu : u ∈ T.leaves) (hu₀ : u₀ ∈ T.leaves)
    (hu_ne : u ≠ u₀) :
    let μ := 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi))
    ∃ f : V → ℝ,
      f ∈ T.laplacianEigenspace μ ∧
      (∀ (s : V), ∀ m ∈ T.majorVertices, (T.dist s m : ℤ) ≡ 0 [ZMOD (2 * q + 1)] → f s = 0) ∧
      f u ≠ 0 ∧
      (∀ u' ∈ T.leaves, u' ≠ u → u' ≠ u₀ → f u' = 0) := by
  classical
  let μ := 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi))
  obtain ⟨v, hv_maj, hv_supp⟩ := hT.exists_majorVertex_mem_uniquePath_of_leaves hm hu hu₀ hu_ne
  have hlm := (forall_leaves_dist_modEq_iff_majorVertices hT hm q).mp hdist
  have huv : (T.dist u v : ℤ) ≡ q [ZMOD (2 * q + 1)] := hlm u hu v hv_maj
  have hu₀v : (T.dist u₀ v : ℤ) ≡ q [ZMOD (2 * q + 1)] := hlm u₀ hu₀ v hv_maj
  obtain ⟨y, hy_mem, -, hy_u, hy_mod⟩ :=
    exists_mem_laplacianEigenspace_uniquePath_of_dist_modEq hT hv_supp huv hu₀v hb₀ hbq
  let P : Set V := {r : V | r ∈ (hT.uniquePath u u₀).support}
  let f : V → ℝ := fun r ↦ if hr : r ∈ P then y ⟨r, hr⟩ else 0
  have hf_mem : f ∈ T.laplacianEigenspace μ := by
    refine extend_zero_mem_laplacianEigenspace_of_adj_outside_eq_zero P hy_mem
      fun a ha z hz hadj ↦ ?_
    have ha_maj : a ∈ T.majorVertices :=
      mem_majorVertices_of_mem_uniquePath_of_adj_outside hT hu hu₀ hu_ne ha hz hadj
    exact hy_mod a ha (majorVertices_dist_modEq_zero hT hdist ha_maj hv_maj)
  have hf_mod : ∀ (s : V), ∀ m ∈ T.majorVertices,
      (T.dist s m : ℤ) ≡ 0 [ZMOD (2 * q + 1)] → f s = 0 := by
    intro s m hm_mem hsm
    by_cases hs : s ∈ P
    · have hsv : (T.dist s v : ℤ) ≡ 0 [ZMOD (2 * q + 1)] :=
        (dist_modEq_zero_iff_of_majorVertices hT hdist s hm_mem hv_maj).mp hsm
      simp [f, hs, hy_mod s hs hsv]
    · simp [f, hs]
  have hfu_ne : f u ≠ 0 := by
    have huP : u ∈ P := (hT.uniquePath u u₀).start_mem_support
    have hfu_eq : f u = Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * (Real.pi / 2)) := by
      simp [f, huP, hy_u]
    rw [hfu_eq]
    exact cos_odd_div_odd_mul_pi_div_two_ne_zero hb₀ hbq
  have hf_leaves : ∀ u' ∈ T.leaves, u' ≠ u → u' ≠ u₀ → f u' = 0 := by
    intro u' hu' hu'u hu'u₀
    have hu'P : u' ∉ P := notMem_uniquePath_of_mem_leaves_ne hT hu' hu'u hu'u₀
    simp [f, hu'P]
  exact ⟨f, hf_mem, hf_mod, hfu_ne, hf_leaves⟩

end SufficiencyHelpers

section SufficiencyTheorems

/-- If a finite tree `T` with at least one major vertex satisfies
`(T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]` for all distinct leaves `α, β ∈ T.leaves`, then for
every integer `0 ≤ b < q`, `μ = 2 * (1 - Real.cos (((2 * b + 1) / (2 * q + 1)) * Real.pi))` lies in
`T.laplacianSpectrum` and admits `T.leaves.card - 1` linearly independent `μ`-eigenvectors vanishing
on `T.majorVertices` and at every vertex whose distance to some major vertex is `0 mod (2 * q + 1)`.
-/
theorem exists_linearIndependent_laplacianEigenspace_of_leaves_dist_modEq {V : Type*}
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hm : T.majorVertices.Nonempty) {q : ℤ}
    (hdist : ∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β →
      (T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)])
    {b : ℤ} (hb₀ : 0 ≤ b) (hbq : b < q) :
    let μ := 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi))
    μ ∈ T.laplacianSpectrum ∧
      ∃ x : Fin (T.leaves.card - 1) → V → ℝ,
        LinearIndependent ℝ x ∧
        (∀ j, x j ∈ T.laplacianEigenspace μ) ∧
        (∀ j, ∀ m ∈ T.majorVertices, x j m = 0) ∧
        (∀ j (s : V), ∀ m ∈ T.majorVertices,
          (T.dist s m : ℤ) ≡ 0 [ZMOD (2 * q + 1)] → x j s = 0) := by
  let μ := 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi))
  have h3 : 3 ≤ T.leaves.card := hT.three_le_card_leaves_of_majorVertices_nonempty hm
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < T.leaves.card)
  let L : Finset V := T.leaves.erase u₀
  have hcard : Fintype.card L = T.leaves.card - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hu₀]
  let e : Fin (T.leaves.card - 1) ≃ L := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ j : Fin (T.leaves.card - 1), ∃ f : V → ℝ,
      f ∈ T.laplacianEigenspace μ ∧
      (∀ (s : V), ∀ m ∈ T.majorVertices, (T.dist s m : ℤ) ≡ 0 [ZMOD (2 * q + 1)] → f s = 0) ∧
      f (e j).1 ≠ 0 ∧
      (∀ u' ∈ T.leaves, u' ≠ (e j).1 → u' ≠ u₀ → f u' = 0) := by
    intro j
    obtain ⟨hj_ne, hj_leaf⟩ := Finset.mem_erase.mp (e j).2
    exact exists_branch_eigenvector_of_leaf hT hm hdist hb₀ hbq hj_leaf hu₀ hj_ne
  choose x hx_mem hx_mod hx_diag hx_off using hex
  have hli : LinearIndependent ℝ x := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have heval : (∑ i : Fin (T.leaves.card - 1), c i • x i) (e j).1 = 0 := by
      rw [hc, Pi.zero_apply]
    rw [Finset.sum_apply] at heval
    have hsingle : ∑ i : Fin (T.leaves.card - 1), (c i • x i) (e j).1 = c j * x j (e j).1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        obtain ⟨hj_ne₀, hj_leaf⟩ := Finset.mem_erase.mp (e j).2
        have he_ne : (e j).1 ≠ (e i).1 := fun h ↦ hij (e.injective (Subtype.ext h.symm))
        simp [hx_off i (e j).1 hj_leaf he_ne hj_ne₀]
      · intro hj_abs
        exact (hj_abs (Finset.mem_univ j)).elim
    rw [hsingle] at heval
    exact (mul_eq_zero.mp heval).resolve_right (hx_diag j)
  have hμ_spec : μ ∈ T.laplacianSpectrum := by
    let j₀ : Fin (T.leaves.card - 1) := ⟨0, by omega⟩
    have hx₀_ne : x j₀ ≠ 0 := fun h0 ↦ hx_diag j₀ (congrFun h0 (e j₀).1)
    exact mem_laplacianSpectrum_iff_exists_eigenvector.mpr ⟨x j₀, hx₀_ne, hx_mem j₀⟩
  refine ⟨hμ_spec, x, hli, hx_mem, fun j m hm_mem ↦ ?_, hx_mod⟩
  exact hx_mod j m m hm_mem (by simp)

/-- Single-major-vertex sufficiency: if `T` is a finite tree with `T.majorVertices = {v}` whose
distinct leaves satisfy `(T.dist uᵢ uⱼ : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]`, then for every integer
`0 ≤ b < q`, `μ = 2 * (1 - Real.cos (((2 * b + 1) / (2 * q + 1)) * Real.pi))` lies in
`T.laplacianSpectrum` and admits `T.leaves.card - 1` linearly independent `μ`-eigenvectors vanishing
at `v` and at every vertex `s` with `(T.dist s v : ℤ) ≡ 0 [ZMOD (2 * q + 1)]`. -/
theorem exists_linearIndependent_laplacianEigenspace_of_majorVertices_singleton {V : Type*}
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {v : V} (hv : T.majorVertices = {v}) {q : ℤ}
    (hdist : ∀ uᵢ ∈ T.leaves, ∀ uⱼ ∈ T.leaves, uᵢ ≠ uⱼ →
      (T.dist uᵢ uⱼ : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)])
    {b : ℤ} (hb₀ : 0 ≤ b) (hbq : b < q) :
    let μ := 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi))
    μ ∈ T.laplacianSpectrum ∧
      ∃ x : Fin (T.leaves.card - 1) → V → ℝ,
        LinearIndependent ℝ x ∧
        (∀ j, x j ∈ T.laplacianEigenspace μ) ∧
        (∀ j, x j v = 0) ∧
        (∀ j (s : V), (T.dist s v : ℤ) ≡ 0 [ZMOD (2 * q + 1)] → x j s = 0) := by
  have hv_mem : v ∈ T.majorVertices := hv ▸ Finset.mem_singleton_self v
  obtain ⟨hμ, x, hli, heig, hmaj, hmod⟩ :=
    exists_linearIndependent_laplacianEigenspace_of_leaves_dist_modEq hT ⟨v, hv_mem⟩ hdist hb₀ hbq
  exact ⟨hμ, x, hli, heig, fun j ↦ hmaj j v hv_mem, fun j s hs ↦ hmod j s v hv_mem hs⟩

/-- Exact extremal Laplacian multiplicity from pendant-distance congruences: if `T` is a finite
tree with at least one major vertex whose distinct leaves satisfy
`(T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]`, then for every integer `0 ≤ b < q`,
`μ = 2 * (1 - Real.cos (((2 * b + 1) / (2 * q + 1)) * Real.pi))` belongs to `T.laplacianSpectrum`
with `T.laplacianMultiplicity μ = T.leaves.card - 1`. -/
theorem laplacianMultiplicity_eq_card_leaves_sub_one_of_leaves_dist_modEq {V : Type*}
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hm : T.majorVertices.Nonempty) {q : ℤ}
    (hdist : ∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β →
      (T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)])
    {b : ℤ} (hb₀ : 0 ≤ b) (hbq : b < q) :
    let μ := 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi))
    μ ∈ T.laplacianSpectrum ∧ T.laplacianMultiplicity μ = T.leaves.card - 1 := by
  let μ := 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi))
  obtain ⟨hμ, x, hli, heig, -, -⟩ :=
    exists_linearIndependent_laplacianEigenspace_of_leaves_dist_modEq hT hm hdist hb₀ hbq
  let xSub : Fin (T.leaves.card - 1) → T.laplacianEigenspace μ := fun j ↦ ⟨x j, heig j⟩
  have hliSub : LinearIndependent ℝ xSub :=
    LinearIndependent.of_comp (T.laplacianEigenspace μ).subtype hli
  have hge : T.leaves.card - 1 ≤ T.laplacianMultiplicity μ := by
    have hcard := hliSub.fintype_card_le_finrank
    rwa [Fintype.card_fin, T.finrank_laplacianEigenspace_eq_laplacianMultiplicity μ] at hcard
  have h3 : 3 ≤ T.leaves.card := hT.three_le_card_leaves_of_majorVertices_nonempty hm
  have : Nontrivial V := hT.two_le_card_leaves_iff_nontrivial.mp (by omega)
  have hle : T.laplacianMultiplicity μ ≤ T.leaves.card - 1 :=
    hT.laplacianMultiplicity_le_card_leaves_sub_one μ
  exact ⟨hμ, le_antisymm hle hge⟩

end SufficiencyTheorems

end Papers.arxiv_2507_15472
