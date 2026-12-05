module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23255.PlanarHomologyGrowth

/-!
# Planar Component Phase Diagram, Main Result G, and $\check{H}_1(J)$ Rank Dichotomy

Completion of Theorem 6.22 (`\label{th:randomSqDim2}` items 3 and 4), Remark 6.23, Main Result
G, and the $\check{H}_1(J; \mathbb{Z})$
rank zero-vs-infinite dichotomy of Remark `L389–397` of `arXiv:2510.23255v2`, proved under standard
Lean axioms:
- `ae_components_horizontal_line_segments`, `ae_components_vertical_line_segments`:
  horizontal/vertical line-segment component structure for $n_0 \le r < n_1$ and $n_1 \le r < n_0$
  (`th:randomSqDim2` item 3).
- `ae_isTotallyDisconnected_planar_of_ge_max`: total disconnectedness for
  $r \ge \max\{n_0, n_1\}$ (`th:randomSqDim2` item 4).
- `ae_planar_nerveComplex_free_and_equiv_cohomology`: freeness and UCT isomorphism
  $H_q(\mathcal{N}_{0,k}; \mathbb{Z}) \simeq_{\mathbb{Z}} H^q(\mathcal{N}_{0,k}; \mathbb{Z})$
  (`rem:tosionFree`, `res:ex`).
- `mainResultG_planar_summary`: unified Main Result G (`res:ex`) planar summary.
- `cechSumiHomology_proj_one_surjective_of_noCorner`,
  `ae_aleph0_le_rank_cechHomology_one`: almost-sure infinite rank
  $\aleph_0 \le \mathrm{rank}_{\mathbb{Z}}\,\check{H}_1(J; \mathbb{Z})$ when
  $1 \le r < \min\{n_0, n_1\}$ and $(n_0, n_1) \ne (2, 2)$ (Remark `L389–397`).
- `subsingleton_orientedHomology_one_of_omitsZeroSlice`,
  `ae_subsingleton_cechHomology_one_of_min_le`: almost-sure vanishing
  $\check{H}_1(J; \mathbb{Z}) = 0$ (hence $\mathrm{rank}_{\mathbb{Z}}\,\check{H}_1(J; \mathbb{Z}) =
  0$) when $\min\{n_0, n_1\} \le r$ (Remark `L389–397`).

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  `\label{res:ex}` (`L350–387`), Remark (`L389–397`), `\label{th:randomSqDim2}` (`L2316–2447`),
  `\label{rem:tosionFree}` (`L2449–2455`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_23255

open Filter Topology MeasureTheory PreAbstractSimplicialComplex AlgebraicTopology
  PaperLib.AlgebraicTopology
open scoped NNReal ENNReal Cardinal

/-! ### 1. Theorem 6.22 Items 3 & 4, Remark 6.23, and Main Result G (`res:ex`) -/

/-- **Theorem 6.22, Item 3 (`th:randomSqDim2`, `L2333`, horizontal case $n_0 \le r < n_1$)**:
almost surely every connected component of $J(\omega)$ is a horizontal closed line segment
$[a_C, b_C] \times \{y_C\}$ (possibly $a_C = b_C$), and at least one component has length `1`
($[0, 1] \times \{y_0\}$). -/
theorem ae_components_horizontal_line_segments {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr_ge : n 0 ≤ r) (hr_lt : r < n 1)
    (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      (∀ C : ConnectedComponents ↥(randomFractalCubeLimitSet hn ω),
        ∃ y_C a_C b_C : Set.Icc (0 : ℝ) 1, (a_C : ℝ) ≤ (b_C : ℝ) ∧
          (randomFractalCubeNIFS hn ω).componentCarrier C =
            {x : UnitCube 2 | x 1 = y_C ∧ (a_C : ℝ) ≤ (x 0 : ℝ) ∧ (x 0 : ℝ) ≤ (b_C : ℝ)}) ∧
      (∃ (C₀ : ConnectedComponents ↥(randomFractalCubeLimitSet hn ω)) (y₀ : Set.Icc (0 : ℝ) 1),
        (randomFractalCubeNIFS hn ω).componentCarrier C₀ =
          {x : UnitCube 2 | x 1 = y₀}) := by
  have hprod1 : (∏ ℓ ∈ Finset.univ.erase (1 : Fin 2), n ℓ) = n 0 := by
    have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he, Finset.prod_singleton]
  have hprod0 : (∏ ℓ ∈ Finset.univ.erase (0 : Fin 2), n ℓ) = n 1 := by
    have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [he, Finset.prod_singleton]
  refine (ae_diam_coordProj_eq_zero_of_ge_prod hn hr (k := 1) (by rw [hprod1]; exact hr_ge)).mono
    fun ω hdiam0 ↦ ?_
  let Φ := randomFractalCubeNIFS hn ω
  have hall : ∀ C : ConnectedComponents ↥(randomFractalCubeLimitSet hn ω),
      ∃ y_C a_C b_C : Set.Icc (0 : ℝ) 1, (a_C : ℝ) ≤ (b_C : ℝ) ∧
        Φ.componentCarrier C =
          {x : UnitCube 2 | x 1 = y_C ∧ (a_C : ℝ) ≤ (x 0 : ℝ) ∧ (x 0 : ℝ) ≤ (b_C : ℝ)} := by
    intro C
    have hC_conn := Φ.isConnected_componentCarrier C
    have hC_comp := (Φ.isClosed_componentCarrier C).isCompact
    obtain ⟨x₀, hx₀⟩ := hC_conn.nonempty
    let y_C : Set.Icc (0 : ℝ) 1 := x₀ 1
    have hy_const : ∀ x ∈ Φ.componentCarrier C, x 1 = y_C := fun x hx ↦ by
      apply Subtype.ext
      have hbdd : Bornology.IsBounded (cubeCoordProj 1 '' Φ.componentCarrier C) := by
        refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
        rintro _ ⟨z, -, rfl⟩
        rw [cubeCoordProj_apply, Real.norm_eq_abs, abs_of_nonneg (z 1).2.1]
        exact (z 1).2.2
      have hd := Metric.dist_le_diam_of_mem hbdd ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩
      rw [hdiam0 C, cubeCoordProj_apply, cubeCoordProj_apply] at hd
      exact dist_le_zero.mp hd
    let P : Set ℝ := (fun p : UnitCube 2 ↦ (p 0 : ℝ)) '' Φ.componentCarrier C
    have hcont_proj0 : Continuous (fun p : UnitCube 2 ↦ (p 0 : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply 0)
    have hP_comp : IsCompact P := hC_comp.image hcont_proj0
    have hP_ne : P.Nonempty := ⟨(x₀ 0 : ℝ), x₀, hx₀, rfl⟩
    have hP_conn : IsPreconnected P :=
      hC_conn.isPreconnected.image _ hcont_proj0.continuousOn
    have ha_mem : sInf P ∈ P := hP_comp.sInf_mem hP_ne
    have hb_mem : sSup P ∈ P := hP_comp.sSup_mem hP_ne
    rcases ha_mem with ⟨za, -, hza⟩
    rcases hb_mem with ⟨zb, -, hzb⟩
    let a_C : Set.Icc (0 : ℝ) 1 := ⟨sInf P, hza ▸ (za 0).2⟩
    let b_C : Set.Icc (0 : ℝ) 1 := ⟨sSup P, hzb ▸ (zb 0).2⟩
    have hab : (a_C : ℝ) ≤ (b_C : ℝ) := le_csSup hP_comp.bddAbove (hP_comp.sInf_mem hP_ne)
    refine ⟨y_C, a_C, b_C, hab, Set.Subset.antisymm (fun x hx ↦ ?_) (fun x ⟨hx1, hlo, hhi⟩ ↦ ?_)⟩
    · exact ⟨hy_const x hx, csInf_le hP_comp.bddBelow ⟨x, hx, rfl⟩,
        le_csSup hP_comp.bddAbove ⟨x, hx, rfl⟩⟩
    · have hx0_P : (x 0 : ℝ) ∈ P :=
        hP_conn.ordConnected.out (hP_comp.sInf_mem hP_ne) (hP_comp.sSup_mem hP_ne) ⟨hlo, hhi⟩
      rcases hx0_P with ⟨z, hzC, hzx⟩
      have hxz : x = z := funext fun s ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · exact Subtype.ext hzx.symm
        · exact hx1.trans (hy_const z hzC).symm
      exact hxz ▸ hzC
  refine ⟨hall, ?_⟩
  obtain ⟨pStar, hpStar⟩ :=
    randomFractalCube_exists_coreLine_of_lt_prod hn (k := 0) (by rw [hprod0]; exact hr_lt) ω
  let L : Set (UnitCube 2) := {x : UnitCube 2 | x 1 = pStar 1}
  have hL_sub : L ⊆ randomFractalCubeLimitSet hn ω := fun x hx ↦
    hpStar fun ℓ hℓ ↦ by
      rcases fin2_eq_zero_or_one ℓ with rfl | rfl
      · exact (hℓ rfl).elim
      · exact hx
  let embL : ℝ → UnitCube 2 := fun t s ↦
    if s = 0 then ⟨max 0 (min 1 t), le_max_left 0 _, max_le (by norm_num) (min_le_left 1 t)⟩
    else pStar 1
  have hemb_cont : Continuous embL := continuous_pi fun s ↦ by
    dsimp only [embL]
    split_ifs
    · exact Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    · exact continuous_const
  have hL_img : L = embL '' Set.Icc 0 1 := by
    ext x; refine ⟨fun hx ↦ ⟨(x 0 : ℝ), (x 0).2, funext fun s ↦ ?_⟩, ?_⟩
    · rcases fin2_eq_zero_or_one s with rfl | rfl
      · apply Subtype.ext; dsimp only [embL]; simp only [↓reduceIte]
        rw [min_eq_right (x 0).2.2, max_eq_right (x 0).2.1]
      · exact hx.symm
    · rintro ⟨t, _, rfl⟩; rfl
  have hL_conn : IsPreconnected L := by
    rw [hL_img]; exact isPreconnected_Icc.image _ hemb_cont.continuousOn
  let p0 : UnitCube 2 := ![⟨0, by norm_num⟩, pStar 1]
  let p1 : UnitCube 2 := ![⟨1, by norm_num⟩, pStar 1]
  have hp0_L : p0 ∈ L := rfl
  have hp1_L : p1 ∈ L := rfl
  let C₀ := ConnectedComponents.mk (⟨p0, hL_sub hp0_L⟩ : ↥Φ.limitSet)
  have hL_sub_C₀ : L ⊆ Φ.componentCarrier C₀ :=
    Φ.subset_componentCarrier_of_isPreconnected hL_sub hL_conn hp0_L
  obtain ⟨y_C, a_C, b_C, _, hC₀_eq⟩ := hall C₀
  have hp0_mem : p0 ∈ Φ.componentCarrier C₀ := hL_sub_C₀ hp0_L
  have hp1_mem : p1 ∈ Φ.componentCarrier C₀ := hL_sub_C₀ hp1_L
  rw [hC₀_eq] at hp0_mem hp1_mem
  have ha0 : (a_C : ℝ) ≤ 0 := hp0_mem.2.1
  have hb1 : 1 ≤ (b_C : ℝ) := hp1_mem.2.2
  refine ⟨C₀, y_C, ?_⟩
  rw [hC₀_eq]
  ext x; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ha0.trans (x 0).2.1, (x 0).2.2.trans hb1⟩⟩

/-- **Theorem 6.22, Item 3 (`th:randomSqDim2`, `L2333`, vertical case $n_1 \le r < n_0$)**:
almost surely every connected component of $J(\omega)$ is a vertical closed line segment
$\{x_C\} \times [a_C, b_C]$ (possibly $a_C = b_C$), and at least one component has length `1`
($\{x_0\} \times [0, 1]$). -/
theorem ae_components_vertical_line_segments {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr_ge : n 1 ≤ r) (hr_lt : r < n 0)
    (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      (∀ C : ConnectedComponents ↥(randomFractalCubeLimitSet hn ω),
        ∃ x_C a_C b_C : Set.Icc (0 : ℝ) 1, (a_C : ℝ) ≤ (b_C : ℝ) ∧
          (randomFractalCubeNIFS hn ω).componentCarrier C =
            {x : UnitCube 2 | x 0 = x_C ∧ (a_C : ℝ) ≤ (x 1 : ℝ) ∧ (x 1 : ℝ) ≤ (b_C : ℝ)}) ∧
      (∃ (C₀ : ConnectedComponents ↥(randomFractalCubeLimitSet hn ω)) (x₀ : Set.Icc (0 : ℝ) 1),
        (randomFractalCubeNIFS hn ω).componentCarrier C₀ =
          {x : UnitCube 2 | x 0 = x₀}) := by
  have hprod0 : (∏ ℓ ∈ Finset.univ.erase (0 : Fin 2), n ℓ) = n 1 := by
    have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [he, Finset.prod_singleton]
  have hprod1 : (∏ ℓ ∈ Finset.univ.erase (1 : Fin 2), n ℓ) = n 0 := by
    have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he, Finset.prod_singleton]
  refine (ae_diam_coordProj_eq_zero_of_ge_prod hn hr (k := 0) (by rw [hprod0]; exact hr_ge)).mono
    fun ω hdiam0 ↦ ?_
  let Φ := randomFractalCubeNIFS hn ω
  have hall : ∀ C : ConnectedComponents ↥(randomFractalCubeLimitSet hn ω),
      ∃ x_C a_C b_C : Set.Icc (0 : ℝ) 1, (a_C : ℝ) ≤ (b_C : ℝ) ∧
        Φ.componentCarrier C =
          {x : UnitCube 2 | x 0 = x_C ∧ (a_C : ℝ) ≤ (x 1 : ℝ) ∧ (x 1 : ℝ) ≤ (b_C : ℝ)} := by
    intro C
    have hC_conn := Φ.isConnected_componentCarrier C
    have hC_comp := (Φ.isClosed_componentCarrier C).isCompact
    obtain ⟨z₀, hz₀⟩ := hC_conn.nonempty
    let x_C : Set.Icc (0 : ℝ) 1 := z₀ 0
    have hx_const : ∀ x ∈ Φ.componentCarrier C, x 0 = x_C := fun x hx ↦ by
      apply Subtype.ext
      have hbdd : Bornology.IsBounded (cubeCoordProj 0 '' Φ.componentCarrier C) := by
        refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
        rintro _ ⟨z, -, rfl⟩
        rw [cubeCoordProj_apply, Real.norm_eq_abs, abs_of_nonneg (z 0).2.1]
        exact (z 0).2.2
      have hd := Metric.dist_le_diam_of_mem hbdd ⟨x, hx, rfl⟩ ⟨z₀, hz₀, rfl⟩
      rw [hdiam0 C, cubeCoordProj_apply, cubeCoordProj_apply] at hd
      exact dist_le_zero.mp hd
    let P : Set ℝ := (fun p : UnitCube 2 ↦ (p 1 : ℝ)) '' Φ.componentCarrier C
    have hcont_proj1 : Continuous (fun p : UnitCube 2 ↦ (p 1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply 1)
    have hP_comp : IsCompact P := hC_comp.image hcont_proj1
    have hP_ne : P.Nonempty := ⟨(z₀ 1 : ℝ), z₀, hz₀, rfl⟩
    have hP_conn : IsPreconnected P :=
      hC_conn.isPreconnected.image _ hcont_proj1.continuousOn
    have ha_mem : sInf P ∈ P := hP_comp.sInf_mem hP_ne
    have hb_mem : sSup P ∈ P := hP_comp.sSup_mem hP_ne
    rcases ha_mem with ⟨za, -, hza⟩
    rcases hb_mem with ⟨zb, -, hzb⟩
    let a_C : Set.Icc (0 : ℝ) 1 := ⟨sInf P, hza ▸ (za 1).2⟩
    let b_C : Set.Icc (0 : ℝ) 1 := ⟨sSup P, hzb ▸ (zb 1).2⟩
    have hab : (a_C : ℝ) ≤ (b_C : ℝ) := le_csSup hP_comp.bddAbove (hP_comp.sInf_mem hP_ne)
    refine ⟨x_C, a_C, b_C, hab, Set.Subset.antisymm (fun x hx ↦ ?_) (fun x ⟨hx0, hlo, hhi⟩ ↦ ?_)⟩
    · exact ⟨hx_const x hx, csInf_le hP_comp.bddBelow ⟨x, hx, rfl⟩,
        le_csSup hP_comp.bddAbove ⟨x, hx, rfl⟩⟩
    · have hx1_P : (x 1 : ℝ) ∈ P :=
        hP_conn.ordConnected.out (hP_comp.sInf_mem hP_ne) (hP_comp.sSup_mem hP_ne) ⟨hlo, hhi⟩
      rcases hx1_P with ⟨z, hzC, hzx⟩
      have hxz : x = z := funext fun s ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · exact hx0.trans (hx_const z hzC).symm
        · exact Subtype.ext hzx.symm
      exact hxz ▸ hzC
  refine ⟨hall, ?_⟩
  obtain ⟨pStar, hpStar⟩ :=
    randomFractalCube_exists_coreLine_of_lt_prod hn (k := 1) (by rw [hprod1]; exact hr_lt) ω
  let L : Set (UnitCube 2) := {x : UnitCube 2 | x 0 = pStar 0}
  have hL_sub : L ⊆ randomFractalCubeLimitSet hn ω := fun x hx ↦
    hpStar fun ℓ hℓ ↦ by
      rcases fin2_eq_zero_or_one ℓ with rfl | rfl
      · exact hx
      · exact (hℓ rfl).elim
  let embL : ℝ → UnitCube 2 := fun t s ↦
    if s = 1 then ⟨max 0 (min 1 t), le_max_left 0 _, max_le (by norm_num) (min_le_left 1 t)⟩
    else pStar 0
  have hemb_cont : Continuous embL := continuous_pi fun s ↦ by
    dsimp only [embL]
    split_ifs
    · exact Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    · exact continuous_const
  have hL_img : L = embL '' Set.Icc 0 1 := by
    ext x; refine ⟨fun hx ↦ ⟨(x 1 : ℝ), (x 1).2, funext fun s ↦ ?_⟩, ?_⟩
    · rcases fin2_eq_zero_or_one s with rfl | rfl
      · exact hx.symm
      · apply Subtype.ext; dsimp only [embL]; simp only [↓reduceIte]
        rw [min_eq_right (x 1).2.2, max_eq_right (x 1).2.1]
    · rintro ⟨t, _, rfl⟩; rfl
  have hL_conn : IsPreconnected L := by
    rw [hL_img]; exact isPreconnected_Icc.image _ hemb_cont.continuousOn
  let p0 : UnitCube 2 := ![pStar 0, ⟨0, by norm_num⟩]
  let p1 : UnitCube 2 := ![pStar 0, ⟨1, by norm_num⟩]
  have hp0_L : p0 ∈ L := rfl
  have hp1_L : p1 ∈ L := rfl
  let C₀ := ConnectedComponents.mk (⟨p0, hL_sub hp0_L⟩ : ↥Φ.limitSet)
  have hL_sub_C₀ : L ⊆ Φ.componentCarrier C₀ :=
    Φ.subset_componentCarrier_of_isPreconnected hL_sub hL_conn hp0_L
  obtain ⟨x_C, a_C, b_C, _, hC₀_eq⟩ := hall C₀
  have hp0_mem : p0 ∈ Φ.componentCarrier C₀ := hL_sub_C₀ hp0_L
  have hp1_mem : p1 ∈ Φ.componentCarrier C₀ := hL_sub_C₀ hp1_L
  rw [hC₀_eq] at hp0_mem hp1_mem
  have ha0 : (a_C : ℝ) ≤ 0 := hp0_mem.2.1
  have hb1 : 1 ≤ (b_C : ℝ) := hp1_mem.2.2
  refine ⟨C₀, x_C, ?_⟩
  rw [hC₀_eq]
  ext x; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ha0.trans (x 1).2.1, (x 1).2.2.trans hb1⟩⟩

/-- **Theorem 6.22, Item 4 (`th:randomSqDim2`, `L2334`)**: when $\max\{n_0, n_1\} \le r$, almost
surely $J(\omega)$ is totally disconnected. -/
theorem ae_isTotallyDisconnected_planar_of_ge_max {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr_ge : max (n 0) (n 1) ≤ r)
    (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      IsTotallyDisconnected (randomFractalCubeLimitSet hn ω) := by
  refine ae_isTotallyDisconnected_randomFractalCubeLimitSet hn hr fun k ↦ ?_
  rcases fin2_eq_zero_or_one k with rfl | rfl
  · have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [he, Finset.prod_singleton]; exact (le_max_right _ _).trans hr_ge
  · have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he, Finset.prod_singleton]; exact (le_max_left _ _).trans hr_ge

/-- **Remark 6.23 & Main Result G (`rem:tosionFree`, `res:ex`, `L385–386`, `L2449–2455`)**: for
$d = 2$ and $1 \le r \le n_0 n_1 - 1$, almost surely for every $k > 0$ and $q \ge 0$,
$H_q(\mathcal{N}_{0, k}; \mathbb{Z})$ is free and isomorphic to
$H^q(\mathcal{N}_{0, k}; \mathbb{Z})$. -/
theorem ae_planar_nerveComplex_free_and_equiv_cohomology {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr1 : 1 ≤ r) (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      ∀ (k : ℕ), 0 < k → ∀ q : ℕ,
        Module.Free ℤ
          (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
            |>.OrientedHomology ℤ q) ∧
        Nonempty
          ((((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
              |>.OrientedHomology ℤ q) ≃ₗ[ℤ]
            (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
              |>.OrientedCohomology ℤ q)) := by
  refine (ae_satisfiesNoCorner hn hr1 hr).mono fun ω hnc k _ q ↦ ?_
  exact ⟨moduleFree_nerveComplex_orientedHomology_of_noCorner hn hnc 0 k q,
    ⟨nerveComplex_orientedHomologyEquivCohomology_of_noCorner hn hnc 0 k q⟩⟩

/-- **Main Result G (`res:ex`, `L350–387`, planar synthesis)**: combined planar homology,
connected-component, total-disconnectedness, and torsion-free UCT statement (pairing with
`randomFractalCube_phase_transition` for arbitrary dimension $d$). -/
theorem mainResultG_planar_summary {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr1 : 1 ≤ r) (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    (∀ᵐ ω ∂codimRProductMeasure hn hr,
      ∀ q : ℕ, 2 ≤ q →
        Subsingleton (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ q)) ∧
    (r = 1 → ∀ ω : ℕ → ↥(CodimRSubsets n r),
      Nonempty (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 0 ≃ₗ[ℤ] ℤ)) ∧
    (r = 1 → n 0 = 2 → n 1 = 2 →
      ∀ᵐ ω ∂codimRProductMeasure hn hr,
        Subsingleton (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1)) ∧
    (r = 1 → (n 0, n 1) ≠ (2, 2) →
      ∀ᵐ ω ∂codimRProductMeasure hn hr,
        Tendsto
          (fun k : ℕ ↦
            Real.log
              (Module.finrank ℤ
                (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
                  |>.OrientedHomology ℤ 1) : ℝ) / (k : ℝ))
          atTop (𝓝 (Real.log ((n 0 * n 1 - r : ℕ) : ℝ)))) ∧
    (2 ≤ r → r < min (n 0) (n 1) →
      ∀ᵐ ω ∂codimRProductMeasure hn hr,
        ∀ q ∈ ({0, 1} : Set ℕ),
          Tendsto
            (fun k : ℕ ↦
              Real.log
                (Module.finrank ℤ
                  (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
                    |>.OrientedHomology ℤ q) : ℝ) / (k : ℝ))
            atTop (𝓝 (Real.log ((n 0 * n 1 - r : ℕ) : ℝ)))) ∧
    (n 0 ≤ r → r < n 1 →
      ∀ᵐ ω ∂codimRProductMeasure hn hr,
        (∀ C : ConnectedComponents ↥(randomFractalCubeLimitSet hn ω),
          ∃ y_C a_C b_C : Set.Icc (0 : ℝ) 1, (a_C : ℝ) ≤ (b_C : ℝ) ∧
            (randomFractalCubeNIFS hn ω).componentCarrier C =
              {x : UnitCube 2 |
                x 1 = y_C ∧ (a_C : ℝ) ≤ (x 0 : ℝ) ∧ (x 0 : ℝ) ≤ (b_C : ℝ)}) ∧
        (∃ (C₀ : ConnectedComponents ↥(randomFractalCubeLimitSet hn ω))
            (y₀ : Set.Icc (0 : ℝ) 1),
          (randomFractalCubeNIFS hn ω).componentCarrier C₀ =
            {x : UnitCube 2 | x 1 = y₀})) ∧
    (n 1 ≤ r → r < n 0 →
      ∀ᵐ ω ∂codimRProductMeasure hn hr,
        (∀ C : ConnectedComponents ↥(randomFractalCubeLimitSet hn ω),
          ∃ x_C a_C b_C : Set.Icc (0 : ℝ) 1, (a_C : ℝ) ≤ (b_C : ℝ) ∧
            (randomFractalCubeNIFS hn ω).componentCarrier C =
              {x : UnitCube 2 |
                x 0 = x_C ∧ (a_C : ℝ) ≤ (x 1 : ℝ) ∧ (x 1 : ℝ) ≤ (b_C : ℝ)}) ∧
        (∃ (C₀ : ConnectedComponents ↥(randomFractalCubeLimitSet hn ω))
            (x₀ : Set.Icc (0 : ℝ) 1),
          (randomFractalCubeNIFS hn ω).componentCarrier C₀ =
            {x : UnitCube 2 | x 0 = x₀})) ∧
    (max (n 0) (n 1) ≤ r →
      ∀ᵐ ω ∂codimRProductMeasure hn hr,
        IsTotallyDisconnected (randomFractalCubeLimitSet hn ω)) ∧
    (∀ᵐ ω ∂codimRProductMeasure hn hr,
      ∀ (k : ℕ), 0 < k → ∀ q : ℕ,
        Module.Free ℤ
          (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
            |>.OrientedHomology ℤ q) ∧
        Nonempty
          ((((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
              |>.OrientedHomology ℤ q) ≃ₗ[ℤ]
            (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
              |>.OrientedCohomology ℤ q))) :=
  ⟨ae_subsingleton_cechHomology_ge_two hn hr1 hr,
   fun hr_eq ω ↦ by subst hr_eq; exact ⟨randomFractalCubeCechHomologyZeroEquivInt hn ω⟩,
   fun hr_eq hn0 hn1 ↦ by
     subst hr_eq
     have hn_eq : n = ![2, 2] := funext fun s ↦ by
       rcases fin2_eq_zero_or_one s with rfl | rfl
       · exact hn0
       · exact hn1
     subst hn_eq
     exact ae_subsingleton_cechHomology_one_two_by_two hn hr,
   fun hr_eq hne' ↦ by
     subst hr_eq
     have hne : n ≠ ![2, 2] := fun h ↦ hne' (by rw [h]; rfl)
     exact ae_tendsto_log_finrank_orientedHomology_one_div_codimOne hn hne hr,
   fun hr2 hr_lt ↦ ae_tendsto_log_finrank_orientedHomology_zero_and_one_div hn hr2 hr_lt hr,
   fun hr_ge hr_lt ↦ ae_components_horizontal_line_segments hn hr_ge hr_lt hr,
   fun hr_ge hr_lt ↦ ae_components_vertical_line_segments hn hr_ge hr_lt hr,
   fun hr_max ↦ ae_isTotallyDisconnected_planar_of_ge_max hn hr_max hr,
   ae_planar_nerveComplex_free_and_equiv_cohomology hn hr1 hr⟩

/-! ### 2. $\check{H}_1(J; \mathbb{Z})$ rank dichotomy (Remark `L389–397`): infinite vs. zero -/

/-- Under `SatisfiesNoCorner` and `#(I \ I^{(s)}) < min(n_0, n_1)`, every inverse-limit projection
$\varprojlim_{k \ge 1} H_1(\mathcal{N}_{0, k}; \mathbb{Z}) \to H_1(\mathcal{N}_{0, m_0 + 1};
\mathbb{Z})$ is surjective. -/
theorem cechSumiHomology_proj_one_surjective_of_noCorner {n : Fin 2 → ℕ}
    (hn : ∀ s, 2 ≤ n s) {ω : ℕ → NonemptySubsets (CubeIndex n)}
    [∀ s, DecidableEq ↥(ω s).1]
    (hcard : ∀ s : ℕ, ((Set.univ : Set (CubeIndex n)) \ (ω s).1).ncard < min (n 0) (n 1))
    (hnc : SatisfiesNoCorner hn ω) (m₀ : ℕ) :
    Function.Surjective
      (inverseLimitProj ((fractalCubeNIFS hn ω).cechSumiHomologyTransition ℤ 1) m₀) := by
  let Φ := fractalCubeNIFS hn ω
  have _ : ∀ s : ℕ, Nonempty ↥(ω s).1 := fun s ↦ (ω s).2.to_subtype
  intro y₀
  let seq : ∀ m : ℕ,
      (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1 :=
    fun m ↦ Nat.recOn m
      (Φ.cechSumiHomologyTransition ℤ 1 (Nat.zero_le m₀) y₀)
      (fun m' prev ↦
        if h : m' + 1 ≤ m₀ then
          Φ.cechSumiHomologyTransition ℤ 1 h y₀
        else
          Classical.choose
            (nerveProj_orientedHomology_one_surjective_of_noCorner hn hcard hnc
              (Nat.zero_le (m' + 1)) ℤ prev))
  have hseq_le : ∀ (m : ℕ) (hm : m ≤ m₀),
      seq m = Φ.cechSumiHomologyTransition ℤ 1 hm y₀ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      dsimp only [seq]
      simp only [hm, ↓reduceDIte]
  have hseq_step : ∀ m : ℕ,
      orientedHomologyMap (Φ.nerveProj (Nat.zero_le (m + 1))) ℤ 1 (seq (m + 1)) = seq m := by
    intro m
    have hseq_succ : seq (m + 1) =
        if h : m + 1 ≤ m₀ then Φ.cechSumiHomologyTransition ℤ 1 h y₀
        else Classical.choose
          (nerveProj_orientedHomology_one_surjective_of_noCorner hn hcard hnc
            (Nat.zero_le (m + 1)) ℤ (seq m)) := rfl
    rw [hseq_succ]
    by_cases hm : m + 1 ≤ m₀
    · simp only [hm, ↓reduceDIte]
      rw [hseq_le m (Nat.le_of_succ_le hm)]
      have hc := LinearMap.congr_fun
        (Φ.cechSumiHomologyTransition_comp ℤ 1 (Nat.le_succ m) hm) y₀
      simp only [LinearMap.comp_apply] at hc
      have hs : Φ.cechSumiHomologyTransition ℤ 1 (Nat.le_succ m) =
          orientedHomologyMap (Φ.nerveProj (Nat.zero_le (m + 1))) ℤ 1 := by
        rw [← Φ.nerveProjIter_succ]
      rwa [hs] at hc
    · simp only [hm, ↓reduceDIte]
      exact Classical.choose_spec
        (nerveProj_orientedHomology_one_surjective_of_noCorner hn hcard hnc
          (Nat.zero_le (m + 1)) ℤ (seq m))
  have hseq_inv : seq ∈ InverseLimit (Φ.cechSumiHomologyTransition ℤ 1) := by
    rw [mem_inverseLimit_iff]
    intro m₁ m₂ h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero =>
      change Φ.cechSumiHomologyTransition ℤ 1 (le_refl m₁) (seq m₁) = seq m₁
      rw [Φ.cechSumiHomologyTransition_id, LinearMap.id_apply]
    | succ d ih =>
      have hle1 : m₁ ≤ m₁ + d := Nat.le_add_right m₁ d
      have hle2 : m₁ + d ≤ m₁ + d + 1 := Nat.le_succ (m₁ + d)
      have hc := LinearMap.congr_fun (Φ.cechSumiHomologyTransition_comp ℤ 1 hle1 hle2)
        (seq (m₁ + d + 1))
      simp only [LinearMap.comp_apply] at hc
      have hs : Φ.cechSumiHomologyTransition ℤ 1 hle2 (seq (m₁ + d + 1)) = seq (m₁ + d) := by
        have h1 : Φ.cechSumiHomologyTransition ℤ 1 hle2 =
            orientedHomologyMap (Φ.nerveProj (Nat.zero_le (m₁ + d + 1))) ℤ 1 := by
          rw [← Φ.nerveProjIter_succ]
        rw [h1]
        exact hseq_step (m₁ + d)
      calc Φ.cechSumiHomologyTransition ℤ 1 h (seq (m₁ + (d + 1)))
          = Φ.cechSumiHomologyTransition ℤ 1 (hle1.trans hle2) (seq (m₁ + d + 1)) := rfl
        _ = Φ.cechSumiHomologyTransition ℤ 1 hle1
              (Φ.cechSumiHomologyTransition ℤ 1 hle2 (seq (m₁ + d + 1))) := hc.symm
        _ = Φ.cechSumiHomologyTransition ℤ 1 hle1 (seq (m₁ + d)) := by rw [hs]
        _ = seq m₁ := ih hle1
  refine ⟨⟨seq, hseq_inv⟩, ?_⟩
  rw [inverseLimitProj_apply]
  dsimp only
  rw [hseq_le m₀ (le_refl m₀), Φ.cechSumiHomologyTransition_id, LinearMap.id_apply]

/-- **Remark `L389–397` ($\check{H}_1$ infinite-rank regime)**: when $1 \le r < \min\{n_0, n_1\}$
and $2 < n_0 \lor 2 < n_1$, almost surely $\aleph_0 \le
\mathrm{rank}_{\mathbb{Z}}\,\check{H}_1(J(\omega); \mathbb{Z})$ and
$\check{H}_1(J(\omega); \mathbb{Z})$ is not finitely generated over $\mathbb{Z}$. -/
theorem ae_aleph0_le_rank_cechHomology_one {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr1 : 1 ≤ r) (hr_lt : r < min (n 0) (n 1))
    (hgt2 : 2 < n 0 ∨ 2 < n 1) (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      ℵ₀ ≤ Module.rank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) ∧
        ¬ Module.Finite ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) := by
  classical
  refine (ae_exists_tau_le_finrank_orientedHomology_one hn hr1 hr_lt hgt2 hr).mono
    fun ω ⟨hnc, tau, htend_tau, hev_ge⟩ ↦ ?_
  let Φ := randomFractalCubeNIFS hn ω
  have hcard : ∀ s : ℕ,
      ((Set.univ : Set (CubeIndex n)) \ ((ω s).1).1).ncard < min (n 0) (n 1) := fun s ↦ by
    rw [ncard_compl_codimRSubsets (ω s)]; exact hr_lt
  have hB_ge2 : 2 ≤ n 0 * n 1 - r := by
    have h0 := hn 0; have h1 := hn 1
    have hr0 : r + 1 ≤ n 0 := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have hmul : r + 2 ≤ n 0 * n 1 := by nlinarith
    omega
  -- Every finite nerve rank embeds `ℤ`-linearly into `CechHomology ↥J ℤ 1`:
  have h_embed : ∀ m : ℕ,
      ∃ sec : ((Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) →ₗ[ℤ]
        CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1,
        Function.Injective sec := fun m ↦ by
    let Q := (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1
    have _ : Module.Free ℤ Q :=
      moduleFree_nerveComplex_orientedHomology_of_noCorner hn hnc 0 (m + 1) 1
    let proj : CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1 →ₗ[ℤ] Q :=
      (inverseLimitProj (Φ.cechSumiHomologyTransition ℤ 1) m).comp
        (Φ.cechSumiHomologyIntEquivCechHomology 1).symm.toLinearMap
    have hproj_surj : Function.Surjective proj :=
      (cechSumiHomology_proj_one_surjective_of_noCorner hn hcard hnc m).comp
        (Φ.cechSumiHomologyIntEquivCechHomology 1).symm.surjective
    obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective proj
      (LinearMap.range_eq_top.mpr hproj_surj)
    have hleft : Function.LeftInverse proj sec :=
      fun x ↦ by simpa using LinearMap.congr_fun hsec x
    exact ⟨sec, hleft.injective⟩
  -- Also `Module.finrank ℤ H_1(N_{0, m+1}; ℤ)` is unbounded in `m`:
  have hunbdd : ∀ M : ℕ, ∃ m : ℕ,
      M ≤ Module.finrank ℤ
        ((Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) := by
    intro M
    have htau_top : Tendsto tau atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun K ↦ ?_
      have hev1 := (Metric.tendsto_atTop.mp htend_tau) (1 / 2) (by norm_num)
      rcases hev1 with ⟨K₀, hK₀⟩
      refine ⟨max K₀ (2 * K + 2), fun k hk ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have : 1 ≤ k := (by omega : 1 ≤ max K₀ (2 * K + 2)).trans hk
        positivity
      have hd := hK₀ k ((le_max_left _ _).trans hk)
      rw [Real.dist_eq, abs_lt] at hd
      have hgt : (k : ℝ) / 2 < (tau k : ℝ) := by
        have h1 : 1 / 2 < (tau k : ℝ) / (k : ℝ) := by linarith [hd.1]
        have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hk_pos).mp h1
        linarith
      have h2K : (2 * K + 2 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (le_max_right K₀ (2 * K + 2)).trans hk
      have hKr : (K : ℝ) < (tau k : ℝ) := by linarith
      exact le_of_lt (by exact_mod_cast hKr)
    obtain ⟨k, hk1, hk_tau, hk_rk⟩ :=
      ((eventually_ge_atTop 1).and
        ((htau_top.eventually (eventually_ge_atTop M)).and hev_ge)).exists
    refine ⟨k - 1, ?_⟩
    rw [show k - 1 + 1 = k by omega]
    have hpow : M ≤ (n 0 * n 1 - r) ^ tau k := by
      calc M ≤ tau k := hk_tau
        _ ≤ 2 ^ tau k := (Nat.lt_two_pow_self (n := tau k)).le
        _ ≤ (n 0 * n 1 - r) ^ tau k := Nat.pow_le_pow_left hB_ge2 _
    exact hpow.trans hk_rk
  refine ⟨Cardinal.aleph0_le.mpr fun M ↦ ?_, fun hfin ↦ ?_⟩
  · obtain ⟨m, hm_rk⟩ := hunbdd M
    obtain ⟨sec, hsec_inj⟩ := h_embed m
    let Q := (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1
    have _ : Module.Free ℤ Q :=
      moduleFree_nerveComplex_orientedHomology_of_noCorner hn hnc 0 (m + 1) 1
    have _ : Finite (StageWord (fun s ↦ ↥((ω s).1).1) 0 (m + 1)) :=
      inferInstanceAs (Finite (∀ r : Fin (m + 1 - 0), ↥((ω (0 + r.1)).1).1))
    have _ : Finite (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.vertices :=
      Set.toFinite _
    have _ : IsNoetherian ℤ
        ((Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedChain ℤ 1) :=
      isNoetherian_of_isNoetherianRing_of_finite ℤ _
    have _ : Module.Finite ℤ Q :=
      Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    calc (M : Cardinal) ≤ (Module.finrank ℤ Q : Cardinal) := Nat.cast_le.mpr hm_rk
      _ = Module.rank ℤ Q := Module.finrank_eq_rank ℤ Q
      _ ≤ Module.rank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) :=
          LinearMap.rank_le_of_injective sec hsec_inj
  · let rkE := Module.finrank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1)
    obtain ⟨m, hm_rk⟩ := hunbdd (rkE + 1)
    obtain ⟨sec, hsec_inj⟩ := h_embed m
    let Q := (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1
    have _ : Module.Free ℤ Q :=
      moduleFree_nerveComplex_orientedHomology_of_noCorner hn hnc 0 (m + 1) 1
    have hle := LinearMap.finrank_le_finrank_of_injective hsec_inj
    omega

/-- Predicate that a planar subset `S ⊆ CubeIndex n` omits the entire zero slice `{i | i k_cut = 0}`
along coordinate `k_cut`. -/
abbrev OmitsZeroSlice {n : Fin 2 → ℕ} (k_cut : Fin 2) (S : Set (CubeIndex n)) : Prop :=
  ∀ i ∈ S, (i k_cut : ℕ) ≠ 0

/-- Under `SatisfiesNoCorner` and `OmitsZeroSlice k_cut (ω k).1`, the stage-`k` nerve
$\mathcal{N}_{0, k}$ has only 1-dimensional path components parallel to the complementary axis, so
`Subsingleton H_1(N_{0, k}; ℤ)`. -/
theorem subsingleton_orientedHomology_one_of_omitsZeroSlice {n : Fin 2 → ℕ}
    (hn : ∀ s, 2 ≤ n s) {ω : ℕ → NonemptySubsets (CubeIndex n)}
    (hnc : SatisfiesNoCorner hn ω) {k : ℕ} {k_cut : Fin 2}
    (homit : OmitsZeroSlice k_cut (ω k).1) :
    Subsingleton
      (((fractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex.OrientedHomology
        ℤ 1) := by
  classical
  let Φ := fractalCubeNIFS hn ω
  let K := (Φ.nerveComplex 0 k).toPreAbstractSimplicialComplex
  let W := StageWord (fun s ↦ ↥(ω s).1) 0 k
  let _ : LinearOrder W := IsWellOrder.linearOrder WellOrderingRel
  let k_other : Fin 2 := if k_cut = 0 then 1 else 0
  have hk_ne : k_other ≠ k_cut := by
    rcases fin2_eq_zero_or_one k_cut with rfl | rfl <;> decide
  -- Every point `y ∈ J_k` has strictly positive `k_cut`-coordinate:
  have hy_pos : ∀ y ∈ Φ.shiftedLimitSet k, (0 : ℝ) < (y k_cut : ℝ) := by
    intro y hy
    rw [Φ.shiftedLimitSet_eq_iUnion_succ k] at hy
    obtain ⟨i, ⟨z, _, rfl⟩⟩ := Set.mem_iUnion.mp hy
    rw [fractalCubeNIFS_map, coe_fractalCubeMap_apply]
    have hi_pos : (1 : ℝ) ≤ (i.1 k_cut : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (homit i.1 i.2)
    have hz0 : (0 : ℝ) ≤ (z k_cut : ℝ) := (z k_cut).2.1
    have hn_pos : (0 : ℝ) < (n k_cut : ℝ) := by have := hn k_cut; positivity
    exact div_pos (by linarith) hn_pos
  -- Every edge `{u, v} ∈ N_{0, k}` (`u ≠ v`) preserves `k_cut` and steps by `±1` in `k_other`:
  have hedge_dir : ∀ {u v : W}, u ≠ v → ({u, v} : Finset W) ∈ Φ.nerveComplex 0 k →
      subWordCoordIndex k_cut u = subWordCoordIndex k_cut v ∧
        (subWordCoordIndex k_other u + 1 = subWordCoordIndex k_other v ∨
          subWordCoordIndex k_other v + 1 = subWordCoordIndex k_other u) := by
    intro u v huv hmem
    have hinter := Φ.pair_mem_nerveComplex_iff.mp hmem
    have hsame_cut : subWordCoordIndex k_cut u = subWordCoordIndex k_cut v := by
      rw [Φ.stagePiece_def, Φ.stagePiece_def] at hinter
      rcases hinter with ⟨p, ⟨x, hxJ, hxp⟩, ⟨y, hyJ, hyp⟩⟩
      have hpow_pos : (0 : ℝ) < (n k_cut : ℝ) ^ (k - 0) := by have := hn k_cut; positivity
      have hp_eq : (((Φ.stageMap u x) k_cut : ℝ)) = (((Φ.stageMap v y) k_cut : ℝ)) := by
        rw [hxp, hyp]
      rw [coe_stageMap_fractalCubeNIFS_apply hn ω u x k_cut,
        coe_stageMap_fractalCubeNIFS_apply hn ω v y k_cut,
        div_eq_div_iff hpow_pos.ne' hpow_pos.ne'] at hp_eq
      have heq_r : (x k_cut : ℝ) + (subWordCoordIndex k_cut u : ℝ) =
          (y k_cut : ℝ) + (subWordCoordIndex k_cut v : ℝ) := by nlinarith
      have hx_gt := hy_pos x hxJ; have hy_gt := hy_pos y hyJ
      have hx_le := (x k_cut).2.2; have hy_le := (y k_cut).2.2
      have h1 : (subWordCoordIndex k_cut u : ℝ) < (subWordCoordIndex k_cut v : ℝ) + 1 := by linarith
      have h2 : (subWordCoordIndex k_cut v : ℝ) < (subWordCoordIndex k_cut u : ℝ) + 1 := by linarith
      have hn1 : subWordCoordIndex k_cut u < subWordCoordIndex k_cut v + 1 := by exact_mod_cast h1
      have hn2 : subWordCoordIndex k_cut v < subWordCoordIndex k_cut u + 1 := by exact_mod_cast h2
      omega
    obtain ⟨r, hstep, hother⟩ := subWordAdjacent_of_nonempty_inter_stagePiece hn hnc huv
      (Φ.pair_mem_nerveComplex_iff.mp hmem)
    have hr_eq : r = k_other := by
      by_contra hne_r
      have hrc : r = k_cut := by
        rcases fin2_eq_zero_or_one r with rfl | rfl <;>
          rcases fin2_eq_zero_or_one k_cut with rfl | rfl <;>
          dsimp only [k_other] at hne_r <;> first | rfl | contradiction
      subst r
      rcases hstep with hs | hs <;> omega
    subst r
    exact ⟨hsame_cut, hstep⟩
  -- Vertex coefficient functional on `OrientedChain ℤ 0`:
  let evalVert (vStar : W) : K.OrientedChain ℤ 0 →ₗ[ℤ] ℤ :=
    liftOrientedChain
      (fun s ↦ AddMonoidHom.mk' (fun g ↦ if s 0 = vStar then g else 0)
        (fun a b ↦ by split_ifs <;> ring))
      (fun s σ g ↦ by
        have hσ1 : σ = 1 := Equiv.ext fun i ↦ (Fin.eq_zero (σ i)).trans (Fin.eq_zero i).symm
        subst hσ1; simp)
  have heval_tuple0 : ∀ (vStar u : W) (g : ℤ),
      evalVert vStar (K.orientedTupleChain ℤ ![u] g) = if u = vStar then g else 0 := by
    intro vStar u g
    let su : K.OrderedSimplex 0 := OrderedSimplex.ofVertex ⟨u, (Φ.nerveComplex 0 k).singleton_mem u⟩
    have hsu : (![u] : Fin 1 → W) = ⇑su := by ext i; rw [Fin.eq_zero i]; simp [su]
    rw [hsu, K.orientedTupleChain_coe_orderedSimplex]
    dsimp only [evalVert]; rw [liftOrientedChain_apply, AddMonoidHom.mk'_apply]; simp [su]
  have heval_bd_single : ∀ (vStar : W) (c : K.FaceCell 1) (g : ℤ),
      let emb := c.1.1.orderEmbOfFin c.2
      evalVert vStar
        (K.orientedBoundary ℤ 0 ((K.orientedChainEquivFaceCell ℤ 1).symm (Finsupp.single c g))) =
        (if emb 1 = vStar then g else 0) - (if emb 0 = vStar then g else 0) := by
    intro vStar c g emb
    have himg : Finset.univ.image ⇑emb ∈ K := by
      have heq : Finset.univ.image ⇑emb = c.1.1 := by
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
        · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact Finset.orderEmbOfFin_mem c.1.1 c.2 i
        · rw [c.2, Finset.card_image_of_injective _ emb.injective, Finset.card_fin]
      exact heq ▸ c.1.2
    have hb0 : (⇑emb ∘ (0 : Fin 2).succAbove) = ![emb 1] := by ext i; rw [Fin.eq_zero i]; rfl
    have hb1 : (⇑emb ∘ (1 : Fin 2).succAbove) = ![emb 0] := by ext i; rw [Fin.eq_zero i]; rfl
    rw [K.orientedChainEquivFaceCell_symm_single, K.orientedBoundary_orientedTupleChain ℤ himg,
      Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      hb0, hb1, map_add, map_neg, heval_tuple0, heval_tuple0, sub_eq_add_neg]
  -- Show `ker (orientedOutBoundary ℤ 1)` is `Subsingleton`:
  have hker_sub : Subsingleton (LinearMap.ker (K.orientedOutBoundary ℤ 1)) := by
    refine ⟨fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ Subtype.ext ?_⟩
    rw [← sub_eq_zero]
    let z := z₁ - z₂
    have hz : K.orientedBoundary ℤ 0 z = 0 := by
      have hmem : z ∈ LinearMap.ker (K.orientedOutBoundary ℤ 1) := Submodule.sub_mem _ hz₁ hz₂
      rwa [LinearMap.mem_ker, K.orientedOutBoundary_succ] at hmem
    by_contra hz_ne
    let f : K.FaceCell 1 →₀ ℤ := K.orientedChainEquivFaceCell ℤ 1 z
    have hf_ne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hf0 ↦
      hz_ne ((K.orientedChainEquivFaceCell ℤ 1).injective (hf0.trans (map_zero _).symm))
    let maxIdx (c : K.FaceCell 1) : ℕ := c.1.1.sup (subWordCoordIndex k_other)
    obtain ⟨cStar, hcStar_mem, hcStar_max⟩ := Finset.exists_max_image f.support maxIdx hf_ne
    let embS := cStar.1.1.orderEmbOfFin cStar.2
    let aS := embS 0; let bS := embS 1
    have hab_ne : aS ≠ bS := fun h ↦ Fin.zero_ne_one (embS.injective h)
    have hcStar_eq : cStar.1.1 = {aS, bS} := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
        (by rw [cStar.2, Finset.card_pair hab_ne])).symm
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.orderEmbOfFin_mem cStar.1.1 cStar.2 0
      · rw [Finset.mem_singleton.mp hx1]; exact Finset.orderEmbOfFin_mem cStar.1.1 cStar.2 1
    have hcStar_N : ({aS, bS} : Finset W) ∈ Φ.nerveComplex 0 k :=
      hcStar_eq ▸ AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mp cStar.1.2
    obtain ⟨hcut_ab, hstep_ab⟩ := hedge_dir hab_ne hcStar_N
    let vStar : W := if subWordCoordIndex k_other aS < subWordCoordIndex k_other bS then bS else aS
    let uStar : W := if subWordCoordIndex k_other aS < subWordCoordIndex k_other bS then aS else bS
    have hvStar_mem : vStar ∈ cStar.1.1 := by
      rw [hcStar_eq]; dsimp only [vStar]; split_ifs <;> simp
    have hmax_eq : maxIdx cStar = subWordCoordIndex k_other vStar := by
      dsimp only [maxIdx]
      rw [hcStar_eq, Finset.sup_insert, Finset.sup_singleton]
      dsimp only [vStar]
      rcases hstep_ab with hs | hs
      · have hlt : subWordCoordIndex k_other aS < subWordCoordIndex k_other bS := by omega
        simp only [hlt, ↓reduceIte]; omega
      · have hnot : ¬ subWordCoordIndex k_other aS < subWordCoordIndex k_other bS := by omega
        simp only [hnot, ↓reduceIte]; omega
    have huStar_step : subWordCoordIndex k_other uStar + 1 = subWordCoordIndex k_other vStar ∧
        subWordCoordIndex k_cut uStar = subWordCoordIndex k_cut vStar := by
      dsimp only [uStar, vStar]
      rcases hstep_ab with hs | hs
      · have hlt : subWordCoordIndex k_other aS < subWordCoordIndex k_other bS := by omega
        simp only [hlt, ↓reduceIte]; exact ⟨hs, hcut_ab⟩
      · have hnot : ¬ subWordCoordIndex k_other aS < subWordCoordIndex k_other bS := by omega
        simp only [hnot, ↓reduceIte]; exact ⟨hs, hcut_ab.symm⟩
    have hnot_mem_other : ∀ c ∈ f.support, c ≠ cStar → vStar ∉ c.1.1 := by
      intro c hc_mem hc_ne hv_in
      obtain ⟨w, hw_in, hw_ne_v⟩ : ∃ w ∈ c.1.1, w ≠ vStar := by
        by_contra! hall
        have hsub : c.1.1 ⊆ {vStar} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
        have hcard := Finset.card_le_card hsub
        rw [c.2, Finset.card_singleton] at hcard; omega
      have hpair_c : c.1.1 = {vStar, w} := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
          (by rw [c.2, Finset.card_pair hw_ne_v.symm])).symm
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hv_in
        · rw [Finset.mem_singleton.mp hx1]; exact hw_in
      have hc_N : ({vStar, w} : Finset W) ∈ Φ.nerveComplex 0 k :=
        hpair_c ▸ AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mp c.1.2
      obtain ⟨hcut_vw, hstep_vw⟩ := hedge_dir hw_ne_v.symm hc_N
      have hw_le : subWordCoordIndex k_other w ≤ subWordCoordIndex k_other vStar := by
        rw [← hmax_eq]
        exact (Finset.le_sup hw_in).trans (hcStar_max c hc_mem)
      have hw_idx_other : subWordCoordIndex k_other w = subWordCoordIndex k_other uStar := by
        rcases hstep_vw with hs | hs <;> omega
      have hw_eq_u : w = uStar := eq_of_forall_subWordCoordIndex_eq hn fun s ↦ by
        by_cases hsc : s = k_cut
        · subst s; exact hcut_vw.symm.trans huStar_step.2.symm
        · have hso : s = k_other := by
            rcases fin2_eq_zero_or_one s with rfl | rfl <;>
              rcases fin2_eq_zero_or_one k_cut with rfl | rfl <;>
              dsimp only [k_other] at * <;> first | rfl | contradiction
          subst s; exact hw_idx_other
      have hc_eq_set : c.1.1 = cStar.1.1 := by
        rw [hpair_c, hw_eq_u, hcStar_eq]
        dsimp only [vStar, uStar]
        split_ifs
        · exact Finset.pair_comm bS aS
        · rfl
      exact hc_ne (Subtype.ext (Subtype.ext hc_eq_set))
    -- Evaluate `evalVert vStar (K.orientedBoundary ℤ 0 z)` across `f.support`:
    have hf_sum_apply : ∀ (F : Finset (K.FaceCell 1)) (x : K.FaceCell 1),
        (∑ c ∈ F, Finsupp.single c (f c)) x = ∑ c ∈ F, Finsupp.single c (f c) x := by
      intro F x
      induction F using Finset.induction with
      | empty => rfl
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert has]
    have hf_sum : (∑ c ∈ f.support, Finsupp.single c (f c)) = f := by
      ext x
      rw [hf_sum_apply]
      by_cases hx : x ∈ f.support
      · rw [Finset.sum_eq_single x
          (fun c _ hcx ↦ Finsupp.single_eq_of_ne' hcx)
          (fun hnot ↦ (hnot hx).elim), Finsupp.single_eq_same]
      · rw [Finset.sum_eq_zero fun c hc ↦
          Finsupp.single_eq_of_ne' (fun h : c = x ↦ hx (h ▸ hc))]
        exact (Finsupp.notMem_support_iff.mp hx).symm
    have hz_sum : z = ∑ c ∈ f.support,
        (K.orientedChainEquivFaceCell ℤ 1).symm (Finsupp.single c (f c)) := by
      apply (K.orientedChainEquivFaceCell ℤ 1).injective
      rw [map_sum]
      simp_rw [LinearEquiv.apply_symm_apply]
      exact hf_sum.symm
    have h0 : evalVert vStar (K.orientedBoundary ℤ 0 z) = 0 := by rw [hz, map_zero]
    rw [hz_sum, map_sum, map_sum,
      Finset.sum_eq_single cStar
        (fun c hc hc_ne ↦ by
          rw [heval_bd_single]
          have hnot_c := hnot_mem_other c hc hc_ne
          have h1_ne : c.1.1.orderEmbOfFin c.2 1 ≠ vStar :=
            fun h ↦ hnot_c (h ▸ Finset.orderEmbOfFin_mem c.1.1 c.2 1)
          have h0_ne : c.1.1.orderEmbOfFin c.2 0 ≠ vStar :=
            fun h ↦ hnot_c (h ▸ Finset.orderEmbOfFin_mem c.1.1 c.2 0)
          simp [h1_ne, h0_ne])
        (fun hnot ↦ (hnot hcStar_mem).elim),
      heval_bd_single] at h0
    change (if bS = vStar then f cStar else 0) - (if aS = vStar then f cStar else 0) = 0 at h0
    have hfc_ne : f cStar ≠ 0 := Finsupp.mem_support_iff.mp hcStar_mem
    rw [hcStar_eq] at hvStar_mem
    rcases Finset.mem_insert.mp hvStar_mem with hva | hv1
    · rw [hva] at h0
      simp only [hab_ne.symm, ↓reduceIte, zero_sub, neg_eq_zero] at h0
      exact hfc_ne h0
    · rw [Finset.mem_singleton.mp hv1] at h0
      simp only [↓reduceIte, hab_ne, sub_zero] at h0
      exact hfc_ne h0
  exact (Submodule.mkQ_surjective _).subsingleton

private lemma exists_codimRSubset_omitsZeroSlice {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr_min : min (n 0) (n 1) ≤ r)
    (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∃ (k_cut : Fin 2) (s₀ : ↥(CodimRSubsets n r)), OmitsZeroSlice k_cut s₀.1.1 := by
  classical
  have hprod_pos : 1 ≤ ∏ k : Fin 2, n k :=
    Finset.one_le_prod fun k _ ↦ by have := hn k; omega
  rcases min_le_iff.mp hr_min with hn0_le | hn1_le
  · let D₀ : Finset (CubeIndex n) :=
      (Finset.univ : Finset (Fin (n 0))).image fun a ↦
        mkPlanarIdx a ⟨0, by have := hn 1; omega⟩
    have hD₀ : D₀.card ≤ r :=
      Finset.card_image_le.trans (by simp [hn0_le])
    obtain ⟨s₀, hs₀_omit, -⟩ :=
      exists_codimRSubset_keep_avoid hn hr D₀ ∅ (Finset.disjoint_empty_right _) hD₀
        (by rw [Finset.card_empty, add_zero]; omega)
    refine ⟨1, s₀, fun i hi hi0 ↦ hs₀_omit i ?_ hi⟩
    refine Finset.mem_image.mpr ⟨i 0, Finset.mem_univ _, funext fun s ↦ ?_⟩
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · simp only [mkPlanarIdx_zero]
    · apply Fin.ext; simp only [mkPlanarIdx_one]; exact hi0.symm
  · let D₀ : Finset (CubeIndex n) :=
      (Finset.univ : Finset (Fin (n 1))).image fun b ↦
        mkPlanarIdx ⟨0, by have := hn 0; omega⟩ b
    have hD₀ : D₀.card ≤ r :=
      Finset.card_image_le.trans (by simp [hn1_le])
    obtain ⟨s₀, hs₀_omit, -⟩ :=
      exists_codimRSubset_keep_avoid hn hr D₀ ∅ (Finset.disjoint_empty_right _) hD₀
        (by rw [Finset.card_empty, add_zero]; omega)
    refine ⟨0, s₀, fun i hi hi0 ↦ hs₀_omit i ?_ hi⟩
    refine Finset.mem_image.mpr ⟨i 1, Finset.mem_univ _, funext fun s ↦ ?_⟩
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · apply Fin.ext; simp only [mkPlanarIdx_zero]; exact hi0.symm
    · simp only [mkPlanarIdx_one]

/-- **Remark `L389–397` ($\check{H}_1 = 0$ regime for $\min\{n_0, n_1\} \le r$)**: whenever
$\min\{n_0, n_1\} \le r \le n_0 n_1 - 1$, almost surely
$\check{H}_1(J(\omega); \mathbb{Z})$ is trivial (`Subsingleton`) and
$\mathrm{rank}_{\mathbb{Z}}\,\check{H}_1(J(\omega); \mathbb{Z}) = 0$. -/
theorem ae_subsingleton_cechHomology_one_of_min_le {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr_min : min (n 0) (n 1) ≤ r)
    (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      Subsingleton (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) ∧
        Module.rank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) = 0 := by
  classical
  obtain ⟨k_cut, s₀, hs₀⟩ := exists_codimRSubset_omitsZeroSlice hn hr_min hr
  have hr1 : 1 ≤ r := by
    have h0 := hn 0; have h1 := hn 1
    exact (le_min (by omega) (by omega)).trans hr_min
  have hae_nc := ae_satisfiesNoCorner hn hr1 hr
  have hae_inf : ∀ᵐ ω ∂codimRProductMeasure hn hr,
      {j : ℕ | OmitsZeroSlice k_cut ((ω j).1).1}.Infinite :=
    ae_infinite_of_singleton_pos (codimRUniformMeasure hn hr)
      (E := {s : ↥(CodimRSubsets n r) | OmitsZeroSlice k_cut s.1.1})
      hs₀ (codimRUniformMeasure_singleton_pos hn hr s₀)
  refine (hae_nc.and hae_inf).mono fun ω ⟨hnc, hinf⟩ ↦ ?_
  let Φ := randomFractalCubeNIFS hn ω
  have hsub_cs : Subsingleton (Φ.CechSumiHomology ℤ 1) := by
    refine ⟨fun x y ↦ Subtype.ext (funext fun m₁ ↦ ?_)⟩
    obtain ⟨j, hj_omit, hj_gt⟩ := hinf.exists_gt (m₁ + 1)
    let m₂ := j - 1
    have hm₂_eq : m₂ + 1 = j := by omega
    have hm₁₂ : m₁ ≤ m₂ := by omega
    have hsub_m₂ : Subsingleton
        ((Φ.nerveComplex 0 (m₂ + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) := by
      rw [hm₂_eq]
      exact subsingleton_orientedHomology_one_of_omitsZeroSlice hn hnc hj_omit
    have hxy_m₂ : x.1 m₂ = y.1 m₂ := Subsingleton.elim _ _
    rw [← x.2 hm₁₂, ← y.2 hm₁₂, hxy_m₂]
  have hsub : Subsingleton (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) :=
    (Φ.cechSumiHomologyIntEquivCechHomology 1).symm.injective.subsingleton
  let _ := hsub
  exact ⟨hsub, rank_subsingleton' ℤ _⟩

end Papers.arxiv_2510_23255
