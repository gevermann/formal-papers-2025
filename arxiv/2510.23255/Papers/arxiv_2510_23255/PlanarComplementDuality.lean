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

public import Papers.arxiv_2510_23255.PlanarPhaseDiagram

/-!
# Planar Complement Connected Components and Zero-vs-Infinite Dichotomy

Direct planar topological formalization of Remark `L389–397` of `arXiv:2510.23255v2` for randomly
generated non-autonomous fractal rectangles $J(\omega) \subset [0, 1]^2 \subset \mathbb{R}^2$,
proved natively from first principles under standard Lean axioms (zero megatheorems):
- `unitSquareEmbed`, `planarComplement`, `BoundedComplementComponents`, `extBasePt`: embedding
  $[0, 1]^2 \hookrightarrow \mathbb{R}^2$, planar complement $\mathbb{R}^2 \setminus J$, bounded
  connected components of $\mathbb{R}^2 \setminus J$, and the unbounded exterior component.
- `ae_empty_boundedComplementComponents_of_min_le`: when $\min\{n_0, n_1\} \le r$, almost surely
  `BoundedComplementComponents J = ∅` via infinitely many disjoint escape lines.
- `ae_empty_boundedComplementComponents_two_by_two`: when $n = ![2, 2]$ and $r = 1$, almost surely
  `BoundedComplementComponents J = ∅` via inductive dyadic-grid escape through omitted subcells.
- `ae_infinite_boundedComplementComponents`: when $1 \le r < \min\{n_0, n_1\}$ and
  $2 < n_0 \lor 2 < n_1$, almost surely `(BoundedComplementComponents J).Infinite` via infinitely
  many pairwise disjoint core-line-framed omitted subrectangles.
- `ae_planarComplement_boundedComponents_dichotomy`,
  `ae_planarComplement_boundedComponents_iff_rank`: unified Remark `L389–397` theorem proving that
  almost surely the set of bounded connected components of $\mathbb{R}^2 \setminus J(\omega)$ is
  either empty or infinite, according as $\mathrm{rank}_{\mathbb{Z}}\,\check{H}_1(J(\omega);
  \mathbb{Z})$ is zero or infinite.

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  Remark (`L389–397`), `\label{res:ex}` (`L350–387`), `\label{th:randomSqDim2}` (`L2316–2447`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_23255

open Filter Topology MeasureTheory PreAbstractSimplicialComplex AlgebraicTopology
open scoped NNReal ENNReal Cardinal

/-! ### 1. Planar embedding, complement $\mathbb{R}^2 \setminus J$, and exterior basepoint -/

/-- Canonical isometric embedding $[0, 1]^2 \hookrightarrow \mathbb{R}^2$ (`Fin 2 → ℝ`). -/
def unitSquareEmbed (x : UnitCube 2) : Fin 2 → ℝ :=
  fun s ↦ (x s : ℝ)

@[simp] theorem unitSquareEmbed_apply (x : UnitCube 2) (s : Fin 2) :
    unitSquareEmbed x s = (x s : ℝ) := by
  rfl

theorem continuous_unitSquareEmbed : Continuous unitSquareEmbed :=
  continuous_pi fun s ↦ continuous_subtype_val.comp (continuous_apply s)

theorem unitSquareEmbed_injective : Function.Injective unitSquareEmbed := fun _ _ h ↦
  funext fun s ↦ Subtype.ext (congrFun h s)

/-- Planar complement $\mathbb{R}^2 \setminus \iota(J)$ of a subset $J \subseteq [0, 1]^2$. -/
def planarComplement (J : Set (UnitCube 2)) : Set (Fin 2 → ℝ) :=
  (unitSquareEmbed '' J)ᶜ

@[simp] theorem mem_planarComplement_iff {J : Set (UnitCube 2)} {z : Fin 2 → ℝ} :
    z ∈ planarComplement J ↔ z ∉ unitSquareEmbed '' J :=
  Iff.rfl

theorem isOpen_planarComplement_of_isCompact {J : Set (UnitCube 2)} (hJ : IsCompact J) :
    IsOpen (planarComplement J) :=
  (hJ.image continuous_unitSquareEmbed).isClosed.isOpen_compl

/-- Set of bounded connected components of $\mathbb{R}^2 \setminus \iota(J)$ (Remark `L389–397`). -/
def BoundedComplementComponents (J : Set (UnitCube 2)) : Set (Set (Fin 2 → ℝ)) :=
  {U : Set (Fin 2 → ℝ) |
    (∃ z ∈ planarComplement J, U = connectedComponentIn (planarComplement J) z) ∧
      Bornology.IsBounded U}

/-- Exterior reference point $(-1, -1) \in \mathbb{R}^2 \setminus [0, 1]^2$. -/
def extBasePt : Fin 2 → ℝ :=
  ![-1, -1]

theorem mem_planarComplement_of_outside_unitSquare {z : Fin 2 → ℝ}
    (hout : z 0 < 0 ∨ 1 < z 0 ∨ z 1 < 0 ∨ 1 < z 1) (J : Set (UnitCube 2)) :
    z ∈ planarComplement J := by
  rintro ⟨x, -, rfl⟩
  have h0_lo := (x 0).2.1; have h0_hi := (x 0).2.2
  have h1_lo := (x 1).2.1; have h1_hi := (x 1).2.2
  dsimp only [unitSquareEmbed] at hout
  rcases hout with h | h | h | h <;> linarith

theorem extBasePt_mem_planarComplement (J : Set (UnitCube 2)) :
    extBasePt ∈ planarComplement J :=
  mem_planarComplement_of_outside_unitSquare (Or.inl (by simp [extBasePt])) J

/-- Straight-line-segment connectedness helper inside any subset $S \subseteq \mathbb{R}^2$. -/
private lemma connectedComponentIn_eq_of_segment_subset {S : Set (Fin 2 → ℝ)} {p q : Fin 2 → ℝ}
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • p + t • q ∈ S) :
    connectedComponentIn S p = connectedComponentIn S q := by
  let γ : ℝ → Fin 2 → ℝ := fun t ↦ (1 - t) • p + t • q
  have hcont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hpre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hcont.continuousOn
  have hp_img : p ∈ γ '' Set.Icc (0 : ℝ) 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
  have hq_img : q ∈ γ '' Set.Icc (0 : ℝ) 1 :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩
  have hsub_S : γ '' Set.Icc (0 : ℝ) 1 ⊆ S := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact hseg t ht0 ht1
  exact connectedComponentIn_eq (hpre.subset_connectedComponentIn hp_img hsub_S hq_img)

private lemma connectedComponentIn_eq_of_mem_ball {S : Set (Fin 2 → ℝ)} {z q : Fin 2 → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hball : Metric.ball z ε ⊆ S) (hq : dist q z < ε) :
    connectedComponentIn S z = connectedComponentIn S q := by
  refine connectedComponentIn_eq_of_segment_subset fun t ht0 ht1 ↦ hball ?_
  rw [Metric.mem_ball]
  refine (dist_pi_lt_iff hε).mpr fun s ↦ ?_
  change |((1 - t) * z s + t * q s) - z s| < ε
  rw [show (1 - t) * z s + t * q s - z s = t * (q s - z s) by ring, abs_mul, abs_of_nonneg ht0]
  have hcoord : |q s - z s| ≤ dist q z := dist_le_pi_dist q z s
  calc t * |q s - z s| ≤ 1 * dist q z :=
        mul_le_mul ht1 hcoord (abs_nonneg _) zero_le_one
    _ = dist q z := one_mul _
    _ < ε := hq

theorem not_isBounded_connectedComponentIn_extBasePt (J : Set (UnitCube 2)) :
    ¬ Bornology.IsBounded (connectedComponentIn (planarComplement J) extBasePt) := by
  intro hbdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by have := le_max_right R 0; linarith
  let zM : Fin 2 → ℝ := ![-1 - M, -1]
  have heq : connectedComponentIn (planarComplement J) extBasePt =
      connectedComponentIn (planarComplement J) zM := by
    refine connectedComponentIn_eq_of_segment_subset fun t ht0 _ ↦ ?_
    refine mem_planarComplement_of_outside_unitSquare (Or.inl ?_) J
    change (1 - t) * (-1) + t * (-1 - M) < 0
    have htm : 0 ≤ t * M := mul_nonneg ht0 hM_pos.le
    linarith
  have hzM_mem : zM ∈ connectedComponentIn (planarComplement J) extBasePt := by
    rw [heq]
    exact mem_connectedComponentIn
      (mem_planarComplement_of_outside_unitSquare (Or.inl (by dsimp [zM]; linarith)) J)
  have hnorm_le : ‖zM‖ ≤ R := hR zM hzM_mem
  have hcoord_le : ‖zM 0‖ ≤ ‖zM‖ := norm_le_pi_norm zM 0
  have hzM0 : ‖zM 0‖ = 1 + M := by
    dsimp only [zM]
    rw [Matrix.cons_val_zero, Real.norm_eq_abs, show -1 - M = -(1 + M) by ring, abs_neg,
      abs_of_pos (by linarith)]
  have hR_le : R ≤ max R 0 := le_max_left R 0
  linarith

theorem connectedComponentIn_eq_extBasePt_of_outside_unitSquare {z : Fin 2 → ℝ}
    (hout : z 0 < 0 ∨ 1 < z 0 ∨ z 1 < 0 ∨ 1 < z 1) (J : Set (UnitCube 2)) :
    connectedComponentIn (planarComplement J) z =
      connectedComponentIn (planarComplement J) extBasePt := by
  have hconv_lt0 : ∀ {w : Fin 2 → ℝ} (s : Fin 2), w s < 0 →
      connectedComponentIn (planarComplement J) w =
        connectedComponentIn (planarComplement J) extBasePt := by
    intro w s hws
    refine connectedComponentIn_eq_of_segment_subset fun t ht0 ht1 ↦ ?_
    have hneg : ((1 - t) • w + t • extBasePt) s < 0 := by
      have hex : extBasePt s = -1 := by rcases fin2_eq_zero_or_one s with rfl | rfl <;> rfl
      change (1 - t) * w s + t * extBasePt s < 0
      rw [hex]
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · linarith
      · have h1 : (1 - t) * w s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hws.le
        nlinarith
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · exact mem_planarComplement_of_outside_unitSquare (Or.inl hneg) J
    · exact mem_planarComplement_of_outside_unitSquare (Or.inr (Or.inr (Or.inl hneg))) J
  rcases hout with h0_lt | h0_gt | h1_lt | h1_gt
  · exact hconv_lt0 0 h0_lt
  · let pR : Fin 2 → ℝ := ![2, -1]
    have h1 : connectedComponentIn (planarComplement J) z =
        connectedComponentIn (planarComplement J) pR := by
      refine connectedComponentIn_eq_of_segment_subset fun t ht0 ht1 ↦ ?_
      refine mem_planarComplement_of_outside_unitSquare (Or.inr (Or.inl ?_)) J
      change 1 < (1 - t) * z 0 + t * 2
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · linarith
      · nlinarith
    exact h1.trans (hconv_lt0 (w := pR) 1 (by norm_num [pR]))
  · exact hconv_lt0 1 h1_lt
  · let pT : Fin 2 → ℝ := ![-1, 2]
    have h1 : connectedComponentIn (planarComplement J) z =
        connectedComponentIn (planarComplement J) pT := by
      refine connectedComponentIn_eq_of_segment_subset fun t ht0 ht1 ↦ ?_
      refine mem_planarComplement_of_outside_unitSquare (Or.inr (Or.inr (Or.inr ?_))) J
      change 1 < (1 - t) * z 1 + t * 2
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · linarith
      · nlinarith
    exact h1.trans (hconv_lt0 (w := pT) 0 (by norm_num [pT]))

theorem boundedComplementComponents_eq_empty_of_forall_eq_extBasePt {J : Set (UnitCube 2)}
    (hall : ∀ z ∈ planarComplement J,
      connectedComponentIn (planarComplement J) z =
        connectedComponentIn (planarComplement J) extBasePt) :
    BoundedComplementComponents J = ∅ := by
  ext U
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨z, hz, rfl⟩, hbdd⟩
  rw [hall z hz] at hbdd
  exact not_isBounded_connectedComponentIn_extBasePt J hbdd

/-! ### 2. Regime II.B ($\min\{n_0, n_1\} \le r$): escape along omitted-slice lines -/

private lemma exists_codimRSubset_omitsZeroSlice_aux {n : Fin 2 → ℕ} {r : ℕ}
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
    have hD₀ : D₀.card ≤ r := Finset.card_image_le.trans (by simp [hn0_le])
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
    have hD₀ : D₀.card ≤ r := Finset.card_image_le.trans (by simp [hn1_le])
    obtain ⟨s₀, hs₀_omit, -⟩ :=
      exists_codimRSubset_keep_avoid hn hr D₀ ∅ (Finset.disjoint_empty_right _) hD₀
        (by rw [Finset.card_empty, add_zero]; omega)
    refine ⟨0, s₀, fun i hi hi0 ↦ hs₀_omit i ?_ hi⟩
    refine Finset.mem_image.mpr ⟨i 1, Finset.mem_univ _, funext fun s ↦ ?_⟩
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · apply Fin.ext; simp only [mkPlanarIdx_zero]; exact hi0.symm
    · simp only [mkPlanarIdx_one]

/-- **Remark `L389–397` (empty bounded complement components for $\min\{n_0, n_1\} \le r$)**:
whenever $\min\{n_0, n_1\} \le r \le n_0 n_1 - 1$, almost surely
`BoundedComplementComponents (randomFractalCubeLimitSet hn ω) = ∅`. -/
theorem ae_empty_boundedComplementComponents_of_min_le {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr_min : min (n 0) (n 1) ≤ r)
    (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      BoundedComplementComponents (randomFractalCubeLimitSet hn ω) = ∅ := by
  obtain ⟨k_cut, s₀, hs₀⟩ := exists_codimRSubset_omitsZeroSlice_aux hn hr_min hr
  have hae_inf : ∀ᵐ ω ∂codimRProductMeasure hn hr,
      {m : ℕ | OmitsZeroSlice k_cut ((ω m).1).1}.Infinite :=
    ae_infinite_of_singleton_pos (codimRUniformMeasure hn hr)
      (E := {s : ↥(CodimRSubsets n r) | OmitsZeroSlice k_cut s.1.1})
      hs₀ (codimRUniformMeasure_singleton_pos hn hr s₀)
  refine hae_inf.mono fun ω hinf ↦ ?_
  let Φ := randomFractalCubeNIFS hn ω
  let J := randomFractalCubeLimitSet hn ω
  have hopen : IsOpen (planarComplement J) :=
    isOpen_planarComplement_of_isCompact Φ.isCompact_limitSet
  refine boundedComplementComponents_eq_empty_of_forall_eq_extBasePt fun z hz ↦ ?_
  by_cases hout : z 0 < 0 ∨ 1 < z 0 ∨ z 1 < 0 ∨ 1 < z 1
  · exact connectedComponentIn_eq_extBasePt_of_outside_unitSquare hout J
  · push Not at hout
    rcases hout with ⟨hz0_lo, hz0_hi, hz1_lo, hz1_hi⟩
    have hzk_lo : 0 ≤ z k_cut := by
      rcases fin2_eq_zero_or_one k_cut with rfl | rfl <;> assumption
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen z hz
    have hnk2 : (2 : ℝ) ≤ (n k_cut : ℝ) := by exact_mod_cast hn k_cut
    have hnk_pos : (0 : ℝ) < (n k_cut : ℝ) := by linarith
    have htend : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (n k_cut : ℝ) ^ M) atTop (𝓝 0) := by
      have hlt1 : (n k_cut : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      simpa [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hnk_pos.le) hlt1
    obtain ⟨M₀, hM₀⟩ := (htend.eventually (gt_mem_nhds hε_pos)).exists
    obtain ⟨m, hm_omit, hm_gt⟩ := hinf.exists_gt M₀
    have hpow_pos : (0 : ℝ) < (n k_cut : ℝ) ^ m := pow_pos hnk_pos m
    have hinv_lt : (1 : ℝ) / (n k_cut : ℝ) ^ m < ε := by
      have hle_pow : (n k_cut : ℝ) ^ M₀ ≤ (n k_cut : ℝ) ^ m :=
        pow_le_pow_right₀ (by linarith) hm_gt.le
      calc (1 : ℝ) / (n k_cut : ℝ) ^ m ≤ (1 : ℝ) / (n k_cut : ℝ) ^ M₀ :=
            one_div_le_one_div_of_le (pow_pos hnk_pos M₀) hle_pow
        _ < ε := hM₀
    let P : ℝ := (n k_cut : ℝ) ^ m
    let b : ℕ := ⌊z k_cut * P⌋₊
    let cLine : ℝ := ((b : ℝ) + 1 / (2 * (n k_cut : ℝ))) / P
    have hb_le : (b : ℝ) ≤ z k_cut * P := Nat.floor_le (mul_nonneg hzk_lo hpow_pos.le)
    have hb_gt : z k_cut * P < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfrac_pos : (0 : ℝ) < 1 / (2 * (n k_cut : ℝ)) := by positivity
    have hfrac_lt1 : 1 / (2 * (n k_cut : ℝ)) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    have hdist_c : |cLine - z k_cut| < ε := by
      have hP_ne : P ≠ 0 := hpow_pos.ne'
      have hdiff : cLine - z k_cut = ((b : ℝ) + 1 / (2 * (n k_cut : ℝ)) - z k_cut * P) / P := by
        dsimp only [cLine]
        rw [sub_div, mul_div_cancel_right₀ _ hP_ne]
      rw [hdiff, abs_div, abs_of_pos hpow_pos]
      have habs_lt1 : |(b : ℝ) + 1 / (2 * (n k_cut : ℝ)) - z k_cut * P| < 1 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      calc |(b : ℝ) + 1 / (2 * (n k_cut : ℝ)) - z k_cut * P| / P
          < 1 / P := (div_lt_div_iff_of_pos_right hpow_pos).mpr habs_lt1
        _ < ε := hinv_lt
    let pLine : Fin 2 → ℝ := Function.update z k_cut cLine
    have hp_ball : dist pLine z < ε := by
      refine (dist_pi_lt_iff hε_pos).mpr fun s ↦ ?_
      by_cases hs : s = k_cut
      · subst s; simpa [pLine, Real.dist_eq] using hdist_c
      · simp [pLine, hs, hε_pos]
    have hline_compl : ∀ p : Fin 2 → ℝ, p k_cut = cLine → p ∈ planarComplement J := by
      intro p hp ⟨x, hxJ, hxp⟩
      have hx0 : x ∈ Φ.shiftedLimitSet 0 := by rwa [Φ.shiftedLimitSet_zero]
      rw [Φ.shiftedLimitSet_eq_iUnion_stagePiece (Nat.zero_le m)] at hx0
      obtain ⟨u, hx_piece⟩ := Set.mem_iUnion.mp hx0
      obtain ⟨y, hyJm, rfl⟩ := Φ.mem_stagePiece_iff.mp hx_piece
      have hy_ge : 1 / (n k_cut : ℝ) ≤ (y k_cut : ℝ) := by
        rw [Φ.shiftedLimitSet_eq_iUnion_succ m] at hyJm
        obtain ⟨i, y', _, rfl⟩ := Set.mem_iUnion.mp hyJm
        rw [fractalCubeNIFS_map, coe_fractalCubeMap_apply]
        have hi1 : (1 : ℝ) ≤ (i.1 k_cut : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (hm_omit i.1 i.2)
        have hy'0 : 0 ≤ (y' k_cut : ℝ) := (y' k_cut).2.1
        exact (div_le_div_iff_of_pos_right hnk_pos).mpr (by linarith)
      have hy_le1 : (y k_cut : ℝ) ≤ 1 := (y k_cut).2.2
      have hxk_eq : ((Φ.stageMap u y) k_cut : ℝ) = cLine := by
        rw [← hp, ← hxp]; rfl
      rw [coe_stageMap_fractalCubeNIFS_apply hn (fun q ↦ (ω q).1) u y k_cut] at hxk_eq
      have hsub0 : m - 0 = m := Nat.sub_zero m
      rw [hsub0] at hxk_eq
      dsimp only [cLine, P] at hxk_eq
      rw [div_eq_div_iff hpow_pos.ne' hpow_pos.ne'] at hxk_eq
      have hlin := mul_right_cancel₀ hpow_pos.ne' hxk_eq
      let idx := subWordCoordIndex k_cut u
      rcases lt_trichotomy idx b with hlt | heq | hgt
      · have hle_b : (idx : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : idx + 1 ≤ b)
        dsimp only [idx] at hle_b
        linarith
      · have heq_b : (idx : ℝ) = (b : ℝ) := by exact_mod_cast heq
        dsimp only [idx] at heq_b
        have hhalf_lt : 1 / (2 * (n k_cut : ℝ)) < 1 / (n k_cut : ℝ) :=
          one_div_lt_one_div_of_lt hnk_pos (by linarith)
        linarith
      · have hy0 : (0 : ℝ) ≤ (y k_cut : ℝ) := (y k_cut).2.1
        have hge_b : (b : ℝ) + 1 ≤ (idx : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ idx)
        dsimp only [idx] at hge_b
        linarith
    let qOut : Fin 2 → ℝ := Function.update (fun _ : Fin 2 ↦ (-1 : ℝ)) k_cut cLine
    have hp_to_q : connectedComponentIn (planarComplement J) pLine =
        connectedComponentIn (planarComplement J) qOut := by
      refine connectedComponentIn_eq_of_segment_subset fun t _ _ ↦ hline_compl _ ?_
      change (1 - t) * pLine k_cut + t * qOut k_cut = cLine
      simp only [pLine, qOut, Function.update_self]
      ring
    have hq_out : qOut 0 < 0 ∨ 1 < qOut 0 ∨ qOut 1 < 0 ∨ 1 < qOut 1 := by
      rcases fin2_eq_zero_or_one k_cut with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (by simp [qOut])))
      · exact Or.inl (by simp [qOut])
    exact (connectedComponentIn_eq_of_mem_ball hε_pos hball hp_ball).trans
      (hp_to_q.trans (connectedComponentIn_eq_extBasePt_of_outside_unitSquare hq_out J))

/-! ### 3. Regime II.A ($n = ![2, 2], r = 1$): dyadic-grid escape through omitted subcells -/

private def dyadicGridPt (k : ℕ) (a b : ℤ) : Fin 2 → ℝ :=
  ![(a : ℝ) / (2 : ℝ) ^ k, (b : ℝ) / (2 : ℝ) ^ k]

private def dyadicOpenCell (m cx cy : ℕ) : Set (Fin 2 → ℝ) :=
  {p : Fin 2 → ℝ |
    (cx : ℝ) / (2 : ℝ) ^ m < p 0 ∧ p 0 < ((cx : ℝ) + 1) / (2 : ℝ) ^ m ∧
    (cy : ℝ) / (2 : ℝ) ^ m < p 1 ∧ p 1 < ((cy : ℝ) + 1) / (2 : ℝ) ^ m}

private def dyadicClosedCell (m cx cy : ℕ) : Set (Fin 2 → ℝ) :=
  {p : Fin 2 → ℝ |
    (cx : ℝ) / (2 : ℝ) ^ m ≤ p 0 ∧ p 0 ≤ ((cx : ℝ) + 1) / (2 : ℝ) ^ m ∧
    (cy : ℝ) / (2 : ℝ) ^ m ≤ p 1 ∧ p 1 ≤ ((cy : ℝ) + 1) / (2 : ℝ) ^ m}

private lemma dyadicGridPt_mem_planarComplement_of_noCorner
    (hn : ∀ s : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) s)
    {ω : ℕ → NonemptySubsets (CubeIndex ![2, 2])} (hnc : SatisfiesNoCorner hn ω)
    (k : ℕ) (a b : ℤ) :
    dyadicGridPt k a b ∈ planarComplement (fractalCubeLimitSet hn ω) := by
  rintro ⟨x, hxJ, hxp⟩
  let Φ := fractalCubeNIFS hn ω
  have hn_two : ∀ s : Fin 2, (![2, 2] : Fin 2 → ℕ) s = 2 := fun s ↦ by
    rcases fin2_eq_zero_or_one s with rfl | rfl <;> rfl
  have hx0 : x ∈ Φ.shiftedLimitSet 0 := by rwa [Φ.shiftedLimitSet_zero]
  rw [Φ.shiftedLimitSet_eq_iUnion_stagePiece (Nat.zero_le k)] at hx0
  obtain ⟨u, hx_piece⟩ := Set.mem_iUnion.mp hx0
  obtain ⟨y, hyJk, rfl⟩ := Φ.mem_stagePiece_iff.mp hx_piece
  have hpow_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  have hcorner : isCornerUnitSquare y := by
    have hcoord : ∀ (s : Fin 2) (c : ℤ),
        dyadicGridPt k a b s = (c : ℝ) / (2 : ℝ) ^ k →
        (y s : ℝ) = 0 ∨ (y s : ℝ) = 1 := by
      intro s c hc
      have hxs : ((Φ.stageMap u y) s : ℝ) = (c : ℝ) / (2 : ℝ) ^ k := by
        rw [← hc, ← hxp]; rfl
      rw [coe_stageMap_fractalCubeNIFS_apply hn ω u y s] at hxs
      have hpow_s : ((![2, 2] : Fin 2 → ℕ) s : ℝ) ^ (k - 0) = (2 : ℝ) ^ k := by
        rw [Nat.sub_zero, hn_two s]; norm_num
      rw [hpow_s, div_eq_div_iff hpow_ne hpow_ne] at hxs
      have hmul := mul_right_cancel₀ hpow_ne hxs
      let m_int : ℤ := c - (subWordCoordIndex s u : ℤ)
      have hym : (y s : ℝ) = (m_int : ℝ) := by
        dsimp only [m_int]; push_cast; linarith
      have hlo : (0 : ℝ) ≤ (m_int : ℝ) := hym ▸ (y s).2.1
      have hhi : (m_int : ℝ) ≤ 1 := hym ▸ (y s).2.2
      have hlo_z : (0 : ℤ) ≤ m_int := by exact_mod_cast hlo
      have hhi_z : m_int ≤ 1 := by exact_mod_cast hhi
      rcases (by omega : m_int = 0 ∨ m_int = 1) with hm0 | hm1
      · exact Or.inl (by rw [hym, hm0]; norm_num)
      · exact Or.inr (by rw [hym, hm1]; norm_num)
    exact ⟨hcoord 0 a rfl, hcoord 1 b rfl⟩
  exact hnc k y hyJk hcorner

private lemma connectedComponentIn_eq_through_omitted_dyadicCell
    (hn : ∀ s : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) s)
    {ω : ℕ → NonemptySubsets (CubeIndex ![2, 2])} {m cx cy : ℕ}
    (homit : ∀ u : StageWord (fun s ↦ ↥(ω s).1) 0 m,
      ¬ (subWordCoordIndex 0 u = cx ∧ subWordCoordIndex 1 u = cy))
    {p₁ p₂ : Fin 2 → ℝ}
    (hp₁_cl : p₁ ∈ dyadicClosedCell m cx cy)
    (hp₁_c : p₁ ∈ planarComplement (fractalCubeLimitSet hn ω))
    (hp₂_cl : p₂ ∈ dyadicClosedCell m cx cy)
    (hp₂_c : p₂ ∈ planarComplement (fractalCubeLimitSet hn ω)) :
    connectedComponentIn (planarComplement (fractalCubeLimitSet hn ω)) p₁ =
      connectedComponentIn (planarComplement (fractalCubeLimitSet hn ω)) p₂ := by
  let Φ := fractalCubeNIFS hn ω
  let J := fractalCubeLimitSet hn ω
  have hn_two : ∀ s : Fin 2, (![2, 2] : Fin 2 → ℕ) s = 2 := fun s ↦ by
    rcases fin2_eq_zero_or_one s with rfl | rfl <;> rfl
  have hopen : IsOpen (planarComplement J) :=
    isOpen_planarComplement_of_isCompact Φ.isCompact_limitSet
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hopenCell_sub : dyadicOpenCell m cx cy ⊆ planarComplement J := by
    rintro p ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ ⟨x, hxJ, rfl⟩
    have hx0 : x ∈ Φ.shiftedLimitSet 0 := by rwa [Φ.shiftedLimitSet_zero]
    rw [Φ.shiftedLimitSet_eq_iUnion_stagePiece (Nat.zero_le m)] at hx0
    obtain ⟨u, hx_piece⟩ := Set.mem_iUnion.mp hx0
    obtain ⟨y, _, rfl⟩ := Φ.mem_stagePiece_iff.mp hx_piece
    have hidx_eq : ∀ (s : Fin 2) (c : ℕ),
        (c : ℝ) / (2 : ℝ) ^ m < ((Φ.stageMap u y) s : ℝ) →
        ((Φ.stageMap u y) s : ℝ) < ((c : ℝ) + 1) / (2 : ℝ) ^ m →
        subWordCoordIndex s u = c := by
      intro s c hlo hhi
      rw [coe_stageMap_fractalCubeNIFS_apply hn ω u y s] at hlo hhi
      have hpow_s : ((![2, 2] : Fin 2 → ℕ) s : ℝ) ^ (m - 0) = (2 : ℝ) ^ m := by
        rw [Nat.sub_zero, hn_two s]; norm_num
      rw [hpow_s, div_lt_div_iff_of_pos_right hpow_pos] at hlo hhi
      have hy0 := (y s).2.1; have hy1 := (y s).2.2
      have h1 : (c : ℝ) < (subWordCoordIndex s u : ℝ) + 1 := by linarith
      have h2 : (subWordCoordIndex s u : ℝ) < (c : ℝ) + 1 := by linarith
      have hn1 : c < subWordCoordIndex s u + 1 := by exact_mod_cast h1
      have hn2 : subWordCoordIndex s u < c + 1 := by exact_mod_cast h2
      omega
    exact homit u ⟨hidx_eq 0 cx hx_lo hx_hi, hidx_eq 1 cy hy_lo hy_hi⟩
  let center : Fin 2 → ℝ :=
    ![((cx : ℝ) + 1 / 2) / (2 : ℝ) ^ m, ((cy : ℝ) + 1 / 2) / (2 : ℝ) ^ m]
  have hcenter_mem : center ∈ dyadicOpenCell m cx cy := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [center] <;>
      exact (div_lt_div_iff_of_pos_right hpow_pos).mpr (by linarith)
  have hto_center : ∀ {p : Fin 2 → ℝ},
      p ∈ dyadicClosedCell m cx cy → p ∈ planarComplement J →
      connectedComponentIn (planarComplement J) p =
        connectedComponentIn (planarComplement J) center := by
    intro p ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ hp_c
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen p hp_c
    let t : ℝ := min (1 / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let q : Fin 2 → ℝ := (1 - t) • p + t • center
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hwidth_le1 : 1 / (2 : ℝ) ^ m ≤ 1 := div_le_one_of_le₀ hpow_ge1 hpow_pos.le
    have hq_ball : dist q p < δ := by
      refine (dist_pi_lt_iff hδ_pos).mpr fun s ↦ ?_
      change |((1 - t) * p s + t * center s) - p s| < δ
      rw [show (1 - t) * p s + t * center s - p s = t * (center s - p s) by ring,
        abs_mul, abs_of_pos ht_pos]
      have hdiff_le1 : |center s - p s| ≤ 1 := by
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · dsimp only [center]
          rw [Matrix.cons_val_zero]
          have h1 : |((cx : ℝ) + 1 / 2) / (2 : ℝ) ^ m - p 0| ≤ 1 / (2 : ℝ) ^ m := by
            rw [abs_le]
            have hlo0 : (cx : ℝ) / (2 : ℝ) ^ m ≤ ((cx : ℝ) + 1 / 2) / (2 : ℝ) ^ m :=
              (div_le_div_iff_of_pos_right hpow_pos).mpr (by linarith)
            have hhi0 : ((cx : ℝ) + 1 / 2) / (2 : ℝ) ^ m ≤ ((cx : ℝ) + 1) / (2 : ℝ) ^ m :=
              (div_le_div_iff_of_pos_right hpow_pos).mpr (by linarith)
            have hw0 : ((cx : ℝ) + 1) / (2 : ℝ) ^ m - (cx : ℝ) / (2 : ℝ) ^ m =
                1 / (2 : ℝ) ^ m := by ring
            exact ⟨by linarith, by linarith⟩
          exact h1.trans hwidth_le1
        · dsimp only [center]
          rw [Matrix.cons_val_one]
          have h1 : |((cy : ℝ) + 1 / 2) / (2 : ℝ) ^ m - p 1| ≤ 1 / (2 : ℝ) ^ m := by
            rw [abs_le]
            have hlo1 : (cy : ℝ) / (2 : ℝ) ^ m ≤ ((cy : ℝ) + 1 / 2) / (2 : ℝ) ^ m :=
              (div_le_div_iff_of_pos_right hpow_pos).mpr (by linarith)
            have hhi1 : ((cy : ℝ) + 1 / 2) / (2 : ℝ) ^ m ≤ ((cy : ℝ) + 1) / (2 : ℝ) ^ m :=
              (div_le_div_iff_of_pos_right hpow_pos).mpr (by linarith)
            have hw1 : ((cy : ℝ) + 1) / (2 : ℝ) ^ m - (cy : ℝ) / (2 : ℝ) ^ m =
                1 / (2 : ℝ) ^ m := by ring
            exact ⟨by linarith, by linarith⟩
          exact h1.trans hwidth_le1
      calc t * |center s - p s| ≤ (δ / 2) * 1 :=
            mul_le_mul (min_le_right _ _) hdiff_le1 (abs_nonneg _) (half_pos hδ_pos).le
        _ < δ := by linarith
    have hq_open : q ∈ dyadicOpenCell m cx cy := by
      obtain ⟨hcx0, hcx1, hcy0, hcy1⟩ := hcenter_mem
      have h1mt : 0 < 1 - t := by linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (cx : ℝ) / (2 : ℝ) ^ m < (1 - t) * p 0 + t * center 0
        nlinarith
      · change (1 - t) * p 0 + t * center 0 < ((cx : ℝ) + 1) / (2 : ℝ) ^ m
        nlinarith
      · change (cy : ℝ) / (2 : ℝ) ^ m < (1 - t) * p 1 + t * center 1
        nlinarith
      · change (1 - t) * p 1 + t * center 1 < ((cy : ℝ) + 1) / (2 : ℝ) ^ m
        nlinarith
    have hq_to_c : connectedComponentIn (planarComplement J) q =
        connectedComponentIn (planarComplement J) center := by
      refine connectedComponentIn_eq_of_segment_subset fun u hu0 hu1 ↦ hopenCell_sub ?_
      obtain ⟨qx0, qx1, qy0, qy1⟩ := hq_open
      obtain ⟨cx0, cx1, cy0, cy1⟩ := hcenter_mem
      have hconv_lt : ∀ {lo hi a b : ℝ}, lo < a → a < hi → lo < b → b < hi →
          lo < (1 - u) * a + u * b ∧ (1 - u) * a + u * b < hi := by
        intro lo hi a b ha0 ha1 hb0 hb1
        rcases eq_or_lt_of_le hu0 with rfl | hu_pos
        · exact ⟨by linarith, by linarith⟩
        · have h1mu : 0 ≤ 1 - u := by linarith
          exact ⟨by nlinarith, by nlinarith⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (cx : ℝ) / (2 : ℝ) ^ m < (1 - u) * q 0 + u * center 0
        exact (hconv_lt qx0 qx1 cx0 cx1).1
      · change (1 - u) * q 0 + u * center 0 < ((cx : ℝ) + 1) / (2 : ℝ) ^ m
        exact (hconv_lt qx0 qx1 cx0 cx1).2
      · change (cy : ℝ) / (2 : ℝ) ^ m < (1 - u) * q 1 + u * center 1
        exact (hconv_lt qy0 qy1 cy0 cy1).1
      · change (1 - u) * q 1 + u * center 1 < ((cy : ℝ) + 1) / (2 : ℝ) ^ m
        exact (hconv_lt qy0 qy1 cy0 cy1).2
    exact (connectedComponentIn_eq_of_mem_ball hδ_pos hball hq_ball).trans hq_to_c
  exact (hto_center hp₁_cl hp₁_c).trans (hto_center hp₂_cl hp₂_c).symm

/-- **Remark `L389–397` (empty bounded complement components for $n = ![2, 2], r = 1$)**:
when $n = ![2, 2]$ and $r = 1$, almost surely
`BoundedComplementComponents (randomFractalCubeLimitSet hn ω) = ∅`. -/
theorem ae_empty_boundedComplementComponents_two_by_two
    (hn : ∀ s : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) s :=
      fun s ↦ by rcases fin2_eq_zero_or_one s with rfl | rfl <;> decide)
    (hr : 1 ≤ (∏ k : Fin 2, (![2, 2] : Fin 2 → ℕ) k) - 1 := by decide) :
    ∀ᵐ ω ∂codimRProductMeasure (r := 1) hn hr,
      BoundedComplementComponents (randomFractalCubeLimitSet hn ω) = ∅ := by
  refine (ae_satisfiesNoCorner hn (le_refl 1) hr).mono fun ω hnc ↦ ?_
  let ω' : ℕ → NonemptySubsets (CubeIndex ![2, 2]) := fun s ↦ (ω s).1
  let Φ := fractalCubeNIFS hn ω'
  let J := fractalCubeLimitSet hn ω'
  have hn_two : ∀ s : Fin 2, (![2, 2] : Fin 2 → ℕ) s = 2 := fun s ↦ by
    rcases fin2_eq_zero_or_one s with rfl | rfl <;> rfl
  have hopen : IsOpen (planarComplement J) :=
    isOpen_planarComplement_of_isCompact Φ.isCompact_limitSet
  have hcard1 : ∀ s : ℕ, ((Set.univ : Set (CubeIndex ![2, 2])) \ (ω' s).1).ncard = 1 :=
    fun s ↦ ncard_compl_codimRSubsets (ω s)
  -- Boundary dyadic points connect directly outside `[0, 1]^2`:
  have hgrid_bdry : ∀ (k : ℕ) (a b : ℤ),
      (a ≤ 0 ∨ (2 : ℤ) ^ k ≤ a ∨ b ≤ 0 ∨ (2 : ℤ) ^ k ≤ b) →
      connectedComponentIn (planarComplement J) (dyadicGridPt k a b) =
        connectedComponentIn (planarComplement J) extBasePt := by
    intro k a b hbd
    let p := dyadicGridPt k a b
    have hp_c := dyadicGridPt_mem_planarComplement_of_noCorner hn hnc k a b
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen p hp_c
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rcases hbd with ha0 | ha1 | hb0 | hb1
    · let q : Fin 2 → ℝ := ![p 0 - ε / 2, p 1]
      have hq_ball : dist q p < ε := (dist_pi_lt_iff hε_pos).mpr fun s ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · dsimp only [q]; rw [Matrix.cons_val_zero, Real.dist_eq]
          rw [show p 0 - ε / 2 - p 0 = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε_pos)]
          linarith
        · dsimp only [q]; rw [Matrix.cons_val_one, Matrix.cons_val_zero, dist_self]; exact hε_pos
      have hp0_le : p 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha0) hpow_pos.le
      exact (connectedComponentIn_eq_of_mem_ball hε_pos hball hq_ball).trans
        (connectedComponentIn_eq_extBasePt_of_outside_unitSquare
          (Or.inl (by dsimp [q]; linarith)) J)
    · let q : Fin 2 → ℝ := ![p 0 + ε / 2, p 1]
      have hq_ball : dist q p < ε := (dist_pi_lt_iff hε_pos).mpr fun s ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · dsimp only [q]; rw [Matrix.cons_val_zero, Real.dist_eq]
          rw [show p 0 + ε / 2 - p 0 = ε / 2 by ring, abs_of_pos (half_pos hε_pos)]
          linarith
        · dsimp only [q]; rw [Matrix.cons_val_one, Matrix.cons_val_zero, dist_self]; exact hε_pos
      have hp0_ge : 1 ≤ p 0 := (one_le_div hpow_pos).mpr (by exact_mod_cast ha1)
      exact (connectedComponentIn_eq_of_mem_ball hε_pos hball hq_ball).trans
        (connectedComponentIn_eq_extBasePt_of_outside_unitSquare
          (Or.inr (Or.inl (by dsimp [q]; linarith))) J)
    · let q : Fin 2 → ℝ := ![p 0, p 1 - ε / 2]
      have hq_ball : dist q p < ε := (dist_pi_lt_iff hε_pos).mpr fun s ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · dsimp only [q]; rw [Matrix.cons_val_zero, dist_self]; exact hε_pos
        · dsimp only [q]; rw [Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq]
          rw [show p 1 - ε / 2 - p 1 = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε_pos)]
          linarith
      have hp1_le : p 1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hb0) hpow_pos.le
      exact (connectedComponentIn_eq_of_mem_ball hε_pos hball hq_ball).trans
        (connectedComponentIn_eq_extBasePt_of_outside_unitSquare
          (Or.inr (Or.inr (Or.inl (by dsimp [q]; linarith)))) J)
    · let q : Fin 2 → ℝ := ![p 0, p 1 + ε / 2]
      have hq_ball : dist q p < ε := (dist_pi_lt_iff hε_pos).mpr fun s ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · dsimp only [q]; rw [Matrix.cons_val_zero, dist_self]; exact hε_pos
        · dsimp only [q]; rw [Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq]
          rw [show p 1 + ε / 2 - p 1 = ε / 2 by ring, abs_of_pos (half_pos hε_pos)]
          linarith
      have hp1_ge : 1 ≤ p 1 := (one_le_div hpow_pos).mpr (by exact_mod_cast hb1)
      exact (connectedComponentIn_eq_of_mem_ball hε_pos hball hq_ball).trans
        (connectedComponentIn_eq_extBasePt_of_outside_unitSquare
          (Or.inr (Or.inr (Or.inr (by dsimp [q]; linarith)))) J)
  -- Induction on `k`: every `dyadicGridPt k a b` connects to `extBasePt`:
  have hgrid_all : ∀ (k : ℕ) (a b : ℤ),
      connectedComponentIn (planarComplement J) (dyadicGridPt k a b) =
        connectedComponentIn (planarComplement J) extBasePt := by
    intro k
    induction k with
    | zero =>
      intro a b
      exact hgrid_bdry 0 a b (by simp only [pow_zero]; omega)
    | succ k ih =>
      intro a b
      by_cases hbd : a ≤ 0 ∨ (2 : ℤ) ^ (k + 1) ≤ a ∨ b ≤ 0 ∨ (2 : ℤ) ^ (k + 1) ≤ b
      · exact hgrid_bdry (k + 1) a b hbd
      · push Not at hbd
        rcases hbd with ⟨ha_gt0, ha_lt, hb_gt0, hb_lt⟩
        obtain ⟨an, rfl⟩ : ∃ an : ℕ, (an : ℤ) = a :=
          ⟨a.toNat, Int.toNat_of_nonneg (by linarith)⟩
        obtain ⟨bn, rfl⟩ : ∃ bn : ℕ, (bn : ℤ) = b :=
          ⟨b.toNat, Int.toNat_of_nonneg (by linarith)⟩
        have han_pos : 1 ≤ an := by omega
        have hbn_pos : 1 ≤ bn := by omega
        obtain ⟨del_k, hdel_k⟩ := Set.ncard_eq_one.mp (hcard1 k)
        have hdel_notMem : del_k ∉ (ω' k).1 := by
          have hm : del_k ∈ (Set.univ : Set _) \ (ω' k).1 :=
            hdel_k ▸ Set.mem_singleton del_k
          exact hm.2
        let d0 : ℕ := (del_k 0 : ℕ)
        let d1 : ℕ := (del_k 1 : ℕ)
        have hd0_lt : d0 < 2 := ((del_k 0).2).trans_eq (hn_two 0)
        have hd1_lt : d1 < 2 := ((del_k 1).2).trans_eq (hn_two 1)
        -- For every `(cx, cy)`, cell `(2 * cx + d0, 2 * cy + d1)` at stage `k + 1` is omitted:
        have homit_subcell : ∀ (cx cy : ℕ) (w : StageWord (fun s ↦ ↥(ω' s).1) 0 (k + 1)),
            ¬ (subWordCoordIndex 0 w = 2 * cx + d0 ∧ subWordCoordIndex 1 w = 2 * cy + d1) := by
          intro cx cy w ⟨hxw, hyw⟩
          let ik := lastCoord (Nat.zero_le k) w
          have hsnoc : ∀ s : Fin 2,
              subWordCoordIndex s w =
                2 * subWordCoordIndex s (phiVertex (Nat.zero_le k) w) + (ik.1 s : ℕ) := fun s ↦ by
            conv_lhs =>
              rw [← stageWordSnoc_phiVertex_lastCoord (Nat.zero_le k) w,
                subWordCoordIndex_stageWordSnoc hn]
            congr 2; exact hn_two s
          have hik0_lt : (ik.1 0 : ℕ) < 2 := ((ik.1 0).2).trans_eq (hn_two 0)
          have hik1_lt : (ik.1 1 : ℕ) < 2 := ((ik.1 1).2).trans_eq (hn_two 1)
          rw [hsnoc 0] at hxw; rw [hsnoc 1] at hyw
          have hik_eq : ik.1 = del_k := funext fun s ↦ by
            rcases fin2_eq_zero_or_one s with rfl | rfl
            · exact Fin.ext (by omega : (ik.1 0 : ℕ) = d0)
            · exact Fin.ext (by omega : (ik.1 1 : ℕ) = d1)
          exact hdel_notMem (hik_eq ▸ ik.2)
        let qa := an / 2; let ra := an % 2
        let qb := bn / 2; let rb := bn % 2
        have han_div : an = 2 * qa + ra := (Nat.div_add_mod an 2).symm
        have hbn_div : bn = 2 * qb + rb := (Nat.div_add_mod bn 2).symm
        have hra_lt : ra < 2 := Nat.mod_lt an (by norm_num)
        have hrb_lt : rb < 2 := Nat.mod_lt bn (by norm_num)
        have hpow_succ : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ (2 : ℝ) k
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        have hdyadic_scale : ∀ x y : ℤ,
            dyadicGridPt k x y = dyadicGridPt (k + 1) (2 * x) (2 * y) := fun x y ↦ by
          funext s
          rcases fin2_eq_zero_or_one s with rfl | rfl <;>
            { dsimp only [dyadicGridPt]; rw [hpow_succ]; push_cast; field_simp }
        have hmem_closed_iff : ∀ (cx cy : ℕ) (ax bx : ℤ),
            (cx : ℤ) ≤ ax ∧ ax ≤ (cx : ℤ) + 1 ∧ (cy : ℤ) ≤ bx ∧ bx ≤ (cy : ℤ) + 1 →
            dyadicGridPt (k + 1) ax bx ∈ dyadicClosedCell (k + 1) cx cy := by
          rintro cx cy ax bx ⟨h1, h2, h3, h4⟩
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [dyadicGridPt] <;>
            exact (div_le_div_iff_of_pos_right hpow_pos).mpr (by exact_mod_cast ‹_›)
        rcases (by omega : ra = 0 ∨ ra = 1) with hra0 | hra1 <;>
          rcases (by omega : rb = 0 ∨ rb = 1) with hrb0 | hrb1
        · -- Case `(ra, rb) = (0, 0)`:
          have ha_2 : (an : ℤ) = 2 * (qa : ℤ) := by omega
          have hb_2 : (bn : ℤ) = 2 * (qb : ℤ) := by omega
          rw [ha_2, hb_2, ← hdyadic_scale]
          exact ih qa qb
        · -- Case `(ra, rb) = (0, 1)` (`1 ≤ qa`):
          have hqa_pos : 1 ≤ qa := by omega
          let cx := qa - d0; let cy := qb
          have heq_cell := connectedComponentIn_eq_through_omitted_dyadicCell hn
            (homit_subcell cx cy)
            (p₁ := dyadicGridPt (k + 1) (an : ℤ) (bn : ℤ))
            (p₂ := dyadicGridPt k (qa : ℤ) ((qb + d1 : ℕ) : ℤ))
            (hmem_closed_iff (2 * cx + d0) (2 * cy + d1) (an : ℤ) (bn : ℤ)
              (by dsimp only [cx, cy]; push_cast; omega))
            (dyadicGridPt_mem_planarComplement_of_noCorner hn hnc (k + 1) (an : ℤ) (bn : ℤ))
            (by
              rw [hdyadic_scale]
              exact hmem_closed_iff (2 * cx + d0) (2 * cy + d1) (2 * (qa : ℤ))
                (2 * ((qb + d1 : ℕ) : ℤ)) (by dsimp only [cx, cy]; push_cast; omega))
            (dyadicGridPt_mem_planarComplement_of_noCorner hn hnc k _ _)
          exact heq_cell.trans (ih _ _)
        · -- Case `(ra, rb) = (1, 0)` (`1 ≤ qb`):
          have hqb_pos : 1 ≤ qb := by omega
          let cx := qa; let cy := qb - d1
          have heq_cell := connectedComponentIn_eq_through_omitted_dyadicCell hn
            (homit_subcell cx cy)
            (p₁ := dyadicGridPt (k + 1) (an : ℤ) (bn : ℤ))
            (p₂ := dyadicGridPt k ((qa + d0 : ℕ) : ℤ) (qb : ℤ))
            (hmem_closed_iff (2 * cx + d0) (2 * cy + d1) (an : ℤ) (bn : ℤ)
              (by dsimp only [cx, cy]; push_cast; omega))
            (dyadicGridPt_mem_planarComplement_of_noCorner hn hnc (k + 1) (an : ℤ) (bn : ℤ))
            (by
              rw [hdyadic_scale]
              exact hmem_closed_iff (2 * cx + d0) (2 * cy + d1)
                (2 * ((qa + d0 : ℕ) : ℤ)) (2 * (qb : ℤ))
                (by dsimp only [cx, cy]; push_cast; omega))
            (dyadicGridPt_mem_planarComplement_of_noCorner hn hnc k _ _)
          exact heq_cell.trans (ih _ _)
        · -- Case `(ra, rb) = (1, 1)`:
          let cx := qa; let cy := qb
          have heq_cell := connectedComponentIn_eq_through_omitted_dyadicCell hn
            (homit_subcell cx cy)
            (p₁ := dyadicGridPt (k + 1) (an : ℤ) (bn : ℤ))
            (p₂ := dyadicGridPt k ((qa + d0 : ℕ) : ℤ) ((qb + d1 : ℕ) : ℤ))
            (hmem_closed_iff (2 * cx + d0) (2 * cy + d1) (an : ℤ) (bn : ℤ)
              (by dsimp only [cx, cy]; push_cast; omega))
            (dyadicGridPt_mem_planarComplement_of_noCorner hn hnc (k + 1) (an : ℤ) (bn : ℤ))
            (by
              rw [hdyadic_scale]
              exact hmem_closed_iff (2 * cx + d0) (2 * cy + d1)
                (2 * ((qa + d0 : ℕ) : ℤ)) (2 * ((qb + d1 : ℕ) : ℤ))
                (by dsimp only [cx, cy]; push_cast; omega))
            (dyadicGridPt_mem_planarComplement_of_noCorner hn hnc k _ _)
          exact heq_cell.trans (ih _ _)
  -- Conclude by dyadic density in every complement ball `Metric.ball z ε`:
  refine boundedComplementComponents_eq_empty_of_forall_eq_extBasePt fun z hz ↦ ?_
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen z hz
  have htend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε_pos)).exists
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let a : ℤ := ⌊z 0 * (2 : ℝ) ^ k⌋
  let b : ℤ := ⌊z 1 * (2 : ℝ) ^ k⌋
  have hdist : dist (dyadicGridPt k a b) z < ε := by
    refine (dist_pi_lt_iff hε_pos).mpr fun s ↦ ?_
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · dsimp only [dyadicGridPt]
      have h1 : (a : ℝ) ≤ z 0 * (2 : ℝ) ^ k := Int.floor_le _
      have h2 : z 0 * (2 : ℝ) ^ k < (a : ℝ) + 1 := Int.lt_floor_add_one _
      have hdiff : |(a : ℝ) / (2 : ℝ) ^ k - z 0| < 1 / (2 : ℝ) ^ k := by
        rw [show (a : ℝ) / (2 : ℝ) ^ k - z 0 = ((a : ℝ) - z 0 * (2 : ℝ) ^ k) / (2 : ℝ) ^ k by
          field_simp [hpow_pos.ne'], abs_div, abs_of_pos hpow_pos]
        exact (div_lt_div_iff_of_pos_right hpow_pos).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
      exact hdiff.trans hk
    · dsimp only [dyadicGridPt]
      have h1 : (b : ℝ) ≤ z 1 * (2 : ℝ) ^ k := Int.floor_le _
      have h2 : z 1 * (2 : ℝ) ^ k < (b : ℝ) + 1 := Int.lt_floor_add_one _
      have hdiff : |(b : ℝ) / (2 : ℝ) ^ k - z 1| < 1 / (2 : ℝ) ^ k := by
        rw [show (b : ℝ) / (2 : ℝ) ^ k - z 1 = ((b : ℝ) - z 1 * (2 : ℝ) ^ k) / (2 : ℝ) ^ k by
          field_simp [hpow_pos.ne'], abs_div, abs_of_pos hpow_pos]
        exact (div_lt_div_iff_of_pos_right hpow_pos).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
      exact hdiff.trans hk
  exact (connectedComponentIn_eq_of_mem_ball hε_pos hball hdist).trans (hgrid_all k a b)

/-! ### 4. Regime I ($1 \le r < \min\{n_0, n_1\}$, $2 < n_0 \lor 2 < n_1$): framed holes -/

/-- Second-step framed-hole predicate on $S \subseteq \mathrm{CubeIndex}\,n$: omits top-right
subcell `(n 0 - 1, n 1 - 1)` while retaining the entire bottom row `y = 0` and left column `x = 0`.
-/
private abbrev HasFramedHoleStep {n : Fin 2 → ℕ} (hn : ∀ s, 2 ≤ n s)
    (S : Set (CubeIndex n)) : Prop :=
  mkPlanarIdx ⟨n 0 - 1, by have := hn 0; omega⟩ ⟨n 1 - 1, by have := hn 1; omega⟩ ∉ S ∧
    (∀ a : Fin (n 0), mkPlanarIdx a ⟨0, by have := hn 1; omega⟩ ∈ S) ∧
    (∀ b : Fin (n 1), mkPlanarIdx ⟨0, by have := hn 0; omega⟩ b ∈ S)

private lemma exists_codimRSubset_framedHolePair {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr1 : 1 ≤ r) (hr_lt : r < min (n 0) (n 1))
    (hgt2 : 2 < n 0 ∨ 2 < n 1) (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∃ s₀ s₁ : ↥(CodimRSubsets n r),
      HasTwoByTwoBlock hn s₀.1.1 ∧ HasFramedHoleStep hn s₁.1.1 := by
  classical
  have h0 := hn 0; have h1 := hn 1
  have hr0 : r < n 0 := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr1' : r < n 1 := lt_of_lt_of_le hr_lt (min_le_right _ _)
  -- Step 1: `s₀` with `HasTwoByTwoBlock`:
  let i00 : CubeIndex n := mkPlanarIdx ⟨0, by omega⟩ ⟨0, by omega⟩
  let i10 : CubeIndex n := mkPlanarIdx ⟨1, by omega⟩ ⟨0, by omega⟩
  let i11 : CubeIndex n := mkPlanarIdx ⟨1, by omega⟩ ⟨1, by omega⟩
  let i01 : CubeIndex n := mkPlanarIdx ⟨0, by omega⟩ ⟨1, by omega⟩
  let A₀ : Finset (CubeIndex n) := {i00, i10, i11, i01}
  have hA₀_le : A₀.card ≤ 4 := by
    calc A₀.card ≤ ({i10, i11, i01} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({i11, i01} : Finset _).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({i01} : Finset _).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have hrA₀ : r + A₀.card ≤ ∏ k : Fin 2, n k := by
    rw [Fin.prod_univ_two]
    rcases hgt2 with hn0_gt | hn1_gt <;> nlinarith
  obtain ⟨s₀, -, hs₀_in⟩ := exists_codimRSubset_keep_avoid hn hr ∅ A₀
    (Finset.disjoint_empty_left _) (Nat.zero_le r) hrA₀
  -- Step 2: `s₁` with `HasFramedHoleStep`:
  let topCorner : CubeIndex n := mkPlanarIdx ⟨n 0 - 1, by omega⟩ ⟨n 1 - 1, by omega⟩
  let D₁ : Finset (CubeIndex n) := {topCorner}
  let A_row : Finset (CubeIndex n) :=
    (Finset.univ : Finset (Fin (n 0))).image fun a ↦ mkPlanarIdx a ⟨0, by omega⟩
  let A_col : Finset (CubeIndex n) :=
    ((Finset.univ : Finset (Fin (n 1))).erase ⟨0, by omega⟩).image
      fun b ↦ mkPlanarIdx ⟨0, by omega⟩ b
  let A₁ : Finset (CubeIndex n) := A_row ∪ A_col
  have hA₁_le : A₁.card ≤ n 0 + (n 1 - 1) := by
    have hrow : A_row.card ≤ n 0 := Finset.card_image_le.trans (by simp)
    have hcol : A_col.card ≤ n 1 - 1 :=
      Finset.card_image_le.trans
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hrow hcol)
  have hdisj₁ : Disjoint D₁ A₁ := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    rcases Finset.mem_union.mp hmem with hrow | hcol
    · rcases Finset.mem_image.mp hrow with ⟨a, -, ha⟩
      have h := congrArg (fun x : CubeIndex n ↦ (x 1 : ℕ)) ha
      simp only [topCorner, mkPlanarIdx_one] at h; omega
    · rcases Finset.mem_image.mp hcol with ⟨b, -, hb⟩
      have h := congrArg (fun x : CubeIndex n ↦ (x 0 : ℕ)) hb
      simp only [topCorner, mkPlanarIdx_zero] at h; omega
  have hrA₁ : r + A₁.card ≤ ∏ k : Fin 2, n k := by
    rw [Fin.prod_univ_two]
    have hn1_add : (n 1 - 1) + 1 = n 1 := Nat.sub_add_cancel (by omega)
    have hprod_bound : r + (n 0 + (n 1 - 1)) ≤ n 0 * n 1 := by
      rcases eq_or_lt_of_le h0 with hn0_eq2 | hn0_gt2
      · have hr_eq1 : r = 1 := by omega
        have hn1_gt2 : 2 < n 1 := by rcases hgt2 with h | h <;> omega
        nlinarith
      · nlinarith
    exact (Nat.add_le_add_left hA₁_le r).trans hprod_bound
  obtain ⟨s₁, hs₁_omit, hs₁_keep⟩ := exists_codimRSubset_keep_avoid hn hr D₁ A₁ hdisj₁
    (by simp [D₁, hr1]) hrA₁
  refine ⟨s₀, s₁,
    ⟨hs₀_in i00 (by simp [A₀]), hs₀_in i10 (by simp [A₀]),
     hs₀_in i11 (by simp [A₀]), hs₀_in i01 (by simp [A₀])⟩,
    hs₁_omit topCorner (Finset.mem_singleton_self _),
    fun a ↦ hs₁_keep _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))),
    fun b ↦ ?_⟩
  by_cases hb0 : b = ⟨0, by omega⟩
  · subst hb0
    exact hs₁_keep _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · exact hs₁_keep _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩)))

/-- Open-rectangle trapping lemma: if $p_0 \in S \cap (x_L, x_R) \times (y_B, y_T)$ and the
boundary of $[x_L, x_R] \times [y_B, y_T]$ avoids $S$, then
`connectedComponentIn S p₀ ⊆ (x_L, x_R) × (y_B, y_T)`. -/
private lemma connectedComponentIn_subset_openRect {S : Set (Fin 2 → ℝ)}
    {xl xr yb yt : ℝ} {p₀ : Fin 2 → ℝ}
    (hp₀_S : p₀ ∈ S)
    (hp₀_rect : xl < p₀ 0 ∧ p₀ 0 < xr ∧ yb < p₀ 1 ∧ p₀ 1 < yt)
    (hbdry : ∀ p : Fin 2 → ℝ,
      xl ≤ p 0 → p 0 ≤ xr → yb ≤ p 1 → p 1 ≤ yt →
      (p 0 = xl ∨ p 0 = xr ∨ p 1 = yb ∨ p 1 = yt) → p ∉ S) :
    connectedComponentIn S p₀ ⊆
      {p : Fin 2 → ℝ | xl < p 0 ∧ p 0 < xr ∧ yb < p 1 ∧ p 1 < yt} := by
  let R_open : Set (Fin 2 → ℝ) := {p | xl < p 0 ∧ p 0 < xr ∧ yb < p 1 ∧ p 1 < yt}
  let R_closed : Set (Fin 2 → ℝ) := {p | xl ≤ p 0 ∧ p 0 ≤ xr ∧ yb ≤ p 1 ∧ p 1 ≤ yt}
  have hopen_in : IsOpen R_open :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter <|
      (isOpen_lt (continuous_apply 0) continuous_const).inter <|
        (isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt (continuous_apply 1) continuous_const)
  have hclosed_box : IsClosed R_closed :=
    (isClosed_le continuous_const (continuous_apply 0)).inter <|
      (isClosed_le (continuous_apply 0) continuous_const).inter <|
        (isClosed_le continuous_const (continuous_apply 1)).inter
          (isClosed_le (continuous_apply 1) continuous_const)
  have hdisj : Disjoint R_open R_closedᶜ :=
    Set.disjoint_left.mpr fun p ⟨h1, h2, h3, h4⟩ hnot ↦ hnot ⟨h1.le, h2.le, h3.le, h4.le⟩
  have hcov : connectedComponentIn S p₀ ⊆ R_open ∪ R_closedᶜ := by
    intro p hp
    have hpS : p ∈ S := connectedComponentIn_subset S p₀ hp
    by_cases hp_cl : p ∈ R_closed
    · obtain ⟨h1, h2, h3, h4⟩ := hp_cl
      refine Or.inl ⟨lt_of_le_of_ne h1 fun he ↦ hbdry p h1 h2 h3 h4 (Or.inl he.symm) hpS,
        lt_of_le_of_ne h2 fun he ↦ hbdry p h1 h2 h3 h4 (Or.inr (Or.inl he)) hpS,
        lt_of_le_of_ne h3 fun he ↦ hbdry p h1 h2 h3 h4 (Or.inr (Or.inr (Or.inl he.symm))) hpS,
        lt_of_le_of_ne h4 fun he ↦ hbdry p h1 h2 h3 h4 (Or.inr (Or.inr (Or.inr he))) hpS⟩
    · exact Or.inr hp_cl
  exact (isConnected_connectedComponentIn_iff.mpr hp₀_S).isPreconnected.subset_left_of_subset_union
    hopen_in hclosed_box.isOpen_compl hdisj hcov ⟨p₀, mem_connectedComponentIn hp₀_S, hp₀_rect⟩

private def canonicalPrefixWord {n : Fin 2 → ℕ} {ω : ℕ → NonemptySubsets (CubeIndex n)}
    (τ : ∀ q : ℕ, ↥(ω q).1) : ∀ k : ℕ, StageWord (fun q ↦ ↥(ω q).1) 0 k
  | 0 => fun idx ↦ (Nat.not_lt_zero idx.1 idx.2).elim
  | k + 1 => stageWordSnoc (Nat.zero_le k) (canonicalPrefixWord τ k) (τ k)

private lemma subWordCoordIndex_canonicalPrefixWord_mono {n : Fin 2 → ℕ} (hn : ∀ s, 2 ≤ n s)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (τ : ∀ q : ℕ, ↥(ω q).1) (s : Fin 2)
    (k d : ℕ) :
    n s ^ d * subWordCoordIndex s (canonicalPrefixWord τ k) ≤
      subWordCoordIndex s (canonicalPrefixWord τ (k + d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsnoc : subWordCoordIndex s (canonicalPrefixWord τ (k + (d + 1))) =
        n s * subWordCoordIndex s (canonicalPrefixWord τ (k + d)) + ((τ (k + d)).1 s : ℕ) := by
      change subWordCoordIndex s (canonicalPrefixWord τ ((k + d) + 1)) = _
      dsimp only [canonicalPrefixWord]
      exact subWordCoordIndex_stageWordSnoc hn s (Nat.zero_le (k + d)) _ _
    rw [hsnoc, pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left (n s) ih).trans (Nat.le_add_right _ _)

/-- **Remark `L389–397` (infinitely many bounded complement components in Regime I)**:
when $1 \le r < \min\{n_0, n_1\}$ and $2 < n_0 \lor 2 < n_1$, almost surely
`(BoundedComplementComponents (randomFractalCubeLimitSet hn ω)).Infinite`. -/
theorem ae_infinite_boundedComplementComponents {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr1 : 1 ≤ r) (hr_lt : r < min (n 0) (n 1))
    (hgt2 : 2 < n 0 ∨ 2 < n 1) (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      (BoundedComplementComponents (randomFractalCubeLimitSet hn ω)).Infinite := by
  classical
  obtain ⟨s₀, s₁, hs₀_blk, hs₁_hole⟩ :=
    exists_codimRSubset_framedHolePair hn hr1 hr_lt hgt2 hr
  let hit : (Fin 2 → ↥(CodimRSubsets n r)) → Prop :=
    fun g ↦ HasTwoByTwoBlock hn ((g 0).1).1 ∧ HasFramedHoleStep hn ((g 1).1).1
  let g₀ : Fin 2 → ↥(CodimRSubsets n r) := ![s₀, s₁]
  have hhit₀ : hit g₀ := ⟨hs₀_blk, hs₁_hole⟩
  have hpos₀ : ∀ t : Fin 2, 0 < codimRUniformMeasure hn hr {g₀ t} :=
    fun t ↦ codimRUniformMeasure_singleton_pos hn hr (g₀ t)
  refine (ae_tendsto_lastBlockHitCount_div_atTop (codimRUniformMeasure hn hr)
    (by norm_num : 1 ≤ 2) hhit₀ hpos₀).mono fun ω ⟨_, htend⟩ ↦ ?_
  let ω' : ℕ → NonemptySubsets (CubeIndex n) := fun q ↦ (ω q).1
  let Φ := fractalCubeNIFS hn ω'
  let J := fractalCubeLimitSet hn ω'
  have hcard_lt : ∀ q : ℕ, ((Set.univ : Set (CubeIndex n)) \ (ω' q).1).ncard < min (n 0) (n 1) :=
    fun q ↦ by rw [ncard_compl_codimRSubsets (ω q)]; exact hr_lt
  have hprod0 : (∏ ℓ ∈ Finset.univ.erase (0 : Fin 2), n ℓ) = n 1 := by
    have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [he, Finset.prod_singleton]
  have hprod1 : (∏ ℓ ∈ Finset.univ.erase (1 : Fin 2), n ℓ) = n 0 := by
    have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he, Finset.prod_singleton]
  -- Deduce infinitely many 2-step block hits `m`:
  let HitSet : Set ℕ :=
    {m : ℕ | HasTwoByTwoBlock hn (ω' (2 * m)).1 ∧ HasFramedHoleStep hn (ω' (2 * m + 1)).1}
  have hHit_inf : HitSet.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro M
    have hev := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
    obtain ⟨N₀, hN₀⟩ := hev
    let N := max N₀ (2 * M + 6)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := (by omega : 1 ≤ max N₀ (2 * M + 6))
      positivity
    have hd := hN₀ N (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at hd
    have hgt_half : (N : ℝ) / 2 < (lastBlockHitCount 2 hit ω N : ℝ) := by
      have h1 : 1 / 2 < (lastBlockHitCount 2 hit ω N : ℝ) / (N : ℝ) := by linarith [hd.1]
      have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hN_pos).mp h1
      linarith
    have h2M : (2 * M + 6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ (2 * M + 6)
    have hcnt_gt : (M + 2 : ℝ) < (lastBlockHitCount 2 hit ω N : ℝ) := by linarith
    have hcnt_nat : M + 2 < lastBlockHitCount 2 hit ω N := by exact_mod_cast hcnt_gt
    let m := lastBlockHitCount 2 hit ω N - 1
    have hhit_m := hit_of_pos_lastBlockHitCount (by omega : 0 < lastBlockHitCount 2 hit ω N)
    exact ⟨m, ⟨hhit_m.1, hhit_m.2⟩, by omega⟩
  -- Canonical path `τ` preferring `(1, 0)` whenever retained:
  let idx10 : CubeIndex n := mkPlanarIdx ⟨1, by have := hn 0; omega⟩ ⟨0, by have := hn 1; omega⟩
  let τ : ∀ q : ℕ, ↥(ω' q).1 := fun q ↦
    if h : idx10 ∈ (ω' q).1 then ⟨idx10, h⟩
    else Classical.choice (ω' q).2.to_subtype
  let pref := canonicalPrefixWord τ
  -- Hole center at stage `m`:
  let holeCenter (m : ℕ) : Fin 2 → ℝ :=
    ![(((n 0 ^ 2 * subWordCoordIndex 0 (pref (2 * m)) + (n 0 - 1) : ℕ) : ℝ) + 1 / 2) /
        (n 0 : ℝ) ^ (2 * m + 2),
      (((n 1 ^ 2 * subWordCoordIndex 1 (pref (2 * m)) + (n 1 - 1) : ℕ) : ℝ) + 1 / 2) /
        (n 1 : ℝ) ^ (2 * m + 2)]
  let compAt (m : ℕ) : Set (Fin 2 → ℝ) :=
    connectedComponentIn (planarComplement J) (holeCenter m)
  -- For every `m ∈ HitSet`, `holeCenter m ∈ planarComplement J` and `compAt m` is trapped in an
  -- open rectangle with x-upper-bound `((n 0 ^ 2 * idx_0 + n 0 + 1) / n 0 ^ (2 * m + 2))`:
  have htrap : ∀ m ∈ HitSet,
      holeCenter m ∈ planarComplement J ∧
      compAt m ∈ BoundedComplementComponents J ∧
      ∀ z ∈ compAt m,
        z 0 < (((n 0 ^ 2 * subWordCoordIndex 0 (pref (2 * m)) + n 0 + 1 : ℕ) : ℝ)) /
          (n 0 : ℝ) ^ (2 * m + 2) := by
    rintro m ⟨⟨h00, h10, h11, h01⟩, homit_top, hrow0, hcol0⟩
    have hn0_pos : (0 : ℝ) < (n 0 : ℝ) := by have := hn 0; positivity
    have hn1_pos : (0 : ℝ) < (n 1 : ℝ) := by have := hn 1; positivity
    have hpow0_pos : (0 : ℝ) < (n 0 : ℝ) ^ (2 * m + 2) := pow_pos hn0_pos _
    have hpow1_pos : (0 : ℝ) < (n 1 : ℝ) ^ (2 * m + 2) := pow_pos hn1_pos _
    let Ix : ℕ := n 0 ^ 2 * subWordCoordIndex 0 (pref (2 * m))
    let Iy : ℕ := n 1 ^ 2 * subWordCoordIndex 1 (pref (2 * m))
    -- 1. `holeCenter m ∈ planarComplement J`:
    have hhole_compl : holeCenter m ∈ planarComplement J := by
      rintro ⟨x, hxJ, hxh⟩
      have hx0 : x ∈ Φ.shiftedLimitSet 0 := by rwa [Φ.shiftedLimitSet_zero]
      rw [Φ.shiftedLimitSet_eq_iUnion_stagePiece (Nat.zero_le (2 * m + 2))] at hx0
      obtain ⟨u, hx_piece⟩ := Set.mem_iUnion.mp hx0
      obtain ⟨y, _, rfl⟩ := Φ.mem_stagePiece_iff.mp hx_piece
      have hidx_eq : ∀ (s : Fin 2) (target : ℕ) (P : ℝ),
          0 < P → P = (n s : ℝ) ^ (2 * m + 2) →
          holeCenter m s = ((target : ℝ) + 1 / 2) / P →
          subWordCoordIndex s u = target := by
        intro s target P hP_pos hP_eq hhc
        have hxs : ((Φ.stageMap u y) s : ℝ) = ((target : ℝ) + 1 / 2) / P := by
          rw [← hhc, ← hxh]; rfl
        rw [coe_stageMap_fractalCubeNIFS_apply hn ω' u y s, Nat.sub_zero, ← hP_eq,
          div_eq_div_iff hP_pos.ne' hP_pos.ne'] at hxs
        have hmul := mul_right_cancel₀ hP_pos.ne' hxs
        have hy0 := (y s).2.1; have hy1 := (y s).2.2
        have h1 : (target : ℝ) < (subWordCoordIndex s u : ℝ) + 1 := by linarith
        have h2 : (subWordCoordIndex s u : ℝ) < (target : ℝ) + 1 := by linarith
        have hn1 : target < subWordCoordIndex s u + 1 := by exact_mod_cast h1
        have hn2 : subWordCoordIndex s u < target + 1 := by exact_mod_cast h2
        omega
      have hu0 := hidx_eq 0 (Ix + (n 0 - 1)) ((n 0 : ℝ) ^ (2 * m + 2)) hpow0_pos rfl rfl
      have hu1 := hidx_eq 1 (Iy + (n 1 - 1)) ((n 1 : ℝ) ^ (2 * m + 2)) hpow1_pos rfl rfl
      let last1 := lastCoord (Nat.zero_le (2 * m + 1)) u
      have hmod : ∀ s : Fin 2,
          subWordCoordIndex s u % n s = (last1.1 s : ℕ) := fun s ↦ by
        conv_lhs =>
          rw [← stageWordSnoc_phiVertex_lastCoord (Nat.zero_le (2 * m + 1)) u,
            subWordCoordIndex_stageWordSnoc hn]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (last1.1 s).2]
      have hlast0 : (last1.1 0 : ℕ) = n 0 - 1 := by
        rw [← hmod 0, hu0]
        have hmul_ix : Ix = n 0 * (n 0 * subWordCoordIndex 0 (pref (2 * m))) := by
          dsimp only [Ix]; ring
        rw [hmul_ix, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := hn 0; omega)]
      have hlast1 : (last1.1 1 : ℕ) = n 1 - 1 := by
        rw [← hmod 1, hu1]
        have hmul_iy : Iy = n 1 * (n 1 * subWordCoordIndex 1 (pref (2 * m))) := by
          dsimp only [Iy]; ring
        rw [hmul_iy, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := hn 1; omega)]
      have hlast_eq : last1.1 =
          mkPlanarIdx ⟨n 0 - 1, by have := hn 0; omega⟩ ⟨n 1 - 1, by have := hn 1; omega⟩ :=
        funext fun s ↦ by
          rcases fin2_eq_zero_or_one s with rfl | rfl
          · apply Fin.ext; simp only [mkPlanarIdx_zero]; exact hlast0
          · apply Fin.ext; simp only [mkPlanarIdx_one]; exact hlast1
      exact homit_top (hlast_eq ▸ last1.2)
    -- 2. Horizontal and vertical core lines in `Φ.shiftedLimitSet (2 * m + 2)`:
    have hshift_eq := shiftedLimitSet_fractalCubeNIFS_eq hn ω' (2 * m + 2)
    obtain ⟨pH, hpH⟩ := exists_coreLine_subset_fractalCubeLimitSet hn
      (ω := fun q ↦ ω' (2 * m + 2 + q)) 0
      (fun q ↦ by rw [hprod0]; exact lt_of_lt_of_le (hcard_lt _) (min_le_right _ _))
    obtain ⟨pV, hpV⟩ := exists_coreLine_subset_fractalCubeLimitSet hn
      (ω := fun q ↦ ω' (2 * m + 2 + q)) 1
      (fun q ↦ by rw [hprod1]; exact lt_of_lt_of_le (hcard_lt _) (min_le_left _ _))
    let xV : ℝ := (pV 0 : ℝ)
    let yH : ℝ := (pH 1 : ℝ)
    let xl : ℝ := ((Ix : ℝ) + xV) / (n 0 : ℝ) ^ (2 * m + 2)
    let xr : ℝ := (((Ix + n 0 : ℕ) : ℝ) + xV) / (n 0 : ℝ) ^ (2 * m + 2)
    let yb : ℝ := ((Iy : ℝ) + yH) / (n 1 : ℝ) ^ (2 * m + 2)
    let yt : ℝ := (((Iy + n 1 : ℕ) : ℝ) + yH) / (n 1 : ℝ) ^ (2 * m + 2)
    have hmk_pt : ∀ (d₀ : ↥(ω' (2 * m)).1) (d₁ : ↥(ω' (2 * m + 1)).1)
        (y : UnitCube 2), y ∈ Φ.shiftedLimitSet (2 * m + 2) →
        ![(((Ix + n 0 * (d₀.1 0 : ℕ) + (d₁.1 0 : ℕ) : ℕ) : ℝ) + (y 0 : ℝ)) /
            (n 0 : ℝ) ^ (2 * m + 2),
          (((Iy + n 1 * (d₀.1 1 : ℕ) + (d₁.1 1 : ℕ) : ℕ) : ℝ) + (y 1 : ℝ)) /
            (n 1 : ℝ) ^ (2 * m + 2)] ∈ unitSquareEmbed '' J := by
      intro d₀ d₁ y hy
      let u := stageWordSnoc (Nat.zero_le (2 * m + 1))
        (stageWordSnoc (Nat.zero_le (2 * m)) (pref (2 * m)) d₀) d₁
      have hx_in : Φ.stageMap u y ∈ J := by
        dsimp only [J]
        rw [fractalCubeLimitSet_def, ← Φ.shiftedLimitSet_zero]
        exact Φ.stagePiece_subset_shiftedLimitSet (Nat.zero_le _) u
          (Φ.mem_stagePiece_iff.mpr ⟨y, hy, rfl⟩)
      refine ⟨Φ.stageMap u y, hx_in, funext fun s ↦ ?_⟩
      rw [unitSquareEmbed_apply, coe_stageMap_fractalCubeNIFS_apply hn ω' u y s, Nat.sub_zero]
      have hu_idx : subWordCoordIndex s u =
          n s ^ 2 * subWordCoordIndex s (pref (2 * m)) +
            n s * (d₀.1 s : ℕ) + (d₁.1 s : ℕ) := by
        dsimp only [u]
        rw [subWordCoordIndex_stageWordSnoc hn, subWordCoordIndex_stageWordSnoc hn]
        ring
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · dsimp only [Ix] at *; rw [hu_idx]; push_cast; ring
      · dsimp only [Iy] at *; rw [hu_idx]; push_cast; ring
    have hbdry_in_J : ∀ p : Fin 2 → ℝ,
        xl ≤ p 0 → p 0 ≤ xr → yb ≤ p 1 → p 1 ≤ yt →
        (p 0 = xl ∨ p 0 = xr ∨ p 1 = yb ∨ p 1 = yt) →
        p ∉ planarComplement J := by
      intro p hxl hxr hyb hyt hside hp_not
      apply hp_not
      let d00 : ↥(ω' (2 * m)).1 := ⟨mkPlanarIdx ⟨0, by have := hn 0; omega⟩
        ⟨0, by have := hn 1; omega⟩, h00⟩
      let d10 : ↥(ω' (2 * m)).1 := ⟨mkPlanarIdx ⟨1, by have := hn 0; omega⟩
        ⟨0, by have := hn 1; omega⟩, h10⟩
      let d11 : ↥(ω' (2 * m)).1 := ⟨mkPlanarIdx ⟨1, by have := hn 0; omega⟩
        ⟨1, by have := hn 1; omega⟩, h11⟩
      let d01 : ↥(ω' (2 * m)).1 := ⟨mkPlanarIdx ⟨0, by have := hn 0; omega⟩
        ⟨1, by have := hn 1; omega⟩, h01⟩
      have hvert_seg : ∀ (d_bot d_top : ↥(ω' (2 * m)).1) (col : ℕ),
          (d_bot.1 0 : ℕ) = col → (d_bot.1 1 : ℕ) = 0 →
          (d_top.1 0 : ℕ) = col → (d_top.1 1 : ℕ) = 1 →
          p 0 = (((Ix + n 0 * col : ℕ) : ℝ) + xV) / (n 0 : ℝ) ^ (2 * m + 2) →
          p ∈ unitSquareEmbed '' J := by
        intro d_bot d_top col hdb0 hdb1 hdt0 hdt1 hp0_eq
        let sy : ℝ := p 1 * (n 1 : ℝ) ^ (2 * m + 2) - (Iy : ℝ)
        have hsy_lo : 0 ≤ sy := by
          have := (div_le_iff₀ hpow1_pos).mp hyb
          have hyH0' : 0 ≤ (pH 1 : ℝ) := (pH 1).2.1
          dsimp only [yb, yH, sy] at *; linarith
        have hsy_hi : sy ≤ (n 1 : ℝ) + 1 := by
          have hyH1 : yH ≤ 1 := (pH 1).2.2
          have := (le_div_iff₀ hpow1_pos).mp hyt
          dsimp only [yt, sy] at *; push_cast at this; linarith
        by_cases hsy_le : sy ≤ (n 1 : ℝ)
        · let b_nat : ℕ := min (n 1 - 1) ⌊sy⌋₊
          have hb_lt : b_nat < n 1 := by have := hn 1; omega
          have hb_lo : (b_nat : ℝ) ≤ sy := by
            dsimp only [b_nat]
            rcases min_cases (n 1 - 1) ⌊sy⌋₊ with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin]
              have hfl : (n 1 - 1 : ℕ) ≤ ⌊sy⌋₊ := by omega
              exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le hsy_lo)
            · rw [hmin]; exact Nat.floor_le hsy_lo
          have hb_hi : sy ≤ (b_nat : ℝ) + 1 := by
            dsimp only [b_nat]
            rcases min_cases (n 1 - 1) ⌊sy⌋₊ with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin]
              have hn1_ge : 1 ≤ n 1 := by have := hn 1; omega
              have hcast : ((n 1 - 1 : ℕ) : ℝ) + 1 = (n 1 : ℝ) := by
                exact_mod_cast Nat.sub_add_cancel hn1_ge
              linarith
            · rw [hmin]; exact (Nat.lt_floor_add_one sy).le
          let t : Set.Icc (0 : ℝ) 1 := ⟨sy - (b_nat : ℝ), ⟨by linarith, by linarith⟩⟩
          let yPt : UnitCube 2 := Function.update pV 1 t
          have hyPt : yPt ∈ Φ.shiftedLimitSet (2 * m + 2) := by
            rw [hshift_eq]; exact hpV fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
          let d₁ : ↥(ω' (2 * m + 1)).1 := ⟨mkPlanarIdx ⟨0, by have := hn 0; omega⟩
            ⟨b_nat, hb_lt⟩, hcol0 ⟨b_nat, hb_lt⟩⟩
          have hm_in := hmk_pt d_bot d₁ yPt hyPt
          convert hm_in using 1
          funext s
          rcases fin2_eq_zero_or_one s with rfl | rfl
          · rw [hp0_eq]; simp [d₁, hdb0, yPt, xV]
          · dsimp only [d₁, yPt, t, sy]
            simp only [mkPlanarIdx_one, hdb1, mul_zero, add_zero, Function.update_self]
            push_cast; field_simp [hpow1_pos.ne']; ring
        · push Not at hsy_le
          let t : Set.Icc (0 : ℝ) 1 := ⟨sy - (n 1 : ℝ), ⟨by linarith, by linarith⟩⟩
          let yPt : UnitCube 2 := Function.update pV 1 t
          have hyPt : yPt ∈ Φ.shiftedLimitSet (2 * m + 2) := by
            rw [hshift_eq]; exact hpV fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
          let d₁ : ↥(ω' (2 * m + 1)).1 := ⟨mkPlanarIdx ⟨0, by have := hn 0; omega⟩
            ⟨0, by have := hn 1; omega⟩, hcol0 _⟩
          have hm_in := hmk_pt d_top d₁ yPt hyPt
          convert hm_in using 1
          funext s
          rcases fin2_eq_zero_or_one s with rfl | rfl
          · rw [hp0_eq]; simp [d₁, hdt0, yPt, xV]
          · dsimp only [d₁, yPt, t, sy]
            simp only [mkPlanarIdx_one, hdt1, mul_one, add_zero, Function.update_self]
            push_cast; field_simp [hpow1_pos.ne']; ring
      have hhoriz_seg : ∀ (d_left d_right : ↥(ω' (2 * m)).1) (row : ℕ),
          (d_left.1 0 : ℕ) = 0 → (d_left.1 1 : ℕ) = row →
          (d_right.1 0 : ℕ) = 1 → (d_right.1 1 : ℕ) = row →
          p 1 = (((Iy + n 1 * row : ℕ) : ℝ) + yH) / (n 1 : ℝ) ^ (2 * m + 2) →
          p ∈ unitSquareEmbed '' J := by
        intro d_left d_right row hdl0 hdl1 hdr0 hdr1 hp1_eq
        let sx : ℝ := p 0 * (n 0 : ℝ) ^ (2 * m + 2) - (Ix : ℝ)
        have hsx_lo : 0 ≤ sx := by
          have hxV0 : 0 ≤ xV := (pV 0).2.1
          have := (div_le_iff₀ hpow0_pos).mp hxl
          dsimp only [xl, sx] at *; linarith
        have hsx_hi : sx ≤ (n 0 : ℝ) + 1 := by
          have hxV1 : xV ≤ 1 := (pV 0).2.2
          have := (le_div_iff₀ hpow0_pos).mp hxr
          dsimp only [xr, sx] at *; push_cast at this; linarith
        by_cases hsx_le : sx ≤ (n 0 : ℝ)
        · let a_nat : ℕ := min (n 0 - 1) ⌊sx⌋₊
          have ha_lt : a_nat < n 0 := by have := hn 0; omega
          have ha_lo : (a_nat : ℝ) ≤ sx := by
            dsimp only [a_nat]
            rcases min_cases (n 0 - 1) ⌊sx⌋₊ with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin]
              have hfl : (n 0 - 1 : ℕ) ≤ ⌊sx⌋₊ := by omega
              exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le hsx_lo)
            · rw [hmin]; exact Nat.floor_le hsx_lo
          have ha_hi : sx ≤ (a_nat : ℝ) + 1 := by
            dsimp only [a_nat]
            rcases min_cases (n 0 - 1) ⌊sx⌋₊ with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin]
              have hn0_ge : 1 ≤ n 0 := by have := hn 0; omega
              have hcast : ((n 0 - 1 : ℕ) : ℝ) + 1 = (n 0 : ℝ) := by
                exact_mod_cast Nat.sub_add_cancel hn0_ge
              linarith
            · rw [hmin]; exact (Nat.lt_floor_add_one sx).le
          let t : Set.Icc (0 : ℝ) 1 := ⟨sx - (a_nat : ℝ), ⟨by linarith, by linarith⟩⟩
          let yPt : UnitCube 2 := Function.update pH 0 t
          have hyPt : yPt ∈ Φ.shiftedLimitSet (2 * m + 2) := by
            rw [hshift_eq]; exact hpH fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
          let d₁ : ↥(ω' (2 * m + 1)).1 := ⟨mkPlanarIdx ⟨a_nat, ha_lt⟩
            ⟨0, by have := hn 1; omega⟩, hrow0 ⟨a_nat, ha_lt⟩⟩
          have hm_in := hmk_pt d_left d₁ yPt hyPt
          convert hm_in using 1
          funext s
          rcases fin2_eq_zero_or_one s with rfl | rfl
          · dsimp only [d₁, yPt, t, sx]
            simp only [mkPlanarIdx_zero, hdl0, mul_zero, add_zero, Function.update_self]
            push_cast; field_simp [hpow0_pos.ne']; ring
          · rw [hp1_eq]; simp [d₁, hdl1, yPt, yH]
        · push Not at hsx_le
          let t : Set.Icc (0 : ℝ) 1 := ⟨sx - (n 0 : ℝ), ⟨by linarith, by linarith⟩⟩
          let yPt : UnitCube 2 := Function.update pH 0 t
          have hyPt : yPt ∈ Φ.shiftedLimitSet (2 * m + 2) := by
            rw [hshift_eq]; exact hpH fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
          let d₁ : ↥(ω' (2 * m + 1)).1 := ⟨mkPlanarIdx ⟨0, by have := hn 0; omega⟩
            ⟨0, by have := hn 1; omega⟩, hrow0 _⟩
          have hm_in := hmk_pt d_right d₁ yPt hyPt
          convert hm_in using 1
          funext s
          rcases fin2_eq_zero_or_one s with rfl | rfl
          · dsimp only [d₁, yPt, t, sx]
            simp only [mkPlanarIdx_zero, hdr0, mul_one, add_zero, Function.update_self]
            push_cast; field_simp [hpow0_pos.ne']; ring
          · rw [hp1_eq]; simp [d₁, hdr1, yPt, yH]
      rcases hside with hp_xl | hp_xr | hp_yb | hp_yt
      · exact hvert_seg d00 d01 0 (by simp [d00]) (by simp [d00])
          (by simp [d01]) (by simp [d01]) (by simpa [xl] using hp_xl)
      · exact hvert_seg d10 d11 1 (by simp [d10]) (by simp [d10])
          (by simp [d11]) (by simp [d11]) (by simpa [xr] using hp_xr)
      · exact hhoriz_seg d00 d10 0 (by simp [d00]) (by simp [d00])
          (by simp [d10]) (by simp [d10]) (by simpa [yb] using hp_yb)
      · exact hhoriz_seg d01 d11 1 (by simp [d01]) (by simp [d01])
          (by simp [d11]) (by simp [d11]) (by simpa [yt] using hp_yt)
    -- 3. `holeCenter m` lies strictly inside `(xl, xr) × (yb, yt)`:
    have hhole_in_rect : xl < holeCenter m 0 ∧ holeCenter m 0 < xr ∧
        yb < holeCenter m 1 ∧ holeCenter m 1 < yt := by
      have hxV0 := (pV 0).2.1; have hxV1 := (pV 0).2.2
      have hyH0 := (pH 1).2.1; have hyH1 := (pH 1).2.2
      have hn0_ge2 : (1 : ℝ) ≤ ((n 0 - 1 : ℕ) : ℝ) := by have := hn 0; exact_mod_cast (by omega)
      have hn1_ge2 : (1 : ℝ) ≤ ((n 1 - 1 : ℕ) : ℝ) := by have := hn 1; exact_mod_cast (by omega)
      have hn0_sub : ((n 0 - 1 : ℕ) : ℝ) + 1 = (n 0 : ℝ) := by
        have := hn 0; exact_mod_cast Nat.sub_add_cancel (by omega)
      have hn1_sub : ((n 1 - 1 : ℕ) : ℝ) + 1 = (n 1 : ℝ) := by
        have := hn 1; exact_mod_cast Nat.sub_add_cancel (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (div_lt_div_iff_of_pos_right hpow0_pos).mpr (by dsimp [Ix, xV]; push_cast; linarith)
      · exact (div_lt_div_iff_of_pos_right hpow0_pos).mpr (by dsimp [Ix, xV]; push_cast; linarith)
      · exact (div_lt_div_iff_of_pos_right hpow1_pos).mpr (by dsimp [Iy, yH]; push_cast; linarith)
      · exact (div_lt_div_iff_of_pos_right hpow1_pos).mpr (by dsimp [Iy, yH]; push_cast; linarith)
    have hsub_rect := connectedComponentIn_subset_openRect hhole_compl hhole_in_rect hbdry_in_J
    have hbdd_comp : Bornology.IsBounded (compAt m) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨max (max |xl| |xr|) (max |yb| |yt|), fun z hz ↦ ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hsub_rect hz
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s ↦ ?_
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · rw [Real.norm_eq_abs, abs_le]
        have hxl_le : -max (max |xl| |xr|) (max |yb| |yt|) ≤ xl := by
          have := neg_abs_le xl
          have : |xl| ≤ max (max |xl| |xr|) (max |yb| |yt|) :=
            (le_max_left _ _).trans (le_max_left _ _)
          linarith
        have hxr_le : xr ≤ max (max |xl| |xr|) (max |yb| |yt|) :=
          (le_abs_self xr).trans ((le_max_right _ _).trans (le_max_left _ _))
        exact ⟨by linarith, by linarith⟩
      · rw [Real.norm_eq_abs, abs_le]
        have hyb_le : -max (max |xl| |xr|) (max |yb| |yt|) ≤ yb := by
          have := neg_abs_le yb
          have : |yb| ≤ max (max |xl| |xr|) (max |yb| |yt|) :=
            (le_max_left _ _).trans (le_max_right _ _)
          linarith
        have hyt_le : yt ≤ max (max |xl| |xr|) (max |yb| |yt|) :=
          (le_abs_self yt).trans ((le_max_right _ _).trans (le_max_right _ _))
        exact ⟨by linarith, by linarith⟩
    refine ⟨hhole_compl, ⟨⟨holeCenter m, hhole_compl, rfl⟩, hbdd_comp⟩, fun z hz ↦ ?_⟩
    have hz_lt_xr : z 0 < xr := (hsub_rect hz).2.1
    have hxV1 : xV ≤ 1 := (pV 0).2.2
    have hxr_le : xr ≤ (((Ix + n 0 + 1 : ℕ) : ℝ)) / (n 0 : ℝ) ^ (2 * m + 2) :=
      (div_le_div_iff_of_pos_right hpow0_pos).mpr (by push_cast; linarith)
    exact hz_lt_xr.trans_le hxr_le
  -- Show `m ↦ compAt m` is injective on `HitSet`, making `compAt '' HitSet` infinite:
  have hinj : Set.InjOn compAt HitSet := by
    intro m₁ hm₁ m₂ hm₂ heq
    by_contra hne
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact this hm₂ hm₁ heq.symm (Ne.symm hne) (by omega)
    obtain ⟨hhole₁, -, hub₁⟩ := htrap m₁ hm₁
    obtain ⟨hhole₂, -, -⟩ := htrap m₂ hm₂
    have hm₂_in₁ : holeCenter m₂ ∈ compAt m₁ := by
      rw [heq]; exact mem_connectedComponentIn hhole₂
    have hlt_x := hub₁ (holeCenter m₂) hm₂_in₁
    -- On the other hand, `τ (2 * m₁) = idx10` and `τ (2 * m₁ + 1) = idx10`:
    have hτ_even : (τ (2 * m₁)).1 = idx10 := by
      have hm10 : idx10 ∈ (ω' (2 * m₁)).1 := hm₁.1.2.1
      dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true hm10)]
    have hτ_odd : (τ (2 * m₁ + 1)).1 = idx10 := by
      have hm10 : idx10 ∈ (ω' (2 * m₁ + 1)).1 := hm₁.2.2.1 ⟨1, by have := hn 0; omega⟩
      dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true hm10)]
    have hpref_step2 : subWordCoordIndex 0 (pref (2 * m₁ + 2)) =
        n 0 ^ 2 * subWordCoordIndex 0 (pref (2 * m₁)) + n 0 + 1 := by
      change subWordCoordIndex 0 (canonicalPrefixWord τ ((2 * m₁ + 1) + 1)) = _
      dsimp only [canonicalPrefixWord]
      rw [subWordCoordIndex_stageWordSnoc hn, subWordCoordIndex_stageWordSnoc hn,
        hτ_even, hτ_odd]
      simp only [idx10, mkPlanarIdx_zero]
      ring
    let d := 2 * m₂ - (2 * m₁ + 2)
    have hd_add : (2 * m₁ + 2) + d = 2 * m₂ := by omega
    have hmono := subWordCoordIndex_canonicalPrefixWord_mono hn τ 0 (2 * m₁ + 2) d
    rw [hd_add, hpref_step2] at hmono
    have hmul_mono : n 0 ^ (d + 2) *
        (n 0 ^ 2 * subWordCoordIndex 0 (pref (2 * m₁)) + n 0 + 1) ≤
        n 0 ^ 2 * subWordCoordIndex 0 (pref (2 * m₂)) := by
      have h1 := Nat.mul_le_mul_left (n 0 ^ 2) hmono
      rwa [← mul_assoc, ← pow_add, show 2 + d = d + 2 by omega] at h1
    have hn0_pos : (0 : ℝ) < (n 0 : ℝ) := by have := hn 0; positivity
    have hpow2_pos : (0 : ℝ) < (n 0 : ℝ) ^ (2 * m₂ + 2) := pow_pos hn0_pos _
    have hge_x : (((n 0 ^ 2 * subWordCoordIndex 0 (pref (2 * m₁)) + n 0 + 1 : ℕ) : ℝ)) /
        (n 0 : ℝ) ^ (2 * m₁ + 2) ≤ holeCenter m₂ 0 := by
      have hpow_split : (n 0 : ℝ) ^ (2 * m₂ + 2) =
          (n 0 : ℝ) ^ (d + 2) * (n 0 : ℝ) ^ (2 * m₁ + 2) := by
        rw [← pow_add]; congr 1; omega
      have hcast_mono : ((n 0 : ℝ) ^ (d + 2)) *
          (((n 0 ^ 2 * subWordCoordIndex 0 (pref (2 * m₁)) + n 0 + 1 : ℕ) : ℝ)) ≤
          ((n 0 ^ 2 * subWordCoordIndex 0 (pref (2 * m₂)) : ℕ) : ℝ) := by
        exact_mod_cast hmul_mono
      dsimp only [holeCenter]
      rw [Matrix.cons_val_zero, hpow_split, div_le_div_iff₀ (pow_pos hn0_pos _)
        (mul_pos (pow_pos hn0_pos _) (pow_pos hn0_pos _))]
      have hpos_p1 : 0 ≤ ((n 0 - 1 : ℕ) : ℝ) + 1 / 2 := by positivity
      have hpos_pow1 : 0 < (n 0 : ℝ) ^ (2 * m₁ + 2) := pow_pos hn0_pos _
      push_cast at hcast_mono ⊢
      nlinarith
    linarith
  exact (hHit_inf.image hinj).mono (by
    rintro _ ⟨m, hm, rfl⟩
    exact (htrap m hm).2.1)

/-! ### 5. Unified Remark `L389–397` zero-vs-infinite complement & $\check{H}_1$ dichotomy -/

/-- **Remark `L389–397` (complete planar complement vs. $\check{H}_1$ rank dichotomy)**:
for every planar grid size `n : Fin 2 → ℕ` ($n_0, n_1 \ge 2$) and deletion count
$1 \le r \le n_0 n_1 - 1$:
1. If $r < \min\{n_0, n_1\}$ and $(n_0, n_1) \ne (2, 2)$, almost surely
   $\mathbb{R}^2 \setminus J(\omega)$ has infinitely many bounded connected components and
   $\aleph_0 \le \mathrm{rank}_{\mathbb{Z}}\,\check{H}_1(J(\omega); \mathbb{Z})$.
2. If $\min\{n_0, n_1\} \le r$ or $(n = ![2, 2] \land r = 1)$, almost surely
   $\mathbb{R}^2 \setminus J(\omega)$ has zero bounded connected components and
   $\check{H}_1(J(\omega); \mathbb{Z}) = 0$ (hence
   $\mathrm{rank}_{\mathbb{Z}}\,\check{H}_1(J(\omega); \mathbb{Z}) = 0$).
3. Consequently, for all $(n, r)$, almost surely the number of bounded connected components of
   $\mathbb{R}^2 \setminus J(\omega)$ is either zero or infinite, according as
   $\mathrm{rank}_{\mathbb{Z}}\,\check{H}_1(J(\omega); \mathbb{Z})$ is zero or infinite. -/
theorem ae_planarComplement_boundedComponents_dichotomy {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr1 : 1 ≤ r) (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ((r < min (n 0) (n 1) ∧ (2 < n 0 ∨ 2 < n 1)) →
      ∀ᵐ ω ∂codimRProductMeasure hn hr,
        (BoundedComplementComponents (randomFractalCubeLimitSet hn ω)).Infinite ∧
          ℵ₀ ≤ Module.rank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1)) ∧
    ((min (n 0) (n 1) ≤ r ∨ (n = ![2, 2] ∧ r = 1)) →
      ∀ᵐ ω ∂codimRProductMeasure hn hr,
        BoundedComplementComponents (randomFractalCubeLimitSet hn ω) = ∅ ∧
          Subsingleton (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) ∧
          Module.rank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) = 0) ∧
    (∀ᵐ ω ∂codimRProductMeasure hn hr,
      ((BoundedComplementComponents (randomFractalCubeLimitSet hn ω)).Infinite ∧
        ℵ₀ ≤ Module.rank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1)) ∨
      (BoundedComplementComponents (randomFractalCubeLimitSet hn ω) = ∅ ∧
        Subsingleton (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) ∧
        Module.rank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) = 0)) := by
  have hpart1 : (r < min (n 0) (n 1) ∧ (2 < n 0 ∨ 2 < n 1)) →
      ∀ᵐ ω ∂codimRProductMeasure hn hr,
        (BoundedComplementComponents (randomFractalCubeLimitSet hn ω)).Infinite ∧
          ℵ₀ ≤ Module.rank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) := by
    rintro ⟨hr_lt, hgt2⟩
    exact (ae_infinite_boundedComplementComponents hn hr1 hr_lt hgt2 hr).and
      ((ae_aleph0_le_rank_cechHomology_one hn hr1 hr_lt hgt2 hr).mono fun _ h ↦ h.1)
  have hpart2 : (min (n 0) (n 1) ≤ r ∨ (n = ![2, 2] ∧ r = 1)) →
      ∀ᵐ ω ∂codimRProductMeasure hn hr,
        BoundedComplementComponents (randomFractalCubeLimitSet hn ω) = ∅ ∧
          Subsingleton (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) ∧
          Module.rank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) = 0 := by
    rintro (hr_min | ⟨rfl, rfl⟩)
    · exact ((ae_empty_boundedComplementComponents_of_min_le hn hr_min hr).and
        (ae_subsingleton_cechHomology_one_of_min_le hn hr_min hr)).mono
          fun _ ⟨hemp, hsub, hrk⟩ ↦ ⟨hemp, hsub, hrk⟩
    · refine ((ae_empty_boundedComplementComponents_two_by_two hn hr).and
        (ae_subsingleton_cechHomology_one_two_by_two hn hr)).mono fun _ ⟨hemp, hsub⟩ ↦ ?_
      let _ := hsub
      exact ⟨hemp, hsub, rank_subsingleton' ℤ _⟩
  refine ⟨hpart1, hpart2, ?_⟩
  by_cases hr_lt : r < min (n 0) (n 1)
  · by_cases hgt2 : 2 < n 0 ∨ 2 < n 1
    · exact (hpart1 ⟨hr_lt, hgt2⟩).mono fun _ h ↦ Or.inl h
    · push Not at hgt2
      have hn_eq : n = ![2, 2] := funext fun s ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · exact le_antisymm hgt2.1 (hn 0)
        · exact le_antisymm hgt2.2 (hn 1)
      have hr_eq1 : r = 1 := by
        rw [hn_eq] at hr_lt
        change r < min 2 2 at hr_lt
        omega
      exact (hpart2 (Or.inr ⟨hn_eq, hr_eq1⟩)).mono fun _ h ↦ Or.inr h
  · exact (hpart2 (Or.inl (le_of_not_gt hr_lt))).mono fun _ h ↦ Or.inr h

/-- **Remark `L389–397` (biconditional form)**: for any planar grid parameters `(n, r)` with
$n_0, n_1 \ge 2$ and $1 \le r \le n_0 n_1 - 1$, almost surely:
- `(BoundedComplementComponents J).Infinite ↔ ℵ₀ ≤ Module.rank ℤ (CechHomology ↥J ℤ 1)`, and
- `BoundedComplementComponents J = ∅ ↔ Module.rank ℤ (CechHomology ↥J ℤ 1) = 0`. -/
theorem ae_planarComplement_boundedComponents_iff_rank {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr1 : 1 ≤ r) (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      ((BoundedComplementComponents (randomFractalCubeLimitSet hn ω)).Infinite ↔
        ℵ₀ ≤ Module.rank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1)) ∧
      (BoundedComplementComponents (randomFractalCubeLimitSet hn ω) = ∅ ↔
        Module.rank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) = 0) := by
  refine (ae_planarComplement_boundedComponents_dichotomy hn hr1 hr).2.2.mono fun ω hcases ↦ ?_
  rcases hcases with ⟨hinf, hrk_inf⟩ | ⟨hemp, _, hrk_zero⟩
  · have hne_empty : BoundedComplementComponents (randomFractalCubeLimitSet hn ω) ≠ ∅ :=
      hinf.nonempty.ne_empty
    have hrk_ne0 : Module.rank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) ≠ 0 :=
      ( Cardinal.aleph0_pos.trans_le hrk_inf ).ne'
    exact ⟨⟨fun _ ↦ hrk_inf, fun _ ↦ hinf⟩,
      ⟨fun h ↦ (hne_empty h).elim, fun h ↦ (hrk_ne0 h).elim⟩⟩
  · have hnot_inf : ¬ (BoundedComplementComponents (randomFractalCubeLimitSet hn ω)).Infinite := by
      rw [hemp]; exact Set.finite_empty.not_infinite
    have hnot_rk : ¬ ℵ₀ ≤ Module.rank ℤ (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) := by
      rw [hrk_zero]; exact not_le_of_gt Cardinal.aleph0_pos
    exact ⟨⟨fun h ↦ (hnot_inf h).elim, fun h ↦ (hnot_rk h).elim⟩,
      ⟨fun _ ↦ hrk_zero, fun _ ↦ hemp⟩⟩

end Papers.arxiv_2510_23255
