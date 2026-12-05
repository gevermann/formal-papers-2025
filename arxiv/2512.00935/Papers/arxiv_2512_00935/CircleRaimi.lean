module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunseok Kang, Doowon Koh, and Dung The Tran,
   "Raimi's theorem for the n-dimensional torus", arXiv:2512.00935 (main_revised.tex),
   https://arxiv.org/abs/2512.00935 (DOI: https://doi.org/10.1007/s40687-026-00658-3).
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2512_00935.RotationMeasure

/-!
# Raimi's Theorem on the Unit Circle

Formalization under standard Lean axioms of the circle partition theorem and its quantitative
iterative rotation estimates from Hunseok Kang, Doowon Koh, and Dung The Tran, *Raimi's theorem for
the $n$-dimensional torus* (`arXiv:2512.00935`, `main_revised.tex`, Section 1 and Section 2):

1. **Equal sub-arc refinement and single-step rightmost shift**
   (`Papers.«arxiv-2512.00935».geomSubArc`,
   `Papers.«arxiv-2512.00935».exists_shift_geomPart_step`): subdividing the $s$-th geometric arc
   `geomPart r k ⟨s, hs⟩` into $k$ equal half-open sub-arcs of length `geomLength r k (s + 1)`,
   selecting the rightmost sub-arc with substantial intersection with a measurable set $S$, and
   shifting it onto `geomPart r k ⟨s + 1, hs1⟩` while retaining at least half of the lower bound
   inside `geomPart r k ⟨s, hs⟩`.
2. **Iterative rotation sequence**
   (`Papers.«arxiv-2512.00935».exists_rotation_seq_geomPart_lower`): starting from a mean-value
   rotation $\theta_1$ on `geomPart r k 0`, recursively constructing real shifts
   $\vartheta_1, \dots, \vartheta_{r-1}$ whose cumulative rotations $\phi_s$ simultaneously
   populate `geomPart r k s` and retain mass in `geomPart r k (s - 1)`.
3. **Quantitative finite-cover overlap bound**
   (`Papers.«arxiv-2512.00935».exists_rotation_geomPart_lower_bound`):
   for any finite measurable $t$-cover $F$ of `UnitAddCircle` and $k \ge 1 + 2^{r+4} t$, finding an
   index $m$ and a terminal rotation $\theta = \phi_{r-1}$ whose image `rotation θ '' F m`
   intersects every geometric piece `geomPart r k i` in real Haar measure at least
   $((1 / t) / 2^{i + 6}) \cdot \Delta_i$.
4. **Raimi's theorem on the unit circle**
   (`Papers.«arxiv-2512.00935».exists_partition_circle_raimi`,
   `Papers.«arxiv-2512.00935».exists_isMeasurableFinPartition_circle_raimi`,
   `Papers.«arxiv-2512.00935».exists_partition_circle_raimi_real`) and a concrete dyadic two-arc
   non-vacuity specialization (`Papers.«arxiv-2512.00935».exists_rotation_dyadic_cover_circle`).

## Main declarations

* `Papers.«arxiv-2512.00935».geomSubArc`, `Papers.«arxiv-2512.00935».geomSubArc_def`,
  `Papers.«arxiv-2512.00935».measurableSet_geomSubArc`,
  `Papers.«arxiv-2512.00935».disjoint_geomSubArc`,
  `Papers.«arxiv-2512.00935».iUnion_geomSubArc_eq_geomPart`,
  `Papers.«arxiv-2512.00935».volume_real_geomSubArc`
* `Papers.«arxiv-2512.00935».exists_shift_geomPart_step`
* `Papers.«arxiv-2512.00935».exists_rotation_seq_geomPart_lower`
* `Papers.«arxiv-2512.00935».exists_rotation_geomPart_lower_bound`
* `Papers.«arxiv-2512.00935».exists_partition_circle_raimi_real`,
  `Papers.«arxiv-2512.00935».exists_partition_circle_raimi`,
  `Papers.«arxiv-2512.00935».exists_isMeasurableFinPartition_circle_raimi`
* `Papers.«arxiv-2512.00935».exists_rotation_dyadic_cover_circle`

## Source correspondence

* Section 2 iterative sub-arc shift (`main_revised.tex`, lines 395–535, `\eqref{eq:Jjs-large}`,
  `\eqref{eq:tail-mass-Es}`): `Papers.«arxiv-2512.00935».geomSubArc`,
  `Papers.«arxiv-2512.00935».exists_shift_geomPart_step`.
* Claim 2.3 (`\label{cl:Es-lower}`, `\eqref{eq:Es-lower-phi-s}`, `\eqref{eq:Es-lower-phi-s+1}`,
  `main_revised.tex`, lines 377–390):
  `Papers.«arxiv-2512.00935».exists_rotation_seq_geomPart_lower`.
* Terminal rotation retention estimate (`\eqref{finalequ}`, `\eqref{HKeq}`, `main_revised.tex`,
  lines 550–569): `Papers.«arxiv-2512.00935».exists_rotation_geomPart_lower_bound`.
* Theorem 1.3 (`\label{thm:circle-raimi1}`, `main_revised.tex`, lines 145–160):
  `Papers.«arxiv-2512.00935».exists_partition_circle_raimi_real`,
  `Papers.«arxiv-2512.00935».exists_partition_circle_raimi`,
  `Papers.«arxiv-2512.00935».exists_isMeasurableFinPartition_circle_raimi`,
  `Papers.«arxiv-2512.00935».exists_rotation_dyadic_cover_circle`.
-/

public section

namespace Papers.arxiv_2512_00935

open Function MeasureTheory Set

/-! ### 1. Equal sub-arc subdivision and single-step rightmost shift -/

/-- The `i`-th equal half-open sub-arc subdividing `geomPart r k ⟨s, hs⟩` into `k` pieces of
length `geomLength r k (s + 1)`. -/
noncomputable def geomSubArc (r k s i : ℕ) : Set UnitAddCircle :=
  arcIco (geomEndpoint r k s + (i : ℝ) * geomLength r k (s + 1))
    (geomEndpoint r k s + ((i : ℝ) + 1) * geomLength r k (s + 1))

/-- Definitional expansion of `geomSubArc`. -/
theorem geomSubArc_def (r k s i : ℕ) :
    geomSubArc r k s i =
      arcIco (geomEndpoint r k s + (i : ℝ) * geomLength r k (s + 1))
        (geomEndpoint r k s + ((i : ℝ) + 1) * geomLength r k (s + 1)) := by
  rfl

private noncomputable def subArcEnd (r k s i : ℕ) : ℝ :=
  geomEndpoint r k s + (i : ℝ) * geomLength r k (s + 1)

private lemma geomSubArc_eq_subArcEnd (r k s i : ℕ) :
    geomSubArc r k s i = arcIco (subArcEnd r k s i) (subArcEnd r k s (i + 1)) := by
  simp only [geomSubArc_def, subArcEnd, Nat.cast_add, Nat.cast_one]

private lemma subArcEnd_zero (r k s : ℕ) : subArcEnd r k s 0 = geomEndpoint r k s := by
  simp [subArcEnd]

private lemma subArcEnd_self {k : ℕ} (hk : 1 ≤ k) (r s : ℕ) :
    subArcEnd r k s k = geomEndpoint r k (s + 1) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [subArcEnd, geomLength_succ, geomEndpoint_succ, mul_div_cancel₀ _ hk_ne]

private lemma subArcEnd_mono (r k s : ℕ) : Monotone (subArcEnd r k s) := by
  intro i j hij
  dsimp only [subArcEnd]
  have hij_real : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have hlen : 0 ≤ geomLength r k (s + 1) := geomLength_nonneg r k (s + 1)
  linarith [mul_le_mul_of_nonneg_right hij_real hlen]

private lemma subArcEnd_nonneg (r k s i : ℕ) : 0 ≤ subArcEnd r k s i :=
  add_nonneg (geomEndpoint_nonneg r k s)
    (mul_nonneg (Nat.cast_nonneg i) (geomLength_nonneg r k (s + 1)))

private lemma subArcEnd_le_one {r k s i : ℕ} (hk : 1 ≤ k) (hs : s < r) (hi : i ≤ k) :
    subArcEnd r k s i ≤ 1 :=
  (subArcEnd_mono r k s hi).trans
    ((subArcEnd_self hk r s).trans_le (geomEndpoint_le_one r k (Nat.succ_le_of_lt hs)))

/-- Every sub-arc `geomSubArc r k s i` is a measurable subset of `UnitAddCircle`. -/
@[measurability]
theorem measurableSet_geomSubArc (r k s i : ℕ) : MeasurableSet (geomSubArc r k s i) :=
  measurableSet_arcIco

/-- Distinct sub-arcs `geomSubArc r k s i` and `geomSubArc r k s j` (`i, j : Fin k`) of
`geomPart r k ⟨s, hs⟩` are disjoint. -/
theorem disjoint_geomSubArc {r k s : ℕ} (hs : s < r) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (geomSubArc r k s i) (geomSubArc r k s j) := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt i.pos
  rw [geomSubArc_eq_subArcEnd, geomSubArc_eq_subArcEnd]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact disjoint_arcIco_of_le (subArcEnd_nonneg r k s i)
      (subArcEnd_mono r k s (Nat.succ_le_of_lt hlt))
      (subArcEnd_le_one hk hs (Nat.succ_le_of_lt j.isLt))
  · exact (hij rfl).elim
  · exact (disjoint_arcIco_of_le (subArcEnd_nonneg r k s j)
      (subArcEnd_mono r k s (Nat.succ_le_of_lt hgt))
      (subArcEnd_le_one hk hs (Nat.succ_le_of_lt i.isLt))).symm

/-- For `1 ≤ k` and `s < r`, the `k` sub-arcs `geomSubArc r k s i` (`i : Fin k`) partition
`geomPart r k ⟨s, hs⟩`. -/
theorem iUnion_geomSubArc_eq_geomPart {r k s : ℕ} (hk : 1 ≤ k) (hs : s < r) :
    (⋃ i : Fin k, geomSubArc r k s i) = geomPart r k ⟨s, hs⟩ := by
  simp_rw [geomSubArc_eq_subArcEnd]
  rw [iUnion_arcIco_eq k (subArcEnd_mono r k s), subArcEnd_zero, subArcEnd_self hk]
  exact (geomPart_def r k ⟨s, hs⟩).symm

/-- Real-valued Haar measure of each sub-arc `geomSubArc r k s i` (`i : Fin k`, `s < r`). -/
@[simp]
theorem volume_real_geomSubArc {r k s : ℕ} (hs : s < r) (i : Fin k) :
    volume.real (geomSubArc r k s i) = geomLength r k (s + 1) := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt i.pos
  rw [geomSubArc_eq_subArcEnd,
    volume_real_arcIco (subArcEnd_nonneg r k s i) (subArcEnd_mono r k s (Nat.le_add_right i 1))
      (subArcEnd_le_one hk hs (Nat.succ_le_of_lt i.isLt))]
  dsimp only [subArcEnd]
  push_cast
  ring

private lemma two_le_of_param_bound {r t k : ℕ} (ht : 1 ≤ t) (hk : 1 + 2 ^ (r + 4) * t ≤ k) :
    2 ≤ k := by
  have hpow : 1 ≤ 2 ^ (r + 4) := Nat.one_le_two_pow
  have hmul : 1 ≤ 2 ^ (r + 4) * t := Nat.le_mul_of_pos_right _ ht |> hpow.trans
  omega

private lemma one_div_sub_one_le_div_two_pow {r t k s : ℕ}
    (ht : 1 ≤ t) (hk : 1 + 2 ^ (r + 4) * t ≤ k) (hs1 : s + 1 < r) :
    1 / ((k : ℝ) - 1) ≤ ((1 : ℝ) / t) / 2 ^ (s + 6) := by
  have hs_exp : s + 6 ≤ r + 4 := by omega
  have hpow : 2 ^ (s + 6) ≤ 2 ^ (r + 4) := Nat.pow_le_pow_right (by decide) hs_exp
  have hnat : 1 + 2 ^ (s + 6) * t ≤ k :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right t hpow) 1).trans hk
  have hreal : (1 : ℝ) + (2 : ℝ) ^ (s + 6) * (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hprod_pos : 0 < (2 : ℝ) ^ (s + 6) * (t : ℝ) := by positivity
  rw [div_div, mul_comm (t : ℝ)]
  exact one_div_le_one_div_of_le hprod_pos (by linarith)

private lemma sum_volume_real_inter_geomSubArc {r k s : ℕ} (hk : 1 ≤ k) (hs : s < r)
    {S : Set UnitAddCircle} (hS : MeasurableSet S) :
    ∑ i : Fin k, volume.real (S ∩ geomSubArc r k s i) =
      volume.real (S ∩ geomPart r k ⟨s, hs⟩) := by
  have hdisj : Pairwise (Disjoint on fun i : Fin k ↦ S ∩ geomSubArc r k s i) :=
    fun _ _ hij ↦ (disjoint_geomSubArc hs hij).inf_left' S |>.inf_right' S
  rw [← iUnion_geomSubArc_eq_geomPart hk hs, Set.inter_iUnion,
    measureReal_iUnion_fintype hdisj (fun i ↦ hS.inter (measurableSet_geomSubArc r k s i))]

/-- **Single-step rightmost sub-arc shift lemma**: if a measurable set `S ⊆ UnitAddCircle`
intersects `geomPart r k ⟨s, hs⟩` (`s + 1 < r`) in real Haar measure at least
`((1 / t) / 2 ^ (s + 3)) * geomLength r k s`, then shifting the rightmost dense `1 / k`-sub-arc of
`geomPart r k ⟨s, hs⟩` onto `geomPart r k ⟨s + 1, hs1⟩` produces a real angle `ϑ ∈ (0, Δ_s]` whose
forward rotation populates `geomPart r k ⟨s + 1, hs1⟩` to density at least `(1 / t) / 2 ^ (s + 4)`
while retaining density at least `(1 / t) / 2 ^ (s + 5)` in `geomPart r k ⟨s, hs⟩`. -/
theorem exists_shift_geomPart_step {r t k s : ℕ}
    (ht : 1 ≤ t) (hk : 1 + 2 ^ (r + 4) * t ≤ k) (hs1 : s + 1 < r)
    {S : Set UnitAddCircle} (hS : MeasurableSet S)
    (hS_lower :
      ((1 : ℝ) / t) / 2 ^ (s + 3) * geomLength r k s ≤
        volume.real (S ∩ geomPart r k ⟨s, Nat.lt_of_succ_lt hs1⟩)) :
    ∃ ϑ : ℝ,
      0 < ϑ ∧
      ϑ ≤ geomLength r k s ∧
      ((1 : ℝ) / t) / 2 ^ ((s + 1) + 3) * geomLength r k (s + 1) ≤
        volume.real (rotation (ϑ : UnitAddCircle) '' S ∩ geomPart r k ⟨s + 1, hs1⟩) ∧
      ((1 : ℝ) / t) / 2 ^ (s + 5) * geomLength r k s ≤
        volume.real
          (rotation (ϑ : UnitAddCircle) '' S ∩ geomPart r k ⟨s, Nat.lt_of_succ_lt hs1⟩) := by
  classical
  have hs : s < r := Nat.lt_of_succ_lt hs1
  have hk2 : 2 ≤ k := two_le_of_param_bound ht hk
  have hk1 : 1 ≤ k := by omega
  have hr1 : 1 ≤ r := by omega
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
  set β : ℝ := (1 : ℝ) / t
  have hβ_nonneg : 0 ≤ β := by positivity
  -- Step 1: Pigeonhole over `Fin k` to show the set of dense sub-arcs is nonempty.
  let denseSet : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦
      β / 2 ^ (s + 4) * geomLength r k (s + 1) ≤ volume.real (S ∩ geomSubArc r k s i)
  have hsum_eq : ∑ i : Fin k, volume.real (S ∩ geomSubArc r k s i) =
      volume.real (S ∩ geomPart r k ⟨s, hs⟩) :=
    sum_volume_real_inter_geomSubArc hk1 hs hS
  have hdense_nonempty : denseSet.Nonempty := by
    have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
    have hsum_lb :
        ∑ _i ∈ (Finset.univ : Finset (Fin k)), (β / 2 ^ (s + 3) * geomLength r k (s + 1)) ≤
          ∑ i ∈ (Finset.univ : Finset (Fin k)), volume.real (S ∩ geomSubArc r k s i) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, geomLength_succ,
        hsum_eq]
      have hmul_cancel :
          (k : ℝ) * (β / 2 ^ (s + 3) * (geomLength r k s / (k : ℝ))) =
            β / 2 ^ (s + 3) * geomLength r k s := by
        field_simp [hk_pos.ne']
      rw [hmul_cancel]
      exact hS_lower
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_le_of_sum_le huniv_ne hsum_lb
    refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ?_⟩⟩
    have hpow_le : β / 2 ^ (s + 4) ≤ β / 2 ^ (s + 3) := by
      gcongr <;> norm_num
    exact (mul_le_mul_of_nonneg_right hpow_le (geomLength_nonneg r k (s + 1))).trans hi₀
  -- Step 2: Choose the rightmost dense sub-arc `j` and set the shift `ϑ`.
  let j : Fin k := denseSet.max' hdense_nonempty
  have hj_dense : β / 2 ^ (s + 4) * geomLength r k (s + 1) ≤
      volume.real (S ∩ geomSubArc r k s j) :=
    (Finset.mem_filter.mp (Finset.max'_mem denseSet hdense_nonempty)).2
  have hj_max : ∀ i : Fin k, j < i →
      volume.real (S ∩ geomSubArc r k s i) ≤ β / 2 ^ (s + 4) * geomLength r k (s + 1) := by
    intro i hji
    by_contra hnot
    push Not at hnot
    have hi_mem : i ∈ denseSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot.le⟩
    exact hji.not_ge (Finset.le_max' denseSet i hi_mem)
  let ϑ : ℝ := geomEndpoint r k (s + 1) - (geomEndpoint r k s + (j : ℝ) * geomLength r k (s + 1))
  have hϑ_alt : ϑ = ((k : ℝ) - (j : ℝ)) * geomLength r k (s + 1) := by
    have hk_mul : geomLength r k s = (k : ℝ) * geomLength r k (s + 1) := by
      rw [geomLength_succ, mul_div_cancel₀ _ hk_pos.ne']
    dsimp only [ϑ]
    rw [geomEndpoint_succ, hk_mul]
    ring
  have hj_lt_k : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hΔ_pos : 0 < geomLength r k (s + 1) := geomLength_pos hr1 hk1 (s + 1)
  have hϑ_pos : 0 < ϑ := by
    rw [hϑ_alt]
    exact mul_pos (by linarith) hΔ_pos
  have hϑ_le : ϑ ≤ geomLength r k s := by
    have hj_nonneg : 0 ≤ (j : ℝ) * geomLength r k (s + 1) :=
      mul_nonneg (Nat.cast_nonneg j) hΔ_pos.le
    dsimp only [ϑ]
    rw [geomEndpoint_succ]
    linarith
  -- Step 3: Verify `rotation ϑ '' J_j = E_{s+1}` and deduce bound (a).
  have hrot_j : rotation (ϑ : UnitAddCircle) '' geomSubArc r k s j = geomPart r k ⟨s + 1, hs1⟩ := by
    rw [geomSubArc_def, rotation_arcIco, geomPart_def]
    congr 1
    · dsimp only [ϑ]
      ring
    · dsimp only [ϑ]
      rw [geomEndpoint_succ r k (s + 1)]
      ring
  have hbound_next :
      β / 2 ^ ((s + 1) + 3) * geomLength r k (s + 1) ≤
        volume.real (rotation (ϑ : UnitAddCircle) '' S ∩ geomPart r k ⟨s + 1, hs1⟩) := by
    rw [← hrot_j, ← Set.image_inter (rotation_injective _), volume_real_rotation_image]
    simpa only [Nat.add_right_comm s 1 3] using hj_dense
  -- Step 4: Bound the left sub-arcs (`i < j`) inside `E_s` and the right tail (`j < i`).
  have hrot_left : ∀ i : Fin k, i < j →
      rotation (ϑ : UnitAddCircle) '' geomSubArc r k s i ⊆ geomPart r k ⟨s, hs⟩ := by
    intro i hij
    have hij_real : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hi_nonneg : 0 ≤ (i : ℝ) * geomLength r k (s + 1) :=
      mul_nonneg (Nat.cast_nonneg i) hΔ_pos.le
    rw [geomSubArc_def, rotation_arcIco, geomPart_def]
    refine arcIco_subset_arcIco (by linarith) ?_
    dsimp only [ϑ]
    nlinarith [hΔ_pos.le]
  let leftIdx : Finset (Fin k) := Finset.univ.filter (· < j)
  let rightIdx : Finset (Fin k) := Finset.univ.filter (j < ·)
  have hleft_keep :
      ∑ i ∈ leftIdx, volume.real (S ∩ geomSubArc r k s i) ≤
        volume.real (rotation (ϑ : UnitAddCircle) '' S ∩ geomPart r k ⟨s, hs⟩) := by
    have hdisj_L : PairwiseDisjoint (↑leftIdx) (fun i : Fin k ↦ S ∩ geomSubArc r k s i) :=
      fun _ _ _ _ hij ↦ (disjoint_geomSubArc hs hij).inf_left' S |>.inf_right' S
    rw [← measureReal_biUnion_finset hdisj_L
        (fun i _ ↦ hS.inter (measurableSet_geomSubArc r k s i)),
      ← volume_real_rotation_image (ϑ : UnitAddCircle)]
    refine measureReal_mono ?_
    rw [Set.image_iUnion₂]
    refine Set.iUnion₂_subset fun i hi ↦ ?_
    rw [Set.image_inter (rotation_injective _)]
    exact Set.inter_subset_inter_right _ (hrot_left i (Finset.mem_filter.mp hi).2)
  have hright_tail :
      ∑ i ∈ rightIdx, volume.real (S ∩ geomSubArc r k s i) ≤
        β / 2 ^ (s + 4) * geomLength r k s := by
    calc ∑ i ∈ rightIdx, volume.real (S ∩ geomSubArc r k s i)
        ≤ ∑ _i ∈ rightIdx, (β / 2 ^ (s + 4) * geomLength r k (s + 1)) :=
          Finset.sum_le_sum fun i hi ↦ hj_max i (Finset.mem_filter.mp hi).2
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin k)), (β / 2 ^ (s + 4) * geomLength r k (s + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = β / 2 ^ (s + 4) * geomLength r k s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, geomLength_succ]
          field_simp [hk_pos.ne']
  have hmid_le : volume.real (S ∩ geomSubArc r k s j) ≤
      β / 2 ^ (s + 6) * geomLength r k s := by
    have h1 : volume.real (S ∩ geomSubArc r k s j) ≤ geomLength r k (s + 1) :=
      (measureReal_mono Set.inter_subset_right).trans_eq (volume_real_geomSubArc hs j)
    have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hk_inv : 1 / (k : ℝ) ≤ β / 2 ^ (s + 6) :=
      (one_div_le_one_div_of_le (by linarith : 0 < (k : ℝ) - 1) (by linarith)).trans
        (one_div_sub_one_le_div_two_pow ht hk hs1)
    calc volume.real (S ∩ geomSubArc r k s j)
        ≤ geomLength r k (s + 1) := h1
      _ = 1 / (k : ℝ) * geomLength r k s := by rw [geomLength_succ]; ring
      _ ≤ β / 2 ^ (s + 6) * geomLength r k s :=
          mul_le_mul_of_nonneg_right hk_inv (geomLength_nonneg r k s)
  have hsplit :
      volume.real (S ∩ geomPart r k ⟨s, hs⟩) =
        (∑ i ∈ leftIdx, volume.real (S ∩ geomSubArc r k s i)) +
          volume.real (S ∩ geomSubArc r k s j) +
          (∑ i ∈ rightIdx, volume.real (S ∩ geomSubArc r k s i)) := by
    rw [← hsum_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)]
    have hcomp :
        Finset.univ.filter (fun i : Fin k ↦ ¬ i < j) = insert j rightIdx := by
      ext i
      simp only [rightIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt,
        le_iff_eq_or_lt, eq_comm]
    have hj_not_right : j ∉ rightIdx := by simp [rightIdx]
    rw [hcomp, Finset.sum_insert hj_not_right, ← add_assoc]
  have hbound_curr :
      β / 2 ^ (s + 5) * geomLength r k s ≤
        volume.real (rotation (ϑ : UnitAddCircle) '' S ∩ geomPart r k ⟨s, hs⟩) := by
    have halg :
        β / 2 ^ (s + 5) * geomLength r k s ≤
          β / 2 ^ (s + 3) * geomLength r k s -
            β / 2 ^ (s + 6) * geomLength r k s -
            β / 2 ^ (s + 4) * geomLength r k s := by
      have hdiff :
          β / 2 ^ (s + 3) * geomLength r k s -
            β / 2 ^ (s + 6) * geomLength r k s -
            β / 2 ^ (s + 4) * geomLength r k s -
            β / 2 ^ (s + 5) * geomLength r k s =
              β / 2 ^ (s + 6) * geomLength r k s := by
        ring
      linarith [geomLength_nonneg r k s,
        mul_nonneg (div_nonneg hβ_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (s + 6)))
          (geomLength_nonneg r k s)]
    linarith [hS_lower, hsplit, hleft_keep, hmid_le, hright_tail]
  exact ⟨ϑ, hϑ_pos, hϑ_le, hbound_next, hbound_curr⟩

/-! ### 2. Iterative rotation construction -/

/-- **Iterative rotation lower-bound lemma**: given `2 ≤ r`, `1 ≤ t`, `1 + 2 ^ (r + 4) * t ≤ k`,
and a measurable set `F ⊆ UnitAddCircle` with `1 / t ≤ volume.real F`, there exist an initial
rotation `θ₁ : UnitAddCircle` and real shifts `ϑ : Fin r → ℝ` with `ϑ 0 = 0` and
`0 < ϑ i ≤ geomLength r k (i - 1)` for `0 < i` such that the cumulative rotations
`φ s = θ₁ + ∑_{x ≤ s} ϑ x` satisfy both single-step lower bounds across all pieces `geomPart r k s`.
-/
theorem exists_rotation_seq_geomPart_lower {r t k : ℕ}
    (hr : 2 ≤ r) (ht : 1 ≤ t) (hk : 1 + 2 ^ (r + 4) * t ≤ k)
    {F : Set UnitAddCircle} (hF : MeasurableSet F)
    (hFm : (1 : ℝ) / t ≤ volume.real F) :
    ∃ (θ₁ : UnitAddCircle) (ϑ : Fin r → ℝ),
      ϑ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hr⟩ = 0 ∧
      (∀ i : Fin r, 0 < (i : ℕ) → 0 < ϑ i ∧ ϑ i ≤ geomLength r k ((i : ℕ) - 1)) ∧
      let φ (s : Fin r) : UnitAddCircle :=
        θ₁ + ((∑ idx ∈ Finset.univ.filter (fun x : Fin r ↦ (x : ℕ) ≤ (s : ℕ)), ϑ idx : ℝ) :
          UnitAddCircle)
      (∀ s : Fin r,
        ((1 : ℝ) / t) / 2 ^ ((s : ℕ) + 3) * geomLength r k s ≤
          volume.real (rotation (φ s) '' F ∩ geomPart r k s)) ∧
      (∀ (s : Fin r) (hs : (s : ℕ) + 1 < r),
        ((1 : ℝ) / t) / 2 ^ ((s : ℕ) + 5) * geomLength r k s ≤
          volume.real (rotation (φ ⟨(s : ℕ) + 1, hs⟩) '' F ∩ geomPart r k s)) := by
  classical
  have hr0 : 0 < r := Nat.lt_of_lt_of_le Nat.zero_lt_two hr
  let e0 : Fin r := ⟨0, hr0⟩
  obtain ⟨θ₁, hθ₁⟩ := exists_rotationInterMeasure_eq_mul (measurableSet_geomPart r k e0) hF
  rw [rotationInterMeasure_apply, volume_real_geomPart] at hθ₁
  have hbase :
      ((1 : ℝ) / t) / 2 ^ (0 + 3) * geomLength r k 0 ≤
        volume.real (rotation θ₁ '' F ∩ geomPart r k e0) := by
    have hpow : ((1 : ℝ) / t) / 2 ^ (0 + 3) ≤ (1 : ℝ) / t := by
      have hβ_nn : 0 ≤ (1 : ℝ) / t := by positivity
      linarith
    calc ((1 : ℝ) / t) / 2 ^ (0 + 3) * geomLength r k 0
        ≤ ((1 : ℝ) / t) * geomLength r k 0 :=
          mul_le_mul_of_nonneg_right hpow (geomLength_nonneg r k 0)
      _ ≤ volume.real F * geomLength r k 0 :=
          mul_le_mul_of_nonneg_right hFm (geomLength_nonneg r k 0)
      _ = geomLength r k 0 * volume.real F := mul_comm _ _
      _ = volume.real (rotation θ₁ '' F ∩ geomPart r k e0) := hθ₁.symm
  -- Step shift selector given stage `s` and current cumulative angle `ψ`.
  let stepShift (s : ℕ) (ψ : UnitAddCircle) : ℝ :=
    if hs1 : s + 1 < r then
      if hlb : ((1 : ℝ) / t) / 2 ^ (s + 3) * geomLength r k s ≤
          volume.real (rotation ψ '' F ∩ geomPart r k ⟨s, Nat.lt_of_succ_lt hs1⟩) then
        Classical.choose
          (exists_shift_geomPart_step ht hk hs1 (measurableSet_rotation_image hF) hlb)
      else 0
    else 0
  let ψ : ℕ → UnitAddCircle := fun n ↦
    Nat.rec θ₁ (fun s acc ↦ acc + (stepShift s acc : UnitAddCircle)) n
  let ϑ_nat : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 0
    | s + 1 => stepShift s (ψ s)
  have hψ_sum (n : ℕ) :
      ψ n = θ₁ + ((∑ idx ∈ Finset.range (n + 1), ϑ_nat idx : ℝ) : UnitAddCircle) := by
    induction n with
    | zero =>
      simp [ψ, ϑ_nat]
    | succ s ih =>
      rw [Finset.sum_range_succ, AddCircle.coe_add, ← add_assoc, ← ih]
  have hψ_inv : ∀ s : ℕ, ∀ hs : s < r,
      ((1 : ℝ) / t) / 2 ^ (s + 3) * geomLength r k s ≤
        volume.real (rotation (ψ s) '' F ∩ geomPart r k ⟨s, hs⟩) := by
    intro s
    induction s with
    | zero =>
      intro _
      exact hbase
    | succ s ih =>
      intro hs1
      have hprev := ih (Nat.lt_of_succ_lt hs1)
      have hstep_eq :
          stepShift s (ψ s) =
            Classical.choose
              (exists_shift_geomPart_step ht hk hs1 (measurableSet_rotation_image hF) hprev) := by
        simp only [stepShift, hs1, hprev, ↓reduceDIte]
      have hspec :=
        Classical.choose_spec
          (exists_shift_geomPart_step ht hk hs1 (measurableSet_rotation_image hF) hprev)
      rw [← hstep_eq] at hspec
      have hrot_eq :
          rotation (ψ (s + 1)) '' F =
            rotation (stepShift s (ψ s) : UnitAddCircle) '' (rotation (ψ s) '' F) :=
        rotation_add_image (ψ s) (stepShift s (ψ s) : UnitAddCircle) F
      rw [hrot_eq]
      exact hspec.2.2.1
  let ϑ : Fin r → ℝ := fun i ↦ ϑ_nat i
  have hφ_eq (s : Fin r) :
      θ₁ + ((∑ idx ∈ Finset.univ.filter (fun x : Fin r ↦ (x : ℕ) ≤ (s : ℕ)), ϑ idx : ℝ) :
          UnitAddCircle) = ψ s := by
    rw [hψ_sum s]
    congr 2
    refine Finset.sum_bij (fun x _ ↦ (x : ℕ)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hx.2)
    · intro x₁ _ x₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨m, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hm) s.isLt⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hm⟩
    · intro _ _
      rfl
  refine ⟨θ₁, ϑ, rfl, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨s, hs_eq⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hs1 : s + 1 < r := by
      have := i.isLt
      omega
    have hprev := hψ_inv s (Nat.lt_of_succ_lt hs1)
    have hstep_eq :
        stepShift s (ψ s) =
          Classical.choose
            (exists_shift_geomPart_step ht hk hs1 (measurableSet_rotation_image hF) hprev) := by
      simp only [stepShift, hs1, hprev, ↓reduceDIte]
    have hspec :=
      Classical.choose_spec
        (exists_shift_geomPart_step ht hk hs1 (measurableSet_rotation_image hF) hprev)
    rw [← hstep_eq] at hspec
    have hϑ_i : ϑ i = stepShift s (ψ s) := by
      change ϑ_nat (i : ℕ) = stepShift s (ψ s)
      rw [hs_eq]
    rw [hϑ_i, hs_eq, Nat.succ_sub_one]
    exact ⟨hspec.1, hspec.2.1⟩
  · intro s
    dsimp only
    rw [hφ_eq s]
    exact hψ_inv s s.isLt
  · intro s hs1
    dsimp only
    rw [hφ_eq ⟨(s : ℕ) + 1, hs1⟩]
    have hprev := hψ_inv s s.isLt
    have hstep_eq :
        stepShift s (ψ s) =
          Classical.choose
            (exists_shift_geomPart_step ht hk hs1 (measurableSet_rotation_image hF) hprev) := by
      simp only [stepShift, hs1, hprev, ↓reduceDIte]
    have hspec :=
      Classical.choose_spec
        (exists_shift_geomPart_step ht hk hs1 (measurableSet_rotation_image hF) hprev)
    rw [← hstep_eq] at hspec
    have hrot_eq :
        rotation (ψ ((s : ℕ) + 1)) '' F =
          rotation (stepShift s (ψ s) : UnitAddCircle) '' (rotation (ψ s) '' F) :=
      rotation_add_image (ψ s) (stepShift s (ψ s) : UnitAddCircle) F
    rw [hrot_eq]
    exact hspec.2.2.2

/-! ### 3. Quantitative finite-cover overlap bound and Raimi's theorem on the circle -/

/-- **Quantitative circle Raimi cover bound**: for `2 ≤ r`, `1 ≤ t`, `1 + 2 ^ (r + 4) * t ≤ k`,
and any finite measurable `t`-cover `F` of `UnitAddCircle`, there exist a piece `F m` and a
rotation angle `θ : UnitAddCircle` such that `rotation θ '' F m` intersects every geometric piece
`geomPart r k i` in real Haar measure at least `((1 / t) / 2 ^ (i + 6)) * geomLength r k i`. -/
theorem exists_rotation_geomPart_lower_bound {r t k : ℕ}
    (hr : 2 ≤ r) (ht : 1 ≤ t) (hk : 1 + 2 ^ (r + 4) * t ≤ k)
    (F : Fin t → Set UnitAddCircle)
    (hF_meas : ∀ j, MeasurableSet (F j))
    (hF_cov : Set.univ ⊆ ⋃ j, F j) :
    ∃ (m : Fin t) (θ : UnitAddCircle),
      ∀ i : Fin r,
        ((1 : ℝ) / t) / 2 ^ ((i : ℕ) + 6) * geomLength r k i ≤
          volume.real (rotation θ '' F m ∩ geomPart r k i) := by
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  -- Step 1: Select a cover member `F m` of real Haar measure at least `1 / t`.
  have hsum_one :
      ∑ _j ∈ (Finset.univ : Finset (Fin t)), ((1 : ℝ) / t) ≤
        ∑ j ∈ (Finset.univ : Finset (Fin t)), volume.real (F j) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel ht_pos.ne']
    calc (1 : ℝ) = volume.real (Set.univ : Set UnitAddCircle) := probReal_univ.symm
      _ ≤ volume.real (⋃ j, F j) := measureReal_mono hF_cov
      _ ≤ ∑ j : Fin t, volume.real (F j) := measureReal_iUnion_fintype_le F
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_le_of_sum_le ⟨⟨0, ht⟩, Finset.mem_univ _⟩ hsum_one
  -- Step 2: Apply the iterative rotation sequence lemma to `F m`.
  obtain ⟨θ₁, ϑ, -, hϑ_bounds, hφ_curr, hφ_next⟩ :=
    exists_rotation_seq_geomPart_lower hr ht hk (hF_meas m) hm
  let φ (s : Fin r) : UnitAddCircle :=
    θ₁ + ((∑ idx ∈ Finset.univ.filter (fun x : Fin r ↦ (x : ℕ) ≤ (s : ℕ)), ϑ idx : ℝ) :
      UnitAddCircle)
  let lastIdx : Fin r := ⟨r - 1, by omega⟩
  refine ⟨m, φ lastIdx, fun i ↦ ?_⟩
  have hfilter_last :
      Finset.univ.filter (fun x : Fin r ↦ (x : ℕ) ≤ (lastIdx : ℕ)) = Finset.univ := by
    ext x
    simp only [lastIdx, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.le_sub_one_of_lt x.isLt
  -- Step 3: Split into the final piece `i = r - 1` and earlier pieces `i + 1 < r`.
  by_cases hi1 : (i : ℕ) + 1 < r
  · let nextIdx : Fin r := ⟨(i : ℕ) + 1, hi1⟩
    let tailIdx : Finset (Fin r) :=
      Finset.univ.filter (fun x : Fin r ↦ ¬ (x : ℕ) ≤ (nextIdx : ℕ))
    let δ : ℝ := ∑ idx ∈ tailIdx, ϑ idx
    have hφ_split : φ lastIdx = φ nextIdx + (δ : UnitAddCircle) := by
      dsimp only [φ, δ, tailIdx]
      rw [hfilter_last,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : Fin r ↦ (x : ℕ) ≤ (nextIdx : ℕ)),
        AddCircle.coe_add, add_assoc]
    have hδ_nonneg : 0 ≤ δ := by
      refine Finset.sum_nonneg fun idx hidx ↦ ?_
      have hgt : (i : ℕ) + 1 < (idx : ℕ) :=
        not_le.mp (Finset.mem_filter.mp hidx).2
      exact (hϑ_bounds idx (by omega)).1.le
    have hδ_le_sum : δ ≤ ∑ j ∈ Finset.Ico ((i : ℕ) + 1) r, geomLength r k j := by
      have h1 : δ ≤ ∑ idx ∈ tailIdx, geomLength r k ((idx : ℕ) - 1) := by
        refine Finset.sum_le_sum fun idx hidx ↦ ?_
        have hgt : (i : ℕ) + 1 < (idx : ℕ) :=
          not_le.mp (Finset.mem_filter.mp hidx).2
        exact (hϑ_bounds idx (by omega)).2
      have hinj : Set.InjOn (fun idx : Fin r ↦ (idx : ℕ) - 1) ↑tailIdx := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx_pos : 0 < (x : ℕ) := by
          have := not_le.mp (Finset.mem_filter.mp hx).2
          omega
        have hy_pos : 0 < (y : ℕ) := by
          have := not_le.mp (Finset.mem_filter.mp hy).2
          omega
        exact Fin.ext (by omega)
      have himg_sub : tailIdx.image (fun idx : Fin r ↦ (idx : ℕ) - 1) ⊆
          Finset.Ico ((i : ℕ) + 1) r := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨idx, hidx, rfl⟩
        have hgt : (i : ℕ) + 1 < (idx : ℕ) :=
          not_le.mp (Finset.mem_filter.mp hidx).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      calc δ ≤ ∑ idx ∈ tailIdx, geomLength r k ((idx : ℕ) - 1) := h1
        _ = ∑ j ∈ tailIdx.image (fun idx : Fin r ↦ (idx : ℕ) - 1), geomLength r k j :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ j ∈ Finset.Ico ((i : ℕ) + 1) r, geomLength r k j :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun j _ _ ↦ geomLength_nonneg r k j
    have hk2 : 2 ≤ k := two_le_of_param_bound ht hk
    have hδ_le : δ ≤ ((1 : ℝ) / t) / 2 ^ ((i : ℕ) + 6) * geomLength r k i := by
      calc δ ≤ ∑ j ∈ Finset.Ico ((i : ℕ) + 1) r, geomLength r k j := hδ_le_sum
        _ ≤ geomLength r k i / ((k : ℝ) - 1) := sum_Ico_geomLength_le hk2 r i
        _ = 1 / ((k : ℝ) - 1) * geomLength r k i := by ring
        _ ≤ ((1 : ℝ) / t) / 2 ^ ((i : ℕ) + 6) * geomLength r k i :=
            mul_le_mul_of_nonneg_right (one_div_sub_one_le_div_two_pow ht hk hi1)
              (geomLength_nonneg r k i)
    have hret :=
      volume_real_inter_geomPart_sub_le_rotation (k := k) i (rotation (φ nextIdx) '' F m)
        hδ_nonneg
    rw [← rotation_add_image, ← hφ_split] at hret
    have hnext := hφ_next i hi1
    have hhalf :
        ((1 : ℝ) / t) / 2 ^ ((i : ℕ) + 5) * geomLength r k i -
          ((1 : ℝ) / t) / 2 ^ ((i : ℕ) + 6) * geomLength r k i =
            ((1 : ℝ) / t) / 2 ^ ((i : ℕ) + 6) * geomLength r k i := by
      ring
    linarith
  · have hi_eq : i = lastIdx := Fin.ext (by dsimp only [lastIdx]; omega)
    rw [hi_eq]
    have hcurr := hφ_curr lastIdx
    have hpow_le :
        ((1 : ℝ) / t) / 2 ^ ((lastIdx : ℕ) + 6) ≤
          ((1 : ℝ) / t) / 2 ^ ((lastIdx : ℕ) + 3) := by
      gcongr <;> norm_num
    exact (mul_le_mul_of_nonneg_right hpow_le (geomLength_nonneg r k lastIdx)).trans hcurr

/-- Real-measure form of Raimi's theorem on the unit circle: for integers `r, t ≥ 2`, there exists
a measurable `r`-element partition `E` of `UnitAddCircle` such that for every measurable `t`-cover
`F` of `UnitAddCircle`, some rotated cover piece `rotation θ '' F m` intersects every `E i` in
strictly positive real Haar measure. -/
theorem exists_partition_circle_raimi_real {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    ∃ E : Fin r → Set UnitAddCircle,
      (∀ i, MeasurableSet (E i)) ∧
      Pairwise (Disjoint on E) ∧
      (⋃ i, E i) = Set.univ ∧
      ∀ F : Fin t → Set UnitAddCircle,
        (∀ j, MeasurableSet (F j)) →
        Set.univ ⊆ ⋃ j, F j →
        ∃ (m : Fin t) (θ : UnitAddCircle),
          ∀ i : Fin r, 0 < volume.real (rotation θ '' F m ∩ E i) := by
  let k : ℕ := 1 + 2 ^ (r + 4) * t
  have hr1 : 1 ≤ r := Nat.le_of_lt hr
  have ht1 : 1 ≤ t := Nat.le_of_lt ht
  have hk1 : 1 ≤ k := Nat.le_add_right 1 _
  refine ⟨geomPart r k, measurableSet_geomPart r k, pairwise_disjoint_geomPart r k,
    iUnion_geomPart_eq_univ hr1 k, fun F hF_meas hF_cov ↦ ?_⟩
  obtain ⟨m, θ, hmθ⟩ :=
    exists_rotation_geomPart_lower_bound hr ht1 le_rfl F hF_meas hF_cov
  refine ⟨m, θ, fun i ↦ ?_⟩
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hΔ_pos : 0 < geomLength r k i := geomLength_pos hr1 hk1 i
  have hlb_pos : 0 < ((1 : ℝ) / t) / 2 ^ ((i : ℕ) + 6) * geomLength r k i := by positivity
  exact hlb_pos.trans_le (hmθ i)

/-- **Raimi's theorem on the unit circle**: for integers `r, t ≥ 2`, there exists a measurable
`r`-element partition `E` of `UnitAddCircle` such that for every finite measurable `t`-cover `F` of
`UnitAddCircle`, there exist an index `m : Fin t` and a circle rotation `θ : UnitAddCircle` whose
image `rotation θ '' F m` intersects every partition piece `E i` in strictly positive Haar
measure. -/
theorem exists_partition_circle_raimi {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    ∃ E : Fin r → Set UnitAddCircle,
      (∀ i, MeasurableSet (E i)) ∧
      Pairwise (Disjoint on E) ∧
      (⋃ i, E i) = Set.univ ∧
      ∀ F : Fin t → Set UnitAddCircle,
        (∀ j, MeasurableSet (F j)) →
        Set.univ ⊆ ⋃ j, F j →
        ∃ (m : Fin t) (θ : UnitAddCircle),
          ∀ i : Fin r, 0 < volume (rotation θ '' F m ∩ E i) := by
  obtain ⟨E, hE_meas, hE_disj, hE_univ, hE_real⟩ := exists_partition_circle_raimi_real hr ht
  refine ⟨E, hE_meas, hE_disj, hE_univ, fun F hF_meas hF_cov ↦ ?_⟩
  obtain ⟨m, θ, hmθ⟩ := hE_real F hF_meas hF_cov
  exact ⟨m, θ, fun i ↦ pos_iff_ne_zero.mpr ((measureReal_ne_zero_iff).mp (hmθ i).ne')⟩

/-- **Raimi's theorem on the unit circle** (bundled measurable finite partition form): for
integers `r, t ≥ 2`, there exists a measurable finite partition `E : Fin r → Set UnitAddCircle`
(`MeasureTheory.IsMeasurableFinPartition E`) such that for every finite measurable `t`-cover `F`
of `UnitAddCircle`, there exist an index `m : Fin t` and a circle rotation `θ : UnitAddCircle`
whose image `rotation θ '' F m` intersects every partition piece `E i` in strictly positive Haar
measure. -/
theorem exists_isMeasurableFinPartition_circle_raimi {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    ∃ E : Fin r → Set UnitAddCircle,
      MeasureTheory.IsMeasurableFinPartition E ∧
      ∀ F : Fin t → Set UnitAddCircle,
        (∀ j, MeasurableSet (F j)) →
        Set.univ ⊆ ⋃ j, F j →
        ∃ (m : Fin t) (θ : UnitAddCircle),
          ∀ i : Fin r, 0 < volume (rotation θ '' F m ∩ E i) := by
  obtain ⟨E, hE_meas, hE_disj, hE_univ, hE_raimi⟩ := exists_partition_circle_raimi hr ht
  exact ⟨E, isMeasurableFinPartition_iff.mpr ⟨hE_meas, hE_disj, hE_univ⟩, hE_raimi⟩

/-- Concrete non-vacuity specialization of `exists_partition_circle_raimi` at `r = 3` and `t = 2`
evaluated on the dyadic two-arc measurable cover `![arcIco 0 (1 / 2), arcIco (1 / 2) 1]` of
`UnitAddCircle`. -/
theorem exists_rotation_dyadic_cover_circle :
    ∃ E : Fin 3 → Set UnitAddCircle,
      (∀ i, MeasurableSet (E i)) ∧
      Pairwise (Disjoint on E) ∧
      (⋃ i, E i) = Set.univ ∧
      ∃ (m : Fin 2) (θ : UnitAddCircle),
        ∀ i : Fin 3,
          0 < volume (rotation θ '' (![arcIco 0 (1 / 2), arcIco (1 / 2) 1] m) ∩ E i) := by
  obtain ⟨E, hE_meas, hE_disj, hE_univ, hE_raimi⟩ :=
    exists_partition_circle_raimi (r := 3) (t := 2) (by decide) le_rfl
  let F : Fin 2 → Set UnitAddCircle := ![arcIco 0 (1 / 2), arcIco (1 / 2) 1]
  have hF_meas : ∀ j : Fin 2, MeasurableSet (F j) := by
    intro j
    fin_cases j <;> exact measurableSet_arcIco
  have hF_cov : Set.univ ⊆ ⋃ j : Fin 2, F j := by
    intro x _
    have hx : x ∈ arcIco 0 (1 / 2) ∪ arcIco (1 / 2) 1 := by
      rw [arcIco_union_arcIco (by norm_num) (by norm_num), arcIco_zero_one]
      exact Set.mem_univ x
    rcases hx with hx0 | hx1
    · exact Set.mem_iUnion.mpr ⟨0, hx0⟩
    · exact Set.mem_iUnion.mpr ⟨1, hx1⟩
  obtain ⟨m, θ, hmθ⟩ := hE_raimi F hF_meas hF_cov
  exact ⟨E, hE_meas, hE_disj, hE_univ, m, θ, hmθ⟩

end Papers.arxiv_2512_00935
