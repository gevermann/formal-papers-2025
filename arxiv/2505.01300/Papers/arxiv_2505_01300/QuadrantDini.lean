module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.QuadrantDerivative
public import Papers.arxiv_2505_01300.QuadrantVitali

/-!
# Dini-Type Quadrant Derivatives and Vitali Comparison

This module defines the `ℝ≥0∞`-valued upper and lower Dini-type quadrant derivatives
`eUpperQuadrantDini` and `eLowerQuadrantDini`, connects them with `HasQuadrantJointDerivAt`, and
proves the Vitali comparison lemma `volume_null_of_eLowerQuadrantDini_lt_eUpperQuadrantDini` showing
that `eLowerQuadrantDini f ε₁ x < eUpperQuadrantDini f ε₂ x` has Lebesgue measure zero on
`interior (Icc a b)` for any jointly monotone function `f` on `Icc a b`.

## Main declarations

* `Papers.arxiv_2505_01300.eUpperQuadrantDini`,
  `Papers.arxiv_2505_01300.eLowerQuadrantDini`,
  `Papers.arxiv_2505_01300.eLowerQuadrantDini_le_eUpperQuadrantDini`.
* `Papers.arxiv_2505_01300.eQuadrantDini_congr_of_eqOn`,
  `Papers.arxiv_2505_01300.hasQuadrantJointDerivAt_of_eDini_eq`,
  `Papers.arxiv_2505_01300.eQuadrantDini_eq_ofReal_of_hasQuadrantJointDerivAt`.
* `Papers.arxiv_2505_01300.volume_null_of_eLowerQuadrantDini_lt_eUpperQuadrantDini`,
  `Papers.arxiv_2505_01300.ae_eUpperQuadrantDini_le_eLowerQuadrantDini`.

## Source correspondence

Formalized from `main.tex` (Section 2.1, Proof of Theorem 1.1 at
lines 349–410, and Section 2.2, Proof of Proposition 1.2 at lines 497–572).
-/

public section

open Filter Set MeasureTheory
open scoped Topology ENNReal Function

namespace Papers.arxiv_2505_01300

section DiniDerivatives

variable {n : ℕ}

/-! ### Dini-type `ℝ≥0∞` quadrant derivatives and Vitali comparison -/

/-- Upper Dini-type quadrant derivative of `f` at `x` in quadrant `ε`, taking values in `ℝ≥0∞`. -/
noncomputable def eUpperQuadrantDini (f : (Fin n → ℝ) → ℝ)
    (ε : Fin n → Bool) (x : Fin n → ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun h : ℝ ↦
      ENNReal.ofReal (jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n))
    (𝓝[>] (0 : ℝ))

/-- Lower Dini-type quadrant derivative of `f` at `x` in quadrant `ε`, taking values in `ℝ≥0∞`. -/
noncomputable def eLowerQuadrantDini (f : (Fin n → ℝ) → ℝ)
    (ε : Fin n → Bool) (x : Fin n → ℝ) : ℝ≥0∞ :=
  Filter.liminf
    (fun h : ℝ ↦
      ENNReal.ofReal (jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n))
    (𝓝[>] (0 : ℝ))

theorem eUpperQuadrantDini_def (f : (Fin n → ℝ) → ℝ)
    (ε : Fin n → Bool) (x : Fin n → ℝ) :
    eUpperQuadrantDini f ε x =
      Filter.limsup
        (fun h : ℝ ↦
          ENNReal.ofReal (jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n))
        (𝓝[>] (0 : ℝ)) := by
  rw [eUpperQuadrantDini]

theorem eLowerQuadrantDini_def (f : (Fin n → ℝ) → ℝ)
    (ε : Fin n → Bool) (x : Fin n → ℝ) :
    eLowerQuadrantDini f ε x =
      Filter.liminf
        (fun h : ℝ ↦
          ENNReal.ofReal (jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n))
        (𝓝[>] (0 : ℝ)) := by
  rw [eLowerQuadrantDini]

/-- The lower Dini quadrant derivative is bounded above by the upper Dini quadrant derivative. -/
theorem eLowerQuadrantDini_le_eUpperQuadrantDini (f : (Fin n → ℝ) → ℝ)
    (ε : Fin n → Bool) (x : Fin n → ℝ) :
    eLowerQuadrantDini f ε x ≤ eUpperQuadrantDini f ε x := by
  rw [eLowerQuadrantDini_def, eUpperQuadrantDini_def]
  exact Filter.liminf_le_limsup

private lemma exists_rat_btwn_ennreal {u v : ℝ≥0∞} (huv : u < v) :
    ∃ s r : ℚ, 0 < s ∧ s < r ∧ u < ENNReal.ofReal (s : ℝ) ∧ ENNReal.ofReal (r : ℝ) < v := by
  have hu_ne : u ≠ ⊤ := huv.ne_top
  let t : ℝ := if v = ⊤ then u.toReal + 1 else v.toReal
  have hut : u.toReal < t := by
    by_cases hv : v = ⊤
    · simp only [t, hv, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one]
    · simp only [t, hv, ↓reduceIte]
      exact (ENNReal.toReal_lt_toReal hu_ne hv).mpr huv
  obtain ⟨s, hus, hst⟩ := exists_rat_btwn hut
  obtain ⟨r, hsr, hrt⟩ := exists_rat_btwn hst
  have hs_pos : 0 < (s : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hus
  have hr_pos : 0 < (r : ℝ) := hs_pos.trans hsr
  refine ⟨s, r, Rat.cast_pos.mp hs_pos, Rat.cast_lt.mp hsr, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal hu_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr hus
  · by_cases hv : v = ⊤
    · simp only [hv, ENNReal.ofReal_lt_top]
    · simp only [t, hv, ↓reduceIte] at hrt
      rw [← ENNReal.ofReal_toReal hv]
      exact (ENNReal.ofReal_lt_ofReal_iff (hr_pos.trans hrt)).mpr hrt

/-- Local equality on a neighborhood preserves `eLowerQuadrantDini` and `eUpperQuadrantDini`. -/
theorem eQuadrantDini_congr_of_eqOn {f g : (Fin n → ℝ) → ℝ}
    {s : Set (Fin n → ℝ)} (hfg : EqOn f g s) {ε : Fin n → Bool} {x : Fin n → ℝ}
    (hx : x ∈ interior s) :
    eLowerQuadrantDini f ε x = eLowerQuadrantDini g ε x ∧
      eUpperQuadrantDini f ε x = eUpperQuadrantDini g ε x := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hfreq : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n) =
        ENNReal.ofReal (jointIncrement g (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n) := by
    filter_upwards [Ioo_mem_nhdsGT hρ] with h hh
    have hsub := (quadrant_Icc_subset_ball x ε hh.1 hh.2).trans hball
    rw [jointIncrement_congr (quadrantLower_le_quadrantUpper x ε hh.1.le) (hfg.mono hsub)]
  simp only [eLowerQuadrantDini_def, eUpperQuadrantDini_def]
  exact ⟨Filter.liminf_congr hfreq, Filter.limsup_congr hfreq⟩

/-- Finite equality of lower and upper `ℝ≥0∞`-valued quadrant Dini derivatives for a jointly
monotone function on a neighborhood yields `HasQuadrantJointDerivAt`. -/
theorem hasQuadrantJointDerivAt_of_eDini_eq {f : (Fin n → ℝ) → ℝ}
    {s : Set (Fin n → ℝ)} (hf : IsJointMonotoneOn f s) {ε : Fin n → Bool} {x : Fin n → ℝ}
    (hx : x ∈ interior s) (heq : eLowerQuadrantDini f ε x = eUpperQuadrantDini f ε x)
    (hlt : eLowerQuadrantDini f ε x < ⊤) :
    HasQuadrantJointDerivAt f ε (eLowerQuadrantDini f ε x).toReal x := by
  rw [hasQuadrantJointDerivAt_iff]
  let d := (eLowerQuadrantDini f ε x).toReal
  have hd_eq : ENNReal.ofReal d = eLowerQuadrantDini f ε x := ENNReal.ofReal_toReal hlt.ne
  have heq' : Filter.liminf (fun h : ℝ ↦
        ENNReal.ofReal (jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n))
        (𝓝[>] (0 : ℝ)) = ENNReal.ofReal d := by
    rw [← eLowerQuadrantDini_def, hd_eq]
  have heq'' : Filter.limsup (fun h : ℝ ↦
        ENNReal.ofReal (jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n))
        (𝓝[>] (0 : ℝ)) = ENNReal.ofReal d := by
    rw [← eUpperQuadrantDini_def, ← heq, hd_eq]
  have htend_enn : Tendsto
      (fun h : ℝ ↦
        ENNReal.ofReal (jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal d)) :=
    tendsto_of_liminf_eq_limsup heq' heq''
  have htend_real : Tendsto
      (fun h : ℝ ↦
        (ENNReal.ofReal
          (jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    have hcont :=
      (ENNReal.continuousAt_toReal (x := ENNReal.ofReal d) ENNReal.ofReal_ne_top).tendsto
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at hcont
    exact hcont.comp htend_enn
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine htend_real.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with h hh
  have hsub := (quadrant_Icc_subset_ball x ε hh.1 hh.2).trans hball
  have hle := quadrantLower_le_quadrantUpper x ε hh.1.le
  have hnn : 0 ≤ jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n :=
    div_nonneg (hf.nonneg (hsub (left_mem_Icc.mpr hle)) (hsub (right_mem_Icc.mpr hle)) hle)
      (pow_pos hh.1 n).le
  exact ENNReal.toReal_ofReal hnn

/-- If `f` has quadrant joint derivative `d` in quadrant `ε` at `x`, then both `ℝ≥0∞`-valued
quadrant Dini derivatives equal `ENNReal.ofReal d`. -/
theorem eQuadrantDini_eq_ofReal_of_hasQuadrantJointDerivAt
    {f : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool} {d : ℝ} {x : Fin n → ℝ}
    (hd : HasQuadrantJointDerivAt f ε d x) :
    eLowerQuadrantDini f ε x = ENNReal.ofReal d ∧
      eUpperQuadrantDini f ε x = ENNReal.ofReal d := by
  rw [hasQuadrantJointDerivAt_iff] at hd
  have htend : Tendsto
      (fun h : ℝ ↦
        ENNReal.ofReal (jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal d)) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hd)
  rw [eLowerQuadrantDini_def, eUpperQuadrantDini_def]
  exact ⟨htend.liminf_eq, htend.limsup_eq⟩

private lemma quadrantCube_cover_measure_lower {S U₂ : Set (Fin n → ℝ)}
    {M₂ : ℕ} {x₂ : Fin M₂ → Fin n → ℝ} {ε₂ : Fin n → Bool} {h₂ : Fin M₂ → ℝ}
    (hh₂_pos : ∀ j, 0 < h₂ j)
    (hQ₂_disj : Pairwise (Disjoint on fun j ↦
      Icc (quadrantLower (x₂ j) ε₂ (h₂ j)) (quadrantUpper (x₂ j) ε₂ (h₂ j))))
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hS_tail : volume (S \ U₂) ≤ ENNReal.ofReal δ)
    (hS₂_tail : volume ((S ∩ U₂) \ ⋃ j : Fin M₂, interior (Icc (quadrantLower (x₂ j) ε₂ (h₂ j))
      (quadrantUpper (x₂ j) ε₂ (h₂ j)))) ≤ ENNReal.ofReal δ) :
    volume.real S - 2 * δ ≤ ∑ j : Fin M₂, h₂ j ^ n := by
  let Q₂ : Fin M₂ → Set (Fin n → ℝ) :=
    fun j ↦ Icc (quadrantLower (x₂ j) ε₂ (h₂ j)) (quadrantUpper (x₂ j) ε₂ (h₂ j))
  have hS_cover :
      S ⊆ (S \ U₂) ∪ ((S ∩ U₂) \ ⋃ j : Fin M₂, interior (Q₂ j)) ∪ ⋃ j : Fin M₂, Q₂ j := by
    intro y hyS
    by_cases hyU : y ∈ U₂
    · by_cases hyQ : y ∈ ⋃ j : Fin M₂, interior (Q₂ j)
      · right
        rcases mem_iUnion.mp hyQ with ⟨j, hj⟩
        exact mem_iUnion.mpr ⟨j, interior_subset hj⟩
      · exact Or.inl (Or.inr ⟨⟨hyS, hyU⟩, hyQ⟩)
    · exact Or.inl (Or.inl ⟨hyS, hyU⟩)
  have hvol_Q₂ : volume (⋃ j : Fin M₂, Q₂ j) = ENNReal.ofReal (∑ j : Fin M₂, h₂ j ^ n) := by
    rw [measure_iUnion hQ₂_disj (fun _ ↦ measurableSet_Icc), tsum_fintype]
    simp_rw [fun j ↦ volume_quadrantCube (x₂ j) ε₂ (hh₂_pos j).le]
    exact (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ pow_nonneg (hh₂_pos j).le n).symm
  have hS_bound : volume S ≤ ENNReal.ofReal (2 * δ + ∑ j : Fin M₂, h₂ j ^ n) := by
    calc
      volume S ≤ volume (S \ U₂) + volume ((S ∩ U₂) \ ⋃ j : Fin M₂, interior (Q₂ j)) +
          volume (⋃ j : Fin M₂, Q₂ j) :=
        (measure_mono hS_cover).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal (∑ j : Fin M₂, h₂ j ^ n) := by
        rw [← hvol_Q₂]
        exact add_le_add (add_le_add hS_tail hS₂_tail) le_rfl
      _ = ENNReal.ofReal (2 * δ + ∑ j : Fin M₂, h₂ j ^ n) := by
        rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le,
          ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun j _ ↦
            pow_nonneg (hh₂_pos j).le n), two_mul]
  have hm_bound : volume.real S ≤ 2 * δ + ∑ j : Fin M₂, h₂ j ^ n := by
    calc
      volume.real S = (volume S).toReal := rfl
      _ ≤ (ENNReal.ofReal (2 * δ + ∑ j : Fin M₂, h₂ j ^ n)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_bound
      _ = 2 * δ + ∑ j : Fin M₂, h₂ j ^ n :=
        ENNReal.toReal_ofReal (add_nonneg (by positivity)
          (Finset.sum_nonneg fun j _ ↦ pow_nonneg (hh₂_pos j).le n))
  linarith

private lemma volume_null_of_eLower_lt_rat_lt_eUpper
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b))
    (ε₁ ε₂ : Fin n → Bool) {s r : ℚ} (hs : 0 < s) (hsr : s < r) :
    volume {x ∈ interior (Icc a b) |
      eLowerQuadrantDini f ε₁ x < ENNReal.ofReal (s : ℝ) ∧
        ENNReal.ofReal (r : ℝ) < eUpperQuadrantDini f ε₂ x} = 0 := by
  classical
  let S := {x ∈ interior (Icc a b) |
    eLowerQuadrantDini f ε₁ x < ENNReal.ofReal (s : ℝ) ∧
      ENNReal.ofReal (r : ℝ) < eUpperQuadrantDini f ε₂ x}
  by_contra hne
  have hIcc_lt : volume (Icc a b) < ⊤ := by
    rw [Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have hS_lt : volume S < ⊤ :=
    (measure_mono (fun _ hx ↦ interior_subset (Set.mem_ofPred_eq.mp hx).1)).trans_lt hIcc_lt
  let m := volume.real S
  have hm_pos : 0 < m := ENNReal.toReal_pos hne hS_lt.ne
  have hs_real : (0 : ℝ) < (s : ℝ) := Rat.cast_pos.mpr hs
  have hsr_real : (s : ℝ) < (r : ℝ) := Rat.cast_lt.mpr hsr
  have hr_real : (0 : ℝ) < (r : ℝ) := hs_real.trans hsr_real
  let δ := ((r : ℝ) - (s : ℝ)) * m / (2 * (2 * (r : ℝ) + (s : ℝ)))
  have hden_pos : 0 < 2 * (2 * (r : ℝ) + (s : ℝ)) := by linarith
  have hδ_pos : 0 < δ := div_pos (mul_pos (sub_pos.mpr hsr_real) hm_pos) hden_pos
  obtain ⟨G₀, hSG₀, hG₀_open, hG₀_lt⟩ :=
    Set.exists_isOpen_lt_of_lt S (volume S + ENNReal.ofReal δ)
      (ENNReal.lt_add_right hS_lt.ne (ENNReal.ofReal_pos.mpr hδ_pos).ne')
  let G := G₀ ∩ interior (Icc a b)
  have hG_open : IsOpen G := hG₀_open.inter isOpen_interior
  have hSG : S ⊆ G := fun x hx ↦ ⟨hSG₀ hx, (Set.mem_ofPred_eq.mp hx).1⟩
  have hG_lt : volume G < volume S + ENNReal.ofReal δ :=
    (measure_mono inter_subset_left).trans_lt hG₀_lt
  have hG_fin : volume G < ⊤ := hG_lt.trans (ENNReal.add_lt_top.mpr ⟨hS_lt, ENNReal.ofReal_lt_top⟩)
  have hG_real : volume.real G ≤ m + δ := by
    calc
      volume.real G ≤ (volume S + ENNReal.ofReal δ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS_lt.ne, ENNReal.ofReal_ne_top⟩) hG_lt.le
      _ = m + δ := by
        rw [ENNReal.toReal_add hS_lt.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ_pos.le]
        rfl
  let P₁ : (Fin n → ℝ) → ℝ → Prop := fun x h ↦
    jointIncrement f (quadrantLower x ε₁ h) (quadrantUpper x ε₁ h) < (s : ℝ) * h ^ n
  have hP₁ : ∀ x ∈ S, ∀ t > 0, ∃ h ∈ Ioo 0 t,
      Icc (quadrantLower x ε₁ h) (quadrantUpper x ε₁ h) ⊆ G ∧ P₁ x h := by
    intro x hx t ht
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hG_open.mem_nhds (hSG hx))
    have hlow : Filter.liminf (fun h : ℝ ↦
        ENNReal.ofReal (jointIncrement f (quadrantLower x ε₁ h) (quadrantUpper x ε₁ h) / h ^ n))
        (𝓝[>] (0 : ℝ)) < ENNReal.ofReal (s : ℝ) := by
      rw [← eLowerQuadrantDini_def]; exact hx.2.1
    have hfreq := Filter.frequently_lt_of_liminf_lt (h := hlow)
    obtain ⟨h, hh_lt, hh_mem⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT (lt_min ht hρ))).exists
    refine ⟨h, ⟨hh_mem.1, hh_mem.2.trans_le (min_le_left _ _)⟩, ?_, ?_⟩
    · exact (quadrant_Icc_subset_ball x ε₁ hh_mem.1
        (hh_mem.2.trans_le (min_le_right _ _))).trans hball
    · have hdiv_lt : jointIncrement f (quadrantLower x ε₁ h) (quadrantUpper x ε₁ h) / h ^ n < s :=
        (ENNReal.ofReal_lt_ofReal_iff hs_real).mp hh_lt
      exact (div_lt_iff₀ (pow_pos hh_mem.1 n)).mp hdiv_lt
  obtain ⟨M₁, x₁, h₁, _, hh₁_pos, hQ₁_sub, hP₁_res, _, hQ₁_sum, hS_tail⟩ :=
    exists_finset_disjoint_quadrantCube_covering hG_fin ε₁ P₁ hP₁ hδ_pos
  let Q₁ : Fin M₁ → Set (Fin n → ℝ) :=
    fun k ↦ Icc (quadrantLower (x₁ k) ε₁ (h₁ k)) (quadrantUpper (x₁ k) ε₁ (h₁ k))
  let U₂ := ⋃ k : Fin M₁, interior (Q₁ k)
  let S₂ := S ∩ U₂
  have hU₂_lt : volume U₂ < ⊤ :=
    (measure_mono (iUnion_subset fun k ↦ interior_subset.trans (hQ₁_sub k))).trans_lt hG_fin
  let P₂ : (Fin n → ℝ) → ℝ → Prop := fun y h ↦
    (r : ℝ) * h ^ n < jointIncrement f (quadrantLower y ε₂ h) (quadrantUpper y ε₂ h) ∧
      ∃ k : Fin M₁, Icc (quadrantLower y ε₂ h) (quadrantUpper y ε₂ h) ⊆ Q₁ k
  have hP₂ : ∀ y ∈ S₂, ∀ t > 0, ∃ h ∈ Ioo 0 t,
      Icc (quadrantLower y ε₂ h) (quadrantUpper y ε₂ h) ⊆ U₂ ∧ P₂ y h := by
    intro y ⟨hyS, hyU⟩ t ht
    obtain ⟨k, hyk⟩ := mem_iUnion.mp hyU
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hyk)
    have hupp : ENNReal.ofReal (r : ℝ) < Filter.limsup (fun h : ℝ ↦
        ENNReal.ofReal (jointIncrement f (quadrantLower y ε₂ h) (quadrantUpper y ε₂ h) / h ^ n))
        (𝓝[>] (0 : ℝ)) := by
      rw [← eUpperQuadrantDini_def]; exact hyS.2.2
    have hfreq := Filter.frequently_lt_of_lt_limsup (h := hupp)
    obtain ⟨h, hh_gt, hh_mem⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT (lt_min ht hρ))).exists
    have hsub_int : Icc (quadrantLower y ε₂ h) (quadrantUpper y ε₂ h) ⊆ interior (Q₁ k) :=
      (quadrant_Icc_subset_ball y ε₂ hh_mem.1 (hh_mem.2.trans_le (min_le_right _ _))).trans hball
    have hdiv_gt :
        (r : ℝ) < jointIncrement f (quadrantLower y ε₂ h) (quadrantUpper y ε₂ h) / h ^ n :=
      lt_of_not_ge fun hle ↦ not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hh_gt
    exact ⟨h, ⟨hh_mem.1, hh_mem.2.trans_le (min_le_left _ _)⟩,
      hsub_int.trans (subset_iUnion (fun k ↦ interior (Q₁ k)) k),
      (lt_div_iff₀ (pow_pos hh_mem.1 n)).mp hdiv_gt, k, hsub_int.trans interior_subset⟩
  obtain ⟨M₂, x₂, h₂, _, hh₂_pos, _, hP₂_res, hQ₂_disj, _, hS₂_tail⟩ :=
    exists_finset_disjoint_quadrantCube_covering hU₂_lt ε₂ P₂ hP₂ hδ_pos
  have hm_le : m - 2 * δ ≤ ∑ j : Fin M₂, h₂ j ^ n :=
    quadrantCube_cover_measure_lower hh₂_pos hQ₂_disj hδ_pos hS_tail hS₂_tail
  let kOf : Fin M₂ → Fin M₁ := fun j ↦ (hP₂_res j).2.choose
  have hsum_cmp :
      ∑ j : Fin M₂, jointIncrement f (quadrantLower (x₂ j) ε₂ (h₂ j))
          (quadrantUpper (x₂ j) ε₂ (h₂ j)) ≤
        ∑ k : Fin M₁, jointIncrement f (quadrantLower (x₁ k) ε₁ (h₁ k))
          (quadrantUpper (x₁ k) ε₁ (h₁ k)) := by
    have hsplit :
        (∑ j : Fin M₂, jointIncrement f (quadrantLower (x₂ j) ε₂ (h₂ j))
            (quadrantUpper (x₂ j) ε₂ (h₂ j))) =
          ∑ k : Fin M₁, ∑ j ∈ Finset.univ.filter (fun j ↦ kOf j = k),
            jointIncrement f (quadrantLower (x₂ j) ε₂ (h₂ j))
              (quadrantUpper (x₂ j) ε₂ (h₂ j)) :=
      (Finset.sum_fiberwise_of_maps_to (fun j _ ↦ Finset.mem_univ (kOf j)) _).symm
    rw [hsplit]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun j : Fin M₂ ↦ kOf j = k))]
    refine hf.sum_box_le_of_pairwiseDisjoint_interior
      (quadrantLower_le_quadrantUpper (x₁ k) ε₁ (hh₁_pos k).le)
      ((hQ₁_sub k).trans (fun _ hy ↦ interior_subset hy.2))
      (fun j ↦ quadrantLower_le_quadrantUpper (x₂ j.1) ε₂ (hh₂_pos j.1).le)
      (fun j ↦ ((hP₂_res j.1).2.choose_spec).trans (by
        have hj : (hP₂_res j.1).2.choose = k := (Finset.mem_filter.mp j.2).2
        rw [hj]))
      (fun j₁ j₂ hne ↦
        (hQ₂_disj (fun h ↦ hne (Subtype.ext h))).mono interior_subset interior_subset)
  have hlow : (r : ℝ) * (m - 2 * δ) ≤
      ∑ j : Fin M₂, jointIncrement f (quadrantLower (x₂ j) ε₂ (h₂ j))
        (quadrantUpper (x₂ j) ε₂ (h₂ j)) :=
    (mul_le_mul_of_nonneg_left hm_le hr_real.le).trans
      ((Finset.mul_sum _ _ _).le.trans (Finset.sum_le_sum fun j _ ↦ (hP₂_res j).1.le))
  have hupp :
      ∑ k : Fin M₁, jointIncrement f (quadrantLower (x₁ k) ε₁ (h₁ k))
          (quadrantUpper (x₁ k) ε₁ (h₁ k)) ≤
        (s : ℝ) * (m + δ) :=
    (Finset.sum_le_sum fun k _ ↦ (hP₁_res k).le).trans
      ((Finset.mul_sum _ _ _).symm.le.trans
        ((mul_le_mul_of_nonneg_left hQ₁_sum hs_real.le).trans
          (mul_le_mul_of_nonneg_left hG_real hs_real.le)))
  have hcomb : (r : ℝ) * (m - 2 * δ) ≤ (s : ℝ) * (m + δ) := hlow.trans (hsum_cmp.trans hupp)
  have hcancel : (2 * (r : ℝ) + (s : ℝ)) * δ = ((r : ℝ) - (s : ℝ)) * m / 2 := by
    dsimp only [δ]
    have hpos : 2 * (r : ℝ) + (s : ℝ) ≠ 0 := by linarith
    field_simp
  linarith [mul_pos (sub_pos.mpr hsr_real) hm_pos]

/-- **Vitali comparison lemma for Dini quadrant derivatives**: for any function `f` that is
jointly monotone increasing on `Icc a b` and any two quadrants `ε₁, ε₂`, the set of interior
points where `eLowerQuadrantDini f ε₁ x < eUpperQuadrantDini f ε₂ x` has Lebesgue measure zero. -/
theorem volume_null_of_eLowerQuadrantDini_lt_eUpperQuadrantDini
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b))
    (ε₁ ε₂ : Fin n → Bool) :
    volume {x ∈ interior (Icc a b) |
      eLowerQuadrantDini f ε₁ x < eUpperQuadrantDini f ε₂ x} = 0 := by
  have hsub : {x ∈ interior (Icc a b) |
      eLowerQuadrantDini f ε₁ x < eUpperQuadrantDini f ε₂ x} ⊆
      ⋃ p : {p : ℚ × ℚ // 0 < p.1 ∧ p.1 < p.2},
        {x ∈ interior (Icc a b) |
          eLowerQuadrantDini f ε₁ x < ENNReal.ofReal (p.1.1 : ℝ) ∧
            ENNReal.ofReal (p.1.2 : ℝ) < eUpperQuadrantDini f ε₂ x} := by
    intro x ⟨hx_int, hlt⟩
    obtain ⟨s, r, hs, hsr, hs_lt, hr_lt⟩ := exists_rat_btwn_ennreal hlt
    exact mem_iUnion.mpr ⟨⟨(s, r), hs, hsr⟩, hx_int, hs_lt, hr_lt⟩
  refine measure_mono_null hsub (measure_iUnion_null fun p ↦ ?_)
  exact volume_null_of_eLower_lt_rat_lt_eUpper hf ε₁ ε₂ p.2.1 p.2.2

/-- Almost everywhere on `Icc a b`, the upper Dini derivative in any quadrant `ε₂` is bounded
above by the lower Dini derivative in any quadrant `ε₁` when `f` is jointly monotone on `Icc a b`.
-/
theorem ae_eUpperQuadrantDini_le_eLowerQuadrantDini
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b))
    (ε₁ ε₂ : Fin n → Bool) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)),
      eUpperQuadrantDini f ε₂ x ≤ eLowerQuadrantDini f ε₁ x := by
  have hnull := volume_null_of_eLowerQuadrantDini_lt_eUpperQuadrantDini hf ε₁ ε₂
  filter_upwards [ae_restrict_interior_Icc a b,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with x hx_int hx_not
  simp only [not_and, not_lt] at hx_not
  exact hx_not hx_int

end DiniDerivatives

end Papers.arxiv_2505_01300
