module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael de la Salle, "Random walk on
   hyperbolic groups and proper powers", arXiv:2508.05438v1, https://arxiv.org/abs/2508.05438v1.
   Original paper copyright (c) 2025 Mikael de la Salle, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Group.CayleyAction
public import Papers.arxiv_2508_05438.HyperbolicFacts
public import Papers.arxiv_2508_05438.WalkProbability

/-!
# Edge-Chain Geodesics and Slim-Triangle Corner Detours

This module provides the piecewise-unit-geodesic curve constructors and thin-triangle corner
approximations used in the proofs of Lemmas 2.2 and 2.3 of `arXiv:2508.05438`:

- `Papers.arxiv_2508_05438.exists_edgeChainCurve`: concatenates unit geodesic segments along a
  unit-step vertex chain $v_0, v_1, \dots, v_m$ in a geodesic space, establishing $1/2$-closeness
  to vertices and local isometry on windows of width $K - 2$ when the chain is $K$-isometric.
- `Papers.arxiv_2508_05438.exists_edgeChain_geodesicSegment` and
  `Papers.arxiv_2508_05438.exists_word_geodesicSegment`: constructs a geodesic segment in the
  unit-edge Cayley graph realization along any minimal-length generator word, with every point
  within distance $1/2$ of a prefix vertex.
- `Papers.arxiv_2508_05438.exists_point_on_geodesic_dist_source_le_of_gromovProduct_gt`:
  thin-triangle corner lemma showing that if $(o, y)_g > r \ge \delta$, then some point on any
  geodesic $[g, y]$ lies at distance $\le d(o, g) - r + 2\delta$ from $o$.

## Source correspondence

- `RW_hyperbolic.tex` (`arXiv:2508.05438`):
  - Geodesic-triangle corner arguments in `\label{lem:single_conjugacy_class}` and
    `\label{lem:power_conjugacy_class}`.
-/

public section

namespace Papers.arxiv_2508_05438

open Metric Set TauCeti

section EdgeChainGeodesics

variable {X : Type*} [PseudoMetricSpace X] [IsGeodesicSpace X]

/-- Concatenate unit geodesic segments along a unit-step vertex sequence $v_0, v_1, \dots, v_m$. -/
theorem exists_edgeChainCurve {v : ℕ → X} {m : ℕ} (hm : 1 ≤ m)
    (hstep : ∀ i < m, dist (v i) (v (i + 1)) = 1) :
    ∃ c : ℝ → X,
      c 0 = v 0 ∧
      c (m : ℝ) = v m ∧
      (∀ i ≤ m, c (i : ℝ) = v i) ∧
      ContinuousOn c (Icc 0 (m : ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) (m : ℝ), ∃ i ≤ m, dist (c t) (v i) ≤ 1 / 2) ∧
      (∀ {K : ℕ}, 2 ≤ K →
        (∀ i ≤ m, ∀ j ≤ m, (i : ℤ) - (j : ℤ) ≤ K → (j : ℤ) - (i : ℤ) ≤ K →
          dist (v i) (v j) = |(i : ℝ) - (j : ℝ)|) →
        ∀ t₁ ∈ Icc (0 : ℝ) (m : ℝ), ∀ t₂ ∈ Icc (0 : ℝ) (m : ℝ),
          |t₁ - t₂| ≤ (K : ℝ) - 2 → dist (c t₁) (c t₂) = |t₁ - t₂|) := by
  have hex_seg : ∀ i : Fin m, ∃ σ : ℝ → X, IsGeodesicSegment σ (v i.1) (v (i.1 + 1)) :=
    fun i ↦ IsGeodesicSpace.exists_isGeodesicSegment (v i.1) (v (i.1 + 1))
  choose σ hσ using hex_seg
  let c : ℝ → X := fun t ↦
    if ht0 : t ≤ 0 then v 0
    else if htm : (m : ℝ) ≤ t then v m
    else
      let i : ℕ := min ⌊t⌋₊ (m - 1)
      have hi : i < m := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hm Nat.zero_lt_one)
      σ ⟨i, hi⟩ (t - (i : ℝ))
  have hc_block : ∀ (i : ℕ) (hi : i < m) {t : ℝ}, (i : ℝ) ≤ t → t ≤ ((i + 1 : ℕ) : ℝ) →
      c t = σ ⟨i, hi⟩ (t - (i : ℝ)) := by
    intro i hi t hlo hhi
    by_cases ht0 : t ≤ 0
    · have hi0 : i = 0 := Nat.cast_nonpos.mp (hlo.trans ht0)
      subst hi0
      have ht_eq : t = 0 := le_antisymm ht0 (by simpa using hlo)
      subst ht_eq
      simp [c, (hσ ⟨0, hi⟩).source]
    · by_cases htm : (m : ℝ) ≤ t
      · have him : i + 1 = m := by
          have : (m : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := htm.trans hhi
          have : m ≤ i + 1 := Nat.cast_le.mp this
          omega
        have ht_eq : t = (m : ℝ) := le_antisymm (hhi.trans (by exact_mod_cast him.le)) htm
        have hsub : t - (i : ℝ) = 1 := by
          rw [ht_eq, ← him]; push_cast; ring
        simp only [c, ht0, htm, ↓reduceDIte]
        rw [hsub, (hσ ⟨i, hi⟩).target, him]
      · simp only [c, ht0, htm, ↓reduceDIte]
        have hfl_ge : i ≤ ⌊t⌋₊ := Nat.le_floor hlo
        by_cases hlt_i1 : t < ((i + 1 : ℕ) : ℝ)
        · have hfl_lt : ⌊t⌋₊ < i + 1 := (Nat.floor_lt (by linarith)).mpr hlt_i1
          have hfl_eq : ⌊t⌋₊ = i := by omega
          have hmin_eq : min ⌊t⌋₊ (m - 1) = i := by rw [hfl_eq]; exact Nat.min_eq_left (by omega)
          have hfin : (⟨min ⌊t⌋₊ (m - 1),
              Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hm Nat.zero_lt_one)⟩ : Fin m) =
              ⟨i, hi⟩ := Fin.ext hmin_eq
          rw [hfin]
          simp_rw [hmin_eq]
        · have ht_eq : t = ((i + 1 : ℕ) : ℝ) := le_antisymm hhi (not_lt.mp hlt_i1)
          have hlt_m : t < (m : ℝ) := lt_of_not_ge htm
          have hi1_lt_m : i + 1 < m := Nat.cast_lt.mp (ht_eq ▸ hlt_m)
          have hfl_eq : ⌊t⌋₊ = i + 1 := by
            rw [ht_eq]
            exact_mod_cast Nat.floor_natCast (i + 1)
          have hmin_eq : min ⌊t⌋₊ (m - 1) = i + 1 := by
            rw [hfl_eq]; exact Nat.min_eq_left (by omega)
          have hfin : (⟨min ⌊t⌋₊ (m - 1),
              Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hm Nat.zero_lt_one)⟩ : Fin m) =
              ⟨i + 1, hi1_lt_m⟩ := Fin.ext hmin_eq
          rw [hfin]
          simp_rw [hmin_eq]
          have hsub0 : t - ((i + 1 : ℕ) : ℝ) = 0 := by rw [ht_eq]; ring
          have hsub1 : t - (i : ℝ) = 1 := by rw [ht_eq]; push_cast; ring
          rw [hsub0, hsub1, (hσ ⟨i + 1, hi1_lt_m⟩).source, (hσ ⟨i, hi⟩).target]
  have hc0 : c 0 = v 0 := by simp [c]
  have hcm : c (m : ℝ) = v m := by
    have hnot : ¬ (m : ℝ) ≤ 0 := not_le.mpr (Nat.cast_pos.mpr hm)
    simp [c, hnot]
  have hcont : ContinuousOn c (Icc 0 (m : ℝ)) := by
    have hblock_cont : ∀ i (hi : i < m), ContinuousOn c (Icc (i : ℝ) ((i + 1 : ℕ) : ℝ)) := by
      intro i hi
      refine ((hσ ⟨i, hi⟩).continuousOn.comp
        (continuous_id.sub continuous_const).continuousOn (fun t ht ↦ ?_)).congr
        fun t ht ↦ hc_block i hi ht.1 ht.2
      simp only [Set.mem_Icc, Pi.sub_apply, id_eq] at ht ⊢
      push_cast at ht
      exact ⟨by linarith, by linarith⟩
    have hprefix : ∀ k ≤ m, ContinuousOn c (Icc 0 (k : ℝ)) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.cast_zero, Icc_self]
        exact continuousOn_singleton c 0
      | succ k ih =>
        intro hk
        have hunion : Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) =
            Icc 0 (k : ℝ) ∪ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
          refine (Icc_union_Icc_eq_Icc (Nat.cast_nonneg k) ?_).symm
          push_cast; linarith
        rw [hunion]
        exact (ih (by omega)).union_of_isClosed (hblock_cont k (by omega))
          isClosed_Icc isClosed_Icc
    exact hprefix m le_rfl
  have hblock_dist : ∀ (i : ℕ) (hi : i < m) {t : ℝ}, (i : ℝ) ≤ t → t ≤ ((i + 1 : ℕ) : ℝ) →
      dist (v i) (c t) = t - (i : ℝ) ∧ dist (c t) (v (i + 1)) = ((i + 1 : ℕ) : ℝ) - t := by
    intro i hi t hlo hhi
    rw [hc_block i hi hlo hhi]
    have hs_mem : t - (i : ℝ) ∈ Icc (0 : ℝ) 1 := by
      push_cast at hhi; exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_⟩
    · rw [(hσ ⟨i, hi⟩).dist_source_apply hs_mem, hstep i hi, mul_one]
    · rw [(hσ ⟨i, hi⟩).dist_apply_target hs_mem, hstep i hi, mul_one]
      push_cast; ring
  have hvertex_near : ∀ t ∈ Icc (0 : ℝ) (m : ℝ), ∃ i ≤ m, dist (c t) (v i) ≤ 1 / 2 := by
    intro t ht
    by_cases htm : t = (m : ℝ)
    · subst htm; exact ⟨m, le_rfl, by rw [hcm, dist_self]; positivity⟩
    · have ht_lt : t < (m : ℝ) := lt_of_le_of_ne ht.2 htm
      set i := ⌊t⌋₊
      have hi : i < m := (Nat.floor_lt ht.1).mpr ht_lt
      have hlo : (i : ℝ) ≤ t := Nat.floor_le ht.1
      have hhi : t ≤ ((i + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one t).le
      obtain ⟨hd1, hd2⟩ := hblock_dist i hi hlo hhi
      rcases le_total (t - (i : ℝ)) (1 / 2) with h1 | h2
      · exact ⟨i, by omega, by rw [dist_comm, hd1]; exact h1⟩
      · refine ⟨i + 1, by omega, ?_⟩
        rw [hd2]; push_cast at hhi ⊢; linarith
  have hci : ∀ i ≤ m, c (i : ℝ) = v i := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact hcm
    · rw [hc_block i hlt le_rfl (by push_cast; linarith), sub_self, (hσ ⟨i, hlt⟩).source]
  refine ⟨c, hc0, hcm, hci, hcont, hvertex_near, ?_⟩
  intro K hK hviso t₁ ht₁ t₂ ht₂ hdiff
  wlog hle12 : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm, abs_sub_comm]
    exact this t₂ ht₂ t₁ ht₁ (by rwa [abs_sub_comm]) (le_of_not_ge hle12)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle12)] at hdiff ⊢
  by_cases heq12 : t₁ = t₂
  · subst heq12; simp
  have hlt12 : t₁ < t₂ := lt_of_le_of_ne hle12 heq12
  by_cases hsame : ∃ (i : ℕ) (hi : i < m), (i : ℝ) ≤ t₁ ∧ t₂ ≤ ((i + 1 : ℕ) : ℝ)
  · obtain ⟨i, hi, hlo1, hhi2⟩ := hsame
    rw [hc_block i hi hlo1 (hle12.trans hhi2), hc_block i hi (hlo1.trans hle12) hhi2]
    have hs1 : t₁ - (i : ℝ) ∈ Icc (0 : ℝ) 1 := by
      push_cast at hhi2; exact ⟨by linarith, by linarith⟩
    have hs2 : t₂ - (i : ℝ) ∈ Icc (0 : ℝ) 1 := by
      push_cast at hhi2; exact ⟨by linarith, by linarith⟩
    rw [(hσ ⟨i, hi⟩).dist_eq _ hs1 _ hs2, hstep i hi, mul_one,
      show t₁ - (i : ℝ) - (t₂ - (i : ℝ)) = -(t₂ - t₁) by ring, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr hle12)]
  · push Not at hsame
    set i₁ := ⌊t₁⌋₊
    have hi₁ : i₁ < m := (Nat.floor_lt ht₁.1).mpr (hlt12.trans_le ht₂.2)
    have hlo1 : (i₁ : ℝ) ≤ t₁ := Nat.floor_le ht₁.1
    have hhi1 : t₁ ≤ ((i₁ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one t₁).le
    have ht₂_gt : ((i₁ + 1 : ℕ) : ℝ) < t₂ := hsame i₁ hi₁ hlo1
    set i₂ := ⌈t₂⌉₊
    have hi₂_le : i₂ ≤ m := Nat.ceil_le.mpr ht₂.2
    have hhi2 : t₂ ≤ (i₂ : ℝ) := Nat.le_ceil t₂
    have hlo2 : ((i₂ - 1 : ℕ) : ℝ) ≤ t₂ := by
      have hi₂_pos : 1 ≤ i₂ := by
        have : (0 : ℝ) < (i₂ : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) (ht₂_gt.trans_le hhi2)
        exact Nat.cast_pos.mp this
      have hi₂_eq : (i₂ : ℝ) = ((i₂ - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : i₂ = (i₂ - 1) + 1)
      have hlt_ceil : ((i₂ - 1 : ℕ) : ℝ) < t₂ := by
        have := Nat.ceil_lt_add_one ht₂.1
        linarith
      exact hlt_ceil.le
    have hi₁_lt_i₂ : i₁ + 1 ≤ i₂ - 1 := by
      have h1 : ((i₁ + 1 : ℕ) : ℝ) < (i₂ : ℝ) := ht₂_gt.trans_le hhi2
      have h2 : i₁ + 1 < i₂ := Nat.cast_lt.mp h1
      omega
    have hi₂_sub_i₁ : (i₂ : ℤ) - (i₁ : ℤ) ≤ K := by
      have hreal : (i₂ : ℝ) - (i₁ : ℝ) < (K : ℝ) := by
        have hc1 : (i₂ : ℝ) < t₂ + 1 := Nat.ceil_lt_add_one ht₂.1
        have hf1 : t₁ < (i₁ : ℝ) + 1 := Nat.lt_floor_add_one t₁
        linarith
      have hcast : ((i₂ - i₁ : ℕ) : ℝ) < (K : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        exact hreal
      have : i₂ - i₁ < K := Nat.cast_lt.mp hcast
      omega
    have h_i2 : (i₂ - 1) + 1 = i₂ := by omega
    obtain ⟨_, hd1_right⟩ := hblock_dist i₁ hi₁ hlo1 hhi1
    obtain ⟨hd2_left, _⟩ := hblock_dist (i₂ - 1) (by omega) hlo2 (by rw [h_i2]; exact hhi2)
    have hd_mid : dist (v (i₁ + 1)) (v (i₂ - 1)) = ((i₂ - 1 : ℕ) : ℝ) - ((i₁ + 1 : ℕ) : ℝ) := by
      have h1 := hviso (i₁ + 1) (by omega) (i₂ - 1) (by omega) (by omega) (by omega)
      rw [h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi₁_lt_i₂))]
    have hupper : dist (c t₁) (c t₂) ≤ t₂ - t₁ := by
      have htri := dist_triangle4 (c t₁) (v (i₁ + 1)) (v (i₂ - 1)) (c t₂)
      linarith
    obtain ⟨hd1_left, _⟩ := hblock_dist i₁ hi₁ hlo1 hhi1
    obtain ⟨_, hd2_right⟩ := hblock_dist (i₂ - 1) (by omega) hlo2 (by rw [h_i2]; exact hhi2)
    simp only [h_i2] at hd2_right
    have hd_outer : dist (v i₁) (v i₂) = (i₂ : ℝ) - (i₁ : ℝ) := by
      have h1 := hviso i₁ (by omega) i₂ hi₂_le (by omega) hi₂_sub_i₁
      rw [h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega : i₁ ≤ i₂)))]
    have hlower : t₂ - t₁ ≤ dist (c t₁) (c t₂) := by
      have htri := dist_triangle4 (v i₁) (c t₁) (c t₂) (v i₂)
      linarith
    linarith

/-- Any unit-step chain $v_0, \dots, v_m$ with $d(v_0, v_m) = m$ induces a geodesic segment from
$v_0$ to $v_m$ whose points all lie within distance $1/2$ of some $v_i$. -/
theorem exists_edgeChain_geodesicSegment {v : ℕ → X} {m : ℕ} (hm : 1 ≤ m)
    (hstep : ∀ i < m, dist (v i) (v (i + 1)) = 1) (hend : dist (v 0) (v m) = (m : ℝ)) :
    ∃ γ : ℝ → X, IsGeodesicSegment γ (v 0) (v m) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ i ≤ m, dist (γ s) (v i) ≤ 1 / 2 := by
  obtain ⟨c, hc0, hcm, _, _, hnear, hdist⟩ := exists_edgeChainCurve hm hstep
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hviso : ∀ i ≤ m, ∀ j ≤ m, (i : ℤ) - (j : ℤ) ≤ ((m + 2 : ℕ) : ℤ) →
      (j : ℤ) - (i : ℤ) ≤ ((m + 2 : ℕ) : ℤ) → dist (v i) (v j) = |(i : ℝ) - (j : ℝ)| := by
    have hchain_le : ∀ a b : ℕ, a ≤ b → b ≤ m → dist (v a) (v b) ≤ ((b - a : ℕ) : ℝ) := by
      intro a b hab hbm
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction r with
      | zero => simp
      | succ r ih =>
        have h1 := dist_triangle (v a) (v (a + r)) (v (a + r + 1))
        have h2 := ih (Nat.le_add_right a r) (by omega)
        have h3 := hstep (a + r) (by omega)
        have hsub1 : ((a + r - a : ℕ) : ℝ) = (r : ℝ) := by
          have : a + r - a = r := by omega
          rw [this]
        have hsub2 : ((a + (r + 1) - a : ℕ) : ℝ) = (r : ℝ) + 1 := by
          have : a + (r + 1) - a = r + 1 := by omega
          rw [this]; push_cast; ring
        rw [hsub1] at h2; rw [hsub2]
        rw [show a + r + 1 = a + (r + 1) by omega] at h1 h3
        linarith
    intro i hi j hj _ _
    wlog hij : i ≤ j generalizing i j
    · rw [dist_comm, abs_sub_comm]
      exact this j hj i hi (by omega) (by omega) (le_of_not_ge hij)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))]
    have h0i := hchain_le 0 i (Nat.zero_le i) hi
    have hij' := hchain_le i j hij hj
    have hjm := hchain_le j m hj le_rfl
    have htri := dist_triangle4 (v 0) (v i) (v j) (v m)
    rw [Nat.sub_zero] at h0i
    rw [Nat.cast_sub hij] at hij'
    rw [Nat.cast_sub hj] at hjm
    linarith
  let γ : ℝ → X := fun s ↦ c (s * (m : ℝ))
  have hγ : IsGeodesicSegment γ (v 0) (v m) := by
    refine isGeodesicSegment_of_dist_le (by simp [γ, hc0]) (by simp [γ, hcm]) fun s hs t ht hst ↦ ?_
    dsimp only [γ]
    have hsm : s * (m : ℝ) ∈ Icc (0 : ℝ) (m : ℝ) :=
      ⟨mul_nonneg hs.1 hm_pos.le, by nlinarith [hs.2]⟩
    have htm : t * (m : ℝ) ∈ Icc (0 : ℝ) (m : ℝ) :=
      ⟨mul_nonneg ht.1 hm_pos.le, by nlinarith [ht.2]⟩
    have hdiff : |s * (m : ℝ) - t * (m : ℝ)| ≤ ((m + 2 : ℕ) : ℝ) - 2 := by
      rw [← sub_mul, abs_mul, abs_of_pos hm_pos, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      push_cast
      nlinarith [hs.1, ht.2]
    rw [hdist (Nat.le_add_left 2 m) hviso _ hsm _ htm hdiff, ← sub_mul, abs_mul,
      abs_of_pos hm_pos, hend, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  refine ⟨γ, hγ, fun s hs ↦ ?_⟩
  exact hnear (s * (m : ℝ)) ⟨mul_nonneg hs.1 hm_pos.le, by nlinarith [hs.2]⟩

/-- Thin-triangle corner detour bound: if $(o, y)_g > r \ge \delta$, then any geodesic segment
$[g, y]$ contains a point within distance $d(o, g) - r + 2\delta$ of $o$. -/
theorem exists_point_on_geodesic_dist_source_le_of_gromovProduct_gt
    {δ : ℝ} (hδ : IsHyperbolicConst X δ) {o g y : X} {r_thresh : ℝ}
    (hr : δ ≤ r_thresh) (hgp : r_thresh < gromovProduct g o y)
    {γgy : ℝ → X} (hγgy : IsGeodesicSegment γgy g y) :
    ∃ s ∈ Icc (0 : ℝ) 1, dist o (γgy s) ≤ dist o g - r_thresh + 2 * δ := by
  obtain ⟨γog, hγog⟩ := IsGeodesicSpace.exists_isGeodesicSegment o g
  obtain ⟨γoy, hγoy⟩ := IsGeodesicSpace.exists_isGeodesicSegment o y
  have hdg_gt : r_thresh < dist g o := hgp.trans_le (gromovProduct_le_dist_left _ _ _)
  have hdg_pos : 0 < dist g o := by linarith [hδ.nonneg]
  have hd_pos : 0 < dist o g := by rwa [dist_comm]
  let t₀ : ℝ := 1 - (r_thresh - δ) / dist o g
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 := by
    dsimp [t₀]
    have hle : r_thresh - δ ≤ dist o g := by rw [dist_comm]; linarith [hδ.nonneg]
    refine ⟨sub_nonneg.mpr ((div_le_one hd_pos).mpr hle),
      sub_le_self _ (div_nonneg (by linarith) hd_pos.le)⟩
  let p : X := γog t₀
  have hp_g : dist p g = r_thresh - δ := by
    dsimp [p, t₀]
    rw [hγog.dist_apply_target ht₀_mem, sub_sub_cancel, div_mul_cancel₀ _ hd_pos.ne']
  have hp_o : dist o p = dist o g - (r_thresh - δ) := by
    have hsum : dist o p + dist p g = dist o g := by
      rw [hγog.dist_source_apply ht₀_mem, hγog.dist_apply_target ht₀_mem]; ring
    linarith
  have htri := hδ.isRipsHyperbolic.2 o g y γog γgy γoy hγog hγgy hγoy
  obtain ⟨q, hq_oy | hq_gy, hpq⟩ := htri.2.1 t₀ ht₀_mem
  · obtain ⟨s, hs, rfl⟩ := hq_oy
    have hgp_ge : r_thresh < dist g (γoy s) :=
      hgp.trans_le ((hδ.geodesic_dist_bounds o y g γoy hγoy).1 s hs)
    exfalso
    linarith [dist_triangle g p (γoy s), dist_comm p g]
  · obtain ⟨s, hs, rfl⟩ := hq_gy
    refine ⟨s, hs, ?_⟩
    linarith [dist_triangle o p (γgy s)]

end EdgeChainGeodesics

section WordGeodesic

variable {G : Type*} [Group G]

/-- Construct a geodesic segment in the unit-edge Cayley graph from `g` to `g * h` along a
minimal-length generator word for `h`, with every point within distance `1/2` of a prefix vertex. -/
theorem exists_word_geodesicSegment {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    (g : G) {m : ℕ} (hm : 1 ≤ m) (l : Fin m → S)
    (hl_len : Group.cayleyWordLength S (finWordProd (fun j ↦ (l j).1)) = m) :
    ∃ γ : ℝ → (SimpleGraph.mulCayley S).toUnitMetricGraph.Point,
      IsGeodesicSegment γ (.vertex g) (.vertex (g * finWordProd (fun j ↦ (l j).1))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ i : Fin (m + 1),
        dist (γ s)
          (.vertex (g * finWordProd (fun j : Fin i.1 ↦ (l ⟨j.1, by omega⟩).1))) ≤ 1 / 2 := by
  let v : ℕ → (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := fun i ↦
    .vertex (g * if hi : i ≤ m then finWordProd (fun j : Fin i ↦ (l ⟨j.1, by omega⟩).1)
      else finWordProd (fun j ↦ (l j).1))
  have hv0 : v 0 = .vertex g := by simp [v]
  have hvm : v m = .vertex (g * finWordProd (fun j ↦ (l j).1)) := by
    simp only [v, le_rfl, ↓reduceDIte]
  have hstep_le : ∀ i < m, dist (v i) (v (i + 1)) ≤ 1 := by
    intro i hi
    dsimp only [v]
    simp only [show i ≤ m by omega, show i + 1 ≤ m by omega, ↓reduceDIte]
    rw [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex, hS.dist_mulCayley_eq_cayleyWordDist,
      Group.cayleyWordDist_mul_left, Group.cayleyWordDist_def]
    have hsucc := finWordProd_succ (fun j : Fin (i + 1) ↦ (l ⟨j.1, by omega⟩).1)
    simp only [Fin.val_castSucc, Fin.val_last] at hsucc
    rw [hsucc, inv_mul_cancel_left]
    have hmem1 : (l ⟨i, hi⟩).1 ∈ Group.cayleyBall S 1 := by
      rw [Group.cayleyBall_one]; exact (l ⟨i, hi⟩).2
    exact_mod_cast Group.cayleyWordLength_le_of_mem hmem1
  have hend : dist (v 0) (v m) = (m : ℝ) := by
    rw [hv0, hvm, SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
      hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_def,
      show g⁻¹ * (g * finWordProd (fun j ↦ (l j).1)) = finWordProd (fun j ↦ (l j).1) by group,
      hl_len]
  have hstep : ∀ i < m, dist (v i) (v (i + 1)) = 1 := by
    have hsum_le : ∀ r ≤ m, dist (v 0) (v r) ≤ (r : ℝ) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have h1 := dist_triangle (v 0) (v r) (v (r + 1))
        have h2 := ih (by omega)
        have h3 := hstep_le r (by omega)
        push_cast; linarith
    have hsuf_le : ∀ d r : ℕ, r + d = m → dist (v r) (v m) ≤ (d : ℝ) := by
      intro d
      induction d with
      | zero =>
        intro r hdr
        have hrm : r = m := by omega
        subst hrm; simp
      | succ d ih =>
        intro r hdr
        have h1 := dist_triangle (v r) (v (r + 1)) (v m)
        have h2 := ih (r + 1) (by omega)
        have h3 := hstep_le r (by omega)
        push_cast; linarith
    intro i hi
    have h0i := hsum_le i (by omega)
    have him := hsuf_le (m - (i + 1)) (i + 1) (by omega)
    rw [Nat.cast_sub (by omega)] at him
    push_cast at him
    have htri := dist_triangle4 (v 0) (v i) (v (i + 1)) (v m)
    linarith [hstep_le i hi]
  obtain ⟨γ, hγ, hnear⟩ := exists_edgeChain_geodesicSegment hm hstep hend
  rw [hv0, hvm] at hγ
  refine ⟨γ, hγ, fun s hs ↦ ?_⟩
  obtain ⟨i, hi_le, hd⟩ := hnear s hs
  refine ⟨⟨i, Nat.lt_succ_of_le hi_le⟩, ?_⟩
  have hvi : v i = .vertex (g * finWordProd (fun j : Fin i ↦ (l ⟨j.1, by omega⟩).1)) := by
    simp [v, hi_le]
  rwa [hvi] at hd

end WordGeodesic

end Papers.arxiv_2508_05438
