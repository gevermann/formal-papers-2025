module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "A note on
   limsup sets of annuli", arXiv:2502.09807, https://arxiv.org/abs/2502.09807v1, DOI:
   https://doi.org/10.1112/mtk.70023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.RectangleMassTransference
public import Papers.arxiv_2502_09807.RectanglesMTP

import PaperLib.MeasureTheory.Geometric.MassTransferenceTree
import Papers.arxiv_2502_09807.WangWuSingleRound

/-!
# Full-Measure Wang–Wu Rectangle-to-Rectangle Mass Transference Principle

Formalizes Theorem 3.3 (`\label{MTPRR}`, `main.tex:401-414`) of Mumtaz Hussain and Benjamin Ward,
*A note on limsup sets of annuli* (`arXiv:2502.09807`, *Mathematika*, DOI `10.1112/mtk.70023`) on
general products `(prodSet X, prodMeasure μ)` of bounded locally compact `δ_j`-Ahlfors-regular
probability spaces (`IsAhlforsProbFactor (X j) (μ j) (δ j)`), together with its `[0, 1]^d`
Lebesgue specialization and a counterexample (`not_le_dimH_prodRectPow_limsup_of_kappa_pos`) showing
that the unbound parameter `κ` in `main.tex:408, 490` cannot be positive under the full-measure
hypothesis.

## Main declarations

- `Papers.arxiv_2502_09807.le_dimH_ball_inter_prodSet_prodRectLimsup`,
  `Papers.arxiv_2502_09807.le_dimH_prodSet_inter_prodRectLimsup`
- `Papers.arxiv_2502_09807.le_dimH_ball_inter_prodSet_prodRectPow_limsup`,
  `Papers.arxiv_2502_09807.le_dimH_prodSet_inter_prodRectPow_limsup`,
  `Papers.arxiv_2502_09807.le_dimH_prodRectPow_limsup`
- `Papers.arxiv_2502_09807.le_dimH_ball_inter_rectLimsup_of_volume_Icc_diff_eq_zero`
- `Papers.arxiv_2502_09807.weightedWangWuCandidateKappa`,
  `Papers.arxiv_2502_09807.not_le_dimH_prodRectPow_limsup_of_kappa_pos`

## Source correspondence

- `main.tex` (`arXiv:2502.09807`, Subsection 3.1,
  Theorem `\label{MTPRR}`, lines 401–414):
  `le_dimH_prodRectPow_limsup`, `le_dimH_prodSet_inter_prodRectPow_limsup`,
  `le_dimH_ball_inter_prodSet_prodRectPow_limsup`,
  `le_dimH_ball_inter_prodSet_prodRectLimsup`,
  `le_dimH_ball_inter_rectLimsup_of_volume_Icc_diff_eq_zero`.

## Formalization Notes

- In Theorem `\label{MTPRR}` (`main.tex:408`) and Theorem `\label{shifted mtprr}` (`main.tex:490`),
  an unbound parameter `κ` is retained from Theorem 3.4 of Wang and Wu (*Math. Ann.* 381 (2021));
  under the full-measure hypothesis `μ(limsup R(x_i, r_i^a)) = μ(X)`, Proposition 3.1 of Wang and
  Wu sets `κ = 0` (`weightedWangWuCandidate`). Theorem `not_le_dimH_prodRectPow_limsup_of_kappa_pos`
  proves that for every `κ > 0` the candidate formula fails on `([0, 1], volume.restrict [0, 1])`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09807

/-! ### Theorem 3.3: Full-Measure Wang–Wu MTPRR on General Product Ahlfors Spaces -/

section GeneralWangWuMTP

/-- Product boundedness `Bornology.IsBounded (prodSet X)` for Ahlfors probability factors. -/
lemma isBounded_prodSet_of_factors {n : ℕ} {E : Fin n → Type*}
    [∀ j, PseudoMetricSpace (E j)] [∀ j, MeasurableSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j)) :
    Bornology.IsBounded (prodSet X) :=
  Bornology.isBounded_pi.mpr (Or.inr fun j ↦ (hX j).isBounded)

/-- Local compactness of `prodSet X` around any `z ∈ prodSet X`. -/
lemma exists_isCompact_prodSet_inter_closedBall_of_factors {n : ℕ} {E : Fin n → Type*}
    [∀ j, PseudoMetricSpace (E j)] [∀ j, MeasurableSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {z : ∀ j, E j} (hz : z ∈ prodSet X) :
    ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (prodSet X ∩ Metric.closedBall z ρ) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, one_pos, Set.Subsingleton.isCompact fun a _ b _ ↦ funext fun j ↦ Fin.elim0 j⟩
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    choose ρ_fn hρ_pos hρ_comp using fun j ↦
      (hX j).exists_isCompact_inter_closedBall (mem_prodSet_iff.mp hz j)
    let ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ_fn
    have hρ : 0 < ρ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hρ_pos j
    refine ⟨ρ, hρ, ?_⟩
    have hcb : Metric.closedBall z ρ = Set.univ.pi fun j ↦ Metric.closedBall (z j) ρ := by
      ext y; simp [Metric.mem_closedBall, dist_pi_le_iff hρ.le]
    rw [show prodSet X ∩ Metric.closedBall z ρ =
        Set.univ.pi fun j ↦ X j ∩ Metric.closedBall (z j) ρ by
      rw [prodSet_def, hcb, ← Set.pi_inter_distrib]]
    refine isCompact_univ_pi fun j ↦ ?_
    have hj_eq : X j ∩ Metric.closedBall (z j) ρ =
        (X j ∩ Metric.closedBall (z j) (ρ_fn j)) ∩ Metric.closedBall (z j) ρ := by
      ext w; simp only [mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Metric.closedBall_subset_closedBall
        (Finset.inf'_le ρ_fn (Finset.mem_univ j)) h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hj_eq]; exact (hρ_comp j).inter_right Metric.isClosed_closedBall

private lemma lt_finset_univ_inf' {d : ℕ} (R₀ : Fin d → ℝ≥0∞) {x : ℝ≥0∞} (hx : x < ⊤)
    (h : ∀ j, x < R₀ j) : x < Finset.univ.inf R₀ := by
  have hgen : ∀ s : Finset (Fin d), x < s.inf R₀ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | insert j s _ ih => simp [lt_min_iff, h j, ih]
  exact hgen Finset.univ

private lemma exists_multiRectRounds {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    (hd : 1 ≤ d) {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ c₁ c₂ : Fin d → ℝ}
    {R₀ : Fin d → ℝ≥0∞}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (hreg : ∀ j, MeasureTheory.IsAhlforsRegularUpTo (μ j) (δ j) (c₁ j) (c₂ j) (R₀ j) (X j))
    {r_reg : ℝ} (hr_reg_pos : 0 < r_reg)
    (h10r_reg : ∀ j, ENNReal.ofReal (10 * r_reg) < R₀ j)
    {a t : Fin d → ℝ} (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    (hsum_t : 0 < ∑ j : Fin d, δ j * t j)
    {J : ℕ → Set (∀ j, E j)} (hJ_X : ∀ k, ∀ y ∈ J k, y ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ) (prodSet X \
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j))) Filter.atTop) = 0)
    {c : ∀ j, E j} (hc : c ∈ prodSet X) {r_L : ℝ} (hr_L : 0 < r_L) (hr_L_le : r_L ≤ r_reg)
    (m₀ T : ℕ) :
    ∃ rounds : List (MultiRectRound E),
      rounds.length = T ∧
      (∀ rd ∈ rounds, MultiRectRoundOk hd X δ c₁ c₂ a t r_reg J r c r_L m₀ rd) ∧
      rounds.Pairwise (fun rd₁ rd₂ ↦
        (∀ u ∈ rd₂.rects, ∀ j, (r u.1) ^ a j ≤ rd₁.δ_min / 8) ∧
        (∀ u₁ ∈ rd₁.rects, ∀ u₂ ∈ rd₂.rects,
          Disjoint (closedProdRect u₁.2 (fun j ↦ (r u₁.1) ^ (a j + t j)))
            (closedProdRect u₂.2 (fun j ↦ (r u₂.1) ^ a j)))) := by
  classical
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty a
  let R' : ℕ → Fin d → ℝ := fun k j ↦ (r k) ^ (a j + t j)
  let C₁ : ℝ := ∏ j : Fin d, c₁ j
  let Δ : ℝ := ∑ j : Fin d, δ j
  have hC₁_pos : 0 < C₁ := Finset.prod_pos fun j _ ↦ (hreg j).c₁_pos
  let T_pos : ℕ := max 1 T
  let η_vol : ℝ := (1 / (4 * (T_pos : ℝ))) * (C₁ * (r_L / 4) ^ Δ)
  have hT_posR : (0 : ℝ) < (T_pos : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_vol_pos : 0 < η_vol := by dsimp only [η_vol]; positivity
  have hB₁_lb : ENNReal.ofReal (C₁ * (r_L / 4) ^ Δ) ≤
      (prodMeasure μ) (Metric.ball c (r_L / 2)) := by
    have hr4_lt : ENNReal.ofReal (r_L / 4) < Finset.univ.inf R₀ :=
      lt_finset_univ_inf' R₀ ENNReal.ofReal_lt_top fun j ↦
        (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt (h10r_reg j)
    refine ((isAhlforsRegularUpTo_prodMeasure hreg).le_measure_inter_closedBall hc
      (by positivity) hr4_lt).trans ?_
    exact measure_mono (inter_subset_right.trans
      (Metric.closedBall_subset_ball (by linarith : r_L / 4 < r_L / 2)))
  suffices hbuild : ∀ s : ℕ, s ≤ T →
      ∃ rounds : List (MultiRectRound E),
        rounds.length = s ∧
        (∀ rd ∈ rounds, MultiRectRoundOk hd X δ c₁ c₂ a t r_reg J r c r_L m₀ rd) ∧
        (prodMeasure μ) (⋃ rd ∈ rounds, ⋃ u ∈ rd.rects,
          closedProdRect u.2 (fun j ↦ 2 * R' u.1 j)) ≤
          (rounds.length : ℝ≥0∞) * ENNReal.ofReal η_vol ∧
        rounds.Pairwise (fun rd₁ rd₂ ↦
          (∀ u ∈ rd₂.rects, ∀ j, (r u.1) ^ a j ≤ rd₁.δ_min / 8) ∧
          (∀ u₁ ∈ rd₁.rects, ∀ u₂ ∈ rd₂.rects,
            Disjoint (closedProdRect u₁.2 (fun j ↦ (r u₁.1) ^ (a j + t j)))
              (closedProdRect u₂.2 (fun j ↦ (r u₂.1) ^ a j)))) by
    obtain ⟨rounds, hlen, hprops, _, hpw⟩ := hbuild T le_rfl
    exact ⟨rounds, hlen, hprops, hpw⟩
  intro s hs
  induction s with
  | zero => exact ⟨[], rfl, by simp, by simp, List.Pairwise.nil⟩
  | succ s ih =>
    obtain ⟨prev, hlen, hprops, hvol_prev, hpw⟩ := ih (Nat.le_of_succ_le hs)
    let m_prev : ℕ := prev.foldr (fun rd m ↦ max (rd.k_max + 1) m) m₀
    let η_rad : ℝ := prev.foldr (fun rd η ↦ min (rd.δ_min / 8) η) (r_L / 32)
    have hm_prev_ge : m₀ ≤ m_prev := by
      have hgen : ∀ l : List (MultiRectRound E),
          m₀ ≤ l.foldr (fun rd m ↦ max (rd.k_max + 1) m) m₀ := fun l ↦ by
        induction l with | nil => exact le_rfl | cons _ _ ih => exact ih.trans (le_max_right _ _)
      exact hgen prev
    have hη_rad_pos : 0 < η_rad := by
      have hgen : ∀ l : List (MultiRectRound E), (∀ rd ∈ l, 0 < rd.δ_min) →
          0 < l.foldr (fun rd η ↦ min (rd.δ_min / 8) η) (r_L / 32) := fun l ↦ by
        induction l with
        | nil => intro _; exact div_pos hr_L (by norm_num)
        | cons a _ ih =>
          intro hl; exact lt_min (div_pos (hl a (List.mem_cons_self ..)) (by norm_num))
            (ih fun rd hrd ↦ hl rd (List.mem_cons_of_mem _ hrd))
      exact hgen prev fun rd hrd ↦ (hprops rd hrd).δ_min_pos
    let C_prev : Set (∀ j, E j) :=
      ⋃ rd ∈ prev, ⋃ u ∈ rd.rects, closedProdRect u.2 (fun j ↦ 2 * R' u.1 j)
    have hC_vol : (prodMeasure μ) C_prev ≤
        ENNReal.ofReal (1 / 4) * (prodMeasure μ) (Metric.ball c (r_L / 2)) := by
      have hs_le_T : (s : ℝ) ≤ (T_pos : ℝ) := by
        exact_mod_cast (Nat.le_of_succ_le hs).trans (le_max_right 1 T)
      have hmul_eq : (s : ℝ) * η_vol ≤ (1 / 4 : ℝ) * (C₁ * (r_L / 4) ^ Δ) := by
        calc (s : ℝ) * η_vol ≤ (T_pos : ℝ) * η_vol :=
              mul_le_mul_of_nonneg_right hs_le_T hη_vol_pos.le
          _ = (1 / 4 : ℝ) * (C₁ * (r_L / 4) ^ Δ) := by
              dsimp only [η_vol]; field_simp [hT_posR.ne']
      calc (prodMeasure μ) C_prev
          ≤ (prev.length : ℝ≥0∞) * ENNReal.ofReal η_vol := hvol_prev
        _ = ENNReal.ofReal ((s : ℝ) * η_vol) := by
            rw [hlen, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (C₁ * (r_L / 4) ^ Δ)) :=
            ENNReal.ofReal_le_ofReal hmul_eq
        _ = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (C₁ * (r_L / 4) ^ Δ) :=
            ENNReal.ofReal_mul (by norm_num)
        _ ≤ ENNReal.ofReal (1 / 4) * (prodMeasure μ) (Metric.ball c (r_L / 2)) := by gcongr
    obtain ⟨rd, hrd_ok, hrd_notC, hrd_rad, hrd_vol⟩ := multiRectRound_single_step hd hX hreg
      hr_reg_pos h10r_reg ha ht hsum_t hJ_X hr_pos hr_tend hfull hc hr_L hr_L_le hC_vol
      m_prev hη_rad_pos hη_vol_pos
    have hrd_ok_m₀ : MultiRectRoundOk hd X δ c₁ c₂ a t r_reg J r c r_L m₀ rd :=
      ⟨hrd_ok.rects_ne, hrd_ok.k_max_ge, hrd_ok.δ_min_pos, hrd_ok.δ_min_le,
        fun u hu ↦ ⟨hm_prev_ge.trans (hrd_ok.rects_mem u hu).1, (hrd_ok.rects_mem u hu).2⟩,
        hrd_ok.rects_disj, hrd_ok.sum_lb, hrd_ok.ch_mem, hrd_ok.ch_pw, hrd_ok.ch_bd_s,
        hrd_ok.ch_bd_d⟩
    have hrel_prev : ∀ rd₁ ∈ prev,
        (∀ u ∈ rd.rects, ∀ j, (r u.1) ^ a j ≤ rd₁.δ_min / 8) ∧
        (∀ u₁ ∈ rd₁.rects, ∀ u₂ ∈ rd.rects,
          Disjoint (closedProdRect u₁.2 (fun j ↦ (r u₁.1) ^ (a j + t j)))
            (closedProdRect u₂.2 (fun j ↦ (r u₂.1) ^ a j))) := by
      intro rd₁ hrd₁
      have hδ_le_η : η_rad ≤ rd₁.δ_min / 8 := by
        have hgen : ∀ l : List (MultiRectRound E), rd₁ ∈ l →
            l.foldr (fun r' η ↦ min (r'.δ_min / 8) η) (r_L / 32) ≤ rd₁.δ_min / 8 := fun l ↦ by
          induction l with
          | nil => simp
          | cons _ _ ih =>
            intro hl; rcases List.mem_cons.mp hl with rfl | hlr
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (ih hlr)
        exact hgen prev hrd₁
      have hrad_le_δ : ∀ u ∈ rd.rects, ∀ j, (r u.1) ^ a j ≤ rd₁.δ_min / 8 := fun u hu j ↦ by
        obtain ⟨_, hr0, hr1, _, _, _, _⟩ := hrd_ok.rects_mem u hu
        exact (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le
          (Finset.inf'_le a (Finset.mem_univ j))).trans ((hrd_rad u hu).trans hδ_le_η)
      refine ⟨hrad_le_δ, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
      obtain ⟨_, hr0₁, hr1₁, _, _, _, _⟩ := (hprops rd₁ hrd₁).rects_mem u₁ hu₁
      obtain ⟨p, hp_open, hp_notC⟩ := hrd_notC u₂ hu₂
      have hp_not_2R' : p ∉ closedProdRect u₁.2 (fun j ↦ 2 * R' u₁.1 j) := fun hp2 ↦
        hp_notC (mem_iUnion₂.mpr ⟨rd₁, hrd₁, mem_iUnion₂.mpr ⟨u₁, hu₁, hp2⟩⟩)
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hp_not_2R' (mem_closedProdRect_iff.mpr fun j ↦ ?_)
      have hR₂_le : (r u₂.1) ^ a j ≤ R' u₁.1 j / 8 := by
        have h2 : rd₁.δ_min ≤ R' u₁.1 j :=
          ((hprops rd₁ hrd₁).δ_min_le u₁ hu₁).trans
            (Real.rpow_le_rpow_of_exponent_ge hr0₁ hr1₁.le
              (Finset.le_sup' (fun i ↦ a i + t i) (Finset.mem_univ j)))
        linarith [hrad_le_δ u₂ hu₂ j]
      have htri1 := dist_triangle (p j) (u₂.2 j) (x j)
      rw [dist_comm (u₂.2 j) (x j)] at htri1
      linarith [mem_closedProdRect_iff.mp hx₁ j, mem_closedProdRect_iff.mp hx₂ j,
        mem_prodRect_iff.mp hp_open j, Real.rpow_pos_of_pos hr0₁ (a j + t j),
        dist_triangle (p j) (x j) (u₁.2 j)]
    refine ⟨prev ++ [rd], by simp [hlen], ?_, ?_, ?_⟩
    · intro r' hr'; rcases List.mem_append.mp hr' with hp | hs'
      · exact hprops r' hp
      · rw [List.mem_singleton] at hs'; subst hs'; exact hrd_ok_m₀
    · have hunion_app :
          (⋃ r' ∈ prev ++ [rd], ⋃ u ∈ r'.rects, closedProdRect u.2 (fun j ↦ 2 * R' u.1 j)) =
            C_prev ∪ ⋃ u ∈ rd.rects, closedProdRect u.2 (fun j ↦ 2 * R' u.1 j) := by
        ext x; simp [C_prev]
      rw [hunion_app, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
        add_one_mul]
      exact (measure_union_le _ _).trans (add_le_add hvol_prev hrd_vol)
    · exact List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun rd₁ hrd₁ rd₂ hrd₂ ↦ by
        rw [List.mem_singleton] at hrd₂; subst hrd₂; exact hrel_prev rd₁ hrd₁⟩

private lemma multiRectRounds_sum_le_of_all_le {d : ℕ} {E : Fin d → Type*}
    [∀ j, PseudoMetricSpace (E j)] {hd : 1 ≤ d} {X : ∀ j, Set (E j)}
    {δ c₁ c₂ a t : Fin d → ℝ} {r_reg : ℝ}
    {J : ℕ → Set (∀ j, E j)} {r : ℕ → ℝ} {c : ∀ j, E j} {r_L : ℝ} {m₀ : ℕ}
    {rounds : List (MultiRectRound E)}
    (hprops : ∀ rd ∈ rounds, MultiRectRoundOk hd X δ c₁ c₂ a t r_reg J r c r_L m₀ rd)
    {y : ∀ j, E j} {ρ : ℝ} (hρ : 0 < ρ) (hρ_reg : ρ ≤ r_reg)
    (hR_le : ∀ rd ∈ rounds, ∀ u ∈ rd.rects, ∀ j, (r u.1) ^ a j ≤ ρ)
    {S : List ((∀ j, E j) × ℝ × ℝ)} (hS : S.Sublist (rounds.flatMap (·.children)))
    (hmeet : ∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty)
    (hrad : ∀ b ∈ S, b.2.1 ≤ ρ) :
    (S.map (·.2.2)).sum ≤
      (rounds.length : ℝ) * (roundMeetAllConst δ c₁ c₂ * ρ ^ (∑ j : Fin d, δ j)) := by
  induction rounds generalizing S with
  | nil => rw [List.flatMap_nil, List.sublist_nil] at hS; subst hS; simp
  | cons rd rest ih =>
    rw [List.flatMap_cons] at hS
    obtain ⟨S₁, S₂, rfl, hS₁, hS₂⟩ := List.sublist_append_iff.mp hS
    have hr := hprops rd (List.mem_cons_self ..)
    have h1 := hr.ch_bd_d y ρ S₁ hρ hρ_reg (hR_le rd (List.mem_cons_self ..)) hS₁
      (fun b hb ↦ hmeet b (List.mem_append_left S₂ hb))
      (fun b hb ↦ hrad b (List.mem_append_left S₂ hb))
    have h2 := ih (fun r' hr' ↦ hprops r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' ↦ hR_le r' (List.mem_cons_of_mem _ hr')) hS₂
      (fun b hb ↦ hmeet b (List.mem_append_right S₁ hb))
      (fun b hb ↦ hrad b (List.mem_append_right S₁ hb))
    simp only [List.map_append, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma multiRectRounds_sum_le {d : ℕ} {E : Fin d → Type*}
    [∀ j, PseudoMetricSpace (E j)] {hd : 1 ≤ d} {X : ∀ j, Set (E j)}
    {δ c₁ c₂ a t : Fin d → ℝ} {r_reg : ℝ}
    {J : ℕ → Set (∀ j, E j)} {r : ℕ → ℝ} {c : ∀ j, E j} {r_L : ℝ} {m₀ : ℕ}
    (hM_sub : 0 ≤ roundMeetSubConst δ c₁ c₂) (hM_all : 0 ≤ roundMeetAllConst δ c₁ c₂)
    {rounds : List (MultiRectRound E)}
    (hprops : ∀ rd ∈ rounds, MultiRectRoundOk hd X δ c₁ c₂ a t r_reg J r c r_L m₀ rd)
    (hpw : rounds.Pairwise (fun rd₁ rd₂ ↦
      (∀ u ∈ rd₂.rects, ∀ j, (r u.1) ^ a j ≤ rd₁.δ_min / 8) ∧
      (∀ u₁ ∈ rd₁.rects, ∀ u₂ ∈ rd₂.rects,
        Disjoint (closedProdRect u₁.2 (fun j ↦ (r u₁.1) ^ (a j + t j)))
          (closedProdRect u₂.2 (fun j ↦ (r u₂.1) ^ a j)))))
    {y : ∀ j, E j} {ρ : ℝ} (hρ : 0 < ρ) (hρ_min : ρ < min 1 r_reg)
    {S : List ((∀ j, E j) × ℝ × ℝ)} (hS : S.Sublist (rounds.flatMap (·.children)))
    (hmeet : ∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty)
    (hrad : ∀ b ∈ S, b.2.1 ≤ ρ) :
    (S.map (·.2.2)).sum ≤ roundMeetSubConst δ c₁ c₂ * ρ ^ weightedWangWuDim δ a t +
      (rounds.length : ℝ) * (roundMeetAllConst δ c₁ c₂ * ρ ^ (∑ j : Fin d, δ j)) := by
  have hρ_reg : ρ ≤ r_reg := (hρ_min.trans_le (min_le_right _ _)).le
  induction rounds generalizing S with
  | nil =>
    rw [List.flatMap_nil, List.sublist_nil] at hS; subst hS
    simp only [List.map_nil, List.sum_nil, List.length_nil]; positivity
  | cons rd rest ih =>
    rw [List.flatMap_cons] at hS
    obtain ⟨S₁, S₂, rfl, hS₁, hS₂⟩ := List.sublist_append_iff.mp hS
    rcases eq_or_ne S₁ [] with rfl | hne₁
    · simp only [List.nil_append]
      refine (ih (fun r' hr' ↦ hprops r' (List.mem_cons_of_mem _ hr'))
        (List.pairwise_cons.mp hpw).2 hS₂ hmeet hrad).trans ?_
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_one_mul]
      linarith [mul_nonneg hM_all (Real.rpow_pos_of_pos hρ (∑ j, δ j)).le]
    · obtain ⟨b₁, hb₁⟩ := List.exists_mem_of_ne_nil S₁ hne₁
      have hr := hprops rd (List.mem_cons_self ..)
      have hS₁_le := hr.ch_bd_s y ρ S₁ hρ hρ_min hS₁
        (fun b hb ↦ hmeet b (List.mem_append_left S₂ hb))
        (fun b hb ↦ hrad b (List.mem_append_left S₂ hb))
      have hδ4 : rd.δ_min / 4 ≤ ρ :=
        (hr.ch_mem b₁ (hS₁.subset hb₁)).2.2.1.trans (hrad b₁ (List.mem_append_left S₂ hb₁))
      have hrest_le : ∀ r' ∈ rest, ∀ u ∈ r'.rects, ∀ j, (r u.1) ^ a j ≤ ρ := fun r' hr' u hu j ↦
        ((List.pairwise_cons.mp hpw).1 r' hr').1 u hu j |>.trans (by linarith [hr.δ_min_pos])
      have hS₂_le := multiRectRounds_sum_le_of_all_le
        (fun r' hr' ↦ hprops r' (List.mem_cons_of_mem _ hr'))
        hρ hρ_reg hrest_le hS₂ (fun b hb ↦ hmeet b (List.mem_append_right S₁ hb))
        (fun b hb ↦ hrad b (List.mem_append_right S₁ hb))
      simp only [List.map_append, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_one_mul]
      linarith [mul_nonneg hM_all (Real.rpow_pos_of_pos hρ (∑ j, δ j)).le]

private lemma wangWu_gaugeHausdorffMeasure_pos_of_full_measure {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    (hd1 : 1 ≤ d) {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin d → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {a t : Fin d → ℝ} (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    (hlt : weightedWangWuDim δ a t < ∑ j : Fin d, δ j)
    {J : ℕ → Set (∀ j, E j)} (hJ_X : ∀ k, ∀ y ∈ J k, y ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ) (prodSet X \
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j))) Filter.atTop) = 0)
    {z : ∀ j, E j} (hz : z ∈ prodSet X) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    0 < gaugeHausdorffMeasure (fun x : ℝ ↦ x ^ weightedWangWuDim δ a t)
      (Metric.ball z r₀ ∩ prodSet X ∩
        Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j + t j)))
          Filter.atTop) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  have : ∀ j, SecondCountableTopology (E j) :=
    fun j ↦ UniformSpace.secondCountable_of_separable (E j)
  have hδ : ∀ j, 0 < δ j := fun j ↦ (hX j).δ_pos
  let s : ℝ := weightedWangWuDim δ a t
  let Δ : ℝ := ∑ j : Fin d, δ j
  have hs_pos : 0 < s := (weightedWangWuDim_pos_and_le_sum hd1 hδ ha ht).1
  have hs_le : s ≤ Δ := (weightedWangWuDim_pos_and_le_sum hd1 hδ ha ht).2
  have hsum_t : 0 < ∑ j : Fin d, δ j * t j := by
    by_contra hle; push Not at hle
    refine hlt.ne ((weightedWangWuDim_eq_sum_iff hδ ha ht).mpr fun j ↦ ?_)
    have hjt0 : δ j * t j = 0 := le_antisymm
      ((Finset.single_le_sum (fun i _ ↦ mul_nonneg (hδ i).le (ht i)) (Finset.mem_univ j)).trans hle)
      (mul_nonneg (hδ j).le (ht j))
    exact (mul_eq_zero.mp hjt0).resolve_left (hδ j).ne'
  choose c₁ c₂ R₀ hreg using fun j ↦ (hX j).exists_isAhlforsRegularUpTo
  have hex_rfac : ∀ j : Fin d, ∃ rj : ℝ, 0 < rj ∧ ENNReal.ofReal rj < R₀ j := fun j ↦ by
    obtain ⟨rj, -, hrj0, hrjR⟩ := ENNReal.lt_iff_exists_real_btwn.mp (hreg j).R₀_pos
    exact ⟨rj, ENNReal.ofReal_pos.mp hrj0, hrjR⟩
  choose r_fac hr_fac_pos hr_fac_lt using hex_rfac
  let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty r_fac
  have hr_min_pos : 0 < r_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hr_fac_pos j
  let r_reg : ℝ := min (1 / 2) (r_min / 20)
  have hr_reg_pos : 0 < r_reg := lt_min (by norm_num) (by positivity)
  have hr_reg_half : r_reg ≤ 1 / 2 := min_le_left _ _
  have h10r_reg : ∀ j, ENNReal.ofReal (10 * r_reg) < R₀ j := fun j ↦ by
    have h1 : 10 * r_reg ≤ r_min / 2 := by linarith [min_le_right (1 / 2) (r_min / 20)]
    have h2 : r_min ≤ r_fac j := Finset.inf'_le r_fac (Finset.mem_univ j)
    exact (ENNReal.ofReal_le_ofReal (by linarith [hr_fac_pos j])).trans_lt (hr_fac_lt j)
  obtain ⟨r_comp, hr_comp_pos, hcomp_r⟩ :=
    exists_isCompact_prodSet_inter_closedBall_of_factors hX hz
  let ρ₀ : ℝ := min (min (r₀ / 2) r_comp) r_reg
  have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min (by positivity) hr_comp_pos) hr_reg_pos
  have hρ₀_reg : ρ₀ ≤ r_reg := min_le_right _ _
  have hρ₀_half : ρ₀ ≤ 1 / 2 := hρ₀_reg.trans hr_reg_half
  have hK_comp : IsCompact (prodSet X ∩ Metric.closedBall z ρ₀) := by
    have heq : prodSet X ∩ Metric.closedBall z ρ₀ =
        (prodSet X ∩ Metric.closedBall z r_comp) ∩ Metric.closedBall z ρ₀ := by
      ext w; simp only [mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Metric.closedBall_subset_closedBall
        ((min_le_left _ _).trans (min_le_right _ _)) h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq]; exact hcomp_r.inter_right Metric.isClosed_closedBall
  have hC₁_pos : 0 < ∏ j : Fin d, c₁ j := Finset.prod_pos fun j _ ↦ (hreg j).c₁_pos
  have hC₂_pos : 0 < ∏ j : Fin d, c₂ j := Finset.prod_pos fun j _ ↦ (hreg j).c₂_pos
  let c₀ : ℝ := roundWeightLb δ c₁ c₂
  let M_sub : ℝ := roundMeetSubConst δ c₁ c₂
  let M_all : ℝ := roundMeetAllConst δ c₁ c₂
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; rw [roundWeightLb_def]; positivity
  have hM_sub_pos : 0 < M_sub := by dsimp only [M_sub]; rw [roundMeetSubConst_def]; positivity
  have hM_all_pos : 0 < M_all := by dsimp only [M_all]; rw [roundMeetAllConst_def]; positivity
  let C_ball : ℝ := max 1 (M_sub + (1 + c₀⁻¹) * M_all)
  have hC_ball : 1 ≤ C_ball := le_max_left _ _
  let f : ℝ → ℝ := fun x ↦ x ^ s
  have hf_doub : IsDoublingDimensionFunction f := isDoublingDimensionFunction_rpow hs_pos
  have hf_scale : ∀ x : ℝ, 0 < x → x ≤ 1 → f (4 * x) ≤ 4 ^ s * f x := fun x hx _ ↦ by
    dsimp only [f]; rw [Real.mul_rpow (by positivity) hx.le]
  let E_seq : ℕ → Set (∀ j, E j) := fun n ↦
    ⋃ k ≥ n, ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j + t j))
  have hE_eq : (⋂ n : ℕ, E_seq n) =
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j + t j)))
        Filter.atTop := by
    ext x; simp [E_seq, Filter.limsup_eq_iInf_iSup_of_nat]
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity : 0 < f ρ₀ / (C_ball * 4 ^ s))) ?_
  refine (le_gaugeHausdorffMeasure_of_weightedBallBranching hf_doub (by positivity) hf_scale
    hz hρ₀_pos (hρ₀_half.trans (by norm_num)) hC_ball hK_comp (E_seq := E_seq) ?_).trans
    (measure_mono ?_)
  · intro c r_L w n hc hr_L hr_L_le hw hw_le
    have hr_L_reg : r_L ≤ r_reg := hr_L_le.trans hρ₀_reg
    have hr_L_lt1 : r_L < 1 := (hr_L_le.trans hρ₀_half).trans_lt (by norm_num)
    let T : ℕ := max 1 (Nat.ceil (w / (c₀ * r_L ^ Δ)))
    obtain ⟨rounds, hlen, hprops, hpw⟩ := exists_multiRectRounds hd1 hX hreg hr_reg_pos h10r_reg
      ha ht hsum_t hJ_X hr_pos hr_tend hfull hc hr_L hr_L_reg n T
    let all_ch := rounds.flatMap (·.children)
    have hS_total_ge : w ≤ (all_ch.map (·.2.2)).sum := by
      have hsum_rounds : ∀ rs : List (MultiRectRound E),
          (∀ rd ∈ rs, c₀ * r_L ^ Δ ≤ (rd.children.map (·.2.2)).sum) →
          (rs.length : ℝ) * (c₀ * r_L ^ Δ) ≤ ((rs.flatMap (·.children)).map (·.2.2)).sum := by
        intro rs hrs; induction rs with
        | nil => simp
        | cons rd rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons,
            Nat.cast_add, Nat.cast_one, add_one_mul]
          linarith [hrs rd (List.mem_cons_self ..),
            ih fun r' hr' ↦ hrs r' (List.mem_cons_of_mem _ hr')]
      refine le_trans ?_ (hsum_rounds rounds fun rd hrd ↦ (hprops rd hrd).sum_lb)
      rw [hlen]; exact (div_le_iff₀ (by positivity)).mp
        ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
    have hS_total_pos : 0 < (all_ch.map (·.2.2)).sum := hw.trans_le hS_total_ge
    let α : ℝ := w / (all_ch.map (·.2.2)).sum
    have hα_pos : 0 < α := div_pos hw hS_total_pos
    have hα_le1 : α ≤ 1 := (div_le_one hS_total_pos).mpr hS_total_ge
    let children := all_ch.map fun b ↦ (b.1, b.2.1, α * b.2.2)
    have hne_all : all_ch ≠ [] := fun h0 ↦ by
      have : (all_ch.map (·.2.2)).sum = 0 := by simp [h0]
      linarith
    have hfρ₀_le1 : f ρ₀ ≤ 1 :=
      Real.rpow_le_one hρ₀_pos.le (hρ₀_half.trans (by norm_num)) hs_pos.le
    have h1_inv : 1 ≤ (f ρ₀)⁻¹ := (one_le_inv₀ (Real.rpow_pos_of_pos hρ₀_pos s)).mpr hfρ₀_le1
    refine ⟨children, by simp [children, hne_all], fun b hb ↦ ?_, ?_,
      fun y ρ S hρ hρ_lt hS hS_len hmeet ↦ ?_⟩
    · rcases List.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
      rcases List.mem_flatMap.mp hb₀ with ⟨rd, hrd, hb₀_rd⟩
      have hr := hprops rd hrd
      obtain ⟨hb0_X, hb0_r, _, hb0_r4, hb0_u, hb0_ule, u₀, hu₀, hu₀_sub, -⟩ := hr.ch_mem b₀ hb₀_rd
      obtain ⟨hu₀_m, hu₀_r0, hu₀_r1, _, hu₀_J, _, hu₀_ball⟩ := hr.rects_mem u₀ hu₀
      have hb_in_B : Metric.closedBall b₀.1 b₀.2.1 ⊆ Metric.closedBall c r_L := fun x hx ↦ by
        have hx3 : x ∈ prodRect u₀.2 (fun j ↦ (r u₀.1) ^ (a j + t j)) :=
          hu₀_sub (Metric.closedBall_subset_closedBall (by linarith) hx)
        have hxR : x ∈ closedProdRect u₀.2 (fun j ↦ (r u₀.1) ^ a j) :=
          mem_closedProdRect_iff.mpr fun j ↦ ((mem_prodRect_iff.mp hx3 j).le).trans
            (Real.rpow_le_rpow_of_exponent_ge hu₀_r0 hu₀_r1.le (le_add_of_nonneg_right (ht j)))
        exact Metric.closedBall_subset_closedBall (by linarith) (hu₀_ball hxR)
      refine ⟨hb0_X, hb0_r, hb0_r4, mul_pos hα_pos hb0_u, ?_, hb_in_B,
        fun x hx ↦ mem_iUnion₂.mpr ⟨u₀.1, hu₀_m, mem_iUnion₂.mpr ⟨u₀.2, hu₀_J,
          hu₀_sub (Metric.closedBall_subset_closedBall (by linarith) hx)⟩⟩⟩
      calc α * b₀.2.2 ≤ 1 * b₀.2.2 := mul_le_mul_of_nonneg_right hα_le1 hb0_u.le
        _ = b₀.2.2 := one_mul _
        _ ≤ f b₀.2.1 := hb0_ule
        _ ≤ (f ρ₀)⁻¹ * f b₀.2.1 :=
            le_mul_of_one_le_left (Real.rpow_pos_of_pos hb0_r s).le h1_inv
    · simp only [children, List.map_map, Function.comp_def]
      have hmul : (all_ch.map fun x ↦ α * x.2.2).sum = α * (all_ch.map (·.2.2)).sum := by
        clear hS_total_ge; induction all_ch with | nil => simp | cons x xs ih => simp [ih, mul_add]
      rw [hmul]; exact div_mul_cancel₀ w hS_total_pos.ne'
    · obtain ⟨S₀, hS₀_sub, rfl⟩ := List.sublist_map_iff.mp hS
      have hS₀_len : 2 ≤ S₀.length := by simpa using hS_len
      have hmeet₀ : ∀ b ∈ S₀, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty :=
        fun b hb ↦ hmeet (b.1, b.2.1, α * b.2.2) (List.mem_map.mpr ⟨b, hb, rfl⟩)
      have hall_pw : all_ch.Pairwise (fun b₁ b₂ ↦
            Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1))
              (Metric.closedBall b₂.1 (3 * b₂.2.1))) := by
        dsimp only [all_ch]; rw [List.pairwise_flatMap]
        refine ⟨fun rd hrd ↦ (hprops rd hrd).ch_pw,
          hpw.imp_of_mem fun {rd₁ rd₂} hrd₁ hrd₂ h12 b₁ hb₁ b₂ hb₂ ↦ ?_⟩
        obtain ⟨-, -, -, -, -, -, u₁, hu₁, hsub₁, -⟩ := (hprops rd₁ hrd₁).ch_mem b₁ hb₁
        obtain ⟨-, -, -, -, -, -, u₂, hu₂, hsub₂, -⟩ := (hprops rd₂ hrd₂).ch_mem b₂ hb₂
        obtain ⟨_, hr0₂, hr1₂, _, _, _, _⟩ := (hprops rd₂ hrd₂).rects_mem u₂ hu₂
        exact (h12.2 u₁ hu₁ u₂ hu₂).mono
          (fun x hx ↦ (prodRect_subset_closedProdRect _ _) (hsub₁ hx))
          (fun x hx ↦ mem_closedProdRect_iff.mpr fun j ↦
            ((mem_prodRect_iff.mp (hsub₂ hx) j).le).trans
              (Real.rpow_le_rpow_of_exponent_ge hr0₂ hr1₂.le (le_add_of_nonneg_right (ht j))))
      have hpos₀ : ∀ b ∈ all_ch, 0 < b.2.1 := fun b hb ↦ by
        rcases List.mem_flatMap.mp hb with ⟨rd, hrd, hbrd⟩
        exact ((hprops rd hrd).ch_mem b hbrd).2.1
      have hrad₀ := sublist_rad_le_of_pairwise_three_disjoint hS₀_sub hall_pw hS₀_len hmeet₀ hpos₀
      have hnn₀ : ∀ b ∈ S₀, 0 ≤ b.2.2 := fun b hb ↦ by
        rcases List.mem_flatMap.mp (hS₀_sub.subset hb) with ⟨rd, hrd, hbrd⟩
        exact ((hprops rd hrd).ch_mem b hbrd).2.2.2.2.1.le
      have hρ_lt1 : ρ < 1 := hρ_lt.trans hr_L_lt1
      have hρ_min : ρ < min 1 r_reg := lt_min hρ_lt1 (hρ_lt.trans_le hr_L_reg)
      have hS₀_sum := multiRectRounds_sum_le hM_sub_pos.le hM_all_pos.le hprops hpw hρ hρ_min
        hS₀_sub hmeet₀ hrad₀
      have hscale : ((S₀.map fun b ↦ (b.1, b.2.1, α * b.2.2)).map (·.2.2)).sum ≤
          (S₀.map (·.2.2)).sum := by
        clear hS₀_sub hS₀_len hS₀_sum hS hS_len hmeet hmeet₀ hrad₀
        simp only [List.map_map, Function.comp_def]
        induction S₀ with
        | nil => simp
        | cons b bs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (mul_le_of_le_one_left (hnn₀ b (List.mem_cons_self ..)) hα_le1)
            (ih fun x hx ↦ hnn₀ x (List.mem_cons_of_mem _ hx))
      have hρ_rL_le : (ρ / r_L) ^ Δ ≤ (ρ / r_L) ^ s :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hr_L) ((div_le_one hr_L).mpr hρ_lt.le) hs_le
      have hT_bd : (T : ℝ) ≤ w / (c₀ * r_L ^ Δ) + 1 := by
        dsimp only [T]; rcases le_or_gt (Nat.ceil (w / (c₀ * r_L ^ Δ))) 1 with h1 | h1
        · rw [max_eq_left h1]; norm_num; positivity
        · rw [max_eq_right h1.le]; exact (Nat.ceil_lt_add_one (by positivity)).le
      have hw_ρ : w * (ρ / r_L) ^ Δ ≤ (f ρ₀)⁻¹ * f ρ := by
        calc w * (ρ / r_L) ^ Δ ≤ ((f ρ₀)⁻¹ * f r_L) * (ρ / r_L) ^ s :=
              mul_le_mul hw_le hρ_rL_le (by positivity) (by positivity)
          _ = (f ρ₀)⁻¹ * f ρ := by
              dsimp only [f]; rw [Real.div_rpow hρ.le hr_L.le, mul_assoc,
                mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr_L s).ne']
      have hρΔ_s : ρ ^ Δ ≤ f ρ := Real.rpow_le_rpow_of_exponent_ge hρ hρ_lt1.le hs_le
      have hT_mul : (T : ℝ) * (M_all * ρ ^ Δ) ≤
          (1 + c₀⁻¹) * M_all * ((f ρ₀)⁻¹ * f ρ) := by
        have hw_eq : (w / (c₀ * r_L ^ Δ) + 1) * (M_all * ρ ^ Δ) =
            M_all * (c₀⁻¹ * (w * (ρ / r_L) ^ Δ) + ρ ^ Δ) := by
          rw [Real.div_rpow hρ.le hr_L.le]; simp only [div_eq_mul_inv, mul_inv]; ring
        calc (T : ℝ) * (M_all * ρ ^ Δ)
            ≤ (w / (c₀ * r_L ^ Δ) + 1) * (M_all * ρ ^ Δ) :=
              mul_le_mul_of_nonneg_right hT_bd (by positivity)
          _ = M_all * (c₀⁻¹ * (w * (ρ / r_L) ^ Δ) + ρ ^ Δ) := hw_eq
          _ ≤ M_all * (c₀⁻¹ * ((f ρ₀)⁻¹ * f ρ) + (f ρ₀)⁻¹ * f ρ) := by
              gcongr
              exact hρΔ_s.trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hρ s).le h1_inv)
          _ = (1 + c₀⁻¹) * M_all * ((f ρ₀)⁻¹ * f ρ) := by ring
      have h1_term : M_sub * f ρ ≤ M_sub * ((f ρ₀)⁻¹ * f ρ) :=
        mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (Real.rpow_pos_of_pos hρ s).le h1_inv) hM_sub_pos.le
      have hC_ge : M_sub + (1 + c₀⁻¹) * M_all ≤ C_ball := le_max_right _ _
      have htot : M_sub * f ρ + (T : ℝ) * (M_all * ρ ^ Δ) ≤ (f ρ₀)⁻¹ * C_ball * f ρ := by
        calc M_sub * f ρ + (T : ℝ) * (M_all * ρ ^ Δ)
            ≤ (M_sub + (1 + c₀⁻¹) * M_all) * ((f ρ₀)⁻¹ * f ρ) := by linarith
          _ ≤ C_ball * ((f ρ₀)⁻¹ * f ρ) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
          _ = (f ρ₀)⁻¹ * C_ball * f ρ := by ring
      rw [hlen] at hS₀_sum
      exact hscale.trans (hS₀_sum.trans htot)
  · rw [hE_eq]
    have hρ₀_lt : ρ₀ < r₀ :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₀)
    exact fun x ⟨⟨hxB, hxK⟩, hxW⟩ ↦ ⟨⟨Metric.closedBall_subset_ball hρ₀_lt hxB, hxK⟩, hxW⟩

/-- **Theorem 3.3 (`\label{MTPRR}`, `main.tex:401-414`, local ball + family form)**: on a product
`(prodSet X, prodMeasure μ)` of bounded locally compact `δ_j`-Ahlfors-regular probability spaces, if
`0 < a j`, `0 ≤ t j`, `0 < r k` with `r k → 0`, `J k ⊆ prodSet X`, and the `limsup` of
hyperrectangles `prodRect y (r_k^a)` has full `prodMeasure μ`-measure on `prodSet X`, then for every
ball `Metric.ball z r₀` centered at `z ∈ prodSet X` (`0 < r₀`),
`ENNReal.ofReal (weightedWangWuDim δ a t) ≤ dimH (Metric.ball z r₀ ∩ prodSet X ∩ limsup ...)`. -/
theorem le_dimH_ball_inter_prodSet_prodRectLimsup {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ a t : Fin d → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    {J : ℕ → Set (∀ j, E j)} (hJ_X : ∀ k, ∀ y ∈ J k, y ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ) (prodSet X \
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j))) Filter.atTop) = 0)
    {z : ∀ j, E j} (hz : z ∈ prodSet X) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ENNReal.ofReal (weightedWangWuDim δ a t) ≤
      dimH (Metric.ball z r₀ ∩ prodSet X ∩
        Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j + t j)))
          Filter.atTop) := by
  by_cases hd : d = 0
  · subst hd; rw [weightedWangWuDim_zero_dim]; simp
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  have hδ : ∀ j, 0 < δ j := fun j ↦ (hX j).δ_pos
  let s : ℝ := weightedWangWuDim δ a t
  let Δ : ℝ := ∑ j : Fin d, δ j
  have hs_pos : 0 < s := (weightedWangWuDim_pos_and_le_sum hd1 hδ ha ht).1
  rcases eq_or_lt_of_le (weightedWangWuDim_pos_and_le_sum hd1 hδ ha ht).2 with heq | hlt
  · have hΔ_pos : 0 < Δ := hs_pos.trans_eq heq
    have ht0 : ∀ j, t j = 0 := (weightedWangWuDim_eq_sum_iff hδ ha ht).mp heq
    have h_eq : ∀ k, (⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j + t j))) =
        ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j)) := fun k ↦ by ext w; simp [ht0]
    simp_rw [h_eq]
    choose c₁ c₂ R₀ hreg_fac using fun j ↦ (hX j).exists_isAhlforsRegularUpTo
    have hreg_prod := isAhlforsRegularUpTo_prodMeasure hreg_fac
    obtain ⟨r_b, -, hrb0, hrb_lt⟩ :=
      ENNReal.lt_iff_exists_real_btwn.mp (lt_min (ENNReal.ofReal_pos.mpr hr₀) hreg_prod.R₀_pos)
    have hrb_pos : 0 < r_b := ENNReal.ofReal_pos.mp hrb0
    have hrb_lt_r₀ : r_b < r₀ := (ENNReal.ofReal_lt_ofReal_iff hr₀).mp (lt_min_iff.mp hrb_lt).1
    let W₀ := Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j))) Filter.atTop
    let S₀ := Metric.ball z r₀ ∩ prodSet X
    have hS₀_pos : 0 < (prodMeasure μ) S₀ := by
      refine (ENNReal.ofReal_pos.mpr
        (mul_pos hreg_prod.c₁_pos (Real.rpow_pos_of_pos hrb_pos Δ))).trans_le ?_
      refine (hreg_prod.le_measure_inter_closedBall hz hrb_pos (lt_min_iff.mp hrb_lt).2).trans ?_
      exact measure_mono fun w ⟨hwX, hwB⟩ ↦ ⟨Metric.closedBall_subset_ball hrb_lt_r₀ hwB, hwX⟩
    have hnull : (prodMeasure μ) (S₀ \ W₀) = 0 := by
      refine measure_mono_null ?_ hfull
      exact fun w hw ↦ ⟨hw.1.2, hw.2⟩
    have hSW_pos : 0 < (prodMeasure μ) (S₀ ∩ W₀) := by
      have hsub : S₀ ⊆ (S₀ ∩ W₀) ∪ (S₀ \ W₀) := fun w hw ↦ by
        by_cases hwW : w ∈ W₀ <;> [exact Or.inl ⟨hw, hwW⟩; exact Or.inr ⟨hw, hwW⟩]
      have hadd := hS₀_pos.trans_le ((measure_mono hsub).trans (measure_union_le _ _))
      rwa [hnull, add_zero] at hadd
    have hH_le := hreg_prod.measure_le_hausdorffMeasure (A := S₀ ∩ W₀)
      (inter_subset_left.trans inter_subset_right)
    have hH_ne : μH[Δ] (S₀ ∩ W₀) ≠ 0 := fun h0 ↦ by
      change μH[∑ j, δ j] (S₀ ∩ W₀) = 0 at h0
      rw [h0, mul_zero, nonpos_iff_eq_zero] at hH_le
      exact hSW_pos.ne' hH_le
    let Δ_nn : ℝ≥0 := ⟨Δ, hΔ_pos.le⟩
    rw [show weightedWangWuDim δ a t = Δ from heq,
      show ENNReal.ofReal Δ = (Δ_nn : ℝ≥0∞) by rw [← ENNReal.ofReal_coe_nnreal]; rfl]
    exact le_dimH_of_hausdorffMeasure_ne_zero hH_ne
  · have hgauge_pos := wangWu_gaugeHausdorffMeasure_pos_of_full_measure hd1 hX ha ht hlt hJ_X
      hr_pos hr_tend hfull hz hr₀
    rw [gaugeHausdorffMeasure_rpow hs_pos] at hgauge_pos
    let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
    rw [show ENNReal.ofReal (weightedWangWuDim δ a t) = (s_nn : ℝ≥0∞) from by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl]
    exact le_dimH_of_hausdorffMeasure_ne_zero hgauge_pos.ne'

/-- **Theorem 3.3 (`\label{MTPRR}`, `main.tex:401-414`, global `prodSet X` family form)**: global
counterpart of `le_dimH_ball_inter_prodSet_prodRectLimsup` on `prodSet X`. -/
theorem le_dimH_prodSet_inter_prodRectLimsup {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ a t : Fin d → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    {J : ℕ → Set (∀ j, E j)} (hJ_X : ∀ k, ∀ y ∈ J k, y ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ) (prodSet X \
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j))) Filter.atTop) = 0) :
    ENNReal.ofReal (weightedWangWuDim δ a t) ≤
      dimH (prodSet X ∩
        Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j + t j)))
          Filter.atTop) := by
  let z₀ : ∀ j, E j := fun j ↦ (hX j).nonempty.some
  have hz₀ : z₀ ∈ prodSet X := mem_prodSet_iff.mpr fun j ↦ (hX j).nonempty.some_mem
  obtain ⟨R_bdd, hR_bdd⟩ := (isBounded_prodSet_of_factors hX).subset_ball z₀
  let R : ℝ := max R_bdd 1
  have hsub : prodSet X ⊆ Metric.ball z₀ R :=
    hR_bdd.trans (Metric.ball_subset_ball (le_max_left _ _))
  simpa only [inter_eq_right.mpr hsub] using le_dimH_ball_inter_prodSet_prodRectLimsup hX ha ht
    hJ_X hr_pos hr_tend hfull hz₀ (r₀ := R) (lt_of_lt_of_le one_pos (le_max_right R_bdd 1))

/-- Helper converting the measure-equality form `(prodMeasure μ) W = (prodMeasure μ) (prodSet X)`
(`main.tex:404`) into `(prodMeasure μ) (prodSet X \ W) = 0` for a measurable set `W`. -/
lemma prodMeasure_diff_eq_zero_of_measure_eq_prodSet {d : ℕ} {E : Fin d → Type*}
    [∀ j, PseudoMetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin d → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {W : Set (∀ j, E j)} (hW : MeasurableSet W)
    (hfull : (prodMeasure μ) W = (prodMeasure μ) (prodSet X)) :
    (prodMeasure μ) (prodSet X \ W) = 0 := by
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  have : IsProbabilityMeasure (prodMeasure μ) := isProbabilityMeasure_prodMeasure hX
  have hcompl := prodMeasure_compl_eq_zero hX
  have hinter : (prodMeasure μ) (prodSet X ∩ W) = (prodMeasure μ) W := by
    refine le_antisymm (measure_mono inter_subset_right) ?_
    have hsub : W ⊆ (prodSet X ∩ W) ∪ (prodSet X)ᶜ := fun w hw ↦ by
      by_cases hwX : w ∈ prodSet X <;> [exact Or.inl ⟨hwX, hw⟩; exact Or.inr hwX]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hcompl, add_zero]))
  have hadd := measure_inter_add_sdiff (μ := prodMeasure μ) (s := prodSet X) hW
  rw [hinter, hfull] at hadd
  exact (ENNReal.add_right_inj (measure_ne_top (prodMeasure μ) (prodSet X))).mp
    (by rw [add_zero]; exact hadd)

/-- **Theorem 3.3 (`\label{MTPRR}`, `main.tex:401-414`, local ball sequence form)**: for a sequence
`(x_i)_{i ∈ ℕ}` in `prodSet X` and radii `(r_i)_{i ∈ ℕ}` (`0 < r_i`, `r_i → 0`) with
`(prodMeasure μ) (limsup_i prodRectPow (x i) (r i) a) = (prodMeasure μ) (prodSet X)`, every ball
centered in `prodSet X` intersects `prodSet X ∩ limsup_i prodRectPow (x i) (r i) (a + t)` in
Hausdorff dimension at least `weightedWangWuDim δ a t`. -/
theorem le_dimH_ball_inter_prodSet_prodRectPow_limsup {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ a t : Fin d → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    {x : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ)
      (Filter.limsup (fun i ↦ prodRectPow (x i) (r i) a) Filter.atTop) =
      (prodMeasure μ) (prodSet X))
    {z : ∀ j, E j} (hz : z ∈ prodSet X) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ENNReal.ofReal (weightedWangWuDim δ a t) ≤
      dimH (Metric.ball z r₀ ∩ prodSet X ∩
        Filter.limsup (fun i ↦ prodRectPow (x i) (r i) (a + t)) Filter.atTop) := by
  have : ∀ j, SecondCountableTopology (E j) :=
    fun j ↦ UniformSpace.secondCountable_of_separable (E j)
  have hW_meas : MeasurableSet
      (Filter.limsup (fun i ↦ prodRectPow (x i) (r i) a) Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ (isOpen_prodRect _ _).measurableSet
  have hdiff := prodMeasure_diff_eq_zero_of_measure_eq_prodSet hX hW_meas hfull
  have hJ_eq : ∀ b : Fin d → ℝ,
      (fun k ↦ ⋃ y ∈ ({x k} : Set (∀ j, E j)), prodRect y (fun j ↦ (r k) ^ b j)) =
      fun i ↦ prodRectPow (x i) (r i) b := fun b ↦ by
    ext i w; simp [prodRectPow_def]
  refine (le_dimH_ball_inter_prodSet_prodRectLimsup hX ha ht
    (J := fun k ↦ {x k}) (fun k y hy ↦ hy ▸ hx k) hr_pos hr_tend ?_ hz hr₀).trans_eq ?_
  · rwa [hJ_eq a]
  · exact congrArg (fun f ↦ dimH (Metric.ball z r₀ ∩ prodSet X ∩ Filter.limsup f Filter.atTop))
      (hJ_eq (a + t))

/-- **Theorem 3.3 (`\label{MTPRR}`, `main.tex:401-414`, `prodSet X`-inter sequence form)**:
`ENNReal.ofReal (weightedWangWuDim δ a t) ≤ dimH (prodSet X ∩ limsup_i R(x_i, r_i^{a + t}))`. -/
theorem le_dimH_prodSet_inter_prodRectPow_limsup {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ a t : Fin d → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    {x : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ)
      (Filter.limsup (fun i ↦ prodRectPow (x i) (r i) a) Filter.atTop) =
      (prodMeasure μ) (prodSet X)) :
    ENNReal.ofReal (weightedWangWuDim δ a t) ≤
      dimH (prodSet X ∩
        Filter.limsup (fun i ↦ prodRectPow (x i) (r i) (a + t)) Filter.atTop) := by
  obtain ⟨R_bdd, hR_bdd⟩ := (isBounded_prodSet_of_factors hX).subset_ball (x 0)
  let R : ℝ := max R_bdd 1
  have hsub : prodSet X ⊆ Metric.ball (x 0) R :=
    hR_bdd.trans (Metric.ball_subset_ball (le_max_left _ _))
  simpa only [inter_eq_right.mpr hsub] using le_dimH_ball_inter_prodSet_prodRectPow_limsup hX ha ht
    hx hr_pos hr_tend hfull (hx 0) (r₀ := R) (lt_of_lt_of_le one_pos (le_max_right R_bdd 1))

/-- **Theorem 3.3 (`\label{MTPRR}`, `main.tex:401-414`, global sequence form)**: direct statement of
Theorem 3.3 on general product Ahlfors-regular probability spaces `(prodSet X, prodMeasure μ)`:
`ENNReal.ofReal (weightedWangWuDim δ a t) ≤ dimH (limsup_i prodRectPow (x i) (r i) (a + t))`. -/
theorem le_dimH_prodRectPow_limsup {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ a t : Fin d → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    {x : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ)
      (Filter.limsup (fun i ↦ prodRectPow (x i) (r i) a) Filter.atTop) =
      (prodMeasure μ) (prodSet X)) :
    ENNReal.ofReal (weightedWangWuDim δ a t) ≤
      dimH (Filter.limsup (fun i ↦ prodRectPow (x i) (r i) (a + t)) Filter.atTop) :=
  (le_dimH_prodSet_inter_prodRectPow_limsup hX ha ht hx hr_pos hr_tend hfull).trans
    (dimH_mono inter_subset_right)

/-- **Full-measure Wang--Wu rectangle-to-rectangle mass transference principle on `[0, 1]^d`
(`\label{MTPRR}` specialization)**: corollary of `le_dimH_ball_inter_prodSet_prodRectLimsup`
for `(X_j, μ_j, δ_j) = ([0, 1], volume.restrict [0, 1], 1)`. -/
theorem le_dimH_ball_inter_rectLimsup_of_volume_Icc_diff_eq_zero {d : ℕ}
    {a t : Fin d → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {J : ℕ → Set (Fin d → ℝ)} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : volume (Set.Icc (0 : Fin d → ℝ) 1 \
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i))) Filter.atTop) = 0)
    {x₀ : Fin d → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1) :
    ENNReal.ofReal (wangWuDim a t) ≤ dimH (Metric.ball x₀ r₀ ∩
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i + t i)))
        Filter.atTop) := by
  by_cases hd : d = 0
  · subst hd; rw [wangWuDim_zero_dim]; simp
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  have hx₀_Icc : x₀ ∈ Set.Icc (0 : Fin d → ℝ) 1 := hB_sub (Metric.mem_ball_self hr₀)
  have hx₀_margin : ∀ i : Fin d, 3 * r₀ / 4 ≤ x₀ i ∧ x₀ i + 3 * r₀ / 4 ≤ 1 := fun i ↦ by
    have hlow : Function.update x₀ i (x₀ i - 3 * r₀ / 4) ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
      refine hB_sub (Metric.mem_ball.mpr ((dist_pi_lt_iff hr₀).mpr fun j ↦ ?_))
      by_cases hij : j = i
      · subst hij; simp only [Function.update_self, Real.dist_eq]
        rw [abs_lt]; constructor <;> linarith
      · simpa [Function.update_of_ne hij] using hr₀
    have hhigh : Function.update x₀ i (x₀ i + 3 * r₀ / 4) ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
      refine hB_sub (Metric.mem_ball.mpr ((dist_pi_lt_iff hr₀).mpr fun j ↦ ?_))
      by_cases hij : j = i
      · subst hij; simp only [Function.update_self, Real.dist_eq]
        rw [abs_lt]; constructor <;> linarith
      · simpa [Function.update_of_ne hij] using hr₀
    have h1 := hlow.1 i; have h2 := hhigh.2 i
    simp only [Function.update_self, Pi.zero_apply, Pi.one_apply] at h1 h2
    exact ⟨by linarith, by linarith⟩
  let clamp : (Fin d → ℝ) → (Fin d → ℝ) := fun y i ↦ max 0 (min 1 (y i))
  let J' : ℕ → Set (Fin d → ℝ) := fun k ↦ clamp '' J k
  let X_fac : Fin d → Set ℝ := fun _ ↦ Set.Icc 0 1
  let μ_fac : Fin d → Measure ℝ := fun _ ↦ (volume : Measure ℝ).restrict (Set.Icc 0 1)
  have hclamp_Icc : ∀ y : Fin d → ℝ, clamp y ∈ prodSet X_fac := fun y ↦ by
    rw [prodSet_unitInterval_eq]
    exact ⟨fun i ↦ le_max_left _ _, fun i ↦ max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_dist : ∀ {z y : Fin d → ℝ}, z ∈ Set.Icc (0 : Fin d → ℝ) 1 →
      ∀ i, |z i - clamp y i| ≤ |z i - y i| := fun {z y} hz i ↦ by
    have hz0 : 0 ≤ z i := hz.1 i; have hz1 : z i ≤ 1 := hz.2 i
    dsimp only [clamp]
    rcases le_total 1 (y i) with h1 | h1
    · rw [min_eq_left h1, max_eq_right zero_le_one, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right h1]
      rcases le_total 0 (y i) with h0 | h0
      · rw [max_eq_right h0]
      · rw [max_eq_left h0, sub_zero, abs_of_nonneg hz0, abs_of_nonneg (by linarith)]; linarith
  have hfull_J' : (prodMeasure μ_fac) (prodSet X_fac \
      Filter.limsup (fun k ↦ ⋃ y' ∈ J' k, prodRect y' (fun i ↦ (r k) ^ a i))
        Filter.atTop) = 0 := by
    rw [prodMeasure_unitInterval_eq, prodSet_unitInterval_eq,
      Measure.restrict_apply' measurableSet_Icc]
    refine measure_mono_null ?_ hfull
    intro z hz
    refine ⟨hz.1.1, fun hzW ↦ hz.1.2 ?_⟩
    rw [Filter.mem_limsup_iff_frequently_mem] at hzW ⊢
    refine hzW.mono fun k hk ↦ ?_
    rcases mem_iUnion₂.mp hk with ⟨y, hyJ, hzy⟩
    exact mem_iUnion₂.mpr ⟨clamp y, Set.mem_image_of_mem clamp hyJ,
      mem_prodRect_iff.mpr fun i ↦ (hclamp_dist hz.2 i).trans_lt (hzy i)⟩
  have hsub_ball : Metric.ball x₀ (r₀ / 2) ∩ prodSet X_fac ∩
      Filter.limsup (fun k ↦ ⋃ y' ∈ J' k, prodRect y' (fun i ↦ (r k) ^ (a i + t i))) Filter.atTop ⊆
      Metric.ball x₀ r₀ ∩
        Filter.limsup (fun k ↦ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i + t i)))
          Filter.atTop := by
    let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty a
    have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha i
    have htend_amin : Filter.Tendsto (fun k ↦ (r k) ^ a_min) Filter.atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow ha_min_pos.ne'] using
        ((Real.continuous_rpow_const ha_min_pos.le).tendsto 0).comp hr_tend
    have hev : ∀ᶠ k in Filter.atTop, r k < 1 ∧ (r k) ^ a_min < r₀ / 4 :=
      (hr_tend.eventually (gt_mem_nhds one_pos)).and
        (htend_amin.eventually (gt_mem_nhds (by positivity)))
    intro z ⟨⟨hzB, _⟩, hzW⟩
    refine ⟨Metric.ball_subset_ball (by linarith) hzB, ?_⟩
    rw [Filter.mem_limsup_iff_frequently_mem] at hzW ⊢
    refine (hzW.and_eventually hev).mono fun k ⟨hk, hr1, hrad4⟩ ↦ ?_
    rcases mem_iUnion₂.mp hk with ⟨_, ⟨y, hyJ, rfl⟩, hzy⟩
    have hclamp_eq : clamp y = y := by
      funext i
      have hzi := abs_lt.mp (by
        simpa [Real.dist_eq] using (dist_pi_lt_iff (half_pos hr₀)).mp (Metric.mem_ball.mp hzB) i)
      have hri : (r k) ^ (a i + t i) < r₀ / 4 :=
        (Real.rpow_le_rpow_of_exponent_ge (hr_pos k) hr1.le
          ((Finset.inf'_le a (Finset.mem_univ i)).trans (le_add_of_nonneg_right (ht i)))).trans_lt
          hrad4
      have hcy := abs_lt.mp (by simpa [Real.dist_eq] using mem_prodRect_iff.mp hzy i)
      have hcy_gt : 0 < clamp y i := by linarith [(hx₀_margin i).1]
      have hcy_lt : clamp y i < 1 := by linarith [(hx₀_margin i).2]
      dsimp only [clamp] at hcy_gt hcy_lt ⊢
      have hmin_pos : 0 < min 1 (y i) := by
        by_contra hle; push Not at hle; rw [max_eq_left hle] at hcy_gt; exact lt_irrefl 0 hcy_gt
      rw [max_eq_right hmin_pos.le] at hcy_lt ⊢
      refine min_eq_right ?_
      by_contra hge; push Not at hge; rw [min_eq_left hge.le] at hcy_lt; linarith
    rw [hclamp_eq] at hzy
    exact mem_iUnion₂.mpr ⟨y, hyJ, fun i ↦ by simpa [Real.dist_eq] using mem_prodRect_iff.mp hzy i⟩
  rw [← weightedWangWuDim_one a t]
  exact (le_dimH_ball_inter_prodSet_prodRectLimsup (fun _ ↦ isAhlforsProbFactor_unitInterval)
    ha ht (fun _ _ hy ↦ by rcases hy with ⟨y, _, rfl⟩; exact hclamp_Icc y) hr_pos hr_tend hfull_J'
    (by rwa [prodSet_unitInterval_eq]) (half_pos hr₀)).trans (dimH_mono hsub_ball)

/-! ### Source-Errata Counterexample for Positive `κ` in `main.tex:408, 490` -/

/-- Literal candidate formula written in `main.tex:408, 490` with parameter `κ : ℝ`, coinciding
with `weightedWangWuCandidate` when `κ = 0`. -/
noncomputable def weightedWangWuCandidateKappa {d : ℕ} (κ : ℝ) (δ a t : Fin d → ℝ) (A : ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.filter fun j ↦ A ≤ a j, δ j) +
    (∑ j ∈ (Finset.univ.filter fun j ↦ a j + t j ≤ A) \
      (Finset.univ.filter fun j ↦ A ≤ a j), δ j) +
    (1 - κ) * ((∑ j ∈ Finset.univ \ ((Finset.univ.filter fun j ↦ A ≤ a j) ∪
        ((Finset.univ.filter fun j ↦ a j + t j ≤ A) \
          (Finset.univ.filter fun j ↦ A ≤ a j))), a j * δ j) -
      (∑ j ∈ (Finset.univ.filter fun j ↦ a j + t j ≤ A) \
        (Finset.univ.filter fun j ↦ A ≤ a j), t j * δ j)) / A

/-- At `κ = 0`, `weightedWangWuCandidateKappa` equals `weightedWangWuCandidate`. -/
@[simp]
theorem weightedWangWuCandidateKappa_zero {d : ℕ} (δ a t : Fin d → ℝ) (A : ℝ) :
    weightedWangWuCandidateKappa 0 δ a t A = weightedWangWuCandidate δ a t A := by
  simp [weightedWangWuCandidateKappa, weightedWangWuCandidate_def]

/-- **Counterexample for `κ > 0` in `main.tex:408, 490`**: on `([0, 1], volume.restrict [0, 1], 1)`
with `a = 1`, `t = 1`, for every `κ > 0` there exist centers `x : ℕ → Fin 1 → ℝ` in `prodSet X`
and radii `r : ℕ → ℝ` (`0 < r i`, `r i → 0`) satisfying the full-measure hypothesis
`(prodMeasure μ) (limsup_i prodRectPow (x i) (r i) a) = (prodMeasure μ) (prodSet X)` while
`dimH (limsup_i prodRectPow (x i) (r i) (a + t)) <
  ENNReal.ofReal (weightedWangWuCandidateKappa κ δ a t (a 0 + t 0))`
(where `{a_i + t_i : 1 ≤ i ≤ 1} = {a 0 + t 0}` is a singleton, so the minimum over `A` in
`main.tex:408, 490` equals `(1 + κ) / 2 > 1 / 2 ≥ dimH`). -/
theorem not_le_dimH_prodRectPow_limsup_of_kappa_pos {κ : ℝ} (hκ : 0 < κ) :
    let X : Fin 1 → Set ℝ := fun _ ↦ Set.Icc 0 1
    let μ : Fin 1 → Measure ℝ := fun _ ↦ (volume : Measure ℝ).restrict (Set.Icc 0 1)
    let δ : Fin 1 → ℝ := fun _ ↦ 1
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let t : Fin 1 → ℝ := fun _ ↦ 1
    (∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j)) ∧
    ∃ (x : ℕ → Fin 1 → ℝ) (r : ℕ → ℝ),
      (∀ i, x i ∈ prodSet X) ∧
      (∀ i, 0 < r i) ∧
      Filter.Tendsto r Filter.atTop (𝓝 0) ∧
      (prodMeasure μ) (Filter.limsup (fun i ↦ prodRectPow (x i) (r i) a) Filter.atTop) =
        (prodMeasure μ) (prodSet X) ∧
      dimH (Filter.limsup (fun i ↦ prodRectPow (x i) (r i) (a + t)) Filter.atTop) <
        ENNReal.ofReal (weightedWangWuCandidateKappa κ δ a t (a 0 + t 0)) := by
  intro X μ δ a t
  refine ⟨fun _ ↦ isAhlforsProbFactor_unitInterval, ?_⟩
  let x : ℕ → Fin 1 → ℝ := fun n _ ↦
    (((n + 1) - 2 ^ Nat.log 2 (n + 1) : ℕ) : ℝ) / (2 ^ Nat.log 2 (n + 1) : ℝ)
  let r : ℕ → ℝ := fun n ↦ 2 / (n + 1 : ℝ)
  have hx_mem : ∀ n, x n ∈ prodSet X := fun n ↦ by
    rw [prodSet_unitInterval_eq]
    have hpow_lt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
    have hsub_le : (n + 1) - 2 ^ Nat.log 2 (n + 1) ≤ 2 ^ Nat.log 2 (n + 1) := by
      rw [pow_succ] at hpow_lt; omega
    refine ⟨fun _ ↦ by dsimp only [x]; positivity, fun _ ↦ ?_⟩
    dsimp only [x, Pi.one_apply]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hsub_le)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp only [r]; positivity
  have hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    simpa [r, div_eq_mul_inv, mul_comm] using h
  have hcov_all : prodSet X ⊆
      Filter.limsup (fun n ↦ prodRectPow (x n) (r n) a) Filter.atTop := by
    intro z hz
    obtain ⟨hz0, hz1⟩ := (prodSet_unitInterval_eq 1 ▸ hz : z ∈ Set.Icc (0 : Fin 1 → ℝ) 1)
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    intro N
    let k : ℕ := N + 1
    have hk_pow : k < 2 ^ k := Nat.lt_pow_self (by norm_num)
    have h1_pow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    let P : ℝ := (2 ^ k : ℝ)
    have hP_pos : 0 < P := by positivity
    let j : ℕ := min (2 ^ k - 1) ⌊z 0 * P⌋₊
    let n : ℕ := 2 ^ k + j - 1
    have hj_lt : j < 2 ^ k := lt_of_le_of_lt (min_le_left _ _) (by omega)
    have hn1 : n + 1 = 2 ^ k + j := by omega
    have hlog_k : Nat.log 2 (n + 1) = k :=
      le_antisymm
        (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega)
          (by rw [hn1, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring]; omega)))
        (Nat.le_log_of_pow_le (by norm_num) (by omega))
    have hxn_eq : x n 0 = (j : ℝ) / P := by
      dsimp only [x, P]; rw [hlog_k, show (n + 1) - 2 ^ k = j by omega]
    have hdist_le : |z 0 - (j : ℝ) / P| ≤ 1 / P := by
      have hz0' : 0 ≤ z 0 := hz0 0; have hz1' : z 0 ≤ 1 := hz1 0
      by_cases hfl : ⌊z 0 * P⌋₊ ≤ 2 ^ k - 1
      · have hj_eq : j = ⌊z 0 * P⌋₊ := min_eq_right hfl
        rw [hj_eq]
        have h1 : (⌊z 0 * P⌋₊ : ℝ) / P ≤ z 0 :=
          (div_le_iff₀ hP_pos).mpr (Nat.floor_le (mul_nonneg hz0' hP_pos.le))
        have h2 : z 0 < ((⌊z 0 * P⌋₊ : ℝ) + 1) / P :=
          (lt_div_iff₀ hP_pos).mpr (Nat.lt_floor_add_one _)
        rw [add_div] at h2
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      · push Not at hfl
        have hj_eq : j = 2 ^ k - 1 := min_eq_left hfl.le
        have hfl_ge : 2 ^ k ≤ ⌊z 0 * P⌋₊ := by omega
        have hP_le : P ≤ z 0 * P :=
          (show (2 ^ k : ℝ) ≤ (⌊z 0 * P⌋₊ : ℝ) by exact_mod_cast hfl_ge).trans
            (Nat.floor_le (mul_nonneg hz0' hP_pos.le))
        have hz_eq1 : z 0 = 1 := le_antisymm hz1' ((le_mul_iff_one_le_left hP_pos).mp hP_le)
        have hj_real : (j : ℝ) = P - 1 := by
          dsimp only [P]; rw [hj_eq, Nat.cast_sub h1_pow]; push_cast; rfl
        rw [hz_eq1, hj_real, show 1 - (P - 1) / P = 1 / P by field_simp [hP_pos.ne']; ring,
          abs_of_pos (div_pos one_pos hP_pos)]
    have hN_le_n : N ≤ n := by
      have hN_pow : N + 1 < 2 ^ k := hk_pow
      omega
    refine ⟨n, hN_le_n, mem_prodRectPow_iff.mpr fun idx ↦ ?_⟩
    rw [Subsingleton.elim idx 0, Real.dist_eq, hxn_eq]
    have hlt_r : 1 / P < (r n) ^ (a 0) := by
      dsimp only [r, a]; rw [Real.rpow_one]
      have hn_lt : (n + 1 : ℝ) < 2 * P := by
        dsimp only [P]; exact_mod_cast (show n + 1 < 2 * 2 ^ k by omega)
      calc 1 / P = 2 / (2 * P) := by field_simp [hP_pos.ne']
        _ < 2 / (n + 1 : ℝ) := div_lt_div_of_pos_left two_pos (by positivity) hn_lt
    exact hdist_le.trans_lt hlt_r
  have hfull_eq : (prodMeasure μ)
      (Filter.limsup (fun n ↦ prodRectPow (x n) (r n) a) Filter.atTop) =
      (prodMeasure μ) (prodSet X) := by
    have : ∀ j, IsProbabilityMeasure (μ j) :=
      fun _ ↦ isAhlforsProbFactor_unitInterval.isProbabilityMeasure
    have : IsProbabilityMeasure (prodMeasure μ) :=
      isProbabilityMeasure_prodMeasure fun _ ↦ isAhlforsProbFactor_unitInterval
    have hX1 : (prodMeasure μ) (prodSet X) = 1 := by
      rw [prodMeasure_unitInterval_eq, prodSet_unitInterval_eq,
        Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc_pi]
      simp
    exact le_antisymm ((prob_le_one (μ := prodMeasure μ)).trans_eq hX1.symm)
      (measure_mono hcov_all)
  have hdim_le : dimH (Filter.limsup (fun n ↦ prodRectPow (x n) (r n) (a + t)) Filter.atTop) ≤
      ENNReal.ofReal (1 / 2) := by
    let ω : ℕ → Fin 1 → ℝ := fun m ↦ if m = 0 then 0 else x (m - 1)
    let τ : Fin 1 → ℝ := fun _ ↦ 2
    have hset_eq : Filter.limsup (fun n ↦ prodRectPow (x n) (r n) (a + t)) Filter.atTop =
        {z : Fin 1 → ℝ | ∃ᶠ N in Filter.atTop,
          ∀ i, |z i - ω (N + 1) i| < (2 * (Real.log (N + 1)) ^ 0 / (N + 1 : ℝ)) ^ (τ i)} := by
      ext z; rw [Filter.mem_limsup_iff_frequently_mem, Set.mem_ofPred_eq]
      refine Filter.frequently_congr (Eventually.of_forall fun N ↦ ?_)
      simp [ω, τ, r, a, t, mem_prodRectPow_iff, Real.dist_eq]
      norm_num
    rw [hset_eq]
    refine (MeasureTheory.dimH_rectLimsup_log_div_le_weightedJarnikDim (k := 0) ω
      (fun _ ↦ two_pos) two_pos).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (MeasureTheory.weightedJarnikDim_le_apply τ 0).trans_eq ?_
    have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ τ i < τ 0) = ∅ := by ext i; simp [τ]
    rw [hfilt]; simp [τ]
  have hcand_eq : weightedWangWuCandidateKappa κ δ a t (a 0 + t 0) = (1 + κ) / 2 := by
    dsimp only [weightedWangWuCandidateKappa, δ, a, t]
    have hf1 : (Finset.univ.filter fun j : Fin 1 ↦ (1 : ℝ) + 1 ≤ 1) = ∅ := by
      ext j; simp; norm_num
    have hf2 : (Finset.univ.filter fun j : Fin 1 ↦ (1 : ℝ) + 1 ≤ 1 + 1) = Finset.univ := by
      ext j; simp
    rw [hf1, hf2]; simp; ring
  refine ⟨x, r, hx_mem, hr_pos, hr_tend, hfull_eq, hdim_le.trans_lt ?_⟩
  rw [hcand_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

end GeneralWangWuMTP

end Papers.arxiv_2502_09807
