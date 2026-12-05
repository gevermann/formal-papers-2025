module
/- Source paper attribution (adapted work):
   Title: "On the weak uniform Diophantine exponent of a real number"
     (Russian original: "О слабой равномерной диофантовой экспоненте вещественного числа")
   Author: Oleg N. German (О. Н. Герман)
   Copyright © 2025 Oleg N. German
   Source: https://arxiv.org/abs/2507.03554 (arXiv:2507.03554v1, submitted 2025-07-04)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (see CC BY 4.0, Section 5).
   Adaptation notice: Adapted into an AI-generated Lean 4 formalization from the source preprint;
     no endorsement by the original author or licensor is implied. -/

public import Papers.arxiv_2507_03554.Counterexamples
public import Papers.arxiv_2507_03554.PlanarBridges

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Successive Hyperbolic Minima (`arXiv:2507.03554v1`, §5.1)

This module formalizes Section 5.1 of `arXiv:2507.03554v1` (`weak_exp_real_number.tex:L476-555`):

- Existence of an infinite sequence $(\mathbf{z}_k)_{k \ge 1}$ of successive hyperbolic minima
  (`exists_isSuccessiveHyperbolicMinimaSeq`) whenever $\Pi(\mathbf{z}) > 0$ on
  $\Lambda \setminus \{\mathbf{0}\}$ and $\inf_{\mathbf{z} \in \Lambda \setminus \{\mathbf{0}\}}
  \Pi(\mathbf{z}) = 0$.
- **Equation (9)** (`\label{eq:hat_hat_omega_in_terms_of_hyperbolic_minima}`,
  `weak_exp_real_number.tex:L553`) and **Equation (8)** (`weak_exp_real_number.tex:L550`)
  expressing $\hat{\hat\omega}(\Lambda)$ and $\omega(\Lambda)$ via $(\mathbf{z}_k)_{k \ge 1}$.
-/

@[expose] public section

namespace Papers.arxiv_2507_03554

open Filter Topology

/-! ### Finite-set minimization and discrete lattice finiteness helpers -/

private theorem finset_exists_min {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t hat ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨b, hb, hmin⟩ := ih ht
      rcases le_total (f a) (f b) with hab | hba
      · refine ⟨a, Finset.mem_cons_self a t, fun y hy ↦ ?_⟩
        rcases Finset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans hab (hmin y hyt)
      · refine ⟨b, Finset.mem_cons_of_mem hb, fun y hy ↦ ?_⟩
        rcases Finset.mem_cons.mp hy with rfl | hyt
        · exact hba
        · exact hmin y hyt
    · have ht_emp : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      refine ⟨a, Finset.mem_cons_self a t, fun y hy ↦ ?_⟩
      rcases Finset.mem_cons.mp hy with rfl | hyt
      · exact le_rfl
      · rw [ht_emp] at hyt
        exact absurd hyt (Finset.notMem_empty y)

/-- Lexicographic minimization on a nonempty finite set: minimizes `f` first and breaks ties by
minimizing `g`. -/
private theorem finset_exists_lex_min {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f g : α → ℝ) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y ∧ (f y ≤ f x → g x ≤ g y) := by
  classical
  obtain ⟨x₀, hx₀, hfx₀⟩ := finset_exists_min s hs f
  let t : Finset α := s.filter fun y ↦ f y ≤ f x₀
  have ht : t.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, le_rfl⟩⟩
  obtain ⟨x, hx_t, hgx⟩ := finset_exists_min t ht g
  obtain ⟨hx_s, hfx_le⟩ := Finset.mem_filter.mp hx_t
  have hfx_eq : f x = f x₀ := le_antisymm hfx_le (hfx₀ x hx_s)
  refine ⟨x, hx_s, fun y hy ↦ ⟨hfx_eq ▸ hfx₀ y hy, fun hfy ↦ ?_⟩⟩
  exact hgx y (Finset.mem_filter.mpr ⟨hy, hfx_eq ▸ hfy⟩)

theorem lattice_closedBall_finite {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ]
    (R : ℝ) : (Metric.closedBall (0 : Fin d → ℝ) R ∩ (Λ : Set (Fin d → ℝ))).Finite := by
  change (Metric.closedBall (0 : Fin d → ℝ) R ∩ (Λ.toAddSubgroup : Set (Fin d → ℝ))).Finite
  have _ : DiscreteTopology Λ.toAddSubgroup := (inferInstance : DiscreteTopology Λ)
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    Metric.isBounded_closedBall AddSubgroup.isClosed_of_discreteTopology

/-! ### Section 5.1: Successive hyperbolic minima and Equations (8)–(9) -/

theorem IsSuccessiveHyperbolicMinimaSeq.strictMono_norm {d : ℕ}
    {Λ : Submodule ℤ (Fin d → ℝ)} {z : ℕ → Fin d → ℝ}
    (hz : IsSuccessiveHyperbolicMinimaSeq Λ z) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    ‖z j‖ < ‖z k‖ := by
  obtain ⟨d₀, rfl⟩ : ∃ d₀ : ℕ, k = j + d₀ + 1 := ⟨k - j - 1, by omega⟩
  induction d₀ with
  | zero => simpa using hz.2.1 j hj
  | succ m ih =>
    have hstep : ‖z (j + m + 1)‖ < ‖z (j + (m + 1) + 1)‖ := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz.2.1 (j + m + 1) (by omega)
    exact lt_trans (ih (by omega)) hstep

theorem IsSuccessiveHyperbolicMinimaSeq.antitone_geomMeanAbs {d : ℕ}
    {Λ : Submodule ℤ (Fin d → ℝ)} {z : ℕ → Fin d → ℝ}
    (hz : IsSuccessiveHyperbolicMinimaSeq Λ z) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    geomMeanAbs (z k) ≤ geomMeanAbs (z j) := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact le_rfl
  · have hnorm : ‖z j‖ ≤ ‖z k‖ := (hz.strictMono_norm hj hlt).le
    have hhyp_k : IsHyperbolicMinimum Λ (z k) := (hz.1 k (by omega)).2
    have hzj_mem : z j ∈ Λ := (hz.1 j hj).2.1
    have hzj_ne : z j ≠ 0 := (hz.1 j hj).1
    by_contra! hgt
    exact hhyp_k.2 ⟨z j, hzj_mem, hzj_ne, hnorm, hgt⟩

theorem IsSuccessiveHyperbolicMinimaSeq.geomMeanAbs_le_of_norm_lt {d : ℕ}
    {Λ : Submodule ℤ (Fin d → ℝ)} {z : ℕ → Fin d → ℝ}
    (hz : IsSuccessiveHyperbolicMinimaSeq Λ z) {k : ℕ} (hk : 1 ≤ k)
    {w : Fin d → ℝ} (hwΛ : w ∈ Λ) (hw0 : w ≠ 0) (hwn : ‖w‖ < ‖z (k + 1)‖) :
    geomMeanAbs (z k) ≤ geomMeanAbs w := by
  by_contra! hlt
  have hmem : w ∈ succHyperbolicRegion (z k) (z (k + 1)) ∩ (Λ : Set (Fin d → ℝ)) :=
    ⟨⟨hwn, hlt⟩, hwΛ⟩
  rw [hz.2.2.2 k hk, Set.mem_singleton_iff] at hmem
  exact hw0 hmem

theorem IsSuccessiveHyperbolicMinimaSeq.tendsto_norm_atTop {d : ℕ}
    {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ] {z : ℕ → Fin d → ℝ}
    (hz : IsSuccessiveHyperbolicMinimaSeq Λ z) :
    Tendsto (fun k : ℕ ↦ ‖z k‖) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro R
  have hfin := lattice_closedBall_finite Λ R
  -- Map m : ℕ ↦ z (m + 1) is injective because ‖z (m + 1)‖ is strictly increasing.
  have hinj : Function.Injective (fun m : ℕ ↦ z (m + 1)) := by
    intro m₁ m₂ heq
    dsimp only at heq
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have := hz.strictMono_norm (by omega : 1 ≤ m₁ + 1) (by omega : m₁ + 1 < m₂ + 1)
      rw [heq] at this; exact absurd this (lt_irrefl _)
    · rfl
    · have := hz.strictMono_norm (by omega : 1 ≤ m₂ + 1) (by omega : m₂ + 1 < m₁ + 1)
      rw [heq] at this; exact absurd this (lt_irrefl _)
  have hpre_fin : ((fun m : ℕ ↦ z (m + 1)) ⁻¹'
      (Metric.closedBall (0 : Fin d → ℝ) R ∩ (Λ : Set (Fin d → ℝ)))).Finite :=
    hfin.preimage hinj.injOn
  obtain ⟨M, hM⟩ := hpre_fin.bddAbove
  refine ⟨M + 2, fun k hk ↦ ?_⟩
  have hm_gt : M < k - 1 := by omega
  have hnot_mem : k - 1 ∉ (fun m : ℕ ↦ z (m + 1)) ⁻¹'
      (Metric.closedBall (0 : Fin d → ℝ) R ∩ (Λ : Set (Fin d → ℝ))) :=
    fun hmem ↦ not_le_of_gt hm_gt (hM hmem)
  have hk_eq : k - 1 + 1 = k := by omega
  simp only [Set.mem_preimage, hk_eq, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
    SetLike.mem_coe] at hnot_mem
  have hz_mem : z k ∈ Λ := (hz.1 k (by omega)).2.1
  by_contra! hlt_R
  exact hnot_mem ⟨hlt_R.le, hz_mem⟩

/-- Section 5.1 (`weak_exp_real_number.tex:L479-548`): if $\Lambda \subset \mathbb{R}^d$ is
discrete, contains a nonzero vector, and $\Pi(\mathbf{z})$ takes arbitrarily small positive values
on $\Lambda \setminus \{\mathbf{0}\}$ without vanishing there, then $\Lambda$ admits an infinite
sequence $(\mathbf{z}_k)_{k \ge 1}$ of successive hyperbolic minima. -/
theorem exists_isSuccessiveHyperbolicMinimaSeq {d : ℕ}
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ]
    (hne : ∃ w ∈ Λ, w ≠ 0)
    (hpos : ∀ w ∈ Λ, w ≠ 0 → 0 < geomMeanAbs w)
    (hsmall : ∀ ε > (0 : ℝ), ∃ w ∈ Λ, w ≠ 0 ∧ geomMeanAbs w < ε) :
    ∃ z : ℕ → Fin d → ℝ, IsSuccessiveHyperbolicMinimaSeq Λ z := by
  classical
  -- Helper 1: given any w₀ ∈ Λ \ {0}, minimizing Π first and ‖·‖ second on ‖w‖ ≤ ‖w₀‖ yields a
  -- hyperbolic minimum v* with ‖v*‖ ≤ ‖w₀‖ and Π(v*) ≤ Π(w₀).
  have h_min_pi : ∀ w₀ ∈ Λ, w₀ ≠ 0 →
      ∃ v ∈ Λ, v ≠ 0 ∧ IsHyperbolicMinimum Λ v ∧ ‖v‖ ≤ ‖w₀‖ ∧ geomMeanAbs v ≤ geomMeanAbs w₀ := by
    intro w₀ hw₀Λ hw₀0
    have hfin : ({ w : Fin d → ℝ | w ∈ Λ ∧ w ≠ 0 ∧ ‖w‖ ≤ ‖w₀‖ }).Finite := by
      refine (lattice_closedBall_finite Λ ‖w₀‖).subset ?_
      rintro w ⟨hwΛ, -, hwn⟩
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hwn, hwΛ⟩
    have hne_s : hfin.toFinset.Nonempty :=
      ⟨w₀, hfin.mem_toFinset.mpr ⟨hw₀Λ, hw₀0, le_rfl⟩⟩
    obtain ⟨v, hv_in, hv_min⟩ := finset_exists_lex_min hfin.toFinset hne_s geomMeanAbs norm
    obtain ⟨hvΛ, hv0, hvn⟩ := hfin.mem_toFinset.mp hv_in
    have hv_w₀ := hv_min w₀ (hfin.mem_toFinset.mpr ⟨hw₀Λ, hw₀0, le_rfl⟩)
    refine ⟨v, hvΛ, hv0, ⟨hvΛ, ?_⟩, hvn, hv_w₀.1⟩
    rintro ⟨u, huΛ, hu0, hun, hupi⟩
    have hu_in : u ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr ⟨huΛ, hu0, le_trans hun hvn⟩
    linarith [(hv_min u hu_in).1]
  -- Helper 2: choose z₁ minimizing ‖·‖ first and Π second on Λ \ {0}.
  have h_first : ∃ z₁ ∈ Λ, z₁ ≠ 0 ∧ IsHyperbolicMinimum Λ z₁ ∧ ∀ w ∈ Λ, w ≠ 0 → ‖z₁‖ ≤ ‖w‖ := by
    obtain ⟨w₀, hw₀Λ, hw₀0⟩ := hne
    have hfin : ({ w : Fin d → ℝ | w ∈ Λ ∧ w ≠ 0 ∧ ‖w‖ ≤ ‖w₀‖ }).Finite := by
      refine (lattice_closedBall_finite Λ ‖w₀‖).subset ?_
      rintro w ⟨hwΛ, -, hwn⟩
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hwn, hwΛ⟩
    have hne_s : hfin.toFinset.Nonempty :=
      ⟨w₀, hfin.mem_toFinset.mpr ⟨hw₀Λ, hw₀0, le_rfl⟩⟩
    obtain ⟨z₁, hz₁_in, hz₁_min⟩ := finset_exists_lex_min hfin.toFinset hne_s norm geomMeanAbs
    obtain ⟨hz₁Λ, hz₁0, hz₁n⟩ := hfin.mem_toFinset.mp hz₁_in
    have hmin_all : ∀ w ∈ Λ, w ≠ 0 → ‖z₁‖ ≤ ‖w‖ := by
      intro w hwΛ hw0
      by_cases hle : ‖w‖ ≤ ‖w₀‖
      · exact (hz₁_min w (hfin.mem_toFinset.mpr ⟨hwΛ, hw0, hle⟩)).1
      · exact le_trans hz₁n (le_of_lt (lt_of_not_ge hle))
    refine ⟨z₁, hz₁Λ, hz₁0, ⟨hz₁Λ, ?_⟩, hmin_all⟩
    rintro ⟨u, huΛ, hu0, hun, hupi⟩
    have hu_in : u ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr ⟨huΛ, hu0, le_trans hun hz₁n⟩
    have hge := (hz₁_min u hu_in).2 hun
    linarith
  -- Helper 3: given zk, choose the next hyperbolic minimum zk1 with minimal ‖zk1‖ > ‖zk‖.
  have h_step : ∀ zk ∈ Λ, zk ≠ 0 → IsHyperbolicMinimum Λ zk →
      ∃ zk1 ∈ Λ, zk1 ≠ 0 ∧ IsHyperbolicMinimum Λ zk1 ∧ ‖zk‖ < ‖zk1‖ ∧
        succHyperbolicRegion zk zk1 ∩ (Λ : Set (Fin d → ℝ)) = {0} := by
    intro zk hzkΛ hzk0 hzk_hyp
    obtain ⟨u₀, hu₀Λ, hu₀0, hu₀_pi⟩ := hsmall (geomMeanAbs zk) (hpos zk hzkΛ hzk0)
    obtain ⟨v₀, hv₀Λ, hv₀0, hv₀_hyp, -, hv₀_pi⟩ := h_min_pi u₀ hu₀Λ hu₀0
    have hv₀_gt : ‖zk‖ < ‖v₀‖ := by
      by_contra! hle
      exact hzk_hyp.2 ⟨v₀, hv₀Λ, hv₀0, hle, lt_of_le_of_lt hv₀_pi hu₀_pi⟩
    have hfin : ({ w : Fin d → ℝ |
        w ∈ Λ ∧ w ≠ 0 ∧ IsHyperbolicMinimum Λ w ∧ ‖zk‖ < ‖w‖ ∧ ‖w‖ ≤ ‖v₀‖ }).Finite := by
      refine (lattice_closedBall_finite Λ ‖v₀‖).subset ?_
      rintro w ⟨hwΛ, -, -, -, hwn⟩
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hwn, hwΛ⟩
    have hne_s : hfin.toFinset.Nonempty :=
      ⟨v₀, hfin.mem_toFinset.mpr ⟨hv₀Λ, hv₀0, hv₀_hyp, hv₀_gt, le_rfl⟩⟩
    obtain ⟨zk1, hzk1_in, hzk1_min⟩ := finset_exists_lex_min hfin.toFinset hne_s norm geomMeanAbs
    obtain ⟨hzk1Λ, hzk10, hzk1_hyp, hzk1_gt, hzk1_le⟩ := hfin.mem_toFinset.mp hzk1_in
    refine ⟨zk1, hzk1Λ, hzk10, hzk1_hyp, hzk1_gt, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, mem_succHyperbolicRegion_iff, SetLike.mem_coe,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hwn, hwpi⟩, hwΛ⟩
      by_contra hw0
      obtain ⟨v, hvΛ, hv0, hv_hyp, hvn_w, hvpi_w⟩ := h_min_pi w hwΛ hw0
      have hv_pi_lt : geomMeanAbs v < geomMeanAbs zk := lt_of_le_of_lt hvpi_w hwpi
      have hv_gt_zk : ‖zk‖ < ‖v‖ := by
        by_contra! hle
        exact hzk_hyp.2 ⟨v, hvΛ, hv0, hle, hv_pi_lt⟩
      have hv_lt_zk1 : ‖v‖ < ‖zk1‖ := lt_of_le_of_lt hvn_w hwn
      have hv_in : v ∈ hfin.toFinset :=
        hfin.mem_toFinset.mpr ⟨hvΛ, hv0, hv_hyp, hv_gt_zk, le_trans hv_lt_zk1.le hzk1_le⟩
      linarith [(hzk1_min v hv_in).1]
    · rintro rfl
      have hzk1_pos : 0 < ‖zk1‖ := norm_pos_iff.mpr hzk10
      have hzk_pi_pos : 0 < geomMeanAbs zk := hpos zk hzkΛ hzk0
      have h0_pi : geomMeanAbs (0 : Fin d → ℝ) = 0 := by
        have hd_pos : 0 < d := by
          by_contra hd0
          have hd_eq : d = 0 := by omega
          subst hd_eq
          exact hzk0 (Subsingleton.elim zk 0)
        let _ : NeZero d := ⟨hd_pos.ne'⟩
        exact geomMeanAbs_zero
      exact ⟨⟨by simpa using hzk1_pos, by rwa [h0_pi]⟩, Λ.zero_mem⟩
  -- Build the 1-indexed sequence inductively on the hyperbolic-minima subtype.
  let Sub := { w : Fin d → ℝ // w ∈ Λ ∧ w ≠ 0 ∧ IsHyperbolicMinimum Λ w }
  obtain ⟨z₁, hz₁Λ, hz₁0, hz₁_hyp, hz₁_min⟩ := h_first
  let s₁ : Sub := ⟨z₁, hz₁Λ, hz₁0, hz₁_hyp⟩
  let nextFn : Sub → Sub := fun s ↦
    let h := h_step s.1 s.2.1 s.2.2.1 s.2.2.2
    ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1,
      (Classical.choose_spec h).2.2.1⟩
  let seq : ℕ → Sub := fun m ↦ Nat.iterate nextFn m s₁
  let z : ℕ → Fin d → ℝ := fun k ↦ if k = 0 then 0 else (seq (k - 1)).1
  have hz_succ : ∀ m : ℕ, z (m + 1) = (seq m).1 := fun m ↦ by simp [z]
  have hseq_step : ∀ m : ℕ, seq (m + 1) = nextFn (seq m) := fun m ↦
    Function.iterate_succ_apply' nextFn m s₁
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hz_succ]
    exact ⟨(seq m).2.2.1, (seq m).2.2.2⟩
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hz_succ, hz_succ, hseq_step]
    exact (Classical.choose_spec
      (h_step (seq m).1 (seq m).2.1 (seq m).2.2.1 (seq m).2.2.2)).2.2.2.1
  · intro w hwΛ hw0
    simpa [z, seq, s₁] using hz₁_min w hwΛ hw0
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hz_succ, hz_succ, hseq_step]
    exact (Classical.choose_spec
      (h_step (seq m).1 (seq m).2.1 (seq m).2.2.1 (seq m).2.2.2)).2.2.2.2

/-- **Equation (9)** (`\label{eq:hat_hat_omega_in_terms_of_hyperbolic_minima}`,
`weak_exp_real_number.tex:L553`): for any full-rank discrete $\mathbb{Z}$-lattice $\Lambda \subset
\mathbb{R}^d$ ($d \ge 1$) on which $\Pi(\mathbf{z})$ takes arbitrarily small values without
vanishing on $\Lambda \setminus \{\mathbf{0}\}$, and any sequence $(\mathbf{z}_k)_{k \ge 1}$ of
successive hyperbolic minima of $\Lambda$,
$\hat{\hat\omega}(\Lambda) = \sup\{\gamma \in \mathbb{R} \mid \exists K \ge 1,\ \forall k \ge K,\
\Pi(\mathbf{z}_k) \le |\mathbf{z}_{k+1}|^{-\gamma}\}$. -/
theorem weakUniformLatticeExponent_eq_sSup_successiveHyperbolicMinima {d : ℕ} [NeZero d]
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {z : ℕ → Fin d → ℝ} (hz : IsSuccessiveHyperbolicMinimaSeq Λ z)
    (hsmall : ∀ ε > (0 : ℝ), ∃ w ∈ Λ, w ≠ 0 ∧ geomMeanAbs w < ε) :
    weakUniformLatticeExponent Λ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
        ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, geomMeanAbs (z k) ≤ ‖z (k + 1)‖ ^ (-γ) }) := by
  have h0_lat : (0 : EReal) ≤ weakUniformLatticeExponent Λ :=
    zero_le_weakUniformLatticeExponent Λ
  -- First show γ = 0 belongs to the RHS set because Π(z k) < 1 eventually.
  have h0_rhs_mem : (0 : ℝ) ∈ { γ : ℝ |
      ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, geomMeanAbs (z k) ≤ ‖z (k + 1)‖ ^ (-γ) } := by
    obtain ⟨w₀, hw₀Λ, hw₀0, hw₀_lt1⟩ := hsmall 1 zero_lt_one
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((hz.tendsto_norm_atTop).eventually (eventually_gt_atTop ‖w₀‖))
    let K₁ := max K 1
    have hlt_norm : ‖w₀‖ < ‖z (K₁ + 1)‖ := hK (K₁ + 1) (by omega)
    have hpi_K₁ : geomMeanAbs (z K₁) ≤ geomMeanAbs w₀ :=
      hz.geomMeanAbs_le_of_norm_lt (le_max_right K 1) hw₀Λ hw₀0 hlt_norm
    refine ⟨K₁, le_max_right K 1, fun k hk ↦ ?_⟩
    rw [neg_zero, Real.rpow_zero]
    exact le_trans (hz.antitone_geomMeanAbs (le_max_right K 1) hk) (le_trans hpi_K₁ hw₀_lt1.le)
  rw [weakUniformLatticeExponent_eq_pointwise]
  apply le_antisymm
  · refine erealSup_le fun γ hγ ↦ ?_
    by_cases hγ0 : γ ≤ 0
    · exact le_trans (EReal.coe_le_coe_iff.mpr hγ0) (le_erealSup_of_mem h0_rhs_mem)
    · have hγ0' : 0 < γ := lt_of_not_ge hγ0
      apply le_erealSup_of_mem
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hγ
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
        ((hz.tendsto_norm_atTop).eventually (eventually_gt_atTop (max T₀ 1)))
      let K := max K₀ 1
      refine ⟨K, le_max_right K₀ 1, fun k hk ↦ ?_⟩
      have hzk_gt : max T₀ 1 < ‖z k‖ := hK₀ k (le_trans (le_max_left K₀ 1) hk)
      have hgap : ‖z k‖ < ‖z (k + 1)‖ := hz.2.1 k (le_trans (le_max_right K₀ 1) hk)
      have hzk1_pos : 0 < ‖z (k + 1)‖ := by linarith [le_max_right T₀ 1]
      -- Test scales t_n = ‖z (k + 1)‖ - (‖z (k + 1)‖ - ‖z k‖) / (n + 2) → ‖z (k + 1)‖ from below.
      let tseq : ℕ → ℝ := fun n ↦ ‖z (k + 1)‖ - (‖z (k + 1)‖ - ‖z k‖) / ((n : ℝ) + 2)
      have htseq_lim : Tendsto tseq atTop (𝓝 ‖z (k + 1)‖) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (‖z (k + 1)‖ - ‖z k‖) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
        simpa [tseq] using tendsto_const_nhds.sub hdiv
      have hrpow_lim : Tendsto (fun n : ℕ ↦ (tseq n) ^ (-γ)) atTop (𝓝 (‖z (k + 1)‖ ^ (-γ))) :=
        (Real.continuousAt_rpow_const ‖z (k + 1)‖ (-γ) (Or.inl hzk1_pos.ne')).tendsto.comp htseq_lim
      have hle_each : ∀ n : ℕ, geomMeanAbs (z k) ≤ (tseq n) ^ (-γ) := by
        intro n
        have hdiv_pos : 0 < (‖z (k + 1)‖ - ‖z k‖) / ((n : ℝ) + 2) :=
          div_pos (by linarith) (by positivity)
        have hdiv_lt : (‖z (k + 1)‖ - ‖z k‖) / ((n : ℝ) + 2) < ‖z (k + 1)‖ - ‖z k‖ :=
          div_lt_self (by linarith) (by linarith : (1 : ℝ) < (n : ℝ) + 2)
        have htn_gt_zk : ‖z k‖ < tseq n := by dsimp [tseq]; linarith
        have htn_lt_zk1 : tseq n < ‖z (k + 1)‖ := by dsimp [tseq]; linarith
        obtain ⟨w, hwΛ, hw0, hwn, hwpi⟩ := hT₀ (tseq n)
          (le_trans (le_max_left T₀ 1) (le_of_lt (lt_trans hzk_gt htn_gt_zk)))
        exact le_trans (hz.geomMeanAbs_le_of_norm_lt (le_trans (le_max_right K₀ 1) hk)
          hwΛ hw0 (lt_of_le_of_lt hwn htn_lt_zk1)) hwpi
      exact ge_of_tendsto hrpow_lim (Eventually.of_forall hle_each)
  · refine erealSup_le fun γ ⟨K, hK1, hK⟩ ↦ ?_
    by_cases hγ0 : γ < 0
    · rw [← weakUniformLatticeExponent_eq_pointwise]
      exact le_trans (EReal.coe_le_coe_iff.mpr hγ0.le) h0_lat
    · have hγ0' : 0 ≤ γ := not_lt.mp hγ0
      apply le_erealSup_of_mem
      rw [Set.mem_ofPred, eventually_atTop]
      refine ⟨max ‖z K‖ 1, fun t ht ↦ ?_⟩
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
      have ht_ge_zK : ‖z K‖ ≤ t := le_trans (le_max_left _ _) ht
      -- Find largest k ≥ K with ‖z k‖ ≤ t using unboundedness of ‖z m‖.
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        ((hz.tendsto_norm_atTop).eventually (eventually_gt_atTop t))
      let M₁ := max (M + 1) (K + 1)
      have ht_lt_M₁ : t < ‖z M₁‖ := hM M₁ (by omega)
      -- Scan Finset.Ico K M₁ to pick the greatest k ∈ Ico K M₁ with ‖z k‖ ≤ t.
      let S : Finset ℕ := (Finset.Ico K M₁).filter fun k ↦ ‖z k‖ ≤ t
      have hS_ne : S.Nonempty :=
        ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ht_ge_zK⟩⟩
      let k := S.max' hS_ne
      have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
      obtain ⟨hk_Ico, hzk_le_t⟩ := Finset.mem_filter.mp hk_mem
      obtain ⟨hk_ge_K, hk_lt_M₁⟩ := Finset.mem_Ico.mp hk_Ico
      have ht_lt_zk1 : t < ‖z (k + 1)‖ := by
        by_contra! hzk1_le_t
        rcases eq_or_lt_of_le (show k + 1 ≤ M₁ by omega) with heq | hlt
        · rw [heq] at hzk1_le_t; linarith
        · have hk1_S : k + 1 ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hlt⟩, hzk1_le_t⟩
          have hle_max : k + 1 ≤ k := Finset.le_max' S (k + 1) hk1_S
          omega
      have hk1 : 1 ≤ k := le_trans hK1 hk_ge_K
      refine ⟨z k, (hz.1 k hk1).2.1, (hz.1 k hk1).1, hzk_le_t, ?_⟩
      refine le_trans (hK k hk_ge_K) ?_
      rw [Real.rpow_neg (by linarith : 0 ≤ ‖z (k + 1)‖), Real.rpow_neg ht_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _)
        (Real.rpow_le_rpow ht_pos.le ht_lt_zk1.le hγ0')

/-- **Equation (8)** (`weak_exp_real_number.tex:L550`): for any full-rank discrete
$\mathbb{Z}$-lattice $\Lambda \subset \mathbb{R}^d$ ($d \ge 1$) on which $\Pi(\mathbf{z})$ takes
arbitrarily small positive values on $\Lambda \setminus \{\mathbf{0}\}$, and any sequence
$(\mathbf{z}_k)_{k \ge 1}$ of successive hyperbolic minima of $\Lambda$,
$\omega(\Lambda) = \sup\{\gamma \in \mathbb{R} \mid \forall K \in \mathbb{N},\ \exists k \ge K,\
k \ge 1 \wedge \Pi(\mathbf{z}_k) \le |\mathbf{z}_k|^{-\gamma}\}$. -/
theorem regularLatticeExponent_eq_sSup_successiveHyperbolicMinima {d : ℕ} [NeZero d]
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {z : ℕ → Fin d → ℝ} (hz : IsSuccessiveHyperbolicMinimaSeq Λ z)
    (hpos : ∀ w ∈ Λ, w ≠ 0 → 0 < geomMeanAbs w)
    (hsmall : ∀ ε > (0 : ℝ), ∃ w ∈ Λ, w ≠ 0 ∧ geomMeanAbs w < ε) :
    regularLatticeExponent Λ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
        ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ geomMeanAbs (z k) ≤ ‖z k‖ ^ (-γ) }) := by
  have h0_rhs_mem : (0 : ℝ) ∈ { γ : ℝ |
      ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ geomMeanAbs (z k) ≤ ‖z k‖ ^ (-γ) } := by
    obtain ⟨w₀, hw₀Λ, hw₀0, hw₀_lt1⟩ := hsmall 1 zero_lt_one
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      ((hz.tendsto_norm_atTop).eventually (eventually_gt_atTop ‖w₀‖))
    intro K
    let k := max (max K K₀) 1
    have hk_K₀ : K₀ ≤ k := le_trans (le_max_right K K₀) (le_max_left _ 1)
    have hlt_norm : ‖w₀‖ < ‖z (k + 1)‖ := hK₀ (k + 1) (by omega)
    have hpi : geomMeanAbs (z k) ≤ geomMeanAbs w₀ :=
      hz.geomMeanAbs_le_of_norm_lt (le_max_right _ 1) hw₀Λ hw₀0 hlt_norm
    refine ⟨k, le_trans (le_max_left K K₀) (le_max_left _ 1), le_max_right _ 1, ?_⟩
    rw [neg_zero, Real.rpow_zero]
    exact le_trans hpi hw₀_lt1.le
  rw [regularLatticeExponent_eq_pointwise]
  apply le_antisymm
  · refine erealSup_le fun γ hγ ↦ ?_
    by_cases hγ0 : γ ≤ 0
    · exact le_trans (EReal.coe_le_coe_iff.mpr hγ0) (le_erealSup_of_mem h0_rhs_mem)
    · have hγ0' : 0 < γ := lt_of_not_ge hγ0
      apply le_erealSup_of_mem
      intro K
      let K₁ := max K 1
      have hK₁_1 : 1 ≤ K₁ := le_max_right K 1
      have hfin_B : ({ u : Fin d → ℝ | u ∈ Λ ∧ u ≠ 0 ∧ ‖u‖ ≤ ‖z K₁‖ }).Finite := by
        refine (lattice_closedBall_finite Λ ‖z K₁‖).subset ?_
        rintro u ⟨huΛ, -, hun⟩
        exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hun, huΛ⟩
      have hne_B : hfin_B.toFinset.Nonempty :=
        ⟨z K₁, hfin_B.mem_toFinset.mpr ⟨(hz.1 K₁ hK₁_1).2.1, (hz.1 K₁ hK₁_1).1, le_rfl⟩⟩
      obtain ⟨u₀, hu₀_in, hu₀_min⟩ := finset_exists_min hfin_B.toFinset hne_B geomMeanAbs
      obtain ⟨hu₀Λ, hu₀0, -⟩ := hfin_B.mem_toFinset.mp hu₀_in
      let δ : ℝ := geomMeanAbs u₀
      have hδ_pos : 0 < δ := hpos u₀ hu₀Λ hu₀0
      have htend : Tendsto (fun t : ℝ ↦ t ^ (-γ)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hγ0'
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ_pos))
      obtain ⟨t, ht_ge, w, hwΛ, hw0, hwn, hwpi⟩ :=
        frequently_atTop.mp hγ (max (max T₁ ‖z K₁‖) 1)
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ 1) ht_ge)
      have hpow_lt_δ : t ^ (-γ) < δ :=
        hT₁ t (le_trans (le_trans (le_max_left T₁ _) (le_max_left _ 1)) ht_ge)
      have hw_gt_K₁ : ‖z K₁‖ < ‖w‖ := by
        by_contra! hle_K₁
        have hw_in : w ∈ hfin_B.toFinset := hfin_B.mem_toFinset.mpr ⟨hwΛ, hw0, hle_K₁⟩
        have hδ_le : δ ≤ geomMeanAbs w := hu₀_min w hw_in
        linarith
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        ((hz.tendsto_norm_atTop).eventually (eventually_gt_atTop ‖w‖))
      let M₁ := max (M + 1) (K₁ + 1)
      have hw_lt_M₁ : ‖w‖ < ‖z M₁‖ := hM M₁ (by omega)
      let S : Finset ℕ := (Finset.Ico K₁ M₁).filter fun k ↦ ‖z k‖ ≤ ‖w‖
      have hS_ne : S.Nonempty :=
        ⟨K₁, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hw_gt_K₁.le⟩⟩
      let k := S.max' hS_ne
      have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
      obtain ⟨hk_Ico, hzk_le_w⟩ := Finset.mem_filter.mp hk_mem
      obtain ⟨hk_ge_K₁, hk_lt_M₁⟩ := Finset.mem_Ico.mp hk_Ico
      have hw_lt_zk1 : ‖w‖ < ‖z (k + 1)‖ := by
        by_contra! hzk1_le_w
        rcases eq_or_lt_of_le (show k + 1 ≤ M₁ by omega) with heq | hlt
        · rw [heq] at hzk1_le_w
          linarith
        · have hk1_S : k + 1 ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hlt⟩, hzk1_le_w⟩
          have hle_max : k + 1 ≤ k := Finset.le_max' S (k + 1) hk1_S
          omega
      have hk1 : 1 ≤ k := le_trans hK₁_1 hk_ge_K₁
      have hzk_pos : 0 < ‖z k‖ := norm_pos_iff.mpr (hz.1 k hk1).1
      refine ⟨k, le_trans (le_max_left K 1) hk_ge_K₁, hk1, ?_⟩
      calc geomMeanAbs (z k) ≤ geomMeanAbs w :=
            hz.geomMeanAbs_le_of_norm_lt hk1 hwΛ hw0 hw_lt_zk1
        _ ≤ t ^ (-γ) := hwpi
        _ ≤ ‖z k‖ ^ (-γ) := by
          rw [Real.rpow_neg ht_pos.le, Real.rpow_neg hzk_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hzk_pos _)
            (Real.rpow_le_rpow hzk_pos.le (le_trans hzk_le_w hwn) hγ0'.le)
  · refine erealSup_le fun γ hγ ↦ ?_
    by_cases hγ0 : γ < 0
    · rw [← regularLatticeExponent_eq_pointwise]
      exact le_trans (EReal.coe_le_coe_iff.mpr hγ0.le)
        (le_trans (zero_le_weakUniformLatticeExponent Λ) (weakUniformLatticeExponent_le_regular Λ))
    · apply le_erealSup_of_mem
      rw [Set.mem_ofPred, frequently_atTop]
      intro T
      obtain ⟨K, hK⟩ := eventually_atTop.mp
        ((hz.tendsto_norm_atTop).eventually (eventually_ge_atTop T))
      obtain ⟨k, hkK, hk1, hpi⟩ := hγ K
      exact ⟨‖z k‖, hK k hkK, z k, (hz.1 k hk1).2.1, (hz.1 k hk1).1, le_rfl, hpi⟩


end Papers.arxiv_2507_03554
