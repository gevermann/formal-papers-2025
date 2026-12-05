module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Elvira, Théo Guyard, Cédric Herzet,
   "A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems with Supplementary
   Material", arXiv:2506.03974, https://arxiv.org/abs/2506.03974. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03974.Definitions

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Properties of Biconjugate Parameters and Conjugate Domain Partition

Structural properties of the biconjugate parameters $\beta = \mathrm{pertDomBound}\,h$,
$\tau = \mathrm{pertSlope}\,h\,\lambda$, $\mu = \mathrm{pertLimit}\,h\,\lambda$, and
$\kappa = \mathrm{pertRightSlope}\,h\,\lambda$, together with the level-set partition of
$(0, \beta)$ for $h^\star$, for the generic branch-and-bound framework of Elvira, Guyard, and
Herzet (`arXiv:2506.03974`).

## Main declarations

- **Degenerate case $h|_{[0, \infty)} = 0$**:
  `fenchelConjugate_h_eq_of_eq_zero_on_nonneg`, `pertDomBound_eq_zero_of_eq_zero_on_nonneg`,
  `pertSlopeEReal_eq_zero_of_eq_zero_on_nonneg`, `pertSlope_eq_zero_of_eq_zero_on_nonneg`,
  `pertLimit_eq_top_of_eq_zero_on_nonneg`, `pertRightSlope_eq_top_of_eq_zero_on_nonneg`,
  `eq_zero_of_even_of_eq_zero_on_nonneg`, `fenchelConjugate_h_eq_of_even_of_eq_zero_on_nonneg`.
- **Properties of $\beta = \mathrm{pertDomBound}\,h$**:
  `pertDomBound_nonneg`, `pertDomBound_eq_zero_iff`, `pertDomBound_pos_iff`,
  `le_pertDomBound_of_mem_dom_fenchelConjugate_h`,
  `Ico_pertDomBound_subset_dom_fenchelConjugate_h`,
  `closure_dom_fenchelConjugate_h_inter_nonneg`,
  `interior_dom_fenchelConjugate_h_sdiff_zero_inter_nonneg`,
  `Ioo_zero_pertDomBound_subset_interior_dom_fenchelConjugate_h`,
  `mem_interior_dom_fenchelConjugate_h_of_even`,
  `zero_mem_interior_dom_fenchelConjugate_h_of_even`.
- **Properties of $\tau = \mathrm{pertSlope}\,h\,\lambda$**:
  `pertSlopeEReal_nonneg`, `pertSlopeEReal_ne_top`, `coe_pertSlope_eq_pertSlopeEReal`,
  `pertSlope_nonneg`, `pertSlope_le_pertDomBound`, `pertSlope_eq_zero_iff`,
  `pertSlope_pos_iff`, `fenchelConjugate_h_pertSlope_le`,
  `pertSlope_mem_dom_fenchelConjugate_h`, `fenchelConjugate_h_eq_iff_eq_pertSlope`.
- **Properties of $\mu = \mathrm{pertLimit}\,h\,\lambda$ and
  $\kappa = \mathrm{pertRightSlope}\,h\,\lambda$**:
  `pertLimit_nonneg`, `coe_pertLimit_eq_of_lt_top`,
  `mem_subdifferential_fenchelConjugate_h_of_pertLimit_lt_top`,
  `pertSlope_pos_and_lt_pertDomBound_of_pertLimit_lt_top`,
  `apply_h_pertLimit_eq`, `pertLimit_pos`,
  `pertSlope_mem_subdifferential_h_of_pertLimit_lt_top`, `pertSlope_le_pertRightSlope`.
- **Level-set partition of $(0, \beta)$**:
  `fenchelConjugate_h_lt_of_lt_pertSlope`, `fenchelConjugate_h_eq_of_eq_pertSlope`,
  `lt_fenchelConjugate_h_of_pertSlope_lt`, `fenchelConjugate_h_partition`.

## Source correspondence

- `sections/proofs-property-param.tex`:
  `\label{lemma:case-id-zero}`, `\label{lem:pertlimite > 0}`.
- `sections/proofs-conj-h.tex`:
  `\label{lemma:partition-int-dom}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2506_03974

private lemma le_iSup_mem {P : ℝ → Prop} {v : ℝ} (hv : P v) :
    (v : EReal) ≤ ⨆ (u : ℝ) (_ : P u), (u : EReal) :=
  (le_iSup (fun _ : P v ↦ (v : EReal)) hv).trans
    (le_iSup (fun u : ℝ ↦ ⨆ (_ : P u), (u : EReal)) v)

private lemma ereal_eq_top_of_forall_coe_le {x : EReal} (h : ∀ r : ℝ, (r : EReal) ≤ x) :
    x = ⊤ := by
  by_contra hne
  rcases eq_or_ne x ⊥ with rfl | hbot
  · exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  · have hlt : x < ((x.toReal + 1 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hne hbot, EReal.coe_lt_coe_iff]
      exact lt_add_one x.toReal
    exact not_le_of_gt hlt (h (x.toReal + 1))

/-! ### Degenerate case $h|_{[0, \infty)} = 0$ -/

section DegenerateZero

/-- When $h$ satisfies `IsZeroMinimized` and vanishes identically on $[0, +\infty)$, its Fenchel
conjugate $h^\star(v)$ for $v \ge 0$ equals `0` at $v = 0$ and $+\infty$ for $v > 0$. -/
theorem fenchelConjugate_h_eq_of_eq_zero_on_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hz : ∀ x : ℝ, 0 ≤ x → h x = 0) {v : ℝ} (hv : 0 ≤ v) :
    TauCeti.fenchelConjugate (innerₗ ℝ) h v = if v = 0 then 0 else ⊤ := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp [fenchelConjugate_h_zero hh]
  · simp only [hv_pos.ne', ↓reduceIte]
    refine ereal_eq_top_of_forall_coe_le fun r ↦ ?_
    set x : ℝ := max 0 ((r + 1) / v)
    have hx0 : 0 ≤ x := le_max_left _ _
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) h x v
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, hz x hx0, sub_zero] at hsub
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
    have hdiv : (r + 1) / v ≤ x := le_max_right _ _
    have hmul : r + 1 ≤ x * v := by
      simpa only [div_mul_cancel₀ _ hv_pos.ne', mul_comm v x] using
        mul_le_mul_of_nonneg_right hdiv hv_pos.le
    linarith

/-- When $h$ satisfies `IsZeroMinimized` and vanishes identically on $[0, +\infty)$,
$\mathrm{pertDomBound}\,h = 0$. -/
theorem pertDomBound_eq_zero_of_eq_zero_on_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hz : ∀ x : ℝ, 0 ≤ x → h x = 0) : pertDomBound h = 0 := by
  rw [pertDomBound_def]
  refine le_antisymm (iSup₂_le fun v ⟨hv0, hv_top⟩ ↦ ?_)
    (le_iSup_mem (P := fun v ↦ 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤)
      ⟨le_rfl, by simp [fenchelConjugate_h_zero hh]⟩)
  by_cases hv : v = 0
  · simp [hv]
  · exfalso
    have htop := fenchelConjugate_h_eq_of_eq_zero_on_nonneg hh hz hv0
    simp only [hv, ↓reduceIte] at htop
    exact hv_top htop

/-- When $h$ satisfies `IsZeroMinimized`, vanishes identically on $[0, +\infty)$, and
$\lambda \ge 0$, $\mathrm{pertSlopeEReal}\,h\,\lambda = 0$. -/
theorem pertSlopeEReal_eq_zero_of_eq_zero_on_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hz : ∀ x : ℝ, 0 ≤ x → h x = 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    pertSlopeEReal h lam = 0 := by
  rw [pertSlopeEReal_def]
  refine le_antisymm (iSup₂_le fun v ⟨hv0, hv_le⟩ ↦ ?_)
    (le_iSup_mem (P := fun v ↦ 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) h v ≤ (lam : EReal))
      ⟨le_rfl, by simpa [fenchelConjugate_h_zero hh] using hlam⟩)
  by_cases hv : v = 0
  · simp [hv]
  · exfalso
    have htop := fenchelConjugate_h_eq_of_eq_zero_on_nonneg hh hz hv0
    simp only [hv, ↓reduceIte] at htop
    rw [htop, top_le_iff] at hv_le
    exact EReal.coe_ne_top lam hv_le

/-- When $h$ satisfies `IsZeroMinimized` and vanishes identically on $[0, +\infty)$,
$\mathrm{pertSlope}\,h\,\lambda = 0$ for every $\lambda \in \mathbb{R}$. -/
theorem pertSlope_eq_zero_of_eq_zero_on_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hz : ∀ x : ℝ, 0 ≤ x → h x = 0) (lam : ℝ) : pertSlope h lam = 0 := by
  rcases le_or_gt 0 lam with hlam | hlam
  · rw [pertSlope_def, pertSlopeEReal_eq_zero_of_eq_zero_on_nonneg hh hz hlam, EReal.toReal_zero]
  · have hempty : pertSlopeEReal h lam = ⊥ := by
      rw [pertSlopeEReal_def, iSup_eq_bot]
      intro v
      rw [iSup_eq_bot]
      rintro ⟨_, hv_le⟩
      have h0 := (fenchelConjugate_h_nonneg hh v).trans hv_le
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
      linarith
    rw [pertSlope_def, hempty, EReal.toReal_bot]

/-- When $h$ satisfies `IsZeroMinimized` and vanishes identically on $[0, +\infty)$,
$\mathrm{pertLimit}\,h\,\lambda = +\infty$ for every $\lambda \in \mathbb{R}$. -/
theorem pertLimit_eq_top_of_eq_zero_on_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hz : ∀ x : ℝ, 0 ≤ x → h x = 0) (lam : ℝ) : pertLimit h lam = ⊤ := by
  have hsub : ∀ y : ℝ, 0 ≤ y →
      y ∈ TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h)
        (pertSlope h lam) := by
    intro y hy
    rw [pertSlope_eq_zero_of_eq_zero_on_nonneg hh hz lam, TauCeti.mem_subdifferential_iff,
      fenchelConjugate_h_zero hh]
    refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun v ↦ ?_⟩
    simp only [sub_zero, zero_add, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    rcases le_or_gt v 0 with hv | hv
    · exact (EReal.coe_le_coe_iff.2 (mul_nonpos_of_nonneg_of_nonpos hy hv)).trans
        (fenchelConjugate_h_nonneg hh v)
    · have htop := fenchelConjugate_h_eq_of_eq_zero_on_nonneg hh hz hv.le
      simp only [hv.ne', ↓reduceIte] at htop
      rw [htop]
      exact le_top
  rw [pertLimit_eq_iSup ⟨0, hsub 0 le_rfl⟩]
  refine ereal_eq_top_of_forall_coe_le fun r ↦ ?_
  set y : ℝ := max 0 (r + 1)
  have hy0 : 0 ≤ y := le_max_left _ _
  exact (EReal.coe_le_coe_iff.2 (by linarith [le_max_right (0 : ℝ) (r + 1)])).trans
    (le_iSup_mem ⟨hy0, hsub y hy0⟩)

/-- When $h$ satisfies `IsZeroMinimized` and vanishes identically on $[0, +\infty)$,
$\mathrm{pertRightSlope}\,h\,\lambda = +\infty$ for every $\lambda \in \mathbb{R}$. -/
theorem pertRightSlope_eq_top_of_eq_zero_on_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hz : ∀ x : ℝ, 0 ≤ x → h x = 0) (lam : ℝ) : pertRightSlope h lam = ⊤ :=
  pertRightSlope_eq_top (pertLimit_eq_top_of_eq_zero_on_nonneg hh hz lam)

/-- An even function $h : \mathbb{R} \to \overline{\mathbb{R}}$ that vanishes identically on
$[0, +\infty)$ vanishes identically on all of $\mathbb{R}$. -/
theorem eq_zero_of_even_of_eq_zero_on_nonneg {h : ℝ → EReal} (heven : Function.Even h)
    (hz : ∀ x : ℝ, 0 ≤ x → h x = 0) (x : ℝ) : h x = 0 := by
  rcases le_or_gt 0 x with hx | hx
  · exact hz x hx
  · rw [← heven x]
    exact hz (-x) (neg_nonneg.2 hx.le)

/-- When $h$ is even, satisfies `IsZeroMinimized`, and vanishes identically on $[0, +\infty)$, its
Fenchel conjugate $h^\star(v)$ equals `0` at $v = 0$ and $+\infty$ for all $v \ne 0$. -/
theorem fenchelConjugate_h_eq_of_even_of_eq_zero_on_nonneg {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (heven : Function.Even h)
    (hz : ∀ x : ℝ, 0 ≤ x → h x = 0) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) h v = if v = 0 then 0 else ⊤ := by
  rcases le_or_gt 0 v with hv | hv
  · exact fenchelConjugate_h_eq_of_eq_zero_on_nonneg hh hz hv
  · rw [← even_fenchelConjugate_h heven v]
    simpa [neg_eq_zero] using
      fenchelConjugate_h_eq_of_eq_zero_on_nonneg hh hz (neg_nonneg.2 hv.le)

end DegenerateZero

/-! ### Properties of $\beta = \mathrm{pertDomBound}\,h$ -/

section DomBound

/-- Under `IsZeroMinimized`, the conjugate domain bound $\beta = \mathrm{pertDomBound}\,h$ is
nonnegative. -/
theorem pertDomBound_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h) : 0 ≤ pertDomBound h := by
  rw [pertDomBound_def]
  exact le_iSup_mem (P := fun v ↦ 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤)
    ⟨le_rfl, by simp [fenchelConjugate_h_zero hh]⟩

/-- Under `IsZeroMinimized`, lower semicontinuity, and epigraph convexity,
$\mathrm{pertDomBound}\,h = 0$ if and only if $h$ vanishes identically on $[0, +\infty)$. -/
theorem pertDomBound_eq_zero_iff {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) :
    pertDomBound h = 0 ↔ ∀ x : ℝ, 0 ≤ x → h x = 0 := by
  refine ⟨fun hbeta ↦ ?_, pertDomBound_eq_zero_of_eq_zero_on_nonneg hh⟩
  by_contra! hne
  obtain ⟨z, hz_pos, hz_top⟩ := exists_pos_mem_dom_fenchelConjugate_h hh hlsc hconv hne
  have hle : (z : EReal) ≤ pertDomBound h := by
    rw [pertDomBound_def]
    exact le_iSup_mem ⟨hz_pos.le, hz_top⟩
  rw [hbeta, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
  linarith

/-- Under `IsZeroMinimized`, lower semicontinuity, and epigraph convexity,
$0 < \mathrm{pertDomBound}\,h$ if and only if $h(x) \ne 0$ for some $x \ge 0$. -/
theorem pertDomBound_pos_iff {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) :
    0 < pertDomBound h ↔ ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (pertDomBound_nonneg hh), ne_comm, ne_eq,
    not_iff_not.2 (pertDomBound_eq_zero_iff hh hlsc hconv)]
  push Not
  rfl

/-- Every point in $\mathrm{dom}\,h^\star$ is bounded above by $\mathrm{pertDomBound}\,h$. -/
theorem le_pertDomBound_of_mem_dom_fenchelConjugate_h {h : ℝ → EReal}
    (hh : IsZeroMinimized h) {v : ℝ}
    (hv : TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤) :
    (v : EReal) ≤ pertDomBound h := by
  rcases le_or_gt 0 v with hv0 | hv0
  · rw [pertDomBound_def]
    exact le_iSup_mem ⟨hv0, hv⟩
  · exact (EReal.coe_lt_coe_iff.2 hv0).le.trans (pertDomBound_nonneg hh)

/-- The half-open interval $[0, \mathrm{pertDomBound}\,h)$ is contained in $\mathrm{dom}\,h^\star$.
-/
theorem Ico_pertDomBound_subset_dom_fenchelConjugate_h {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {v : ℝ} (hv0 : 0 ≤ v) (hv : (v : EReal) < pertDomBound h) :
    TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤ := by
  obtain ⟨z, hz_pos, hz_sub⟩ := exists_pos_Icc_subset_dom_fenchelConjugate_h hh hlsc hconv
    ((pertDomBound_pos_iff hh hlsc hconv).1 ((EReal.coe_nonneg.2 hv0).trans_lt hv))
  rw [pertDomBound_def] at hv
  simp only [lt_iSup_iff, exists_prop] at hv
  obtain ⟨w, ⟨_, hw_top⟩, hvw⟩ := hv
  rw [EReal.coe_lt_coe_iff] at hvw
  have hD_conv : Convex ℝ {u : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h u ≠ ⊤} :=
    TauCeti.convex_setOf_ne_top (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
  have h0_mem : (0 : ℝ) ∈ {u : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h u ≠ ⊤} :=
    hz_sub ⟨le_rfl, hz_pos.le⟩
  exact hD_conv.ordConnected.out h0_mem hw_top ⟨hv0, hvw.le⟩

/-- The nonnegative part of the closure of $\mathrm{dom}\,h^\star$ equals
$[0, \mathrm{pertDomBound}\,h] \cap \mathbb{R}_+$. -/
theorem closure_dom_fenchelConjugate_h_inter_nonneg {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) :
    closure {v : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤} ∩ Set.Ici 0 =
      {v : ℝ | 0 ≤ v ∧ (v : EReal) ≤ pertDomBound h} := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hv_cl, hv0⟩
    refine ⟨hv0, ?_⟩
    rcases eq_or_ne (pertDomBound h) ⊤ with htop | htop
    · rw [htop]
      exact le_top
    · have hne_bot : pertDomBound h ≠ ⊥ := fun hb ↦
        absurd (hb ▸ pertDomBound_nonneg hh) (not_le_of_gt (EReal.bot_lt_coe 0))
      set b : ℝ := (pertDomBound h).toReal
      have hb : (b : EReal) = pertDomBound h := EReal.coe_toReal htop hne_bot
      have hsub : {w : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h w ≠ ⊤} ⊆ Set.Iic b := by
        intro w hw
        have hle := (le_pertDomBound_of_mem_dom_fenchelConjugate_h hh hw).trans_eq hb.symm
        exact EReal.coe_le_coe_iff.1 hle
      have hvb : v ≤ b := closure_minimal hsub isClosed_Iic hv_cl
      exact (EReal.coe_le_coe_iff.2 hvb).trans_eq hb
  · rintro ⟨hv0, hv_le⟩
    refine ⟨?_, hv0⟩
    rcases eq_or_lt_of_le hv0 with rfl | hv_pos
    · exact subset_closure (by simp [fenchelConjugate_h_zero hh])
    · rw [Metric.mem_closure_iff]
      intro ε hε
      set w : ℝ := max 0 (v - ε / 2)
      have hw0 : 0 ≤ w := le_max_left _ _
      have hwv : w < v := max_lt hv_pos (sub_lt_self v (half_pos hε))
      have hw_lt : (w : EReal) < pertDomBound h :=
        (EReal.coe_lt_coe_iff.2 hwv).trans_le hv_le
      have hw_mem := Ico_pertDomBound_subset_dom_fenchelConjugate_h hh hlsc hconv hw0 hw_lt
      refine ⟨w, hw_mem, ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hwv)]
      linarith [le_max_right (0 : ℝ) (v - ε / 2)]

/-- The positive punctured interior of $\mathrm{dom}\,h^\star$ equals
$(0, \mathrm{pertDomBound}\,h)$. -/
theorem interior_dom_fenchelConjugate_h_sdiff_zero_inter_nonneg {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) :
    (interior {v : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤} \ {0}) ∩ Set.Ici 0 =
      {v : ℝ | 0 < v ∧ (v : EReal) < pertDomBound h} := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Ici,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hv_int, hv0_ne⟩, hv0⟩
    have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv0_ne)
    refine ⟨hv_pos, ?_⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hv_int)
    set w : ℝ := v + r / 2
    have hw_ball : w ∈ Metric.ball v r := by
      simp only [w, Metric.mem_ball, dist_self_add_left, Real.norm_eq_abs,
        abs_of_pos (half_pos hr_pos)]
      exact half_lt_self hr_pos
    have hw_le := le_pertDomBound_of_mem_dom_fenchelConjugate_h hh (hr_sub hw_ball)
    exact (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right v (half_pos hr_pos))).trans_le hw_le
  · rintro ⟨hv_pos, hv_lt⟩
    refine ⟨⟨?_, hv_pos.ne'⟩, hv_pos.le⟩
    have hv_lt' := hv_lt
    rw [pertDomBound_def] at hv_lt'
    simp only [lt_iSup_iff, exists_prop] at hv_lt'
    obtain ⟨w, ⟨_, hw_top⟩, hvw⟩ := hv_lt'
    rw [EReal.coe_lt_coe_iff] at hvw
    have hsub : Set.Ioo 0 w ⊆ {u : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h u ≠ ⊤} := by
      intro u hu
      exact Ico_pertDomBound_subset_dom_fenchelConjugate_h hh hlsc hconv hu.1.le
        ((EReal.coe_lt_coe_iff.2 hu.2).trans_le
          (le_pertDomBound_of_mem_dom_fenchelConjugate_h hh hw_top))
    exact mem_interior.2 ⟨Set.Ioo 0 w, hsub, isOpen_Ioo, ⟨hv_pos, hvw⟩⟩

/-- Every $v \in \mathbb{R}$ with $0 < v < \mathrm{pertDomBound}\,h$ belongs to
$\mathrm{int}(\mathrm{dom}\,h^\star)$. -/
theorem Ioo_zero_pertDomBound_subset_interior_dom_fenchelConjugate_h {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {v : ℝ} (hv0 : 0 < v) (hv : (v : EReal) < pertDomBound h) :
    v ∈ interior {w : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h w ≠ ⊤} := by
  have hmem : v ∈ (interior {w : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h w ≠ ⊤} \ {0}) ∩
      Set.Ici 0 := by
    rw [interior_dom_fenchelConjugate_h_sdiff_zero_inter_nonneg hh hlsc hconv]
    exact ⟨hv0, hv⟩
  exact hmem.1.1

/-- When $h$ is even, every $v \in \mathbb{R}$ with $|v| < \mathrm{pertDomBound}\,h$ belongs to
$\mathrm{int}(\mathrm{dom}\,h^\star)$. -/
theorem mem_interior_dom_fenchelConjugate_h_of_even {h : ℝ → EReal}
    (heven : Function.Even h)
    {v : ℝ} (hv : ((|v| : ℝ) : EReal) < pertDomBound h) :
    v ∈ interior {w : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h w ≠ ⊤} := by
  rw [pertDomBound_def] at hv
  simp only [lt_iSup_iff, exists_prop] at hv
  obtain ⟨w, ⟨_, hw_top⟩, hvw⟩ := hv
  rw [EReal.coe_lt_coe_iff] at hvw
  have hD_conv : Convex ℝ {u : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h u ≠ ⊤} :=
    TauCeti.convex_setOf_ne_top (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
  have hneg_top : TauCeti.fenchelConjugate (innerₗ ℝ) h (-w) ≠ ⊤ := by
    simpa [even_fenchelConjugate_h heven w] using hw_top
  exact mem_interior.2 ⟨Set.Ioo (-w) w,
    Set.Ioo_subset_Icc_self.trans (hD_conv.ordConnected.out hneg_top hw_top),
    isOpen_Ioo, abs_lt.1 hvw⟩

/-- When $h$ is even, satisfies `IsZeroMinimized`, lower semicontinuity, and epigraph convexity,
and is not identically zero on $[0, +\infty)$, the origin belongs to
$\mathrm{int}(\mathrm{dom}\,h^\star)$. -/
theorem zero_mem_interior_dom_fenchelConjugate_h_of_even {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) (hne : ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0) :
    (0 : ℝ) ∈ interior {w : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h w ≠ ⊤} := by
  refine mem_interior_dom_fenchelConjugate_h_of_even heven ?_
  simpa using (pertDomBound_pos_iff hh hlsc hconv).2 hne

end DomBound

/-! ### Properties of $\tau = \mathrm{pertSlope}\,h\,\lambda$ -/

section SlopeParameter

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $\mathrm{pertSlopeEReal}\,h\,\lambda \ge 0$. -/
theorem pertSlopeEReal_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ pertSlopeEReal h lam := by
  rw [pertSlopeEReal_def]
  exact le_iSup_mem
    (P := fun v ↦ 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) h v ≤ (lam : EReal))
    ⟨le_rfl, by simpa [fenchelConjugate_h_zero hh] using hlam⟩

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $\mathrm{pertSlopeEReal}\,h\,\lambda \ne +\infty$.
-/
theorem pertSlopeEReal_ne_top {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) : pertSlopeEReal h lam ≠ ⊤ := by
  rcases eq_or_lt_of_le (pertSlopeEReal_nonneg hh hlam) with h0 | _
  · rw [← h0]
    exact EReal.coe_ne_top 0
  · obtain ⟨x₀, hx₀_pos, hx₀_top⟩ := hh.exists_pos_ne_top
    set r₀ : ℝ := (h x₀).toReal
    have hr₀ : h x₀ = (r₀ : EReal) := (EReal.coe_toReal hx₀_top (hh.ne_bot x₀)).symm
    have hle : pertSlopeEReal h lam ≤ (((lam + r₀) / x₀ : ℝ) : EReal) := by
      rw [pertSlopeEReal_def]
      refine iSup₂_le fun v ⟨_, hv_le⟩ ↦ EReal.coe_le_coe_iff.2 ?_
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) h x₀ v
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, hr₀,
        ← EReal.coe_sub] at hsub
      have hreal : v * x₀ - r₀ ≤ lam := EReal.coe_le_coe_iff.1 (hsub.trans hv_le)
      exact (le_div_iff₀ hx₀_pos).2 (by linarith)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, `pertSlope h lam` coerces to
`pertSlopeEReal h lam`. -/
theorem coe_pertSlope_eq_pertSlopeEReal {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ((pertSlope h lam : ℝ) : EReal) = pertSlopeEReal h lam := by
  rw [pertSlope_def]
  exact EReal.coe_toReal (pertSlopeEReal_ne_top hh hlam)
    (fun hb ↦ absurd (hb ▸ pertSlopeEReal_nonneg hh hlam) (not_le_of_gt (EReal.bot_lt_coe 0)))

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $\mathrm{pertSlope}\,h\,\lambda \ge 0$. -/
theorem pertSlope_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ pertSlope h lam := by
  rw [pertSlope_def]
  exact EReal.toReal_nonneg (pertSlopeEReal_nonneg hh hlam)

/-- Under `IsZeroMinimized` and $\lambda \ge 0$,
$\mathrm{pertSlope}\,h\,\lambda \le \mathrm{pertDomBound}\,h$. -/
theorem pertSlope_le_pertDomBound {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) : (pertSlope h lam : EReal) ≤ pertDomBound h := by
  rw [coe_pertSlope_eq_pertSlopeEReal hh hlam, pertSlopeEReal_def, pertDomBound_def]
  exact iSup₂_le fun v ⟨hv0, hv_le⟩ ↦
    le_iSup_mem ⟨hv0, ne_top_of_le_ne_top (EReal.coe_ne_top lam) hv_le⟩

/-- Under `IsZeroMinimized`, lower semicontinuity, epigraph convexity, and $\lambda > 0$,
$\mathrm{pertSlope}\,h\,\lambda = 0$ if and only if $h$ vanishes identically on $[0, +\infty)$. -/
theorem pertSlope_eq_zero_iff {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) :
    pertSlope h lam = 0 ↔ ∀ x : ℝ, 0 ≤ x → h x = 0 := by
  refine ⟨fun htau ↦ ?_, fun hz ↦ pertSlope_eq_zero_of_eq_zero_on_nonneg hh hz lam⟩
  by_contra! hne
  obtain ⟨z₀, hz₀_pos, hz₀_sub⟩ :=
    exists_pos_Icc_subset_dom_fenchelConjugate_h hh hlsc hconv hne
  have hcont : ContinuousWithinAt
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) h z).toReal)
      (Set.Icc 0 z₀) 0 :=
    (continuousOn_fenchelConjugate_h hh).continuousWithinAt
      (hz₀_sub ⟨le_rfl, hz₀_pos.le⟩) |>.mono hz₀_sub
  have h0_lt : (TauCeti.fenchelConjugate (innerₗ ℝ) h 0).toReal < lam := by
    simpa [fenchelConjugate_h_zero hh] using hlam
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.1 hcont (lam - (TauCeti.fenchelConjugate (innerₗ ℝ) h 0).toReal)
      (sub_pos.2 h0_lt)
  set v : ℝ := min z₀ (δ / 2)
  have hv_pos : 0 < v := lt_min hz₀_pos (half_pos hδ_pos)
  have hv_mem : v ∈ Set.Icc 0 z₀ := ⟨hv_pos.le, min_le_left _ _⟩
  have hv_dist : dist v 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hv_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hv_real_lt : (TauCeti.fenchelConjugate (innerₗ ℝ) h v).toReal < lam := by
    have hd := hδ hv_mem hv_dist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hv_top := hz₀_sub hv_mem
  have hv_bot := (inGamma0_fenchelConjugate_h hh).ne_bot v
  have hv_le : TauCeti.fenchelConjugate (innerₗ ℝ) h v ≤ (lam : EReal) := by
    rw [← EReal.coe_toReal hv_top hv_bot, EReal.coe_le_coe_iff]
    exact hv_real_lt.le
  have hle_tau : (v : EReal) ≤ ((pertSlope h lam : ℝ) : EReal) := by
    rw [coe_pertSlope_eq_pertSlopeEReal hh hlam.le, pertSlopeEReal_def]
    exact le_iSup_mem ⟨hv_pos.le, hv_le⟩
  rw [htau, EReal.coe_le_coe_iff] at hle_tau
  linarith

/-- Under `IsZeroMinimized`, lower semicontinuity, epigraph convexity, and $\lambda > 0$,
$0 < \mathrm{pertSlope}\,h\,\lambda$ if and only if $h(x) \ne 0$ for some $x \ge 0$. -/
theorem pertSlope_pos_iff {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) :
    0 < pertSlope h lam ↔ ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (pertSlope_nonneg hh hlam.le), ne_comm, ne_eq,
    not_iff_not.2 (pertSlope_eq_zero_iff hh hlsc hconv hlam)]
  push Not
  rfl

/-- Under `IsZeroMinimized`, lower semicontinuity, epigraph convexity, and $\lambda > 0$,
$h^\star(\mathrm{pertSlope}\,h\,\lambda) \le \lambda$. -/
theorem fenchelConjugate_h_pertSlope_le {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.fenchelConjugate (innerₗ ℝ) h (pertSlope h lam) ≤ (lam : EReal) := by
  by_cases hz : ∀ x : ℝ, 0 ≤ x → h x = 0
  · rw [pertSlope_eq_zero_of_eq_zero_on_nonneg hh hz lam, fenchelConjugate_h_zero hh]
    exact EReal.coe_nonneg.2 hlam.le
  · push Not at hz
    have htau_pos : 0 < pertSlope h lam := (pertSlope_pos_iff hh hlsc hconv hlam).2 hz
    by_contra! hlt
    set τ : ℝ := pertSlope h lam
    have hnhds : {v : ℝ | (lam : EReal) < TauCeti.fenchelConjugate (innerₗ ℝ) h v} ∈ nhds τ :=
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ h).isOpen_preimage (lam : EReal)
        |>.mem_nhds hlt
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 hnhds
    set v : ℝ := max 0 (τ - δ / 2)
    have hv0 : 0 ≤ v := le_max_left _ _
    have hv_lt : v < τ := max_lt htau_pos (sub_lt_self τ (half_pos hδ_pos))
    have hv_ball : v ∈ Metric.ball τ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hv_lt), neg_sub]
      linarith [le_max_right (0 : ℝ) (τ - δ / 2)]
    have hv_gt : (lam : EReal) < TauCeti.fenchelConjugate (innerₗ ℝ) h v := hδ_sub hv_ball
    have hv_lt_sup : (v : EReal) < pertSlopeEReal h lam := by
      rw [← coe_pertSlope_eq_pertSlopeEReal hh hlam.le, EReal.coe_lt_coe_iff]
      exact hv_lt
    rw [pertSlopeEReal_def] at hv_lt_sup
    simp only [lt_iSup_iff, exists_prop] at hv_lt_sup
    obtain ⟨w, ⟨_, hw_le⟩, hvw⟩ := hv_lt_sup
    rw [EReal.coe_lt_coe_iff] at hvw
    have hw_top : TauCeti.fenchelConjugate (innerₗ ℝ) h w ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top lam) hw_le
    have hD_conv : Convex ℝ {u : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h u ≠ ⊤} :=
      TauCeti.convex_setOf_ne_top (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
    have h0_mem : (0 : ℝ) ∈ {u : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h u ≠ ⊤} := by
      simp [fenchelConjugate_h_zero hh]
    have hv_top : TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤ :=
      hD_conv.ordConnected.out h0_mem hw_top ⟨hv0, hvw.le⟩
    have hmono := monotoneOn_nonneg_fenchelConjugate_h hh ⟨hv0, hv_top⟩ ⟨hv0.trans hvw.le, hw_top⟩
      hvw.le
    exact not_le_of_gt hv_gt (hmono.trans hw_le)

/-- Under `IsZeroMinimized`, lower semicontinuity, epigraph convexity, and $\lambda > 0$,
$\mathrm{pertSlope}\,h\,\lambda \in \mathrm{dom}\,h^\star$. -/
theorem pertSlope_mem_dom_fenchelConjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.fenchelConjugate (innerₗ ℝ) h (pertSlope h lam) ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top lam) (fenchelConjugate_h_pertSlope_le hh hlsc hconv hlam)

/-- Under `IsZeroMinimized`, lower semicontinuity, epigraph convexity, $\lambda > 0$, and
$\mathrm{pertSlope}\,h\,\lambda < \mathrm{pertDomBound}\,h$, for any $v \ge 0$ one has
$h^\star(v) = \lambda$ if and only if $v = \mathrm{pertSlope}\,h\,\lambda$. -/
theorem fenchelConjugate_h_eq_iff_eq_pertSlope {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam)
    (hlt : (pertSlope h lam : EReal) < pertDomBound h)
    {v : ℝ} (hv : 0 ≤ v) :
    TauCeti.fenchelConjugate (innerₗ ℝ) h v = (lam : EReal) ↔ v = pertSlope h lam := by
  set τ : ℝ := pertSlope h lam
  have htau_nonneg : 0 ≤ τ := pertSlope_nonneg hh hlam.le
  have htau_top : TauCeti.fenchelConjugate (innerₗ ℝ) h τ ≠ ⊤ :=
    pertSlope_mem_dom_fenchelConjugate_h hh hlsc hconv hlam
  have htau_le : TauCeti.fenchelConjugate (innerₗ ℝ) h τ ≤ (lam : EReal) :=
    fenchelConjugate_h_pertSlope_le hh hlsc hconv hlam
  constructor
  · intro hv_eq
    have hv_le_tau : v ≤ τ := by
      have hle : (v : EReal) ≤ pertSlopeEReal h lam := by
        rw [pertSlopeEReal_def]
        exact le_iSup_mem ⟨hv, hv_eq.le⟩
      rwa [← coe_pertSlope_eq_pertSlopeEReal hh hlam.le, EReal.coe_le_coe_iff] at hle
    rcases eq_or_lt_of_le hv_le_tau with rfl | hv_lt
    · rfl
    · exfalso
      have hv_top : TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤ := by
        rw [hv_eq]
        exact EReal.coe_ne_top lam
      have hv_pos : 0 < TauCeti.fenchelConjugate (innerₗ ℝ) h v := by
        rw [hv_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
        exact hlam
      have hlt_tau := strictMonoOn_pos_fenchelConjugate_h hh hv hv_top hv_pos
        ⟨le_rfl, hv_top⟩ ⟨hv_lt.le, htau_top⟩ hv_lt
      rw [hv_eq] at hlt_tau
      exact not_le_of_gt hlt_tau htau_le
  · rintro rfl
    refine le_antisymm htau_le ?_
    by_contra! htau_lt
    have hlt' := hlt
    rw [pertDomBound_def] at hlt'
    simp only [lt_iSup_iff, exists_prop] at hlt'
    obtain ⟨w, ⟨hw0, hw_top⟩, htau_w⟩ := hlt'
    rw [EReal.coe_lt_coe_iff] at htau_w
    have hD_conv : Convex ℝ {u : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h u ≠ ⊤} :=
      TauCeti.convex_setOf_ne_top (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
    have hIcc_sub : Set.Icc τ w ⊆ {u : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h u ≠ ⊤} :=
      hD_conv.ordConnected.out htau_top hw_top
    have hcont : ContinuousOn
        (fun u ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) h u).toReal) (Set.Icc τ w) :=
      (continuousOn_fenchelConjugate_h hh).mono hIcc_sub
    have htau_real_lt : (TauCeti.fenchelConjugate (innerₗ ℝ) h τ).toReal < lam := by
      have htau_bot := (inGamma0_fenchelConjugate_h hh).ne_bot τ
      rw [← EReal.coe_toReal htau_top htau_bot, EReal.coe_lt_coe_iff] at htau_lt
      exact htau_lt
    have hlam_lt_w : lam < (TauCeti.fenchelConjugate (innerₗ ℝ) h w).toReal := by
      have hw_gt : (lam : EReal) < TauCeti.fenchelConjugate (innerₗ ℝ) h w := by
        by_contra! hw_le
        have hle : (w : EReal) ≤ pertSlopeEReal h lam := by
          rw [pertSlopeEReal_def]
          exact le_iSup_mem ⟨hw0, hw_le⟩
        rw [← coe_pertSlope_eq_pertSlopeEReal hh hlam.le, EReal.coe_le_coe_iff] at hle
        linarith
      have hw_bot := (inGamma0_fenchelConjugate_h hh).ne_bot w
      rw [← EReal.coe_toReal hw_top hw_bot, EReal.coe_lt_coe_iff] at hw_gt
      exact hw_gt
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc htau_w.le hcont
      ⟨htau_real_lt.le, hlam_lt_w.le⟩
    dsimp only at hu_eq
    have hu_top : TauCeti.fenchelConjugate (innerₗ ℝ) h u ≠ ⊤ := hIcc_sub hu_mem
    have hu_bot := (inGamma0_fenchelConjugate_h hh).ne_bot u
    have hu_ereal : TauCeti.fenchelConjugate (innerₗ ℝ) h u = (lam : EReal) := by
      rw [← EReal.coe_toReal hu_top hu_bot, hu_eq]
    have hu_le_tau : u ≤ τ := by
      have hle : (u : EReal) ≤ pertSlopeEReal h lam := by
        rw [pertSlopeEReal_def]
        exact le_iSup_mem ⟨htau_nonneg.trans hu_mem.1, hu_ereal.le⟩
      rwa [← coe_pertSlope_eq_pertSlopeEReal hh hlam.le, EReal.coe_le_coe_iff] at hle
    have hu_tau : u = τ := le_antisymm hu_le_tau hu_mem.1
    rw [hu_tau] at hu_eq
    linarith

end SlopeParameter

/-! ### Properties of $\mu = \mathrm{pertLimit}\,h\,\lambda$ and
$\kappa = \mathrm{pertRightSlope}\,h\,\lambda$ -/

section LimitAndRightSlope

/-- Under `IsZeroMinimized`, lower semicontinuity, epigraph convexity, and $\lambda > 0$,
$\mathrm{pertLimit}\,h\,\lambda \ge 0$. -/
theorem pertLimit_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) : 0 ≤ pertLimit h lam := by
  by_cases hz : ∀ x : ℝ, 0 ≤ x → h x = 0
  · rw [pertLimit_eq_top_of_eq_zero_on_nonneg hh hz lam]
    exact le_top
  · push Not at hz
    have htau_pos : 0 < pertSlope h lam := (pertSlope_pos_iff hh hlsc hconv hlam).2 hz
    by_cases hne : (TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) h) (pertSlope h lam)).Nonempty
    · rw [pertLimit_eq_iSup hne]
      obtain ⟨v, hv⟩ := hne
      have hv0 := nonneg_of_mem_subdifferential_pos (fenchelConjugate_h_zero hh)
        (fenchelConjugate_h_nonneg hh) htau_pos hv
      exact (EReal.coe_nonneg.2 hv0).trans (le_iSup_mem ⟨hv0, hv⟩)
    · rw [pertLimit_eq_top hne]
      exact le_top

/-- When $\mathrm{pertLimit}\,h\,\lambda < +\infty$, its real part coerces back to
$\mathrm{pertLimit}\,h\,\lambda$. -/
theorem coe_pertLimit_eq_of_lt_top {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) (hmu : pertLimit h lam < ⊤) :
    ((pertLimit h lam).toReal : EReal) = pertLimit h lam :=
  EReal.coe_toReal hmu.ne fun hb ↦
    absurd (hb ▸ pertLimit_nonneg hh hlsc hconv hlam) (not_le_of_gt (EReal.bot_lt_coe 0))

/-- Under `IsZeroMinimized`, lower semicontinuity, epigraph convexity, and $\lambda > 0$, if
$\mu = \mathrm{pertLimit}\,h\,\lambda < +\infty$, then $\mu \in \partial h^\star(\tau)$. -/
theorem mem_subdifferential_fenchelConjugate_h_of_pertLimit_lt_top {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) (hmu : pertLimit h lam < ⊤) :
    (pertLimit h lam).toReal ∈
      TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h)
        (pertSlope h lam) := by
  set τ : ℝ := pertSlope h lam
  set S : Set ℝ :=
    TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h) τ
  have hne : S.Nonempty := by
    by_contra hempty
    exact hmu.ne (pertLimit_eq_top hempty)
  set Splus : Set ℝ := Set.Ici 0 ∩ S
  have hSplus_ne : Splus.Nonempty := by
    rcases eq_or_lt_of_le (pertSlope_nonneg hh hlam.le) with h0 | hpos
    · refine ⟨0, le_rfl, ?_⟩
      simp only [S, τ, ← h0]
      exact zero_mem_subdifferential_fenchelConjugate_h hh
    · obtain ⟨v, hv⟩ := hne
      have hv0 := nonneg_of_mem_subdifferential_pos (fenchelConjugate_h_zero hh)
        (fenchelConjugate_h_nonneg hh) hpos hv
      exact ⟨v, hv0, hv⟩
  have hcoe : ((pertLimit h lam).toReal : EReal) = pertLimit h lam :=
    coe_pertLimit_eq_of_lt_top hh hlsc hconv hlam hmu
  have hSplus_bdd : BddAbove Splus := by
    refine ⟨(pertLimit h lam).toReal, fun v ⟨hv0, hvS⟩ ↦ ?_⟩
    have hle : (v : EReal) ≤ pertLimit h lam := by
      rw [pertLimit_eq_iSup hne]
      exact le_iSup_mem ⟨hv0, hvS⟩
    rwa [← hcoe, EReal.coe_le_coe_iff] at hle
  have hS_closed : IsClosed S :=
    TauCeti.isClosed_subdifferential (innerₗ ℝ)
      (fun x : ℝ ↦ (continuous_const.inner continuous_id).congr fun y ↦
        (innerₗ_apply_apply x y).symm)
      (TauCeti.fenchelConjugate (innerₗ ℝ) h) τ
  have hSplus_closed : IsClosed Splus := isClosed_Ici.inter hS_closed
  have hsup_mem : sSup Splus ∈ Splus :=
    hSplus_closed.csSup_mem hSplus_ne hSplus_bdd
  have hsup_eq : sSup Splus = (pertLimit h lam).toReal := by
    refine le_antisymm (csSup_le hSplus_ne fun v ⟨hv0, hvS⟩ ↦ ?_) ?_
    · have hle : (v : EReal) ≤ pertLimit h lam := by
        rw [pertLimit_eq_iSup hne]
        exact le_iSup_mem ⟨hv0, hvS⟩
      rwa [← hcoe, EReal.coe_le_coe_iff] at hle
    · have hle : pertLimit h lam ≤ ((sSup Splus : ℝ) : EReal) := by
        rw [pertLimit_eq_iSup hne]
        refine iSup₂_le fun v ⟨hv0, hvS⟩ ↦ EReal.coe_le_coe_iff.2 ?_
        exact le_csSup hSplus_bdd ⟨hv0, hvS⟩
      rwa [← hcoe, EReal.coe_le_coe_iff] at hle
  rw [← hsup_eq]
  exact hsup_mem.2

/-- Under `IsZeroMinimized`, lower semicontinuity, epigraph convexity, and $\lambda > 0$, if
$\mathrm{pertLimit}\,h\,\lambda < +\infty$, then
$0 < \mathrm{pertSlope}\,h\,\lambda < \mathrm{pertDomBound}\,h$. -/
theorem pertSlope_pos_and_lt_pertDomBound_of_pertLimit_lt_top {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) (hmu : pertLimit h lam < ⊤) :
    0 < pertSlope h lam ∧ (pertSlope h lam : EReal) < pertDomBound h := by
  have hne_zero : ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0 := by
    by_contra! hz
    exact hmu.ne (pertLimit_eq_top_of_eq_zero_on_nonneg hh hz lam)
  have htau_pos : 0 < pertSlope h lam := (pertSlope_pos_iff hh hlsc hconv hlam).2 hne_zero
  refine ⟨htau_pos, ?_⟩
  set φ : ℝ → EReal := TauCeti.fenchelConjugate (innerₗ ℝ) h
  set τ : ℝ := pertSlope h lam
  have htau_le_beta : (τ : EReal) ≤ pertDomBound h := pertSlope_le_pertDomBound hh hlam.le
  have hne_int : (interior {y : ℝ | φ y ≠ ⊤}).Nonempty := by
    refine ⟨τ / 2, Ioo_zero_pertDomBound_subset_interior_dom_fenchelConjugate_h hh hlsc hconv
      (half_pos htau_pos) ?_⟩
    exact (EReal.coe_lt_coe_iff.2 (half_lt_self htau_pos)).trans_le htau_le_beta
  have hmem_sub := mem_subdifferential_fenchelConjugate_h_of_pertLimit_lt_top hh hlsc hconv hlam hmu
  have hbdd : Bornology.IsBounded (TauCeti.subdifferential (innerₗ ℝ) φ τ) := by
    refine (Metric.isBounded_Icc 0 (pertLimit h lam).toReal).subset fun v hv ↦ ⟨?_, ?_⟩
    · exact nonneg_of_mem_subdifferential_pos (fenchelConjugate_h_zero hh)
        (fenchelConjugate_h_nonneg hh) htau_pos hv
    · have hv0 := nonneg_of_mem_subdifferential_pos (fenchelConjugate_h_zero hh)
        (fenchelConjugate_h_nonneg hh) htau_pos hv
      have hle : (v : EReal) ≤ pertLimit h lam := by
        rw [pertLimit_eq_iSup ⟨_, hmem_sub⟩]
        exact le_iSup_mem ⟨hv0, hv⟩
      rwa [← coe_pertLimit_eq_of_lt_top hh hlsc hconv hlam hmu, EReal.coe_le_coe_iff] at hle
  have htau_int : τ ∈ interior {y : ℝ | φ y ≠ ⊤} :=
    VariationalAnalysis.mem_interior_effectiveDomain_of_bdd_subdifferential
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
      (inGamma0_fenchelConjugate_h hh).ne_bot hne_int ⟨_, hmem_sub⟩ hbdd
  have hmem : τ ∈ (interior {y : ℝ | φ y ≠ ⊤} \ {0}) ∩ Set.Ici 0 :=
    ⟨⟨htau_int, htau_pos.ne'⟩, htau_pos.le⟩
  rw [interior_dom_fenchelConjugate_h_sdiff_zero_inter_nonneg hh hlsc hconv] at hmem
  exact hmem.2

/-- Under `IsZeroMinimized`, lower semicontinuity, epigraph convexity, and $\lambda > 0$, if
$\mu = \mathrm{pertLimit}\,h\,\lambda < +\infty$, then $h(\mu) = \tau\mu - \lambda$. -/
theorem apply_h_pertLimit_eq {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) (hmu : pertLimit h lam < ⊤) :
    h (pertLimit h lam).toReal =
      ((pertSlope h lam * (pertLimit h lam).toReal - lam : ℝ) : EReal) := by
  have hmem := mem_subdifferential_fenchelConjugate_h_of_pertLimit_lt_top hh hlsc hconv hlam hmu
  have hfy := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ ℝ) hmem
  have hbiconj : TauCeti.fenchelConjugate (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) h) (pertLimit h lam).toReal =
      h (pertLimit h lam).toReal :=
    congrFun
      (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hh.ne_bot)
      (pertLimit h lam).toReal
  obtain ⟨htau_pos, htau_lt⟩ :=
    pertSlope_pos_and_lt_pertDomBound_of_pertLimit_lt_top hh hlsc hconv hlam hmu
  have hconj_eq :=
    (fenchelConjugate_h_eq_iff_eq_pertSlope hh hlsc hconv hlam htau_lt htau_pos.le).2 rfl
  rw [hbiconj, hconj_eq] at hfy
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub] at hfy
  rw [hfy, mul_comm]

/-- Under `IsZeroMinimized`, lower semicontinuity, epigraph convexity, and $\lambda > 0$,
$\mathrm{pertLimit}\,h\,\lambda > 0$. -/
theorem pertLimit_pos {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) : 0 < pertLimit h lam := by
  rcases eq_or_ne (pertLimit h lam) ⊤ with htop | htop
  · rw [htop]
    exact EReal.coe_lt_top 0
  · have hmu : pertLimit h lam < ⊤ := lt_top_iff_ne_top.2 htop
    have hh_eq := apply_h_pertLimit_eq hh hlsc hconv hlam hmu
    have hnonneg := hh.nonneg (pertLimit h lam).toReal
    rw [hh_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hnonneg
    obtain ⟨htau_pos, _⟩ :=
      pertSlope_pos_and_lt_pertDomBound_of_pertLimit_lt_top hh hlsc hconv hlam hmu
    have hmul_pos : 0 < pertSlope h lam * (pertLimit h lam).toReal := by linarith
    have htoReal_pos : 0 < (pertLimit h lam).toReal := pos_of_mul_pos_right hmul_pos htau_pos.le
    rw [← coe_pertLimit_eq_of_lt_top hh hlsc hconv hlam hmu, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff]
    exact htoReal_pos

/-- Under `IsZeroMinimized`, lower semicontinuity, epigraph convexity, and $\lambda > 0$, if
$\mu = \mathrm{pertLimit}\,h\,\lambda < +\infty$, then $\tau \in \partial h(\mu)$. -/
theorem pertSlope_mem_subdifferential_h_of_pertLimit_lt_top {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) (hmu : pertLimit h lam < ⊤) :
    pertSlope h lam ∈ TauCeti.subdifferential (innerₗ ℝ) h (pertLimit h lam).toReal := by
  have hmem := mem_subdifferential_fenchelConjugate_h_of_pertLimit_lt_top hh hlsc hconv hlam hmu
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp
  have hbiconj : TauCeti.fenchelConjugate (innerₗ ℝ).flip
      (TauCeti.fenchelConjugate (innerₗ ℝ) h) (pertLimit h lam).toReal =
      h (pertLimit h lam).toReal := by
    rw [hflip]
    exact congrFun
      (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hh.ne_bot)
      (pertLimit h lam).toReal
  rw [← TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ ℝ) hbiconj, hflip]
  exact hmem

/-- Under `IsZeroMinimized`, lower semicontinuity, epigraph convexity, and $\lambda > 0$, if
$\mathrm{pertLimit}\,h\,\lambda < +\infty$, then
$\mathrm{pertSlope}\,h\,\lambda \le \mathrm{pertRightSlope}\,h\,\lambda$. -/
theorem pertSlope_le_pertRightSlope {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) (hmu : pertLimit h lam < ⊤) :
    (pertSlope h lam : EReal) ≤ pertRightSlope h lam := by
  rw [pertRightSlope_eq_iSup hmu]
  exact le_iSup_mem ⟨pertSlope_nonneg hh hlam.le,
    pertSlope_mem_subdifferential_h_of_pertLimit_lt_top hh hlsc hconv hlam hmu⟩

end LimitAndRightSlope

/-! ### Level-set partition of $(0, \beta)$ -/

section Partition

/-- Level-set partition of $(0, \mathrm{pertDomBound}\,h)$ for $h^\star$ relative to $\lambda > 0$
when $h$ is not identically zero on $[0, +\infty)$. -/
theorem fenchelConjugate_h_partition {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) (hne : ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0)
    {v : ℝ} (hv0 : 0 < v) (hv : (v : EReal) < pertDomBound h) :
    (v < pertSlope h lam → TauCeti.fenchelConjugate (innerₗ ℝ) h v < (lam : EReal)) ∧
    (v = pertSlope h lam → TauCeti.fenchelConjugate (innerₗ ℝ) h v = (lam : EReal)) ∧
    (pertSlope h lam < v → (lam : EReal) < TauCeti.fenchelConjugate (innerₗ ℝ) h v) := by
  have htau_pos := (pertSlope_pos_iff hh hlsc hconv hlam).2 hne
  have hv_top := Ico_pertDomBound_subset_dom_fenchelConjugate_h hh hlsc hconv hv0.le hv
  have htau_top := pertSlope_mem_dom_fenchelConjugate_h hh hlsc hconv hlam
  have htau_le := fenchelConjugate_h_pertSlope_le hh hlsc hconv hlam
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · rcases eq_or_lt_of_le (fenchelConjugate_h_nonneg hh v) with hv_zero | hv_pos
    · rw [← hv_zero, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact hlam
    · exact (strictMonoOn_pos_fenchelConjugate_h hh hv0.le hv_top hv_pos
        ⟨le_rfl, hv_top⟩ ⟨hlt.le, htau_top⟩ hlt).trans_le htau_le
  · have hlt : (pertSlope h lam : EReal) < pertDomBound h := heq ▸ hv
    exact (fenchelConjugate_h_eq_iff_eq_pertSlope hh hlsc hconv hlam hlt hv0.le).2 heq
  · have hlt : (pertSlope h lam : EReal) < pertDomBound h :=
      (EReal.coe_lt_coe_iff.2 hgt).trans hv
    have htau_eq : TauCeti.fenchelConjugate (innerₗ ℝ) h (pertSlope h lam) = (lam : EReal) :=
      (fenchelConjugate_h_eq_iff_eq_pertSlope hh hlsc hconv hlam hlt htau_pos.le).2 rfl
    have htau_conj_pos : 0 < TauCeti.fenchelConjugate (innerₗ ℝ) h (pertSlope h lam) := by
      rw [htau_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact hlam
    rw [← htau_eq]
    exact strictMonoOn_pos_fenchelConjugate_h hh htau_pos.le htau_top htau_conj_pos
      ⟨le_rfl, htau_top⟩ ⟨hgt.le, hv_top⟩ hgt

/-- On $(0, \mathrm{pertDomBound}\,h)$, if $v < \mathrm{pertSlope}\,h\,\lambda$, then
$h^\star(v) < \lambda$. -/
theorem fenchelConjugate_h_lt_of_lt_pertSlope {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) (hne : ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0)
    {v : ℝ} (hv0 : 0 < v) (hv : (v : EReal) < pertDomBound h)
    (hlt : v < pertSlope h lam) :
    TauCeti.fenchelConjugate (innerₗ ℝ) h v < (lam : EReal) :=
  (fenchelConjugate_h_partition hh hlsc hconv hlam hne hv0 hv).1 hlt

/-- On $(0, \mathrm{pertDomBound}\,h)$, if $v = \mathrm{pertSlope}\,h\,\lambda$, then
$h^\star(v) = \lambda$. -/
theorem fenchelConjugate_h_eq_of_eq_pertSlope {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) (hne : ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0)
    {v : ℝ} (hv0 : 0 < v) (hv : (v : EReal) < pertDomBound h)
    (heq : v = pertSlope h lam) :
    TauCeti.fenchelConjugate (innerₗ ℝ) h v = (lam : EReal) :=
  (fenchelConjugate_h_partition hh hlsc hconv hlam hne hv0 hv).2.1 heq

/-- On $(0, \mathrm{pertDomBound}\,h)$, if $\mathrm{pertSlope}\,h\,\lambda < v$, then
$\lambda < h^\star(v)$. -/
theorem lt_fenchelConjugate_h_of_pertSlope_lt {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) (hne : ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0)
    {v : ℝ} (hv0 : 0 < v) (hv : (v : EReal) < pertDomBound h)
    (hgt : pertSlope h lam < v) :
    (lam : EReal) < TauCeti.fenchelConjugate (innerₗ ℝ) h v :=
  (fenchelConjugate_h_partition hh hlsc hconv hlam hne hv0 hv).2.2 hgt

end Partition

end Papers.arxiv_2506_03974
