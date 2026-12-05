module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Ngoc Kien, Nguyen Van Tuyen, Tran Van
   Nghi, "Directional Subdifferentials at Infinity and Its Applications", arXiv:2510.09179,
   https://arxiv.org/abs/2510.09179. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfinitySubdiff
public import PaperLib.Optimization.VariationalAnalysis.InfinityLipschitz
public import PaperLib.Optimization.VariationalAnalysis.InfinitySubdiffCalculus

import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Section 2: Preliminaries

Formalization of Section 2 (Preliminaries) of *Directional Subdifferentials at Infinity and Its
Applications* on `EuclideanSpace ℝ (Fin n)` over canonical `VariationalAnalysis` carriers,
verified under standard Lean axioms:

1. **Normal cones and subdifferentials**: Fréchet normal cone `innerFrechetNormalCone`, limiting
   normal cone `innerLimitingNormalCone`, Fréchet subdifferential `innerFrechetSubdiff`, limiting
   subdifferential `innerLimitingSubdiff`, singular subdifferential `innerHorizonSubdiff`, and
   indicator function identities.
2. **Nonsmooth Fermat's rule and Ekeland's variational principle**: necessary optimality condition
   at a local minimum of a proper extended-real function, and Ekeland's variational principle on
   `EuclideanSpace ℝ (Fin n)` for proper lower semicontinuous bounded-below extended-real
   functions.
3. **Normal cones, subdifferentials, and Lipschitzness at infinity**: global normal cone at
   infinity `normalConeAtInfinity`, coordinate-infinity normal cones `coordInfNormalCone`, limiting
   and boundary-unboundedness characterizations (`Kim-Tung-Son-23` Propositions 3.5–3.6), global
   limiting and singular subdifferentials at infinity `limitingSubdiffAtInfinity` and
   `horizonSubdiffAtInfinity`, sequential outer-limit characterizations, indicator identities at
   infinity, and global Lipschitzness at infinity `IsLipschitzAtInfinity` (`pro52`).
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2510_09179

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma innerFrechetSubdiff_iff_prodLp_mem_innerFrechetNormalCone_epigraph
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {x g : H} {r : ℝ}
    (hr : f x = (r : EReal)) :
    g ∈ innerFrechetSubdiff f x ↔
      WithLp.toLp 2 (g, (-1 : ℝ)) ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x, r)) := by
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] (H × ℝ) := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  have hlin : (innerSL ℝ (WithLp.toLp 2 (g, (-1 : ℝ)))).comp
      (e.symm : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) =
      epigraphLinear (innerSL ℝ g) := by
    refine ContinuousLinearMap.ext fun q ↦ ?_
    rcases q with ⟨v, s⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, innerSL_apply_apply,
      epigraphLinear_apply, e, WithLp.prodContinuousLinearEquiv_symm_apply,
      WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hr,
    ← hlin]
  change (innerSL ℝ (WithLp.toLp 2 (g, (-1 : ℝ)))).comp
      (e.symm : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) ∈
    frechetNormalCone (epigraph f) (e (WithLp.toLp 2 (x, r))) ↔ _
  rw [← mem_frechetNormalCone_preimage_iff e, mem_innerFrechetNormalCone_iff]
  rfl

/-! ### Normal Cones and Subdifferentials -/

section Subdifferentials

variable {n : ℕ}

/-- Every Fréchet normal vector belongs to the limiting normal cone on
`EuclideanSpace ℝ (Fin n)`. -/
theorem innerFrechetNormalCone_subset_innerLimitingNormalCone_eucl
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (xBar : EuclideanSpace ℝ (Fin n)) :
    innerFrechetNormalCone Ω xBar ⊆ innerLimitingNormalCone Ω xBar :=
  innerFrechetNormalCone_subset_innerLimitingNormalCone Ω xBar

/-- Epigraph normal-cone characterization of the Fréchet subdifferential on
`EuclideanSpace ℝ (Fin n)`. -/
theorem mem_innerFrechetSubdiff_iff_epigraph {f : EuclideanSpace ℝ (Fin n) → EReal}
    {xBar v : EuclideanSpace ℝ (Fin n)} (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) :
    v ∈ innerFrechetSubdiff f xBar ↔
      WithLp.toLp 2 (v, (-1 : ℝ)) ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (xBar, (f xBar).toReal)) :=
  innerFrechetSubdiff_iff_prodLp_mem_innerFrechetNormalCone_epigraph
    (EReal.coe_toReal htop hbot).symm

/-- Epigraph normal-cone characterization of the limiting subdifferential on
`EuclideanSpace ℝ (Fin n)`. -/
theorem mem_innerLimitingSubdiff_iff_epigraph {f : EuclideanSpace ℝ (Fin n) → EReal}
    {xBar v : EuclideanSpace ℝ (Fin n)} (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) :
    v ∈ innerLimitingSubdiff f xBar ↔
      WithLp.toLp 2 (v, (-1 : ℝ)) ∈ innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (xBar, (f xBar).toReal)) :=
  mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
    (EReal.coe_toReal htop hbot).symm

/-- Sequential characterization of the singular subdifferential on `EuclideanSpace ℝ (Fin n)`. -/
theorem mem_innerHorizonSubdiff_iff_seq {f : EuclideanSpace ℝ (Fin n) → EReal}
    {xBar v : EuclideanSpace ℝ (Fin n)} :
    v ∈ innerHorizonSubdiff f xBar ↔ f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
      ∃ (u d : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ),
        (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
        (∀ k, d k ∈ innerFrechetSubdiff f (u k)) ∧ Tendsto u atTop (𝓝 xBar) ∧
        Tendsto (fun k ↦ (f (u k)).toReal) atTop (𝓝 (f xBar).toReal) ∧
        Tendsto (fun k ↦ t k • d k) atTop (𝓝 v) :=
  mem_innerHorizonSubdiff_iff_exists_seq

/-- Every Fréchet subgradient belongs to the limiting subdifferential on
`EuclideanSpace ℝ (Fin n)`. -/
theorem innerFrechetSubdiff_subset_innerLimitingSubdiff_eucl
    (f : EuclideanSpace ℝ (Fin n) → EReal) (xBar : EuclideanSpace ℝ (Fin n)) :
    innerFrechetSubdiff f xBar ⊆ innerLimitingSubdiff f xBar :=
  innerFrechetSubdiff_subset_innerLimitingSubdiff f xBar

/-- At any `xBar ∈ Ω`, the limiting subdifferential of the indicator `charIndicator Ω` equals
`innerLimitingNormalCone Ω xBar`. -/
theorem innerLimitingSubdiff_charIndicator_eq_eucl
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ Ω) :
    innerLimitingSubdiff (charIndicator Ω) xBar = innerLimitingNormalCone Ω xBar := by
  ext v
  rw [mem_innerLimitingSubdiff_iff, mem_innerLimitingNormalCone_iff]
  exact mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hxBar

/-- At any `xBar ∈ Ω`, the singular subdifferential of the indicator `charIndicator Ω` equals
`innerLimitingNormalCone Ω xBar`. -/
theorem innerHorizonSubdiff_charIndicator_eq_eucl
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ Ω) :
    innerHorizonSubdiff (charIndicator Ω) xBar = innerLimitingNormalCone Ω xBar := by
  ext v
  constructor
  · intro hv
    obtain ⟨_, _, u, d, t, ht_pos, _, hd_mem, hu_lim, _, htd_lim⟩ :=
      mem_innerHorizonSubdiff_iff_exists_seq.1 hv
    have hd_norm : ∀ k, d k ∈ innerFrechetNormalCone Ω (u k) := fun k ↦ by
      rw [mem_innerFrechetNormalCone_iff,
        ← mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone]
      exact hd_mem k
    exact mem_innerLimitingNormalCone_iff_exists_seq.2
      ⟨u, fun k ↦ t k • d k, fun k ↦ (hd_norm k).1, hu_lim, htd_lim,
        fun k ↦ smul_mem_innerFrechetNormalCone (ht_pos k).le (hd_norm k)⟩
  · intro hv
    obtain ⟨u, d, huΩ, hu_lim, hd_lim, hd_norm⟩ :=
      mem_innerLimitingNormalCone_iff_exists_seq.1 hv
    refine mem_innerHorizonSubdiff_iff_exists_seq.2
      ⟨charIndicator_ne_bot Ω xBar, by simp [hxBar],
        u, fun k ↦ ((k : ℝ) + 1) • d k, fun k ↦ (1 : ℝ) / ((k : ℝ) + 1),
        inv_nat_pos, tendsto_inv_nat, fun k ↦ ?_, hu_lim, ?_, ?_⟩
    · rw [mem_innerFrechetSubdiff_iff,
        mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
        ← mem_innerFrechetNormalCone_iff]
      exact smul_mem_innerFrechetNormalCone (by positivity) (hd_norm k)
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [charIndicator_of_mem (huΩ k), charIndicator_of_mem hxBar]
    · refine hd_lim.congr fun k ↦ ?_
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [smul_smul, one_div_mul_cancel hk.ne', one_smul]

end Subdifferentials

/-! ### Nonsmooth Fermat Rule and Ekeland Variational Principle -/

section OptimalityAndEkeland

variable {n : ℕ}

/-- **Nonsmooth Fermat's rule**: if a proper extended-real function `f` on
`EuclideanSpace ℝ (Fin n)` has a local minimum at `xBar` (`f xBar ≠ ⊥ ∧ f xBar ≠ ⊤`), then
`0 ∈ innerFrechetSubdiff f xBar`. -/
theorem zero_mem_innerFrechetSubdiff_of_isLocalMin {f : EuclideanSpace ℝ (Fin n) → EReal}
    {xBar : EuclideanSpace ℝ (Fin n)} (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤)
    (hmin : IsLocalMin f xBar) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ innerFrechetSubdiff f xBar := by
  rw [mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hmin
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hle : f xBar ≤ f y := hball (by simpa [dist_eq_norm] using hy)
  have hfx : f xBar = ((f xBar).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  have hreal : (f xBar).toReal + ⟪(0 : EuclideanSpace ℝ (Fin n)), y - xBar⟫_ℝ - ε * ‖y - xBar‖ ≤
      (f xBar).toReal := by
    simp only [inner_zero_left, add_zero, sub_le_self_iff]
    exact mul_nonneg hε.le (norm_nonneg _)
  exact (EReal.coe_le_coe_iff.2 hreal).trans (hfx ▸ hle)

/-- **Nonsmooth Fermat's rule (limiting subdifferential)**: if a proper extended-real function `f`
on `EuclideanSpace ℝ (Fin n)` has a local minimum at `xBar`, then
`0 ∈ innerLimitingSubdiff f xBar`. -/
theorem zero_mem_innerLimitingSubdiff_of_isLocalMin {f : EuclideanSpace ℝ (Fin n) → EReal}
    {xBar : EuclideanSpace ℝ (Fin n)} (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤)
    (hmin : IsLocalMin f xBar) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ innerLimitingSubdiff f xBar :=
  innerFrechetSubdiff_subset_innerLimitingSubdiff f xBar
    (zero_mem_innerFrechetSubdiff_of_isLocalMin hbot htop hmin)

/-- **Ekeland's variational principle** for proper lower semicontinuous bounded-below functions
`f : EuclideanSpace ℝ (Fin n) → EReal`. -/
theorem exists_ekeland_ereal {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin n)} (hu : f u ≤ sInf (Set.range f) + (ε : EReal)) :
    ∃ v : EuclideanSpace ℝ (Fin n), f v ≤ f u ∧ ‖v - u‖ ≤ lam ∧
      ∀ x, f v ≤ f x + (((ε / lam) * ‖x - v‖ : ℝ) : EReal) := by
  by_cases hu_top : f u = ⊤
  · refine ⟨u, le_rfl, by simp [hlam.le], fun x ↦ ?_⟩
    have hinf_le : sInf (Set.range f) ≤ f x := sInf_le ⟨x, rfl⟩
    have htop_le : (⊤ : EReal) ≤ f x + (ε : EReal) :=
      hu_top ▸ hu.trans (add_le_add hinf_le le_rfl)
    have hfx_top : f x = ⊤ := by
      by_contra hfx
      have hfx_eq : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hfx (hbot x)).symm
      rw [hfx_eq, ← EReal.coe_add, top_le_iff] at htop_le
      exact EReal.coe_ne_top _ htop_le
    rw [hu_top, hfx_top]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))
  · obtain ⟨m, hm⟩ := hbdd
    let S : Set (EuclideanSpace ℝ (Fin n)) := {x | f x ≤ f u}
    have hS_cl : IsClosed S := by
      have heq : S = {x | f u < f x}ᶜ := by
        ext x
        simp [S]
      rw [heq]
      exact (hf.isOpen_preimage (f u)).isClosed_compl
    have : CompleteSpace S := hS_cl.completeSpace_coe
    let φ : S → ℝ := fun z ↦ (f z.1).toReal
    have hz_eq : ∀ z : S, f z.1 = (φ z : EReal) := fun z ↦
      (EReal.coe_toReal (ne_top_of_le_ne_top hu_top z.2) (hbot z.1)).symm
    have hφ_lsc : LowerSemicontinuous φ := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro r
      change IsOpen {z : S | r < φ z}
      have hpre : {z : S | r < φ z} = Subtype.val ⁻¹' {x | (r : EReal) < f x} := by
        ext z
        simp only [mem_ofPred_eq, mem_preimage, hz_eq z, EReal.coe_lt_coe_iff]
      rw [hpre]
      exact (hf.isOpen_preimage (r : EReal)).preimage continuous_subtype_val
    have hφ_bdd : BddBelow (Set.range φ) := by
      refine ⟨m, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact EReal.coe_le_coe_iff.1 ((hz_eq z) ▸ hm z.1)
    let u₀ : S := ⟨u, show f u ≤ f u from le_rfl⟩
    obtain ⟨v₀, hv₀_le, hv₀_min⟩ :=
      hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd (div_pos hε hlam) u₀
    refine ⟨v₀.1, v₀.2, ?_, fun x ↦ ?_⟩
    · have hinf_v : sInf (Set.range f) ≤ f v₀.1 := sInf_le ⟨v₀.1, rfl⟩
      have hu_v : φ u₀ ≤ φ v₀ + ε := by
        have h1 : ((φ u₀ : ℝ) : EReal) ≤ ((φ v₀ + ε : ℝ) : EReal) := by
          rw [← hz_eq u₀, EReal.coe_add, ← hz_eq v₀]
          exact hu.trans (add_le_add hinf_v le_rfl)
        exact EReal.coe_le_coe_iff.1 h1
      have h1 : (ε / lam) * dist v₀ u₀ ≤ ε := by linarith
      rw [Subtype.dist_eq, dist_eq_norm, div_mul_eq_mul_div, div_le_iff₀ hlam] at h1
      nlinarith
    · by_cases hxS : x ∈ S
      · let z₀ : S := ⟨x, hxS⟩
        have hreal : φ v₀ ≤ φ z₀ + (ε / lam) * ‖x - v₀.1‖ := by
          by_cases hzv : z₀ = v₀
          · subst hzv
            simp [mul_nonneg (div_pos hε hlam).le (norm_nonneg _)]
          · have hlt := hv₀_min z₀ hzv
            rw [Subtype.dist_eq, dist_eq_norm] at hlt
            exact hlt.le
        rw [hz_eq v₀, hz_eq z₀, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact hreal
      · have hux : f u ≤ f x := le_of_not_ge hxS
        have hnn : (0 : EReal) ≤ (((ε / lam) * ‖x - v₀.1‖ : ℝ) : EReal) :=
          EReal.coe_nonneg.2 (mul_nonneg (div_pos hε hlam).le (norm_nonneg _))
        calc f v₀.1 ≤ f u := v₀.2
          _ ≤ f x := hux
          _ = f x + 0 := (add_zero _).symm
          _ ≤ f x + (((ε / lam) * ‖x - v₀.1‖ : ℝ) : EReal) := add_le_add le_rfl hnn

/-- **Ekeland's variational principle** stated with the pointwise `ε`-optimality hypothesis
`∀ x, f u ≤ f x + (ε : EReal)`. -/
theorem exists_ekeland_ereal_of_forall_le {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ∀ x, f u ≤ f x + (ε : EReal)) :
    ∃ v : EuclideanSpace ℝ (Fin n), f v ≤ f u ∧ ‖v - u‖ ≤ lam ∧
      ∀ x, f v ≤ f x + (((ε / lam) * ‖x - v‖ : ℝ) : EReal) := by
  refine exists_ekeland_ereal hf hbot hbdd hε hlam ?_
  by_cases hu_top : f u = ⊤
  · have hinf_top : sInf (Set.range f) = ⊤ := by
      refine top_le_iff.1 (le_sInf ?_)
      rintro _ ⟨x, rfl⟩
      have htop_le : (⊤ : EReal) ≤ f x + (ε : EReal) := hu_top ▸ hu x
      by_contra hfx
      have hfx_ne : f x ≠ ⊤ := fun htop ↦ hfx (top_le_iff.2 htop)
      have hfx_eq : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hfx_ne (hbot x)).symm
      rw [hfx_eq, ← EReal.coe_add, top_le_iff] at htop_le
      exact EReal.coe_ne_top _ htop_le
    simp [hu_top, hinf_top]
  · have hu_eq : f u = ((f u).toReal : EReal) := (EReal.coe_toReal hu_top (hbot u)).symm
    have hle_inf : (((f u).toReal - ε : ℝ) : EReal) ≤ sInf (Set.range f) := by
      refine le_sInf ?_
      rintro _ ⟨x, rfl⟩
      by_cases hfx : f x = ⊤
      · rw [hfx]; exact le_top
      · have hfx_eq : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hfx (hbot x)).symm
        have h1 : ((f u).toReal : EReal) ≤ (((f x).toReal + ε : ℝ) : EReal) := by
          rw [← hu_eq]
          exact (hu x).trans_eq (by conv_lhs => rw [hfx_eq]; rw [← EReal.coe_add])
        rw [EReal.coe_le_coe_iff] at h1
        rw [hfx_eq]
        exact EReal.coe_le_coe_iff.2 (by linarith)
    calc f u = ((f u).toReal : EReal) := hu_eq
      _ = (((f u).toReal - ε + ε : ℝ) : EReal) := by congr 1; ring
      _ = (((f u).toReal - ε : ℝ) : EReal) + (ε : EReal) := EReal.coe_add _ _
      _ ≤ sInf (Set.range f) + (ε : EReal) := add_le_add hle_inf le_rfl

end OptimalityAndEkeland

/-! ### Normal Cones, Subdifferentials, and Lipschitzness at Infinity -/

section InfinityPreliminaries

variable {n : ℕ}

/-- Membership characterization of the normal cone at infinity `normalConeAtInfinity Ω` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem mem_normalConeAtInfinity_iff_eucl {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ normalConeAtInfinity Ω ↔
      ∃ (x d : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, x k ∈ Ω) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
        (∀ k, d k ∈ innerFrechetNormalCone Ω (x k)) ∧ Tendsto d atTop (𝓝 ξ) :=
  mem_normalConeAtInfinity_iff

/-- Limiting-normal outer-limit characterization of `normalConeAtInfinity Ω` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem normalConeAtInfinity_eq_limsup_limiting (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    normalConeAtInfinity Ω =
      {ξ : EuclideanSpace ℝ (Fin n) | ∃ (x d : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, d k ∈ innerLimitingNormalCone Ω (x k)) ∧
        Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto d atTop (𝓝 ξ)} := by
  ext ξ
  constructor
  · rintro ⟨x, d, _, hx_inf, hd, hd_lim⟩
    exact ⟨x, d, fun k ↦ innerFrechetNormalCone_subset_innerLimitingNormalCone Ω (x k) (hd k),
      hx_inf, hd_lim⟩
  · rintro ⟨x, d, hd, hx_inf, hd_lim⟩
    have hstep : ∀ k : ℕ, ∃ (z η : EuclideanSpace ℝ (Fin n)),
        η ∈ innerFrechetNormalCone Ω z ∧
        ‖z - x k‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ∧ ‖η - d k‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨x', d', _, hx'_lim, hd'_lim, hd'⟩ :=
        mem_innerLimitingNormalCone_iff_exists_seq.1 (hd k)
      obtain ⟨m, hm1, hm2⟩ :=
        ((hx'_lim.eventually (Metric.ball_mem_nhds (x k) (inv_nat_pos k))).and
          (hd'_lim.eventually (Metric.ball_mem_nhds (d k) (inv_nat_pos k)))).exists
      exact ⟨x' m, d' m, hd' m, le_of_lt (by simpa [dist_eq_norm] using Metric.mem_ball.1 hm1),
        le_of_lt (by simpa [dist_eq_norm] using Metric.mem_ball.1 hm2)⟩
    choose z η hη_mem hzx hηd using hstep
    have hz_inf : Tendsto (fun k ↦ ‖z k‖) atTop atTop := by
      have hlow : ∀ᶠ k in atTop, ‖x k‖ - 1 ≤ ‖z k‖ := by
        filter_upwards [tendsto_inv_nat.eventually (Iio_mem_nhds zero_lt_one)] with k hk
        have h1 : ‖z k - x k‖ < 1 := (hzx k).trans_lt hk
        linarith [norm_sub_norm_le (x k) (z k), norm_sub_rev (z k) (x k)]
      refine tendsto_atTop_mono' atTop hlow ?_
      refine tendsto_atTop.2 fun M ↦ ?_
      exact (hx_inf.eventually (eventually_ge_atTop (M + 1))).mono fun _ hk ↦ by linarith
    have hη_lim : Tendsto η atTop (𝓝 ξ) := by
      have h0 : Tendsto (fun k ↦ η k - d k) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) hηd tendsto_inv_nat)
      simpa using h0.add hd_lim
    exact ⟨z, η, fun k ↦ (hη_mem k).1, hz_inf, hη_mem, hη_lim⟩

/-- Membership characterization of the limiting subdifferential at infinity
`limitingSubdiffAtInfinity f` on `EuclideanSpace ℝ (Fin n)`. -/
theorem mem_limitingSubdiffAtInfinity_iff_eucl {f : EuclideanSpace ℝ (Fin n) → EReal}
    {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ limitingSubdiffAtInfinity f ↔
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (v : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → ℝ),
        (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
        (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, (f (x k)).toReal))) ∧
        Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 (-1)) := by
  rw [mem_limitingSubdiffAtInfinity_iff, mem_epigraphNormalSetAtInfinity_iff]
  constructor
  · rintro ⟨x, w, hfin, hx_inf, hw, hv, hμ⟩
    exact ⟨x, fun k ↦ (w k).fst, fun k ↦ (w k).snd, hfin, hx_inf, hw, hv, hμ⟩
  · rintro ⟨x, v, μ, hfin, hx_inf, hw, hv, hμ⟩
    exact ⟨x, fun k ↦ WithLp.toLp 2 (v k, μ k), hfin, hx_inf, hw, hv, hμ⟩

/-- Membership characterization of the singular subdifferential at infinity
`horizonSubdiffAtInfinity f` on `EuclideanSpace ℝ (Fin n)`. -/
theorem mem_horizonSubdiffAtInfinity_iff_eucl {f : EuclideanSpace ℝ (Fin n) → EReal}
    {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ horizonSubdiffAtInfinity f ↔
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (v : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → ℝ),
        (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
        (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, (f (x k)).toReal))) ∧
        Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 0) := by
  rw [mem_horizonSubdiffAtInfinity_iff, mem_epigraphNormalSetAtInfinity_iff]
  constructor
  · rintro ⟨x, w, hfin, hx_inf, hw, hv, hμ⟩
    exact ⟨x, fun k ↦ (w k).fst, fun k ↦ (w k).snd, hfin, hx_inf, hw, hv, hμ⟩
  · rintro ⟨x, v, μ, hfin, hx_inf, hw, hv, hμ⟩
    exact ⟨x, fun k ↦ WithLp.toLp 2 (v k, μ k), hfin, hx_inf, hw, hv, hμ⟩

/-- Sequential limiting-subdifferential outer-limit characterization of
`limitingSubdiffAtInfinity` on `EuclideanSpace ℝ (Fin n)`. -/
theorem limitingSubdiffAtInfinity_eq_limsup_limiting_eucl (f : EuclideanSpace ℝ (Fin n) → EReal) :
    limitingSubdiffAtInfinity f =
      {ξ : EuclideanSpace ℝ (Fin n) |
        ∃ (x ξs : ℕ → EuclideanSpace ℝ (Fin n)),
          (∀ k, ξs k ∈ innerLimitingSubdiff f (x k)) ∧
          Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto ξs atTop (𝓝 ξ)} := by
  ext ξ
  exact mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff

/-- Sequential Fréchet-subdifferential outer-limit characterization of
`limitingSubdiffAtInfinity` on `EuclideanSpace ℝ (Fin n)`. -/
theorem limitingSubdiffAtInfinity_eq_limsup_frechet_eucl (f : EuclideanSpace ℝ (Fin n) → EReal) :
    limitingSubdiffAtInfinity f =
      {ξ : EuclideanSpace ℝ (Fin n) |
        ∃ (x ξs : ℕ → EuclideanSpace ℝ (Fin n)),
          (∀ k, ξs k ∈ innerFrechetSubdiff f (x k)) ∧
          Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto ξs atTop (𝓝 ξ)} := by
  ext ξ
  exact mem_limitingSubdiffAtInfinity_iff_exists_innerFrechetSubdiff

/-- Sequential scaled limiting-subdifferential characterization of `horizonSubdiffAtInfinity` for
proper lower semicontinuous functions on `EuclideanSpace ℝ (Fin n)`. -/
theorem horizonSubdiffAtInfinity_eq_limsup_smul_limiting_eucl
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) :
    horizonSubdiffAtInfinity f =
      {ξ : EuclideanSpace ℝ (Fin n) |
        ∃ (x ξs : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ),
          (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
          (∀ k, ξs k ∈ innerLimitingSubdiff f (x k)) ∧
          Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
          Tendsto (fun k ↦ t k • ξs k) atTop (𝓝 ξ)} := by
  ext ξ
  exact mem_horizonSubdiffAtInfinity_iff_exists_innerLimitingSubdiff hf hbot

/-- Outer limits of `innerHorizonSubdiff f (x k)` along `‖x k‖ → +∞` lie inside
`horizonSubdiffAtInfinity f` on `EuclideanSpace ℝ (Fin n)`. -/
theorem limsup_horizon_subset_horizonSubdiffAtInfinity_eucl
    (f : EuclideanSpace ℝ (Fin n) → EReal) :
    {ξ : EuclideanSpace ℝ (Fin n) |
      ∃ (x ξs : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, ξs k ∈ innerHorizonSubdiff f (x k)) ∧
        Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto ξs atTop (𝓝 ξ)} ⊆
    horizonSubdiffAtInfinity f := by
  rintro ξ ⟨x, ξs, hξs, hx_inf, hξ_lim⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_inf.eventually (eventually_gt_atTop (0 : ℝ)))
  let y : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖x (k + N)‖⁻¹ • x (k + N)
  have hy_sph : ∀ k, y k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    have hpos : 0 < ‖x (k + N)‖ := hN (k + N) (Nat.le_add_left N k)
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨u, _, φ, hφ, hu_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hy_sph
  let ψ : ℕ → ℕ := fun k ↦ φ k + N
  have hψ : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ hab) N
  exact innerDirInfHorizonSubdiff_subset_horizonSubdiffAtInfinity f u
    (limsup_horizon_subset_innerDirInfHorizonSubdiff f u
      ⟨fun k ↦ x (ψ k), fun k ↦ ξs (ψ k), fun k ↦ hξs (ψ k),
        ⟨hx_inf.comp hψ.tendsto_atTop, hu_lim⟩, hξ_lim.comp hψ.tendsto_atTop⟩)

/-- The limiting subdifferential at infinity of `charIndicator Ω` coincides with
`normalConeAtInfinity Ω` on `EuclideanSpace ℝ (Fin n)`. -/
theorem limitingSubdiffAtInfinity_charIndicator_eq_eucl (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    limitingSubdiffAtInfinity (charIndicator Ω) = normalConeAtInfinity Ω :=
  limitingSubdiffAtInfinity_charIndicator

/-- The singular subdifferential at infinity of `charIndicator Ω` coincides with
`normalConeAtInfinity Ω` on `EuclideanSpace ℝ (Fin n)`. -/
theorem horizonSubdiffAtInfinity_charIndicator_eq_eucl (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    horizonSubdiffAtInfinity (charIndicator Ω) = normalConeAtInfinity Ω :=
  horizonSubdiffAtInfinity_charIndicator

/-- Characterization of Lipschitz continuity at infinity `IsLipschitzAtInfinity f` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isLipschitzAtInfinity_eucl_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsLipschitzAtInfinity f ↔
      ∃ L > (0 : ℝ), ∃ R > (0 : ℝ),
        ∀ x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
          ∀ y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
            |f x - f y| ≤ L * ‖x - y‖ := by
  rw [isLipschitzAtInfinity_iff]
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  exact ⟨fun ⟨L, hL, R, hR, h⟩ ↦ ⟨L, hL, R, hR, fun x hx y hy ↦ h x y hx hy⟩,
    fun ⟨L, hL, R, hR, h⟩ ↦ ⟨L, hL, R, hR, fun x y hx hy ↦ h x hx y hy⟩⟩

/-- If `f : EuclideanSpace ℝ (Fin n) → ℝ` is Lipschitz at infinity, then
`horizonSubdiffAtInfinity (fun x ↦ (f x : EReal)) ⊆ {0}`. -/
theorem isLipschitzAtInfinity_horizonSubdiffAtInfinity_subset_zero
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLipschitzAtInfinity f) :
    horizonSubdiffAtInfinity (fun x ↦ (f x : EReal)) ⊆ {0} := by
  by_cases hn : n = 0
  · subst hn
    intro ξ _
    exact mem_singleton_iff.2 (Subsingleton.elim ξ 0)
  · have : NeZero n := ⟨hn⟩
    exact (horizonSubdiffAtInfinity_coe_eq_singleton_zero_of_isLipschitzAtInfinity hf).subset

/-- **Coordinate-infinity normal cone** `N_Ω(∞_{i})` (`\label{Preliminaries}`, line 257). -/
def coordInfNormalCone (Ω : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ : EuclideanSpace ℝ (Fin n) |
    ∃ (x d : ℕ → EuclideanSpace ℝ (Fin n)),
      (∀ k, d k ∈ innerFrechetNormalCone Ω (x k)) ∧
      Tendsto (fun k ↦ |x k i|) atTop atTop ∧ Tendsto d atTop (𝓝 ξ)}

/-- Membership characterization of `coordInfNormalCone Ω i`. -/
theorem mem_coordInfNormalCone_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n}
    {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ coordInfNormalCone Ω i ↔
      ∃ (x d : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, d k ∈ innerFrechetNormalCone Ω (x k)) ∧
        Tendsto (fun k ↦ |x k i|) atTop atTop ∧ Tendsto d atTop (𝓝 ξ) := Iff.rfl

/-- **Coordinate decomposition of the normal cone at infinity (line 253)**:
`N_Ω(∞) = ⋃ i : Fin n, N_Ω(∞_{i})`. -/
theorem normalConeAtInfinity_eq_iUnion_coordInfNormalCone (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    normalConeAtInfinity Ω = ⋃ i : Fin n, coordInfNormalCone Ω i := by
  ext ξ
  simp only [mem_iUnion, mem_normalConeAtInfinity_iff_eucl, mem_coordInfNormalCone_iff]
  constructor
  · rintro ⟨x, d, _, hx_inf, hd, hd_lim⟩
    by_cases hn : n = 0
    · subst hn
      obtain ⟨k, hk⟩ := (hx_inf.eventually (eventually_gt_atTop (0 : ℝ))).exists
      have hx0 : x k = 0 := Subsingleton.elim _ _
      rw [hx0, norm_zero] at hk
      exact absurd hk (lt_irrefl 0)
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
      have hmax : ∀ k : ℕ, ∃ j : Fin n, ∀ i : Fin n, |x k i| ≤ |x k j| := fun k ↦ by
        obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ |x k i|)
          Finset.univ_nonempty
        exact ⟨j, fun i ↦ hj i (Finset.mem_univ i)⟩
      choose j hj using hmax
      have hpigeon : ∃ i : Fin n, ∀ N : ℕ, ∃ k ≥ N, j k = i := by
        by_contra hnot
        push Not at hnot
        choose N hN using hnot
        let M : ℕ := Finset.univ.sup N
        exact hN (j M) M (Finset.le_sup (Finset.mem_univ (j M))) rfl
      obtain ⟨i, hi⟩ := hpigeon
      choose k_step hk_ge hjk using hi
      let φ : ℕ → ℕ := Nat.rec (k_step 0) fun _ pm ↦ k_step (pm + 1)
      have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hk_ge (φ m + 1))
      have hjφ : ∀ m : ℕ, j (φ m) = i := fun m ↦ by
        cases m with
        | zero => exact hjk 0
        | succ m => exact hjk (φ m + 1)
      refine ⟨i, fun m ↦ x (φ m), fun m ↦ d (φ m), fun m ↦ hd (φ m), ?_,
        hd_lim.comp hφ.tendsto_atTop⟩
      rw [tendsto_atTop]
      intro B
      have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hnpos
      let M : ℝ := max B 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      obtain ⟨m₀, hm₀⟩ := eventually_atTop.1
        ((hx_inf.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop (Real.sqrt n * M)))
      refine eventually_atTop.2 ⟨m₀, fun m hm ↦ ?_⟩
      have hnorm_gt : Real.sqrt n * M < ‖x (φ m)‖ := hm₀ m hm
      have hsq_lt : (n : ℝ) * M ^ 2 < ‖x (φ m)‖ ^ 2 := by
        have h1 : Real.sqrt n * M = Real.sqrt ((n : ℝ) * M ^ 2) := by
          rw [Real.sqrt_mul hnR.le, Real.sqrt_sq hM_pos.le]
        rw [h1] at hnorm_gt
        have h2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((n : ℝ) * M ^ 2)]) hnorm_gt
        rwa [Real.sq_sqrt (by positivity)] at h2
      have hsum_le : ‖x (φ m)‖ ^ 2 ≤ (n : ℝ) * |x (φ m) i| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ r : Fin n, ‖x (φ m) r‖ ^ 2
            ≤ ∑ _r : Fin n, |x (φ m) i| ^ 2 := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              rw [Real.norm_eq_abs, ← hjφ m]
              exact sq_le_sq' (by linarith [abs_nonneg (x (φ m) r), hj (φ m) r]) (hj (φ m) r)
          _ = (n : ℝ) * |x (φ m) i| ^ 2 := by simp
      have hsq_i : M ^ 2 < |x (φ m) i| ^ 2 :=
        (mul_lt_mul_iff_right₀ hnR).1 (lt_of_lt_of_le hsq_lt hsum_le)
      have hM_lt : M < |x (φ m) i| := by
        by_contra hle
        push Not at hle
        have hle2 : |x (φ m) i| ^ 2 ≤ M ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (x (φ m) i)]) hle
        linarith
      exact (le_max_left B 1).trans hM_lt.le
  · rintro ⟨i, x, d, hd, hi, hd_lim⟩
    refine ⟨x, d, fun k ↦ (hd k).1, tendsto_atTop_mono (fun k ↦ ?_) hi, hd, hd_lim⟩
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x k) i

private lemma pos_smul_mem_asymptoticCone {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {v : E} (hv : v ∈ asymptoticCone ℝ Ω) {c : ℝ}
    (hc : 0 < c) : c • v ∈ asymptoticCone ℝ Ω := by
  obtain ⟨t, x, ht_lim, ht_pos, hx_mem, hlim⟩ := mem_asymptoticCone_iff_exists_seq.1 hv
  refine mem_asymptoticCone_iff_exists_seq.2
    ⟨fun k ↦ c⁻¹ * t k, x, ht_lim.const_mul_atTop (inv_pos.2 hc),
      fun k ↦ mul_pos (inv_pos.2 hc) (ht_pos k), hx_mem, ?_⟩
  refine (hlim.const_smul c).congr fun k ↦ ?_
  rw [mul_inv_rev, inv_inv, mul_comm (t k)⁻¹ c, mul_smul]

/-- **Nontriviality of the normal cone at infinity (`[Kim-Tung-Son-23]`, Propositions 3.5–3.6)**:
for a closed unbounded set `Ω` in `EuclideanSpace ℝ (Fin n)`, `normalConeAtInfinity Ω ≠ {0}` if
and only if `frontier Ω` is unbounded. -/
theorem normalConeAtInfinity_ne_singleton_zero_iff_eucl
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsClosed Ω) (hunb : ¬ Bornology.IsBounded Ω) :
    normalConeAtInfinity Ω ≠ {0} ↔ ¬ Bornology.IsBounded (frontier Ω) := by
  constructor
  · intro hne
    rw [isBounded_iff_asymptoticCone_subset_singleton_zero] at hunb
    obtain ⟨v, hv_cone, hv_ne⟩ := not_subset.1 hunb
    have hv0 : v ≠ 0 := fun h ↦ hv_ne (mem_singleton_iff.2 h)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    let u₀ : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hu₀_cone : u₀ ∈ asymptoticCone ℝ Ω :=
      pos_smul_mem_asymptoticCone hv_cone (inv_pos.2 hv_pos)
    have hu₀_norm : ‖u₀‖ = 1 := by
      dsimp [u₀]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ normalConeAtInfinity Ω :=
      innerDirInfNormalCone_subset_normalConeAtInfinity Ω u₀
        (zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone hu₀_norm hu₀_cone)
    have hex : ∃ ξ ∈ normalConeAtInfinity Ω, ξ ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (eq_singleton_iff_unique_mem.2 ⟨h0, h⟩)
    obtain ⟨ξ, hξ, hξ0⟩ := hex
    rw [normalConeAtInfinity_eq_iUnion_innerDirInfNormalCone Ω, mem_iUnion₂] at hξ
    obtain ⟨u, ⟨hu_cone, hu_sph⟩, hξu⟩ := hξ
    have hu_ne : innerDirInfNormalCone Ω u ≠ {0} := fun heq ↦
      hξ0 (mem_singleton_iff.1 (heq ▸ hξu))
    have hu_bd : u ∈ asymptoticCone ℝ (frontier Ω) :=
      (innerDirInfNormalCone_ne_singleton_zero_iff hΩ hu_sph hu_cone).1 hu_ne
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    have hu0 : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    rw [isBounded_iff_asymptoticCone_subset_singleton_zero]
    exact fun hsub ↦ hu0 (mem_singleton_iff.1 (hsub hu_bd))
  · intro hbd_unb
    rw [isBounded_iff_asymptoticCone_subset_singleton_zero] at hbd_unb
    obtain ⟨v, hv_bd, hv_ne⟩ := not_subset.1 hbd_unb
    have hv0 : v ≠ 0 := fun h ↦ hv_ne (mem_singleton_iff.2 h)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    have hu_bd : u ∈ asymptoticCone ℝ (frontier Ω) :=
      pos_smul_mem_asymptoticCone hv_bd (inv_pos.2 hv_pos)
    have hu_cone : u ∈ asymptoticCone ℝ Ω :=
      asymptoticCone_mono (frontier_subset_iff_isClosed.2 hΩ) hu_bd
    have hu_ne : innerDirInfNormalCone Ω u ≠ {0} :=
      (innerDirInfNormalCone_ne_singleton_zero_iff hΩ hu_sph hu_cone).2 hu_bd
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ innerDirInfNormalCone Ω u :=
      zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone hu_norm hu_cone
    have hex : ∃ ξ ∈ innerDirInfNormalCone Ω u, ξ ≠ 0 := by
      by_contra h
      push Not at h
      exact hu_ne (eq_singleton_iff_unique_mem.2 ⟨h0, h⟩)
    obtain ⟨ξ, hξu, hξ0⟩ := hex
    intro heq
    have hξ : ξ ∈ normalConeAtInfinity Ω :=
      innerDirInfNormalCone_subset_normalConeAtInfinity Ω u hξu
    rw [heq, mem_singleton_iff] at hξ
    exact hξ0 hξ

/-- **Proposition 2.10 (`\label{pro52}`, `[Kim-Tung-Son-23]`, Proposition 5.2)**: a lower
semicontinuous function `f : EuclideanSpace ℝ (Fin n) → ℝ` (`n ≠ 0`) is Lipschitz at infinity if
and only if `horizonSubdiffAtInfinity (fun x ↦ (f x : EReal)) = {0}`. -/
theorem isLipschitzAtInfinity_iff_horizonSubdiffAtInfinity_eq_singleton_zero_eucl [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LowerSemicontinuous (fun x ↦ (f x : EReal))) :
    IsLipschitzAtInfinity f ↔ horizonSubdiffAtInfinity (fun x ↦ (f x : EReal)) = {0} :=
  isLipschitzAtInfinity_iff_horizonSubdiffAtInfinity_eq_singleton_zero hf

/-- **Proposition 2.10 (`\label{pro52}`, nonemptiness)**: if `f : EuclideanSpace ℝ (Fin n) → ℝ`
(`n ≠ 0`) is Lipschitz at infinity, then `limitingSubdiffAtInfinity (fun x ↦ (f x : EReal))` is
nonempty. -/
theorem nonempty_limitingSubdiffAtInfinity_of_isLipschitzAtInfinity_eucl [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlip : IsLipschitzAtInfinity f) :
    (limitingSubdiffAtInfinity (fun x ↦ (f x : EReal))).Nonempty :=
  nonempty_limitingSubdiffAtInfinity_coe_of_isLipschitzAtInfinity hlip

/-- **Proposition 2.10 (`\label{pro52}`, compactness)**: if `f : EuclideanSpace ℝ (Fin n) → ℝ`
is Lipschitz at infinity, then `limitingSubdiffAtInfinity (fun x ↦ (f x : EReal))` is compact. -/
theorem isCompact_limitingSubdiffAtInfinity_of_isLipschitzAtInfinity_eucl
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlip : IsLipschitzAtInfinity f) :
    IsCompact (limitingSubdiffAtInfinity (fun x ↦ (f x : EReal))) :=
  isCompact_limitingSubdiffAtInfinity_coe_of_isLipschitzAtInfinity hlip

end InfinityPreliminaries

end Papers.arxiv_2510_09179
