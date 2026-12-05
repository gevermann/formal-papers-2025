module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung The Tran, "Raimi's theorem for
   manifolds with circle symmetry", arXiv:2512.08676, https://arxiv.org/abs/2512.08676.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.RaimiPartition
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2512_08676.PowerSurfaceMeasure

import PaperLib.MeasureTheory.Group.CircleRaimi
import Papers.arxiv_2512_08676.CircleBundle
import Papers.arxiv_2512_08676.CircleDisintegration

/-!
# Raimi's Theorem on Rotational Power Surfaces $\mathcal{S}_{k,R}$

This module formalizes the equivariant polar trivialization, product disintegration, and Raimi
partition theorems for rotational power surfaces
\[
  \mathcal{S}_{k,R} = \{(x', x_n) \in \mathbb{R}^{n-1} \times \mathbb{R} :
    x_n = |x'|^k,\ 0 < |x'| \le R\}
\]
($n \ge 3$, $k > 0$, $R > 0$) equipped with their normalized $(n - 1)$-dimensional Euclidean
Hausdorff surface measure $\sigma_{k,R}$ and planar circle rotation action
`Papers.arxiv_2512_08676.powerSurfaceRotation` from
`Papers.arxiv_2512_08676.PowerSurfaceMeasure`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_08676.powerSurfaceBase`,
  `Papers.arxiv_2512_08676.powerSurfaceBase_def`,
  `Papers.arxiv_2512_08676.mem_powerSurfaceBase_iff`: base parameter space
  $Y = \{(\rho, x'') \in (0, \infty) \times \mathbb{R}^{n-3} : \rho^2 + |x''|^2 \le R^2\}$.
- `Papers.arxiv_2512_08676.powerSurfaceTrivialization`,
  `Papers.arxiv_2512_08676.coe_powerSurfaceTrivialization_add`: equivariant homeomorphism
  $\Phi_k : C \times Y \simeqₜ \mathcal{S}_{k,R} \setminus N$.
- `Papers.arxiv_2512_08676.powerSurfaceProjection`,
  `Papers.arxiv_2512_08676.powerSurfaceProjection_def`,
  `Papers.arxiv_2512_08676.measurable_powerSurfaceProjection`,
  `Papers.arxiv_2512_08676.powerSurfaceBaseMeasure`,
  `Papers.arxiv_2512_08676.powerSurfaceBaseMeasure_def`: continuous projection
  $\pi : \mathcal{S}_{k,R} \setminus N \to Y$ and pushforward base measure $\nu$.
- `Papers.arxiv_2512_08676.integral_powerSurface_eq_disintegration`: product disintegration
  of $\sigma_{k,R}$ along `powerSurfaceTrivialization`.
- `Papers.arxiv_2512_08676.power_surface_raimi`: existence of Raimi `r`-partitions (`1 ≤ r`)
  on $\mathcal{S}_{k,R}$ under planar circle rotations,
  specialized to the cone (`Papers.arxiv_2512_08676.cone_raimi`, $k = 1$), the paraboloid
  (`Papers.arxiv_2512_08676.paraboloid_raimi`, $k = 2$), and a concrete $\mathbb{R}^3$ witness
  (`Papers.arxiv_2512_08676.power_surface_fin_three_raimi_two`).

## Source correspondence

- `\label{thm:power-surface-Raimi}`, `\label{definition:measure-nu-paraboloid}`
  (`Raimi_s_theorem__1_.tex`, Sections 1 and 4): equivariant
  polar trivialization, product disintegration, and Raimi partitions on $\mathcal{S}_{k,R}$,
  cone ($k = 1$), and paraboloid ($k = 2$).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08676

open MeasureTheory Metric Set PaperLib.MeasureTheory
open scoped ENNReal Real

/-! ### Equivariant Trivialization $\Phi_k$ and Power-Surface Raimi Theorem -/

section PowerTrivialization

/-- Base parameter space
$Y = \{(\rho, x'') \in (0, \infty) \times \mathbb{R}^{n-3} : \rho^2 + |x''|^2 \le R^2\}$. -/
def powerSurfaceBase (n : ℕ) (R : ℝ) :
    Set (Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin (n - 3))) :=
  {q | (q.1 : ℝ) ^ 2 + ‖q.2‖ ^ 2 ≤ R ^ 2}

/-- Definitional characterization of `powerSurfaceBase`. -/
theorem powerSurfaceBase_def (n : ℕ) (R : ℝ) :
    powerSurfaceBase n R =
      {q : Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin (n - 3)) |
        (q.1 : ℝ) ^ 2 + ‖q.2‖ ^ 2 ≤ R ^ 2} := by
  rfl

/-- Membership characterization for `powerSurfaceBase`. -/
@[simp, grind =]
theorem mem_powerSurfaceBase_iff {n : ℕ} {R : ℝ}
    {q : Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin (n - 3))} :
    q ∈ powerSurfaceBase n R ↔ (q.1 : ℝ) ^ 2 + ‖q.2‖ ^ 2 ≤ R ^ 2 :=
  Iff.rfl

private def tailCastEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n - 1 - 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 3)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.sub_sub n 1 2))

private lemma norm_tailCastEquiv (n : ℕ) (v : EuclideanSpace ℝ (Fin (n - 1 - 2))) :
    ‖tailCastEquiv n v‖ = ‖v‖ :=
  (tailCastEquiv n).norm_map v

private lemma norm_tailCastEquiv_symm (n : ℕ) (v : EuclideanSpace ℝ (Fin (n - 3))) :
    ‖(tailCastEquiv n).symm v‖ = ‖v‖ :=
  (tailCastEquiv n).symm.norm_map v

private def powerTrivTo {n : ℕ} (hn : 3 ≤ n) (k : ℝ) {R : ℝ} (hR : 0 < R)
    (p : AddCircle (1 : ℝ) × powerSurfaceBase n R) :
    {x : powerSurface hn k R // x ∉ powerSurfaceAxisSet hn k R} :=
  let x' : EuclideanSpace ℝ (Fin (n - 1)) :=
    cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)
      (p.1, p.2.1.1, (tailCastEquiv n).symm p.2.1.2)
  let x : EuclideanSpace ℝ (Fin n) :=
    snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)
      (WithLp.toLp 2 (‖x'‖ ^ k, x'))
  have hx_init : planeInit hn x = x' := by
    dsimp only [x]
    rw [planeInit_snocRealEquiv]
    rfl
  have hx_last :
      x ⟨n - 1, Nat.sub_lt (Nat.le_trans (by decide : 1 ≤ 3) hn) zero_lt_one⟩ = ‖x'‖ ^ k := by
    dsimp only [x]
    rw [snocRealEquiv_apply_last]
    rfl
  have hx_sq : ‖x'‖ ^ 2 = (p.2.1.1 : ℝ) ^ 2 + ‖p.2.1.2‖ ^ 2 := by
    dsimp only [x']
    rw [norm_sq_cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)
      (p.1, p.2.1.1, (tailCastEquiv n).symm p.2.1.2), norm_tailCastEquiv_symm]
  have hx_pos : 0 < ‖x'‖ := by
    have hρ_pos : 0 < (p.2.1.1 : ℝ) := p.2.1.1.2
    have hsum_pos : 0 < (p.2.1.1 : ℝ) ^ 2 + ‖p.2.1.2‖ ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hρ_pos) (sq_nonneg _)
    have hx_sq_pos : 0 < ‖x'‖ ^ 2 := hx_sq ▸ hsum_pos
    exact lt_of_le_of_ne (norm_nonneg _) fun h ↦ by simp [← h] at hx_sq_pos
  have hx_le : ‖x'‖ ≤ R :=
    (abs_le_of_sq_le_sq' (hx_sq ▸ p.2.2) hR.le).2
  have hx_mem : x ∈ powerSurface hn k R := by
    rw [mem_powerSurface_iff, hx_init, hx_last]
    exact ⟨rfl, hx_pos, hx_le⟩
  have hx_axis : ⟨x, hx_mem⟩ ∉ powerSurfaceAxisSet hn k R := by
    rw [mem_powerSurfaceAxisSet_iff]
    intro hzero
    have hft := planeFirstTwo_planeInit hn (hn2 := Nat.le_of_succ_le hn) x
    rw [hx_init, hzero] at hft
    exact (cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)
      (p.1, p.2.1.1, (tailCastEquiv n).symm p.2.1.2)).2 hft
  ⟨⟨x, hx_mem⟩, hx_axis⟩

private def powerTrivInv {n : ℕ} (hn : 3 ≤ n) {k R : ℝ}
    (u : {x : powerSurface hn k R // x ∉ powerSurfaceAxisSet hn k R}) :
    AddCircle (1 : ℝ) × powerSurfaceBase n R :=
  let x' := planeInit hn (u.1 : EuclideanSpace ℝ (Fin n))
  have hx'_ne : planeFirstTwo (Nat.le_sub_one_of_lt hn) x' ≠ 0 := by
    intro hzero
    apply u.2
    rw [mem_powerSurfaceAxisSet_iff]
    rwa [← planeFirstTwo_planeInit hn (hn2 := Nat.le_of_succ_le hn) u.1]
  let q := (cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)).symm ⟨x', hx'_ne⟩
  have hq_mem : (q.2.1, tailCastEquiv n q.2.2) ∈ powerSurfaceBase n R := by
    rw [mem_powerSurfaceBase_iff, norm_tailCastEquiv]
    have hqx :
        (cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn) q :
          EuclideanSpace ℝ (Fin (n - 1))) = x' :=
      congrArg Subtype.val
        ((cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)).apply_symm_apply ⟨x', hx'_ne⟩)
    have hsq := norm_sq_cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn) q
    rw [hqx] at hsq
    rw [← hsq]
    have hu_mem := (mem_powerSurface_iff hn).mp u.1.2
    exact pow_le_pow_left₀ (norm_nonneg _) hu_mem.2.2 2
  (q.1, ⟨(q.2.1, tailCastEquiv n q.2.2), hq_mem⟩)

/-- Canonical equivariant homeomorphism
$\Phi_k : C \times Y \simeqₜ \mathcal{S}_{k,R} \setminus N$. -/
def powerSurfaceTrivialization {n : ℕ} (hn : 3 ≤ n) (k : ℝ) {R : ℝ} (hR : 0 < R) :
    AddCircle (1 : ℝ) × powerSurfaceBase n R ≃ₜ
      {x : powerSurface hn k R // x ∉ powerSurfaceAxisSet hn k R} where
  toFun := powerTrivTo hn k hR
  invFun := powerTrivInv hn
  left_inv p := by
    rcases p with ⟨θ, ⟨⟨ρ, v⟩, hq⟩⟩
    dsimp only [powerTrivInv, powerTrivTo]
    set x' : EuclideanSpace ℝ (Fin (n - 1)) :=
      (cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)
        (θ, ρ, (tailCastEquiv n).symm v) : EuclideanSpace ℝ (Fin (n - 1)))
    have hinit : planeInit hn
        (snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)
          (WithLp.toLp 2 (‖x'‖ ^ k, x'))) = x' := by
      rw [planeInit_snocRealEquiv]
      rfl
    have hx'_ne : planeFirstTwo (Nat.le_sub_one_of_lt hn) x' ≠ 0 :=
      (cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)
        (θ, ρ, (tailCastEquiv n).symm v)).2
    have hsub :
        (⟨planeInit hn
            (snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)
              (WithLp.toLp 2 (‖x'‖ ^ k, x'))),
            by rw [hinit]; exact hx'_ne⟩ :
            {y : EuclideanSpace ℝ (Fin (n - 1)) //
              planeFirstTwo (Nat.le_sub_one_of_lt hn) y ≠ 0}) =
          cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)
            (θ, ρ, (tailCastEquiv n).symm v) :=
      Subtype.ext hinit
    have hid :=
      (cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)).symm_apply_apply
        (θ, ρ, (tailCastEquiv n).symm v)
    apply Prod.ext
    · exact (congrArg (fun u ↦ ((cylindricalPolarHomeomorph
        (Nat.le_sub_one_of_lt hn)).symm u).1) hsub).trans (congrArg Prod.fst hid)
    · apply Subtype.ext
      apply Prod.ext
      · exact (congrArg (fun u ↦ ((cylindricalPolarHomeomorph
          (Nat.le_sub_one_of_lt hn)).symm u).2.1) hsub).trans
            (congrArg (fun q ↦ q.2.1) hid)
      · have htail :=
          (congrArg (fun u ↦ ((cylindricalPolarHomeomorph
            (Nat.le_sub_one_of_lt hn)).symm u).2.2) hsub).trans
              (congrArg (fun q ↦ q.2.2) hid)
        exact (congrArg (tailCastEquiv n) htail).trans
          ((tailCastEquiv n).apply_symm_apply v)
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [powerTrivTo, powerTrivInv]
    let e := snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)
    set x' := planeInit hn (u.1 : EuclideanSpace ℝ (Fin n))
    have hx'_ne : planeFirstTwo (Nat.le_sub_one_of_lt hn) x' ≠ 0 := by
      intro hzero
      apply u.2
      rw [mem_powerSurfaceAxisSet_iff]
      rwa [← planeFirstTwo_planeInit hn (hn2 := Nat.le_of_succ_le hn) u.1]
    set q := (cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)).symm ⟨x', hx'_ne⟩
    have hqx :
        (cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)
          (q.1, q.2.1, (tailCastEquiv n).symm (tailCastEquiv n q.2.2)) :
            EuclideanSpace ℝ (Fin (n - 1))) = x' := by
      rw [(tailCastEquiv n).symm_apply_apply]
      exact congrArg Subtype.val
        ((cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)).apply_symm_apply ⟨x', hx'_ne⟩)
    simp_rw [hqx]
    apply e.symm.injective
    rw [e.symm_apply_apply, snocRealEquiv_symm_apply hn u.1]
    have hu_mem := (mem_powerSurface_iff hn).mp u.1.2
    apply WithLp.ofLp_injective 2
    ext <;> simp [x', hu_mem.1]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hc_pol :
        Continuous fun p : AddCircle (1 : ℝ) × powerSurfaceBase n R ↦
          (cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)
            (p.1, p.2.1.1, (tailCastEquiv n).symm p.2.1.2) : EuclideanSpace ℝ (Fin (n - 1))) := by
      refine continuous_subtype_val.comp
        ((cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)).continuous.comp ?_)
      refine continuous_fst.prodMk ?_
      have hc_base :
          Continuous fun p : AddCircle (1 : ℝ) × powerSurfaceBase n R ↦ p.2.1 :=
        continuous_subtype_val.comp continuous_snd
      exact (continuous_fst.comp hc_base).prodMk
        ((tailCastEquiv n).symm.continuous.comp (continuous_snd.comp hc_base))
    have hc_pow :
        Continuous fun p : AddCircle (1 : ℝ) × powerSurfaceBase n R ↦
          ‖(cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)
            (p.1, p.2.1.1, (tailCastEquiv n).symm p.2.1.2) :
              EuclideanSpace ℝ (Fin (n - 1)))‖ ^ k := by
      refine (continuous_norm.comp hc_pol).rpow continuous_const fun p ↦ Or.inl ?_
      have hρ : 0 < (p.2.1.1 : ℝ) := p.2.1.1.2
      have hsum_pos : 0 < (p.2.1.1 : ℝ) ^ 2 + ‖(tailCastEquiv n).symm p.2.1.2‖ ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos hρ) (sq_nonneg _)
      have hpos :
          0 < ‖(cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)
            (p.1, p.2.1.1, (tailCastEquiv n).symm p.2.1.2) :
              EuclideanSpace ℝ (Fin (n - 1)))‖ ^ 2 := by
        rw [norm_sq_cylindricalPolarHomeomorph]
        exact hsum_pos
      exact fun h ↦ by
        dsimp only [Function.comp_apply] at h
        rw [h] at hpos
        norm_num at hpos
    exact (snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)).continuous.comp
      ((WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin (n - 1)))).comp
        (hc_pow.prodMk hc_pol))
  continuous_invFun := by
    have hc_pol :
        Continuous fun u : {x : powerSurface hn k R // x ∉ powerSurfaceAxisSet hn k R} ↦
          (cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)).symm
            ⟨planeInit hn (u.1 : EuclideanSpace ℝ (Fin n)), fun hzero ↦ by
              apply u.2
              rw [mem_powerSurfaceAxisSet_iff]
              rwa [← planeFirstTwo_planeInit hn (hn2 := Nat.le_of_succ_le hn) u.1]⟩ := by
      refine (cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)).symm.continuous.comp
        (Continuous.subtype_mk ?_ _)
      exact (continuous_planeInit hn).comp (continuous_subtype_val.comp continuous_subtype_val)
    refine (continuous_fst.comp hc_pol).prodMk (Continuous.subtype_mk ?_ _)
    exact (continuous_fst.comp (continuous_snd.comp hc_pol)).prodMk
      ((tailCastEquiv n).continuous.comp (continuous_snd.comp (continuous_snd.comp hc_pol)))

/-- Equivariance of `powerSurfaceTrivialization`: shifting the angle by `α` applies
`powerSurfaceRotation hn k R α`. -/
@[simp, grind =]
theorem coe_powerSurfaceTrivialization_add {n : ℕ} (hn : 3 ≤ n) (k : ℝ) {R : ℝ} (hR : 0 < R)
    (θ α : AddCircle (1 : ℝ)) (q : powerSurfaceBase n R) :
    (powerSurfaceTrivialization hn k hR (θ + α, q) : powerSurface hn k R) =
      powerSurfaceRotation hn k R α (powerSurfaceTrivialization hn k hR (θ, q)) := by
  apply Subtype.ext
  rw [coe_powerSurfaceRotation]
  change ((powerTrivTo hn k hR (θ + α, q) : powerSurface hn k R) : EuclideanSpace ℝ (Fin n)) =
    planeRotation (Nat.le_of_succ_le hn) α
      ((powerTrivTo hn k hR (θ, q) : powerSurface hn k R) : EuclideanSpace ℝ (Fin n))
  dsimp only [powerTrivTo]
  set x' := (cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)
    (θ, q.1.1, (tailCastEquiv n).symm q.1.2) : EuclideanSpace ℝ (Fin (n - 1)))
  have hpol :
      (cylindricalPolarHomeomorph (Nat.le_sub_one_of_lt hn)
        (θ + α, q.1.1, (tailCastEquiv n).symm q.1.2) : EuclideanSpace ℝ (Fin (n - 1))) =
      planeRotation (Nat.le_sub_one_of_lt hn) α x' := by
    rw [add_comm θ α]
    exact coe_cylindricalPolarHomeomorph_add (Nat.le_sub_one_of_lt hn) α θ _ _
  have hnorm : ‖planeRotation (Nat.le_sub_one_of_lt hn) α x'‖ = ‖x'‖ :=
    norm_planeRotation (Nat.le_sub_one_of_lt hn) α x'
  change (snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)
      (WithLp.toLp 2 (‖_‖ ^ k, _))) =
    planeRotation (Nat.le_of_succ_le hn) α
      (snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)
        (WithLp.toLp 2 (‖x'‖ ^ k, x')))
  rw [hpol, hnorm]
  apply (snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)).symm.injective
  rw [snocRealEquiv_symm_apply hn, snocRealEquiv_symm_apply hn]
  apply WithLp.ofLp_injective 2
  ext
  · simp [planeRotation_apply_last hn]
  · simp [planeInit_planeRotation hn]

/-- Continuous projection $\pi : \mathcal{S}_{k,R} \setminus N \to Y$ extracting $(\rho, x'')$. -/
def powerSurfaceProjection {n : ℕ} (hn : 3 ≤ n) (k : ℝ) {R : ℝ} (hR : 0 < R)
    (u : {x : powerSurface hn k R // x ∉ powerSurfaceAxisSet hn k R}) :
    powerSurfaceBase n R :=
  ((powerSurfaceTrivialization hn k hR).symm u).2

/-- Definitional characterization of `powerSurfaceProjection`. -/
theorem powerSurfaceProjection_def {n : ℕ} (hn : 3 ≤ n) (k : ℝ) {R : ℝ} (hR : 0 < R)
    (u : {x : powerSurface hn k R // x ∉ powerSurfaceAxisSet hn k R}) :
    powerSurfaceProjection hn k hR u = ((powerSurfaceTrivialization hn k hR).symm u).2 := by
  rfl

/-- Measurability of `powerSurfaceProjection hn k hR`. -/
@[fun_prop]
theorem measurable_powerSurfaceProjection {n : ℕ} (hn : 3 ≤ n) (k : ℝ) {R : ℝ} (hR : 0 < R) :
    Measurable (powerSurfaceProjection hn k hR) :=
  (continuous_snd.comp (powerSurfaceTrivialization hn k hR).symm.continuous).measurable

/-- Pushforward base measure $\nu$ on $Y$ induced
from $\sigma_{k,R}$ by `powerSurfaceProjection hn k hR`. -/
def powerSurfaceBaseMeasure {n : ℕ} (hn : 3 ≤ n) (k : ℝ) {R : ℝ} (hR : 0 < R) :
    Measure (powerSurfaceBase n R) :=
  ((powerSurfaceMeasure hn k R).comap Subtype.val).map (powerSurfaceProjection hn k hR)

/-- Definitional characterization of `powerSurfaceBaseMeasure`. -/
theorem powerSurfaceBaseMeasure_def {n : ℕ} (hn : 3 ≤ n) (k : ℝ) {R : ℝ} (hR : 0 < R) :
    powerSurfaceBaseMeasure hn k hR =
      ((powerSurfaceMeasure hn k R).comap Subtype.val).map (powerSurfaceProjection hn k hR) := by
  rfl

/-- Product disintegration of the normalized surface measure $\sigma_{k,R}$ along
`powerSurfaceTrivialization hn k hR`. -/
theorem integral_powerSurface_eq_disintegration {n : ℕ} (hn : 3 ≤ n) {k R : ℝ}
    (hk : 0 < k) (hR : 0 < R) :
    IsProbabilityMeasure (powerSurfaceBaseMeasure hn k hR) ∧
      ∀ f : powerSurface hn k R → ℝ, Measurable f →
        (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
        ∫ x, f x ∂(powerSurfaceMeasure hn k R) =
          ∫ θ, ∫ q, f (powerSurfaceTrivialization hn k hR (θ, q))
            ∂(powerSurfaceBaseMeasure hn k hR) ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have : IsProbabilityMeasure (powerSurfaceMeasure hn k R) :=
    isProbabilityMeasure_powerSurfaceMeasure hn hk hR
  have hcomp :
      Prod.snd ∘ ((powerSurfaceTrivialization hn k hR).toMeasurableEquiv.symm) =
        powerSurfaceProjection hn k hR :=
    rfl
  simpa only [powerSurfaceBaseMeasure_def, ← hcomp, Homeomorph.toMeasurableEquiv_coe] using
    integral_eq_haarAddCircle_prod_of_equivariant
      (powerSurfaceMeasure hn k R)
      (fun θ x ↦ powerSurfaceRotation hn k R θ x)
      (measurePreserving_powerSurfaceRotation hn k R)
      (measurableSet_powerSurfaceAxisSet hn k R)
      (powerSurfaceMeasure_powerSurfaceAxisSet_eq_zero hn k R)
      (powerSurfaceTrivialization hn k hR).toMeasurableEquiv
      (coe_powerSurfaceTrivialization_add hn k hR)

/-- **Rotational Power Surfaces Raimi Theorem**: for every
`n ≥ 3`, `k > 0`, `R > 0`, and `r ≥ 1`, the rotational power surface $\mathcal{S}_{k,R}$ equipped
with its normalized surface measure $\sigma_{k,R}$ admits a Raimi `r`-partition with respect to
planar rotation `powerSurfaceRotation`. -/
theorem power_surface_raimi {n : ℕ} (hn : 3 ≤ n) {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ E : Fin r → Set (powerSurface hn k R),
      IsRaimiPartition (powerSurfaceMeasure hn k R)
        (fun θ x ↦ powerSurfaceRotation hn k R θ x) E := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨hprob_ν, h_disint⟩ := integral_powerSurface_eq_disintegration hn hk hR
  have : IsProbabilityMeasure (powerSurfaceBaseMeasure hn k hR) := hprob_ν
  exact ⟨circleBundleLiftPartition (powerSurfaceAxisSet hn k R)
      (powerSurfaceTrivialization hn k hR).toMeasurableEquiv (circleRaimiSet 1 r),
    general_circle_bundle_raimi
      (powerSurfaceMeasure hn k R)
      (powerSurfaceBaseMeasure hn k hR)
      (fun θ x ↦ powerSurfaceRotation hn k R θ x)
      (powerSurfaceRotation_zero hn k R)
      (powerSurfaceRotation_add hn k R)
      (measurable_powerSurfaceRotation hn k R)
      (measurableSet_powerSurfaceAxisSet hn k R)
      (powerSurfaceTrivialization hn k hR).toMeasurableEquiv
      (coe_powerSurfaceTrivialization_add hn k hR)
      h_disint
      (isRaimiPartition_circleRaimiSet (T := 1) hr)⟩

/-- Specialization of `power_surface_raimi` to the cone ($k = 1$). -/
theorem cone_raimi {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R) {r : ℕ} (hr : 1 ≤ r) :
    ∃ E : Fin r → Set (powerSurface hn 1 R),
      IsRaimiPartition (powerSurfaceMeasure hn 1 R)
        (fun θ x ↦ powerSurfaceRotation hn 1 R θ x) E :=
  power_surface_raimi hn one_pos hR hr

/-- Specialization of `power_surface_raimi` to the paraboloid ($k = 2$). -/
theorem paraboloid_raimi {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R) {r : ℕ} (hr : 1 ≤ r) :
    ∃ E : Fin r → Set (powerSurface hn 2 R),
      IsRaimiPartition (powerSurfaceMeasure hn 2 R)
        (fun θ x ↦ powerSurfaceRotation hn 2 R θ x) E :=
  power_surface_raimi hn two_pos hR hr

/-- Intended-domain witness on the unit-radius paraboloid
$\mathcal{S}_{2,1} \subset \mathbb{R}^3$: there exists a Raimi `2`-partition under planar circle
rotation. -/
theorem power_surface_fin_three_raimi_two :
    ∃ E : Fin 2 → Set (powerSurface (by decide : 3 ≤ 3) 2 1),
      IsRaimiPartition (powerSurfaceMeasure (by decide : 3 ≤ 3) 2 1)
        (fun θ x ↦ powerSurfaceRotation (by decide : 3 ≤ 3) 2 1 θ x) E :=
  paraboloid_raimi (by decide : 3 ≤ 3) one_pos (by decide : 1 ≤ 2)

end PowerTrivialization

end Papers.arxiv_2512_08676

end
