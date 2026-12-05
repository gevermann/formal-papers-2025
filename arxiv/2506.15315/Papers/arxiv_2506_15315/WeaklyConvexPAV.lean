module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Gagneux, Mathurin Massias, and Emmanuel
   Soubies, "Proximal Operators of Sorted Nonconvex Penalties", arXiv:2506.15315 (v1),
   https://arxiv.org/abs/2506.15315v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15315.PAV
public import Papers.arxiv_2506_15315.WeaklyConvex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# PAV Exactness and Block-Pooling Operator for Weakly Convex Sorted Penalties

Formalization of Section III-A of `arXiv:2506.15315v1`: the block proximal objective `blockProxObj`,
the nonnegative block-pooling operator `weakChi`, its first-order KKT optimality characterization,
its reduction to a scalar proximal operator of the block-averaged penalty evaluated at `blockAvg`,
verification of `IsPoolBracketRule`, and exactness of `pavAlgo` on `nonnegAntitoneCone p` and `ℝ^p`.

## Main declarations

* `Papers.arxiv_2506_15315.blockProxObj`,
  `Papers.arxiv_2506_15315.strictConvexOn_blockProxObj`,
  `Papers.arxiv_2506_15315.existsUnique_isMinOn_blockProxObj`
* `Papers.arxiv_2506_15315.weakChi`,
  `Papers.arxiv_2506_15315.weakChi_nonneg`,
  `Papers.arxiv_2506_15315.weakChi_isMinOn`,
  `Papers.arxiv_2506_15315.eq_weakChi_of_isMinOn`,
  `Papers.arxiv_2506_15315.weakChi_eq_iff_isMinOn`
* `Papers.arxiv_2506_15315.hasDerivAt_blockProxObj`,
  `Papers.arxiv_2506_15315.deriv_blockProxObj_eq`,
  `Papers.arxiv_2506_15315.weakChi_deriv_eq_zero_of_pos`,
  `Papers.arxiv_2506_15315.eq_weakChi_of_deriv_eq_zero`,
  `Papers.arxiv_2506_15315.weakChi_eq_zero_iff`
* `Papers.arxiv_2506_15315.weakChi_eq_avg_prox`,
  `Papers.arxiv_2506_15315.proxMapReal_blockAvg_eq_singleton`,
  `Papers.arxiv_2506_15315.weakChi_eq_separable_prox`,
  `Papers.arxiv_2506_15315.proxMapReal_separable_blockAvg_eq_singleton`
* `Papers.arxiv_2506_15315.isPoolBracketRule_weakChi`,
  `Papers.arxiv_2506_15315.pavAlgo_weakChi_mem_proxMapReal`,
  `Papers.arxiv_2506_15315.pavAlgo_weakChi_eq_unique`,
  `Papers.arxiv_2506_15315.proxMapReal_sortedPenalty_eq_sign_perm_pavAlgo_weakChi`

## Source correspondence

Read against `TSP_clean.tex` (`arXiv:2506.15315v1`, Section III-A):

* `\label{eq:chi_b}`: `Papers.arxiv_2506_15315.blockProxObj`,
  `Papers.arxiv_2506_15315.existsUnique_isMinOn_blockProxObj`,
  `Papers.arxiv_2506_15315.weakChi`,
  `Papers.arxiv_2506_15315.weakChi_isMinOn`.
* `\label{proposition:chi_prox_ope}`:
  `Papers.arxiv_2506_15315.weakChi_deriv_eq_zero_of_pos`,
  `Papers.arxiv_2506_15315.eq_weakChi_of_deriv_eq_zero`,
  `Papers.arxiv_2506_15315.weakChi_eq_zero_iff`,
  `Papers.arxiv_2506_15315.weakChi_eq_avg_prox`,
  `Papers.arxiv_2506_15315.proxMapReal_blockAvg_eq_singleton`,
  `Papers.arxiv_2506_15315.weakChi_eq_separable_prox`,
  `Papers.arxiv_2506_15315.proxMapReal_separable_blockAvg_eq_singleton`.
* Section III-A PAV exactness (`\label{algo:pava_weak_nonneg}` + `\label{eq:chi_b}`):
  `Papers.arxiv_2506_15315.isPoolBracketRule_weakChi`,
  `Papers.arxiv_2506_15315.pavAlgo_weakChi_mem_proxMapReal`,
  `Papers.arxiv_2506_15315.pavAlgo_weakChi_eq_unique`,
  `Papers.arxiv_2506_15315.proxMapReal_sortedPenalty_eq_sign_perm_pavAlgo_weakChi`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set Topology

namespace Papers.arxiv_2506_15315

section BlockPooling

/-- Block proximal objective
`z ↦ ∑ i ∈ B.finset, ((1 / (2 * η)) * (z - y i) ^ 2 + ψ z (lam i))`. -/
noncomputable def blockProxObj {p : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) (z : ℝ) : ℝ :=
  ∑ i ∈ B.finset, ((1 / (2 * η)) * (z - y i) ^ 2 + ψ z (lam i))

theorem blockProxObj_def {p : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) (z : ℝ) :
    blockProxObj ψ lam η y B z =
      ∑ i ∈ B.finset, ((1 / (2 * η)) * (z - y i) ^ 2 + ψ z (lam i)) := by
  rw [blockProxObj]

@[simp]
theorem blockProxObj_singleton {p : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (i : Fin p) (z : ℝ) :
    blockProxObj ψ lam η y (Block.singleton i) z =
      (1 / (2 * η)) * (z - y i) ^ 2 + ψ z (lam i) := by
  simp [blockProxObj_def]

/-- Additivity of `blockProxObj` across adjacent merged blocks. -/
theorem blockProxObj_merge {p : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (B₁ B₂ : Block p) (hadj : B₁.hi + 1 = B₂.lo) (z : ℝ) :
    blockProxObj ψ lam η y (B₁.merge B₂ hadj) z =
      blockProxObj ψ lam η y B₁ z + blockProxObj ψ lam η y B₂ z := by
  rw [blockProxObj_def, blockProxObj_def, blockProxObj_def, Block.finset_merge,
    Finset.sum_union (Block.disjoint_finset_of_adj B₁ B₂ hadj)]

private lemma blockProxObj_eq_avg_scaled {p : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) (z : ℝ) :
    blockProxObj ψ lam η y B z =
      (B.finset.card : ℝ) *
        ((1 / (2 * η)) * (z - blockAvg (fun i ↦ y i) B) ^ 2 +
          (1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ z (lam i)) +
        (1 / (2 * η)) *
          (∑ i ∈ B.finset, (y i) ^ 2 -
            (B.finset.card : ℝ) * (blockAvg (fun i ↦ y i) B) ^ 2) := by
  have hm : (B.finset.card : ℝ) ≠ 0 := by exact_mod_cast B.card_pos.ne'
  have hsum_y := sum_eq_card_mul_blockAvg (fun i ↦ y i) B
  have hsq : ∑ i ∈ B.finset, (z - y i) ^ 2 =
      (B.finset.card : ℝ) * (z - blockAvg (fun i ↦ y i) B) ^ 2 +
        (∑ i ∈ B.finset, (y i) ^ 2 - (B.finset.card : ℝ) * (blockAvg (fun i ↦ y i) B) ^ 2) := by
    calc ∑ i ∈ B.finset, (z - y i) ^ 2
        = ∑ i ∈ B.finset, (z ^ 2 - 2 * y i * z + (y i) ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (B.finset.card : ℝ) * z ^ 2 - 2 * (∑ i ∈ B.finset, y i) * z + ∑ i ∈ B.finset, (y i) ^ 2 :=
          by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.sum_mul, ← Finset.mul_sum]
      _ = _ := by rw [hsum_y]; ring
  rw [blockProxObj_def, Finset.sum_add_distrib, ← Finset.mul_sum, hsq]
  field_simp [hm]; ring

private lemma isWeaklyConvexPenalty_blockSum {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ : ℝ}
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (B : Block p) :
    IsWeaklyConvexPenalty (fun z _ ↦ ∑ i ∈ B.finset, ψ z (lam i))
      (fun _ : Fin 1 ↦ (1 : ℝ)) ((B.finset.card : ℝ) * μ) := by
  have hc : (0 : ℝ) < B.finset.card := Nat.cast_pos.mpr B.card_pos
  refine ⟨mul_pos hc hwc.pos, fun _ ↦ ?_⟩
  have hsum : ConvexOn ℝ (Set.Ici 0)
      (∑ i ∈ B.finset, fun z : ℝ ↦ ψ z (lam i) + (μ / 2) * z ^ 2) := by
    classical
    refine Finset.sum_induction _ (ConvexOn ℝ (Set.Ici 0)) (fun _ _ ha hb ↦ ha.add hb)
      (convexOn_const 0 (convex_Ici 0)) fun i _ ↦ hwc.convexOn i
  refine hsum.congr fun z _ ↦ ?_
  rw [Finset.sum_apply, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma blockProxObj_eq_unsorted1 {p : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) (z : ℝ) :
    blockProxObj ψ lam η y B z =
      unsortedProxObj (fun t _ ↦ ∑ i ∈ B.finset, ψ t (lam i)) (fun _ : Fin 1 ↦ 1)
        (η / (B.finset.card : ℝ))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ blockAvg (fun i ↦ y i) B))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ z)) +
      (1 / (2 * η)) *
        (∑ i ∈ B.finset, (y i) ^ 2 - (B.finset.card : ℝ) * (blockAvg (fun i ↦ y i) B) ^ 2) := by
  have hm : (B.finset.card : ℝ) ≠ 0 := by exact_mod_cast B.card_pos.ne'
  rw [blockProxObj_eq_avg_scaled, unsortedProxObj_def, Fin.sum_univ_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [sub_sq_comm]
  field_simp [hm]; ring

/-- Under `IsWeaklyConvexPenalty ψ lam μ` and `0 < η < 1 / μ`, `blockProxObj ψ lam η y B` is
strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_blockProxObj {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ η : ℝ}
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) :
    StrictConvexOn ℝ (Set.Ici 0) (blockProxObj ψ lam η y B) := by
  have hc : (0 : ℝ) < B.finset.card := Nat.cast_pos.mpr B.card_pos
  have hηBμ : η / (B.finset.card : ℝ) < 1 / ((B.finset.card : ℝ) * μ) := by
    rw [div_lt_div_iff₀ hc (mul_pos hc hwc.pos)]
    nlinarith [(lt_div_iff₀ hwc.pos).mp hημ]
  have hsc := strictConvexOn_unsortedProxObj (isWeaklyConvexPenalty_blockSum hwc B)
    (div_pos hη0 hc) hηBμ (WithLp.toLp 2 (fun _ : Fin 1 ↦ blockAvg (fun i ↦ y i) B))
  refine ⟨convex_Ici 0, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab ↦ ?_⟩
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ z₁)
  let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ z₂)
  have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h)
  have hlt := hsc.2 (show x₁ ∈ _ from fun _ ↦ hz₁) (show x₂ ∈ _ from fun _ ↦ hz₂) hxne ha hb hab
  have hcomb : a • x₁ + b • x₂ = WithLp.toLp 2 (fun _ : Fin 1 ↦ a * z₁ + b * z₂) := by
    ext i; simp [x₁, x₂, smul_eq_mul]
  rw [hcomb] at hlt
  simp only [smul_eq_mul] at hlt ⊢
  rw [blockProxObj_eq_unsorted1, blockProxObj_eq_unsorted1, blockProxObj_eq_unsorted1]
  let K : ℝ := (1 / (2 * η)) *
    (∑ i ∈ B.finset, (y i) ^ 2 - (B.finset.card : ℝ) * (blockAvg (fun i ↦ y i) B) ^ 2)
  have hK : a * K + b * K = K := by rw [← add_mul, hab, one_mul]
  dsimp only [K] at hK
  linarith

private lemma continuousOn_blockProxObj {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} (η : ℝ)
    (hcont : ∀ i : Fin p, ContinuousOn (fun z ↦ ψ z (lam i)) (Set.Ici 0))
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) :
    ContinuousOn (blockProxObj ψ lam η y B) (Set.Ici 0) := by
  rw [funext (blockProxObj_def ψ lam η y B)]
  exact continuousOn_finsetSum B.finset fun i _ ↦
    ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn).add (hcont i)

/-- Under continuity on `[0, ∞)`, `IsWeaklyConvexPenalty ψ lam μ`, and `0 < η < 1 / μ`,
`blockProxObj ψ lam η y B` attains a unique minimum on `[0, ∞)`. -/
theorem existsUnique_isMinOn_blockProxObj {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ η : ℝ}
    (hcont : ∀ i : Fin p, ContinuousOn (fun z ↦ ψ z (lam i)) (Set.Ici 0))
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) :
    ∃! z : ℝ, 0 ≤ z ∧ IsMinOn (blockProxObj ψ lam η y B) (Set.Ici 0) z := by
  have hc : (0 : ℝ) < B.finset.card := Nat.cast_pos.mpr B.card_pos
  have hηBμ : η / (B.finset.card : ℝ) < 1 / ((B.finset.card : ℝ) * μ) := by
    rw [div_lt_div_iff₀ hc (mul_pos hc hwc.pos)]
    nlinarith [(lt_div_iff₀ hwc.pos).mp hημ]
  obtain ⟨xstar, ⟨hx_cone, hx_min⟩, hx_uniq⟩ := existsUnique_isMinOn_unsortedProxObj
    (fun _ ↦ continuousOn_finsetSum B.finset fun i _ ↦ hcont i)
    (isWeaklyConvexPenalty_blockSum hwc B) (div_pos hη0 hc) hηBμ
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ blockAvg (fun i ↦ y i) B))
  have hcone1 : ∀ z : ℝ,
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ z) : EuclideanSpace ℝ (Fin 1)) ∈ nonnegAntitoneCone 1 ↔
        0 ≤ z := fun z ↦
    (mem_nonnegAntitoneCone_iff).trans
      ⟨fun h ↦ h.2 0, fun hz ↦ ⟨fun i j _ ↦ by rw [Subsingleton.elim i j], fun _ ↦ hz⟩⟩
  have hmin_iff : ∀ z : ℝ,
      IsMinOn (blockProxObj ψ lam η y B) (Set.Ici 0) z ↔
        IsMinOn (unsortedProxObj (fun t _ ↦ ∑ i ∈ B.finset, ψ t (lam i)) (fun _ : Fin 1 ↦ 1)
          (η / (B.finset.card : ℝ))
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ blockAvg (fun i ↦ y i) B)))
          (nonnegAntitoneCone 1) (WithLp.toLp 2 (fun _ : Fin 1 ↦ z)) := fun z ↦ by
    constructor <;> intro h w hw
    · have hw_eq : w = WithLp.toLp 2 (fun _ : Fin 1 ↦ w 0) := by ext i; fin_cases i; rfl
      have hzw := h ((mem_nonnegAntitoneCone_iff.mp hw).2 0)
      change blockProxObj ψ lam η y B z ≤ blockProxObj ψ lam η y B (w 0) at hzw
      rw [blockProxObj_eq_unsorted1, blockProxObj_eq_unsorted1, ← hw_eq] at hzw
      change _ ≤ _; linarith
    · have hzw := h ((hcone1 w).mpr hw)
      change _ ≤ _ at hzw
      change blockProxObj ψ lam η y B z ≤ blockProxObj ψ lam η y B w
      rw [blockProxObj_eq_unsorted1, blockProxObj_eq_unsorted1]; linarith
  have hx_eq : xstar = WithLp.toLp 2 (fun _ : Fin 1 ↦ xstar 0) := by ext i; fin_cases i; rfl
  refine ⟨xstar 0, ⟨(mem_nonnegAntitoneCone_iff.mp hx_cone).2 0,
      (hmin_iff (xstar 0)).mpr (hx_eq ▸ hx_min)⟩, fun z ⟨hz, hmin⟩ ↦ ?_⟩
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
    (hx_uniq (WithLp.toLp 2 (fun _ : Fin 1 ↦ z)) ⟨(hcone1 z).mpr hz, (hmin_iff z).mp hmin⟩)

/-- Block-pooling operator `weakChi ψ lam η y B`: the unique nonnegative minimizer of
`blockProxObj ψ lam η y B` on `[0, ∞)`. -/
noncomputable def weakChi {p : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) : ℝ :=
  sInf {z : ℝ | 0 ≤ z ∧ IsMinOn (blockProxObj ψ lam η y B) (Set.Ici 0) z}

theorem weakChi_def {p : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) :
    weakChi ψ lam η y B =
      sInf {z : ℝ | 0 ≤ z ∧ IsMinOn (blockProxObj ψ lam η y B) (Set.Ici 0) z} := by
  rw [weakChi]

/-- `weakChi ψ lam η y B` is always nonnegative. -/
theorem weakChi_nonneg {p : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) : 0 ≤ weakChi ψ lam η y B := by
  rw [weakChi_def]; exact Real.sInf_nonneg fun _ hz ↦ hz.1

/-- `weakChi ψ lam η y B` minimizes `blockProxObj ψ lam η y B` on `[0, ∞)`. -/
theorem weakChi_isMinOn {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ η : ℝ}
    (hcont : ∀ i : Fin p, ContinuousOn (fun z ↦ ψ z (lam i)) (Set.Ici 0))
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) :
    IsMinOn (blockProxObj ψ lam η y B) (Set.Ici 0) (weakChi ψ lam η y B) := by
  obtain ⟨zstar, ⟨hzstar_nn, hzstar_min⟩, hzstar_uniq⟩ :=
    existsUnique_isMinOn_blockProxObj hcont hwc hη0 hημ y B
  have hset : {z : ℝ | 0 ≤ z ∧ IsMinOn (blockProxObj ψ lam η y B) (Set.Ici 0) z} = {zstar} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ hzstar_uniq z h, fun h ↦ h ▸ ⟨hzstar_nn, hzstar_min⟩⟩
  rw [weakChi_def, hset, csInf_singleton]; exact hzstar_min

/-- Any nonnegative minimizer of `blockProxObj ψ lam η y B` on `[0, ∞)` equals `weakChi`. -/
theorem eq_weakChi_of_isMinOn {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ η : ℝ}
    (hcont : ∀ i : Fin p, ContinuousOn (fun z ↦ ψ z (lam i)) (Set.Ici 0))
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    {y : EuclideanSpace ℝ (Fin p)} {B : Block p} {z : ℝ}
    (hz : 0 ≤ z) (hmin : IsMinOn (blockProxObj ψ lam η y B) (Set.Ici 0) z) :
    z = weakChi ψ lam η y B := by
  obtain ⟨_, _, hzstar_uniq⟩ := existsUnique_isMinOn_blockProxObj hcont hwc hη0 hημ y B
  exact (hzstar_uniq z ⟨hz, hmin⟩).trans
    (hzstar_uniq _ ⟨weakChi_nonneg ψ lam η y B, weakChi_isMinOn hcont hwc hη0 hημ y B⟩).symm

/-- Equivalence characterizing `weakChi ψ lam η y B = z`. -/
theorem weakChi_eq_iff_isMinOn {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ η : ℝ}
    (hcont : ∀ i : Fin p, ContinuousOn (fun z ↦ ψ z (lam i)) (Set.Ici 0))
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    {y : EuclideanSpace ℝ (Fin p)} {B : Block p} {z : ℝ} :
    weakChi ψ lam η y B = z ↔ 0 ≤ z ∧ IsMinOn (blockProxObj ψ lam η y B) (Set.Ici 0) z :=
  ⟨fun h ↦ h ▸ ⟨weakChi_nonneg ψ lam η y B, weakChi_isMinOn hcont hwc hη0 hημ y B⟩,
    fun ⟨hz, hmin⟩ ↦ (eq_weakChi_of_isMinOn hcont hwc hη0 hημ hz hmin).symm⟩

private lemma differentiableAt_psi_of_pos {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {l : ℝ} (hl : 0 ≤ l) {z : ℝ} (hz : 0 < z) :
    DifferentiableAt ℝ (fun t ↦ ψ t l) z := by
  rcases hl.eq_or_lt with rfl | hl_pos
  · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hz] with t ht; exact hψ.zero_right t ht.le)
  · exact ((hψ.contDiffOn_Ioi l hl_pos).differentiableOn one_ne_zero).differentiableAt
      (Ioi_mem_nhds hz)

/-- At any `z > 0`, `blockProxObj ψ lam η y B` is differentiable with derivative
`∑ i ∈ B.finset, ((1 / η) * (z - y i) + deriv (fun t ↦ ψ t (lam i)) z)`. -/
theorem hasDerivAt_blockProxObj {p : ℕ} {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) (η : ℝ) (y : EuclideanSpace ℝ (Fin p))
    (B : Block p) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (blockProxObj ψ lam η y B)
      (∑ i ∈ B.finset, ((1 / η) * (z - y i) + deriv (fun t ↦ ψ t (lam i)) z)) z := by
  have hsum : blockProxObj ψ lam η y B =
      ∑ i ∈ B.finset, (fun t ↦ (1 / (2 * η)) * (t - y i) ^ 2 + ψ t (lam i)) := by
    ext t; rw [blockProxObj_def, Finset.sum_apply]
  rw [hsum]
  refine HasDerivAt.sum fun i _ ↦ ?_
  have hsub : HasDerivAt (fun t : ℝ ↦ t - y i) (1 - 0) z :=
    (hasDerivAt_id z).sub (hasDerivAt_const z (y i))
  have h1 : HasDerivAt (fun t ↦ (1 / (2 * η)) * (t - y i) ^ 2) ((1 / η) * (z - y i)) z := by
    convert (hsub.pow 2).const_mul (1 / (2 * η)) using 1; ring
  exact h1.add (differentiableAt_psi_of_pos hψ (hlam i) hz).hasDerivAt

/-- Formula for `deriv (blockProxObj ψ lam η y B) z` at `z > 0` in terms of `blockAvg`. -/
theorem deriv_blockProxObj_eq {p : ℕ} {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) (η : ℝ) (y : EuclideanSpace ℝ (Fin p))
    (B : Block p) {z : ℝ} (hz : 0 < z) :
    deriv (blockProxObj ψ lam η y B) z =
      (B.finset.card : ℝ) / η * (z - blockAvg (fun i ↦ y i) B) +
        ∑ i ∈ B.finset, deriv (fun t ↦ ψ t (lam i)) z := by
  rw [(hasDerivAt_blockProxObj hψ hlam η y B hz).deriv, Finset.sum_add_distrib]
  congr 1
  have hcard : (B.finset.card : ℝ) ≠ 0 := by exact_mod_cast B.card_pos.ne'
  calc ∑ i ∈ B.finset, (1 / η) * (z - y i)
      = (1 / η) * ((B.finset.card : ℝ) * z - ∑ i ∈ B.finset, y i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = (B.finset.card : ℝ) / η * (z - blockAvg (fun i ↦ y i) B) := by
        rw [blockAvg_def]; field_simp [hcard]

/-- First-order KKT condition at an interior minimizer: if `0 < weakChi ψ lam η y B`, then
`deriv (blockProxObj ψ lam η y B) (weakChi ψ lam η y B) = 0`. -/
theorem weakChi_deriv_eq_zero_of_pos {p : ℕ} {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) {μ η : ℝ}
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    {y : EuclideanSpace ℝ (Fin p)} {B : Block p} (hpos : 0 < weakChi ψ lam η y B) :
    deriv (blockProxObj ψ lam η y B) (weakChi ψ lam η y B) = 0 := by
  have hcont : ∀ i : Fin p, ContinuousOn (fun z ↦ ψ z (lam i)) (Set.Ici 0) :=
    fun i ↦ hψ.continuousOn_of_nonneg (hlam i)
  have hloc := (weakChi_isMinOn hcont hwc hη0 hημ y B).isLocalMin (Ici_mem_nhds hpos)
  have hd := hasDerivAt_blockProxObj hψ hlam η y B hpos
  rw [hd.deriv]; exact hloc.hasDerivAt_eq_zero hd

private lemma convexOn_Ici_sub_ge_deriv_mul {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {z d : ℝ} (hz : 0 < z) (hd : HasDerivAt f d z) {x : ℝ} (hx : 0 ≤ x) :
    d * (x - z) ≤ f x - f z := by
  have hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (f (z + t * (x - z)) - f z) / t ≤ f x - f z := by
    intro t ht
    have hcomb := hf.2 hz.le hx (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    simp only [smul_eq_mul] at hcomb
    rw [show (1 - t) * z + t * x = z + t * (x - z) by ring] at hcomb
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  have haff : HasDerivAt (fun t : ℝ ↦ z + t * (x - z)) (x - z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x - z)).const_add z
  have hd' : HasDerivAt f d (z + (0 : ℝ) * (x - z)) := by simpa using hd
  have hline : HasDerivAt (fun t : ℝ ↦ f (z + t * (x - z))) (d * (x - z)) 0 :=
    hd'.comp (0 : ℝ) haff
  have htend : Tendsto (fun t ↦ (f (z + t * (x - z)) - f z) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (d * (x - z))) := by
    simpa [sub_zero, add_zero, zero_mul, smul_eq_mul, div_eq_inv_mul] using
      hline.tendsto_slope_zero_right
  exact le_of_tendsto htend
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact hslope t ht)

/-- Converse KKT sufficiency: any `z > 0` where `deriv (blockProxObj ψ lam η y B) z = 0`
equals `weakChi ψ lam η y B`. -/
theorem eq_weakChi_of_deriv_eq_zero {p : ℕ} {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) {μ η : ℝ}
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    {y : EuclideanSpace ℝ (Fin p)} {B : Block p} {z : ℝ} (hz : 0 < z)
    (hderiv : deriv (blockProxObj ψ lam η y B) z = 0) :
    z = weakChi ψ lam η y B := by
  have hcont : ∀ i : Fin p, ContinuousOn (fun t ↦ ψ t (lam i)) (Set.Ici 0) :=
    fun i ↦ hψ.continuousOn_of_nonneg (hlam i)
  have hd_raw := hasDerivAt_blockProxObj hψ hlam η y B hz
  have hd : HasDerivAt (blockProxObj ψ lam η y B) 0 z := by
    rwa [← hd_raw.deriv, hderiv] at hd_raw
  refine eq_weakChi_of_isMinOn hcont hwc hη0 hημ hz.le fun x hx ↦ ?_
  have hsub := convexOn_Ici_sub_ge_deriv_mul
    (strictConvexOn_blockProxObj hwc hη0 hημ y B).convexOn hz hd hx
  change blockProxObj ψ lam η y B z ≤ blockProxObj ψ lam η y B x; linarith

/-- Boundary KKT characterization: `weakChi ψ lam η y B = 0` iff the derivative of
`blockProxObj ψ lam η y B` is nonnegative on all of `(0, ∞)`. -/
theorem weakChi_eq_zero_iff {p : ℕ} {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) {μ η : ℝ}
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) :
    weakChi ψ lam η y B = 0 ↔ ∀ z > 0, 0 ≤ deriv (blockProxObj ψ lam η y B) z := by
  have hcont : ∀ i : Fin p, ContinuousOn (fun t ↦ ψ t (lam i)) (Set.Ici 0) :=
    fun i ↦ hψ.continuousOn_of_nonneg (hlam i)
  have hconv := (strictConvexOn_blockProxObj hwc hη0 hημ y B).convexOn
  constructor
  · intro h0 z hz
    have hmin : blockProxObj ψ lam η y B 0 ≤ blockProxObj ψ lam η y B z :=
      (h0 ▸ weakChi_isMinOn hcont hwc hη0 hημ y B) hz.le
    have hd := hasDerivAt_blockProxObj hψ hlam η y B hz
    have hsub := convexOn_Ici_sub_ge_deriv_mul hconv hz hd le_rfl
    rw [← hd.deriv] at hsub; nlinarith
  · intro hnonneg
    have hmono : MonotoneOn (blockProxObj ψ lam η y B) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_blockProxObj η hcont y B)
        ?_ (by rw [interior_Ici]; exact hnonneg)
      rw [interior_Ici]
      exact fun z (hz : 0 < z) ↦
        (hasDerivAt_blockProxObj hψ hlam η y B hz).differentiableAt.differentiableWithinAt
    exact (eq_weakChi_of_isMinOn hcont hwc hη0 hημ le_rfl fun z hz ↦
      hmono self_mem_Ici hz hz).symm

/-- `weakChi ψ lam η y B` is the unique minimizer on `[0, ∞)` of the block-averaged objective
`z ↦ (1 / (2 * η)) * (z - blockAvg (fun i ↦ y i) B) ^ 2 + (1 / |B|) * ∑ i ∈ B, ψ z (lam i)`. -/
theorem weakChi_eq_avg_prox {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ η : ℝ}
    (hcont : ∀ i : Fin p, ContinuousOn (fun z ↦ ψ z (lam i)) (Set.Ici 0))
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) :
    IsMinOn
        (fun z ↦ (1 / (2 * η)) * (z - blockAvg (fun i ↦ y i) B) ^ 2 +
          (1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ z (lam i))
        (Set.Ici 0) (weakChi ψ lam η y B) ∧
      ∀ z, 0 ≤ z →
        IsMinOn
          (fun z ↦ (1 / (2 * η)) * (z - blockAvg (fun i ↦ y i) B) ^ 2 +
            (1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ z (lam i))
          (Set.Ici 0) z → z = weakChi ψ lam η y B := by
  have hm : (0 : ℝ) < B.finset.card := Nat.cast_pos.mpr B.card_pos
  have hiff : ∀ z : ℝ,
      IsMinOn
          (fun t ↦ (1 / (2 * η)) * (t - blockAvg (fun i ↦ y i) B) ^ 2 +
            (1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ t (lam i))
          (Set.Ici 0) z ↔
        IsMinOn (blockProxObj ψ lam η y B) (Set.Ici 0) z := fun z ↦ by
    constructor <;> intro h w hw
    · have hzw := h hw; change _ ≤ _ at hzw
      change blockProxObj ψ lam η y B z ≤ blockProxObj ψ lam η y B w
      rw [blockProxObj_eq_avg_scaled, blockProxObj_eq_avg_scaled]; nlinarith
    · have hzw := h hw
      change blockProxObj ψ lam η y B z ≤ blockProxObj ψ lam η y B w at hzw
      rw [blockProxObj_eq_avg_scaled, blockProxObj_eq_avg_scaled] at hzw
      change _ ≤ _; nlinarith
  exact ⟨(hiff _).mpr (weakChi_isMinOn hcont hwc hη0 hημ y B),
    fun z hz hmin ↦ eq_weakChi_of_isMinOn hcont hwc hη0 hημ hz ((hiff z).mp hmin)⟩

/-- When `0 ≤ blockAvg (fun i ↦ y i) B` and `IsSortedPenaltyKernel ψ`, `weakChi ψ lam η y B`
realizes the unique 1D proximal point in `proxMapReal` of the block-averaged scalar penalty. -/
theorem proxMapReal_blockAvg_eq_singleton {p : ℕ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {μ η : ℝ} (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    {y : EuclideanSpace ℝ (Fin p)} {B : Block p}
    (hybar : 0 ≤ blockAvg (fun i ↦ y i) B) :
    proxMapReal
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          (1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ |x 0| (lam i))
        η (WithLp.toLp 2 (fun _ ↦ blockAvg (fun i ↦ y i) B)) =
      {WithLp.toLp 2 (fun _ ↦ weakChi ψ lam η y B)} := by
  have hcont : ∀ i : Fin p, ContinuousOn (fun z ↦ ψ z (lam i)) (Set.Ici 0) :=
    fun i ↦ hψ.continuousOn_of_nonneg (hlam i)
  obtain ⟨hmin_avg, huniq_avg⟩ := weakChi_eq_avg_prox hcont hwc hη0 hημ y B
  let ybar := blockAvg (fun i ↦ y i) B
  let y1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ ybar)
  have hnorm1 : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x - y1‖ ^ 2 = (x 0 - ybar) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, y1]
  have hobj_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      η * ((1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ |x 0| (lam i)) +
          (1 / 2 : ℝ) * ‖x - y1‖ ^ 2 =
        η * ((1 / (2 * η)) * (|x 0| - ybar) ^ 2 +
            (1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ |x 0| (lam i)) +
          (1 / 2 : ℝ) * ((x 0 - ybar) ^ 2 - (|x 0| - ybar) ^ 2) := fun x ↦ by
    rw [hnorm1]; field_simp [hη0.ne']; ring
  ext x; rw [mem_proxMapReal_iff, isMinOn_univ_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hx0_nn : 0 ≤ x 0 := by
      by_contra hneg; push Not at hneg
      rcases hybar.eq_or_lt with hy0 | hypos
      · have h0 := hx (WithLp.toLp 2 (fun _ ↦ 0))
        have hsum0 : ∑ i ∈ B.finset, ψ |0| (lam i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
          rw [abs_zero]
          rcases (hlam i).eq_or_lt with hli0 | hli_pos
          · rw [← hli0]; exact hψ.zero_right 0 le_rfl
          · exact hψ.map_zero (lam i) hli_pos
        have hsum_nn : 0 ≤ ∑ i ∈ B.finset, ψ |x 0| (lam i) :=
          Finset.sum_nonneg fun i _ ↦ hψ.nonneg (abs_nonneg _) (hlam i)
        rw [hnorm1, hnorm1] at h0
        change _ ≤ η * ((1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ |0| (lam i)) +
            (1 / 2 : ℝ) * ((0 : ℝ) - ybar) ^ 2 at h0
        rw [hsum0, mul_zero, mul_zero, zero_add, show ybar = 0 from hy0.symm] at h0
        have hmul_nn : 0 ≤ η * ((1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ |x 0| (lam i)) :=
          mul_nonneg hη0.le (mul_nonneg (by positivity) hsum_nn)
        nlinarith [sq_pos_of_ne_zero hneg.ne]
      · have hle := hx (WithLp.toLp 2 (fun _ ↦ |x 0|))
        rw [hnorm1, hnorm1] at hle
        change _ ≤ η * ((1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ (|(|x 0|)|) (lam i)) +
            (1 / 2 : ℝ) * (|x 0| - ybar) ^ 2 at hle
        rw [abs_abs, abs_of_neg hneg] at hle; nlinarith
    have hx_min : IsMinOn
        (fun z ↦ (1 / (2 * η)) * (z - ybar) ^ 2 +
          (1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ z (lam i)) (Set.Ici 0) (x 0) := by
      intro z hz
      have hle := hx (WithLp.toLp 2 (fun _ ↦ z))
      change η * ((1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ |x 0| (lam i)) +
          (1 / 2 : ℝ) * ‖x - y1‖ ^ 2 ≤
        η * ((1 / (B.finset.card : ℝ)) *
            ∑ i ∈ B.finset, ψ |(WithLp.toLp 2 (fun _ ↦ z) : EuclideanSpace ℝ (Fin 1)) 0| (lam i)) +
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 (fun _ ↦ z) - y1‖ ^ 2 at hle
      have h0z : (WithLp.toLp 2 (fun _ ↦ z) : EuclideanSpace ℝ (Fin 1)) 0 = z := rfl
      rw [hobj_eq, hobj_eq, h0z, abs_of_nonneg hx0_nn, abs_of_nonneg hz, sub_self, sub_self,
        mul_zero, add_zero, add_zero] at hle
      exact le_of_mul_le_mul_left hle hη0
    ext i; fin_cases i; exact huniq_avg (x 0) hx0_nn hx_min
  · rintro rfl z
    have hle := hmin_avg (abs_nonneg (z 0))
    have hsq_le : (|z 0| - ybar) ^ 2 ≤ (z 0 - ybar) ^ 2 := by
      rcases le_total 0 (z 0) with hz0 | hz0
      · rw [abs_of_nonneg hz0]
      · rw [abs_of_nonpos hz0]; nlinarith [hybar]
    have hx_nn := weakChi_nonneg ψ lam η y B
    change η * ((1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset,
          ψ |(WithLp.toLp 2 (fun _ ↦ weakChi ψ lam η y B) : EuclideanSpace ℝ (Fin 1)) 0| (lam i)) +
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (fun _ ↦ weakChi ψ lam η y B) - y1‖ ^ 2 ≤
      η * ((1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ |z 0| (lam i)) +
        (1 / 2 : ℝ) * ‖z - y1‖ ^ 2
    rw [hobj_eq, hobj_eq]
    have h0 : (WithLp.toLp 2 (fun _ ↦ weakChi ψ lam η y B) : EuclideanSpace ℝ (Fin 1)) 0 =
        weakChi ψ lam η y B := rfl
    rw [h0, abs_of_nonneg hx_nn, sub_self, mul_zero, add_zero]
    have hmul := mul_le_mul_of_nonneg_left hle hη0.le
    change _ ≤ _ at hmul; nlinarith

/-- Separable penalty specialization: when `ψ z (lam i) = lam i * ψ₀ z` on `[0, ∞)` for every
`i ∈ B.finset`, `weakChi ψ lam η y B` is the unique minimizer on `[0, ∞)` of
`z ↦ (1 / 2) * (z - blockAvg (fun i ↦ y i) B) ^ 2 + (blockAvg lam B * η) * ψ₀ z`. -/
theorem weakChi_eq_separable_prox {p : ℕ} {ψ : ℝ → ℝ → ℝ} {ψ₀ : ℝ → ℝ}
    {lam : Fin p → ℝ} {μ η : ℝ} (y : EuclideanSpace ℝ (Fin p)) (B : Block p)
    (hsep : ∀ i ∈ B.finset, ∀ z ≥ 0, ψ z (lam i) = lam i * ψ₀ z)
    (hcont : ∀ i : Fin p, ContinuousOn (fun z ↦ ψ z (lam i)) (Set.Ici 0))
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ) :
    IsMinOn
        (fun z ↦ (1 / 2 : ℝ) * (z - blockAvg (fun i ↦ y i) B) ^ 2 +
          (blockAvg lam B * η) * ψ₀ z)
        (Set.Ici 0) (weakChi ψ lam η y B) ∧
      ∀ z, 0 ≤ z →
        IsMinOn
          (fun z ↦ (1 / 2 : ℝ) * (z - blockAvg (fun i ↦ y i) B) ^ 2 +
            (blockAvg lam B * η) * ψ₀ z)
          (Set.Ici 0) z → z = weakChi ψ lam η y B := by
  obtain ⟨hmin_avg, huniq_avg⟩ := weakChi_eq_avg_prox hcont hwc hη0 hημ y B
  have hcard : (B.finset.card : ℝ) ≠ 0 := by exact_mod_cast B.card_pos.ne'
  have hscale : ∀ z ≥ 0,
      (1 / 2 : ℝ) * (z - blockAvg (fun i ↦ y i) B) ^ 2 + (blockAvg lam B * η) * ψ₀ z =
        η * ((1 / (2 * η)) * (z - blockAvg (fun i ↦ y i) B) ^ 2 +
          (1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ z (lam i)) := fun z hz ↦ by
    have hsum : ∑ i ∈ B.finset, ψ z (lam i) = (∑ i ∈ B.finset, lam i) * ψ₀ z := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ hsep i hi z hz
    rw [hsum, sum_eq_card_mul_blockAvg lam B]
    field_simp [hη0.ne', hcard]
  have hiff : ∀ z ≥ 0,
      IsMinOn (fun t ↦ (1 / 2 : ℝ) * (t - blockAvg (fun i ↦ y i) B) ^ 2 +
          (blockAvg lam B * η) * ψ₀ t) (Set.Ici 0) z ↔
        IsMinOn (fun t ↦ (1 / (2 * η)) * (t - blockAvg (fun i ↦ y i) B) ^ 2 +
          (1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ t (lam i)) (Set.Ici 0) z := fun z hz ↦ by
    constructor <;> intro h w hw
    · have hzw : _ ≤ _ := h hw
      change _ ≤ _
      dsimp only at hzw ⊢
      rw [hscale z hz, hscale w hw] at hzw; exact le_of_mul_le_mul_left hzw hη0
    · have hzw : _ ≤ _ := h hw
      change _ ≤ _
      dsimp only at hzw ⊢
      rw [hscale z hz, hscale w hw]; exact mul_le_mul_of_nonneg_left hzw hη0.le
  exact ⟨(hiff _ (weakChi_nonneg ψ lam η y B)).mpr hmin_avg,
    fun z hz hmin ↦ huniq_avg z hz ((hiff z hz).mp hmin)⟩

/-- Separable 1D `proxMapReal` representation: when `ψ z (lam i) = lam i * ψ₀ z` on `[0, ∞)` for
every `i ∈ B.finset` and `0 ≤ blockAvg (fun i ↦ y i) B`, `weakChi ψ lam η y B` realizes the unique
1D proximal point `proxMapReal (fun x ↦ blockAvg lam B * ψ₀ |x 0|) η ȳ_B`. -/
theorem proxMapReal_separable_blockAvg_eq_singleton {p : ℕ} {ψ : ℝ → ℝ → ℝ} {ψ₀ : ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {μ η : ℝ} (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    {y : EuclideanSpace ℝ (Fin p)} {B : Block p}
    (hsep : ∀ i ∈ B.finset, ∀ z ≥ 0, ψ z (lam i) = lam i * ψ₀ z)
    (hybar : 0 ≤ blockAvg (fun i ↦ y i) B) :
    proxMapReal
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ blockAvg lam B * ψ₀ |x 0|)
        η (WithLp.toLp 2 (fun _ ↦ blockAvg (fun i ↦ y i) B)) =
      {WithLp.toLp 2 (fun _ ↦ weakChi ψ lam η y B)} := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ blockAvg lam B * ψ₀ |x 0|) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦
        (1 / (B.finset.card : ℝ)) * ∑ i ∈ B.finset, ψ |x 0| (lam i) := by
    ext x
    have hsum : ∑ i ∈ B.finset, ψ |x 0| (lam i) = (∑ i ∈ B.finset, lam i) * ψ₀ |x 0| := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ hsep i hi |x 0| (abs_nonneg _)
    rw [hsum, blockAvg_def]; ring
  rw [hfun]; exact proxMapReal_blockAvg_eq_singleton hψ hlam hwc hη0 hημ hybar

private lemma strictMonoOn_or_anti_of_isMinOn {f : ℝ → ℝ} {zstar : ℝ}
    (hf_strict : StrictConvexOn ℝ (Set.Ici 0) f) (hzstar : 0 ≤ zstar)
    (hmin : IsMinOn f (Set.Ici 0) zstar) :
    (∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ zstar → f v < f u) ∧
      (∀ {u v : ℝ}, zstar ≤ u → u < v → f u < f v) := by
  refine ⟨fun {u v} hu huv hv ↦ ?_, fun {u v} hu huv ↦ ?_⟩
  · rcases hv.eq_or_lt with rfl | hv_lt
    · have hle : f v ≤ f u := hmin hu
      by_contra hnot
      have heq : f v = f u := le_antisymm hle (not_lt.mp hnot)
      have hlt := hf_strict.2 hu hzstar huv.ne (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hlt
      have hm : f v ≤ f ((1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v) := hmin (show (0 : ℝ) ≤ _ by linarith)
      linarith
    · let b : ℝ := (v - u) / (zstar - u)
      have hden : 0 < zstar - u := by linarith
      have hb1 : b < 1 := (div_lt_one hden).mpr (by linarith : v - u < zstar - u)
      have hb0 : 0 < b := div_pos (sub_pos.mpr huv) hden
      have hlt := hf_strict.2 hu hzstar (lt_trans huv hv_lt).ne (sub_pos.mpr hb1) hb0 (by ring)
      simp only [smul_eq_mul] at hlt
      rw [show (1 - b) * u + b * zstar = v by dsimp only [b]; field_simp [hden.ne']; ring] at hlt
      have hz_le : f zstar ≤ f u := hmin hu
      nlinarith
  · have hv0 : 0 ≤ v := le_trans hzstar (le_trans hu huv.le)
    rcases hu.eq_or_lt with rfl | hu_gt
    · have hle : f zstar ≤ f v := hmin hv0
      by_contra hnot
      have heq : f zstar = f v := le_antisymm hle (not_lt.mp hnot)
      have hlt := hf_strict.2 hzstar hv0 huv.ne (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hlt
      have hm : f zstar ≤ f ((1 / 2 : ℝ) * zstar + (1 / 2 : ℝ) * v) :=
        hmin (show (0 : ℝ) ≤ _ by linarith)
      linarith
    · let b : ℝ := (u - zstar) / (v - zstar)
      have hden : 0 < v - zstar := by linarith
      have hb1 : b < 1 := (div_lt_one hden).mpr (by linarith : u - zstar < v - zstar)
      have hb0 : 0 < b := div_pos (sub_pos.mpr hu_gt) hden
      have hlt := hf_strict.2 hzstar hv0 (lt_trans hu_gt huv).ne (sub_pos.mpr hb1) hb0 (by ring)
      simp only [smul_eq_mul] at hlt
      rw [show (1 - b) * zstar + b * v = u by dsimp only [b]; field_simp [hden.ne']; ring] at hlt
      have hz_le : f zstar ≤ f v := hmin hv0
      nlinarith

/-- Under `IsSortedPenaltyKernel ψ`, `∀ i, 0 ≤ lam i`, `IsWeaklyConvexPenalty ψ lam μ`, and
`0 < η < 1 / μ`, `weakChi ψ lam η y` satisfies `IsPoolBracketRule`. -/
theorem isPoolBracketRule_weakChi {p : ℕ} {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) {μ η : ℝ}
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    (y : EuclideanSpace ℝ (Fin p)) :
    IsPoolBracketRule (weakChi ψ lam η y) := by
  have hcont : ∀ i : Fin p, ContinuousOn (fun z ↦ ψ z (lam i)) (Set.Ici 0) :=
    fun i ↦ hψ.continuousOn_of_nonneg (hlam i)
  have hmono_B : ∀ B : Block p,
      (∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ weakChi ψ lam η y B →
        blockProxObj ψ lam η y B v < blockProxObj ψ lam η y B u) ∧
      (∀ {u v : ℝ}, weakChi ψ lam η y B ≤ u → u < v →
        blockProxObj ψ lam η y B u < blockProxObj ψ lam η y B v) := fun B ↦
    strictMonoOn_or_anti_of_isMinOn (strictConvexOn_blockProxObj hwc hη0 hημ y B)
      (weakChi_nonneg ψ lam η y B) (weakChi_isMinOn hcont hwc hη0 hημ y B)
  refine ⟨?_, ?_, ?_⟩
  · intro B₁ B₂ hadj hle
    constructor
    · by_contra hlt; push Not at hlt
      have h1 := (hmono_B B₁).1 (weakChi_nonneg ψ lam η y _) hlt le_rfl
      have h2 := (hmono_B B₂).1 (weakChi_nonneg ψ lam η y _) hlt hle
      have hm : blockProxObj ψ lam η y (B₁.merge B₂ hadj) (weakChi ψ lam η y (B₁.merge B₂ hadj)) ≤
          blockProxObj ψ lam η y (B₁.merge B₂ hadj) (weakChi ψ lam η y B₁) :=
        weakChi_isMinOn hcont hwc hη0 hημ y (B₁.merge B₂ hadj) (weakChi_nonneg ψ lam η y B₁)
      rw [blockProxObj_merge, blockProxObj_merge] at hm; linarith
    · by_contra hlt; push Not at hlt
      have h1 := (hmono_B B₁).2 hle hlt
      have h2 := (hmono_B B₂).2 le_rfl hlt
      have hm : blockProxObj ψ lam η y (B₁.merge B₂ hadj) (weakChi ψ lam η y (B₁.merge B₂ hadj)) ≤
          blockProxObj ψ lam η y (B₁.merge B₂ hadj) (weakChi ψ lam η y B₂) :=
        weakChi_isMinOn hcont hwc hη0 hημ y (B₁.merge B₂ hadj) (weakChi_nonneg ψ lam η y B₂)
      rw [blockProxObj_merge, blockProxObj_merge] at hm; linarith
  · intro B₁ B₂ hadj
    by_contra hlt; push Not at hlt
    let m := max (weakChi ψ lam η y B₁) (weakChi ψ lam η y B₂)
    have hm_nn : 0 ≤ m := le_trans (weakChi_nonneg ψ lam η y B₁) (le_max_left _ _)
    have h1 := (hmono_B B₁).2 (le_max_left _ _) hlt
    have h2 := (hmono_B B₂).2 (le_max_right _ _) hlt
    have hm : blockProxObj ψ lam η y (B₁.merge B₂ hadj) (weakChi ψ lam η y (B₁.merge B₂ hadj)) ≤
        blockProxObj ψ lam η y (B₁.merge B₂ hadj) m :=
      weakChi_isMinOn hcont hwc hη0 hημ y (B₁.merge B₂ hadj) hm_nn
    rw [blockProxObj_merge, blockProxObj_merge] at hm; linarith
  · intro B₁ B₂ hadj heq
    let z₁ := weakChi ψ lam η y B₁
    let z₂ := weakChi ψ lam η y B₂
    let zstar := weakChi ψ lam η y (B₁.merge B₂ hadj)
    rcases (weakChi_nonneg ψ lam η y (B₁.merge B₂ hadj)).eq_or_lt with hz0 | hzpos
    · change zstar ≤ z₂; rw [show zstar = 0 from hz0.symm]; exact weakChi_nonneg ψ lam η y B₂
    · by_contra hlt; push Not at hlt
      have hz₁_pos : 0 < z₁ := by dsimp only [z₁]; rw [heq]; exact hzpos
      have hd₁_raw := hasDerivAt_blockProxObj hψ hlam η y B₁ hz₁_pos
      have hd₁ : HasDerivAt (blockProxObj ψ lam η y B₁) 0 z₁ := by
        rwa [← hd₁_raw.deriv, weakChi_deriv_eq_zero_of_pos hψ hlam hwc hη0 hημ hz₁_pos] at hd₁_raw
      have hz₂_lt_z₁ : z₂ < z₁ := by dsimp only [z₁, z₂]; rwa [heq]
      let δ := blockProxObj ψ lam η y B₂ z₁ - blockProxObj ψ lam η y B₂ z₂
      have hδ : 0 < δ := sub_pos.mpr ((hmono_B B₂).2 le_rfl hz₂_lt_z₁)
      have haff : HasDerivAt (fun t : ℝ ↦ z₁ + t * (z₂ - z₁)) (z₂ - z₁) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z₂ - z₁)).const_add z₁
      have hd₁' : HasDerivAt (blockProxObj ψ lam η y B₁) 0 (z₁ + (0 : ℝ) * (z₂ - z₁)) := by
        simpa using hd₁
      have hline := hd₁'.comp (0 : ℝ) haff
      have htend : Tendsto
          (fun t : ℝ ↦ (blockProxObj ψ lam η y B₁ (z₁ + t * (z₂ - z₁)) -
            blockProxObj ψ lam η y B₁ z₁) / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Function.comp_def, sub_zero, add_zero, zero_mul, smul_eq_mul, div_eq_inv_mul] using
          hline.tendsto_slope_zero_right
      obtain ⟨t, ht1, ht2⟩ :=
        ((htend.eventually (Iio_mem_nhds hδ)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
      let zt : ℝ := z₁ + t * (z₂ - z₁)
      have hcomb : zt = (1 - t) * z₁ + t * z₂ := by dsimp only [zt]; ring
      have hzt_nn : 0 ≤ zt := hcomb ▸ add_nonneg
        (mul_nonneg (sub_nonneg.mpr ht2.2.le) hz₁_pos.le)
        (mul_nonneg ht2.1.le (weakChi_nonneg ψ lam η y B₂))
      have hF₁ : blockProxObj ψ lam η y B₁ zt < blockProxObj ψ lam η y B₁ z₁ + t * δ := by
        linarith [(div_lt_iff₀ ht2.1).mp ht1]
      have hconv₂ := (strictConvexOn_blockProxObj hwc hη0 hημ y B₂).convexOn.2
        (weakChi_nonneg ψ lam η y B₁) (weakChi_nonneg ψ lam η y B₂)
        (sub_nonneg.mpr ht2.2.le) ht2.1.le (by ring)
      simp only [smul_eq_mul] at hconv₂
      rw [← hcomb] at hconv₂
      change blockProxObj ψ lam η y B₂ zt ≤
        (1 - t) * blockProxObj ψ lam η y B₂ z₁ + t * blockProxObj ψ lam η y B₂ z₂ at hconv₂
      have hm : blockProxObj ψ lam η y (B₁.merge B₂ hadj) zstar ≤
          blockProxObj ψ lam η y (B₁.merge B₂ hadj) zt :=
        weakChi_isMinOn hcont hwc hη0 hημ y (B₁.merge B₂ hadj) hzt_nn
      rw [blockProxObj_merge, blockProxObj_merge] at hm
      dsimp only [z₁, z₂, zstar, δ] at hm hF₁ hconv₂
      rw [← heq] at hm; linarith

private lemma sum_Icc_mul_eq_abel {lo hi : ℕ} (hle : lo ≤ hi) (a b : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc lo hi, a k * b k =
      ∑ j ∈ Finset.Ico lo hi, (∑ k ∈ Finset.Icc lo j, a k) * (b j - b (j + 1)) +
        (∑ k ∈ Finset.Icc lo hi, a k) * b hi := by
  induction hi, hle using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), ih,
      Finset.sum_Ico_succ_top hm, Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm)]
    ring

private lemma sum_Icc_eq_block {p : ℕ} (B : Block p) (f : Fin p → ℝ) :
    ∑ k ∈ Finset.Icc B.lo B.hi, (if hk : k < p then f ⟨k, hk⟩ else 0) =
      ∑ i ∈ B.finset, f i := by
  refine Finset.sum_bij (fun k hk ↦ ⟨k, lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 B.hi_lt⟩)
    (fun k hk ↦ (Block.mem_finset_iff B _).mpr (Finset.mem_Icc.mp hk))
    (fun _ _ _ _ h ↦ Fin.mk.inj h)
    (fun i hi ↦ ⟨i.val, Finset.mem_Icc.mpr ((Block.mem_finset_iff B i).mp hi), Fin.ext rfl⟩)
    fun k hk ↦ by simp [lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 B.hi_lt]

private lemma block_deriv_nonneg_of_weakChi_le {p : ℕ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {μ η : ℝ} (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) {z : ℝ} (hz : 0 < z)
    (hchi : weakChi ψ lam η y B ≤ z) :
    0 ≤ deriv (blockProxObj ψ lam η y B) z := by
  have hcont : ∀ i : Fin p, ContinuousOn (fun t ↦ ψ t (lam i)) (Set.Ici 0) :=
    fun i ↦ hψ.continuousOn_of_nonneg (hlam i)
  rcases hchi.eq_or_lt with heq | hlt
  · rw [← heq]; exact (weakChi_deriv_eq_zero_of_pos hψ hlam hwc hη0 hημ (heq ▸ hz)).ge
  · have hd := hasDerivAt_blockProxObj hψ hlam η y B hz
    have hsub := convexOn_Ici_sub_ge_deriv_mul
      (strictConvexOn_blockProxObj hwc hη0 hημ y B).convexOn hz hd (weakChi_nonneg ψ lam η y B)
    have hle : blockProxObj ψ lam η y B (weakChi ψ lam η y B) ≤ blockProxObj ψ lam η y B z :=
      weakChi_isMinOn hcont hwc hη0 hημ y B hz.le
    rw [← hd.deriv] at hsub; nlinarith

private lemma block_abel_lower_bound {p : ℕ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {μ η : ℝ} (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ nonnegAntitoneCone p) {z : ℝ} (hz : 0 < z)
    (hsplit : ∀ j (hq : B.lo ≤ j) (hj : j < B.hi), weakChi ψ lam η y (B.leftSplit j hq hj) ≤ z)
    (hlast : 0 ≤ deriv (blockProxObj ψ lam η y B) z * (x B.hiFin - z)) :
    blockProxObj ψ lam η y B z ≤
      ∑ i ∈ B.finset, ((1 / (2 * η)) * (x i - y i) ^ 2 + ψ (x i) (lam i)) := by
  have hx_props := mem_nonnegAntitoneCone_iff.mp hx
  let term : Fin p → ℝ → ℝ := fun i t ↦ (1 / (2 * η)) * (t - y i) ^ 2 + ψ t (lam i)
  let d : ℕ → ℝ := fun k ↦ if hk : k < p then
    (1 / η) * (z - y ⟨k, hk⟩) + deriv (fun s ↦ ψ s (lam ⟨k, hk⟩)) z else 0
  let b : ℕ → ℝ := fun k ↦ if hk : k < p then x ⟨k, hk⟩ - z else 0
  have hsub_ge : blockProxObj ψ lam η y B z ≤
      ∑ i ∈ B.finset, term i (x i) - ∑ k ∈ Finset.Icc B.lo B.hi, d k * b k := by
    have hbij : ∑ k ∈ Finset.Icc B.lo B.hi, d k * b k =
        ∑ i ∈ B.finset, ((1 / η) * (z - y i) + deriv (fun s ↦ ψ s (lam i)) z) * (x i - z) := by
      convert sum_Icc_eq_block B
        (fun i ↦ ((1 / η) * (z - y i) + deriv (fun s ↦ ψ s (lam i)) z) * (x i - z)) using 2
      with k
      split_ifs with hk <;> simp [d, b, hk]
    rw [hbij, blockProxObj_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hterm_eq : term i = blockProxObj ψ lam η y (Block.singleton i) :=
      funext fun t ↦ (blockProxObj_singleton ψ lam η y i t).symm
    have hconv : ConvexOn ℝ (Set.Ici 0) (term i) :=
      hterm_eq ▸ (strictConvexOn_blockProxObj hwc hη0 hημ y (Block.singleton i)).convexOn
    have hd1 := hasDerivAt_blockProxObj hψ hlam η y (Block.singleton i) hz
    simp only [Block.finset_singleton, Finset.sum_singleton] at hd1
    have hd : HasDerivAt (term i) ((1 / η) * (z - y i) + deriv (fun s ↦ ψ s (lam i)) z) z :=
      hterm_eq ▸ hd1
    have hcv := convexOn_Ici_sub_ge_deriv_mul hconv hz hd (hx_props.2 i)
    change _ ≤ term i (x i) - term i z at hcv; linarith
  have habel_nn : 0 ≤ ∑ k ∈ Finset.Icc B.lo B.hi, d k * b k := by
    rw [sum_Icc_mul_eq_abel B.lo_le_hi d b]
    refine add_nonneg (Finset.sum_nonneg fun j hj ↦ ?_) ?_
    · rw [Finset.mem_Ico] at hj
      have hlt_j : j < p := Nat.lt_of_lt_of_le hj.2 B.hi_lt.le
      have hlt_j1 : j + 1 < p := Nat.lt_of_le_of_lt hj.2 B.hi_lt
      have hb_diff : 0 ≤ b j - b (j + 1) := by
        simp only [b, hlt_j, hlt_j1, ↓reduceDIte]
        have hanti := hx_props.1 (Fin.le_def.mpr
          (show (⟨j, hlt_j⟩ : Fin p).val ≤ (⟨j + 1, hlt_j1⟩ : Fin p).val from Nat.le_succ j))
        linarith
      have hsum_d : ∑ k ∈ Finset.Icc B.lo j, d k =
          deriv (blockProxObj ψ lam η y (B.leftSplit j hj.1 hj.2)) z := by
        have hbij := sum_Icc_eq_block (B.leftSplit j hj.1 hj.2)
          (fun i ↦ (1 / η) * (z - y i) + deriv (fun s ↦ ψ s (lam i)) z)
        rw [Block.leftSplit_lo, Block.leftSplit_hi] at hbij
        rw [(hasDerivAt_blockProxObj hψ hlam η y (B.leftSplit j hj.1 hj.2) hz).deriv, ← hbij]
      rw [hsum_d]
      exact mul_nonneg (block_deriv_nonneg_of_weakChi_le hψ hlam hwc hη0 hημ y _ hz
        (hsplit j hj.1 hj.2)) hb_diff
    · have hsum_d : ∑ k ∈ Finset.Icc B.lo B.hi, d k = deriv (blockProxObj ψ lam η y B) z := by
        have hbij := sum_Icc_eq_block B
          (fun i ↦ (1 / η) * (z - y i) + deriv (fun s ↦ ψ s (lam i)) z)
        rw [(hasDerivAt_blockProxObj hψ hlam η y B hz).deriv, ← hbij]
      have hb_last : b B.hi = x B.hiFin - z := by
        have hfin : (⟨B.hi, B.hi_lt⟩ : Fin p) = B.hiFin := Fin.ext B.hiFin_val.symm
        simp only [b, B.hi_lt, ↓reduceDIte, hfin]
      rw [hsum_d, hb_last]; exact hlast
  linarith

private lemma block_sum_le_of_hasPAVSplitInv {p : ℕ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {μ η : ℝ} (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    (y : EuclideanSpace ℝ (Fin p)) {B : Block p}
    (hinv : HasPAVSplitInv (weakChi ψ lam η y) B)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ nonnegAntitoneCone p) :
    blockProxObj ψ lam η y B (weakChi ψ lam η y B) ≤
      ∑ i ∈ B.finset, ((1 / (2 * η)) * (x i - y i) ^ 2 + ψ (x i) (lam i)) := by
  have hx_props := mem_nonnegAntitoneCone_iff.mp hx
  have hcont : ∀ i : Fin p, ContinuousOn (fun t ↦ ψ t (lam i)) (Set.Ici 0) :=
    fun i ↦ hψ.continuousOn_of_nonneg (hlam i)
  rcases (weakChi_nonneg ψ lam η y B).eq_or_lt with h0 | hpos
  · let P : Finset (Fin p) := B.finset.filter fun i ↦ 0 < x i
    by_cases hP : P.Nonempty
    · let l := P.max' hP
      have hl_mem : l ∈ B.finset ∧ 0 < x l := by simpa [P] using Finset.max'_mem P hP
      have hl_lo : B.lo ≤ l.val := ((Block.mem_finset_iff B l).mp hl_mem.1).1
      have hl_hi : l.val ≤ B.hi := ((Block.mem_finset_iff B l).mp hl_mem.1).2
      let B' : Block p := ⟨B.lo, l.val, hl_lo, l.isLt⟩
      have hB'_sub : B'.finset ⊆ B.finset := fun i hi ↦ by
        rw [Block.mem_finset_iff] at hi ⊢; exact ⟨hi.1, hi.2.trans hl_hi⟩
      have hB'0 : weakChi ψ lam η y B' = 0 := by
        by_cases hlt : l.val < B.hi
        · have hB'_eq : B' = B.leftSplit l.val hl_lo hlt := by ext <;> rfl
          exact le_antisymm ((hB'_eq ▸ (hinv l.val hl_lo hlt).1).trans h0.symm.le)
            (weakChi_nonneg ψ lam η y B')
        · have hB'_eq : B' = B := by ext <;> simp [B', show l.val = B.hi by omega]
          rw [hB'_eq, ← h0]
      have hB'split : ∀ j (hq : B'.lo ≤ j) (hj : j < B'.hi),
          weakChi ψ lam η y (B'.leftSplit j hq hj) ≤ weakChi ψ lam η y B' := by
        intro j hq hj
        have hj_B : j < B.hi := lt_of_lt_of_le hj hl_hi
        have hls : B'.leftSplit j hq hj = B.leftSplit j hq hj_B := by ext <;> rfl
        rw [hls, hB'0]; exact (hinv j hq hj_B).1.trans h0.symm.le
      have htend_f : Tendsto (blockProxObj ψ lam η y B') (𝓝[>] 0)
          (𝓝 (blockProxObj ψ lam η y B' 0)) :=
        (continuousOn_blockProxObj η hcont y B' 0 self_mem_Ici).mono_left
          (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hev_le : ∀ᶠ ε in 𝓝[>] 0, blockProxObj ψ lam η y B' ε ≤
          ∑ i ∈ B'.finset, ((1 / (2 * η)) * (x i - y i) ^ 2 + ψ (x i) (lam i)) := by
        filter_upwards [Ioc_mem_nhdsGT hl_mem.2] with ε hε
        refine block_abel_lower_bound hψ hlam hwc hη0 hημ y B' hx hε.1
          (fun j hq hj ↦ (hB'split j hq hj).trans (hB'0.le.trans hε.1.le)) ?_
        have hd_nn := block_deriv_nonneg_of_weakChi_le hψ hlam hwc hη0 hημ y B' hε.1
          (hB'0.le.trans hε.1.le)
        have hhi_le : ε ≤ x B'.hiFin := hε.2.trans (hx_props.1 (Fin.le_def.mpr (by simp [B'])))
        exact mul_nonneg hd_nn (sub_nonneg.mpr hhi_le)
      have hB'_le := le_of_tendsto htend_f hev_le
      have hzero_rest : ∀ i ∈ B.finset \ B'.finset, x i = 0 := by
        intro i hi
        have hiB : i ∈ B.finset := (Finset.mem_sdiff.mp hi).1
        have hiB' : i ∉ B'.finset := (Finset.mem_sdiff.mp hi).2
        have hgt : l.val < i.val := by
          rw [Block.mem_finset_iff] at hiB hiB'; simp [B'] at hiB'; omega
        by_contra hne
        have hle := Finset.le_max' P i (Finset.mem_filter.mpr
          ⟨hiB, lt_of_le_of_ne (hx_props.2 i) (Ne.symm hne)⟩)
        change i.val ≤ l.val at hle; omega
      have hrest_eq : blockProxObj ψ lam η y B 0 - blockProxObj ψ lam η y B' 0 =
          ∑ i ∈ B.finset \ B'.finset, ((1 / (2 * η)) * (x i - y i) ^ 2 + ψ (x i) (lam i)) := by
        rw [blockProxObj_def, blockProxObj_def, ← Finset.sum_sdiff hB'_sub, add_sub_cancel_right]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hzero_rest i hi]
      rw [← h0, ← Finset.sum_sdiff hB'_sub, ← hrest_eq]; linarith
    · have hzero_all : ∀ i ∈ B.finset, x i = 0 := fun i hi ↦ by
        by_contra hne
        exact hP ⟨i, Finset.mem_filter.mpr ⟨hi, lt_of_le_of_ne (hx_props.2 i) (Ne.symm hne)⟩⟩
      rw [← h0, blockProxObj_def]; exact Finset.sum_le_sum fun i hi ↦ by rw [hzero_all i hi]
  · refine block_abel_lower_bound hψ hlam hwc hη0 hημ y B hx hpos
      (fun j hq hj ↦ (hinv j hq hj).1) ?_
    rw [weakChi_deriv_eq_zero_of_pos hψ hlam hwc hη0 hημ hpos, zero_mul]

/-- PAV exactness in the weakly convex regime: under `IsSortedPenaltyKernel ψ`,
`∀ i, 0 ≤ lam i`, `IsWeaklyConvexPenalty ψ lam μ`, `0 < η < 1 / μ`, and
`y ∈ nonnegAntitoneCone p`, `WithLp.toLp 2 (pavAlgo (weakChi ψ lam η y))` lies in
`proxMapReal (sortedPenalty ψ lam) η y`. -/
theorem pavAlgo_weakChi_mem_proxMapReal {p : ℕ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    {μ η : ℝ} (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ nonnegAntitoneCone p) :
    WithLp.toLp 2 (pavAlgo (weakChi ψ lam η y)) ∈ proxMapReal (sortedPenalty ψ lam) η y := by
  classical
  let χ := weakChi ψ lam η y
  let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (pavAlgo χ)
  have huK : u ∈ nonnegAntitoneCone p :=
    mem_nonnegAntitoneCone_iff.mpr ⟨pavAlgo_antitone χ, pavAlgo_nonneg χ⟩
  have hinv := pavBlocks_hasPAVSplitInv (isPoolBracketRule_weakChi hψ hlam_nn hwc hη0 hημ y)
  have hnn : ∀ B : Block p, 0 ≤ χ B := fun B ↦ weakChi_nonneg ψ lam η y B
  have hu_min : IsMinOn (unsortedProxObj ψ lam η y) (nonnegAntitoneCone p) u := by
    intro x hx
    have hnorm_eq : ∀ w : EuclideanSpace ℝ (Fin p),
        ‖y - w‖ ^ 2 = ∑ i : Fin p, (w i - y i) ^ 2 := fun w ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; rw [sub_sq_comm]
    have hobj_eq : ∀ w : EuclideanSpace ℝ (Fin p),
        unsortedProxObj ψ lam η y w =
          ∑ i : Fin p, ((1 / (2 * η)) * (w i - y i) ^ 2 + ψ (w i) (lam i)) := fun w ↦ by
      rw [unsortedProxObj_def, hnorm_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change unsortedProxObj ψ lam η y u ≤ unsortedProxObj ψ lam η y x
    rw [hobj_eq u, hobj_eq x, pavBlocks_sum_eq χ, pavBlocks_sum_eq χ]
    refine Finset.sum_le_sum fun B hB ↦ ?_
    rw [List.mem_toFinset] at hB
    have hu_eq : ∑ i ∈ B.finset, ((1 / (2 * η)) * (u i - y i) ^ 2 + ψ (u i) (lam i)) =
        blockProxObj ψ lam η y B (χ B) := by
      rw [blockProxObj_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hui : u i = χ B := pavAlgo_eq_chi_of_nonneg χ hnn hB hi
      rw [hui]
    rw [hu_eq]
    exact block_sum_le_of_hasPAVSplitInv hψ hlam_nn hwc hη0 hημ y (hinv B hB) hx
  have hinter := proxMapReal_sortedPenalty_inter_cone (ψ := ψ) (lam := lam) hη0 hy
  have hmem : u ∈ {x ∈ nonnegAntitoneCone p |
      IsMinOn (unsortedProxObj ψ lam η y) (nonnegAntitoneCone p) x} := ⟨huK, hu_min⟩
  rw [← hinter] at hmem; exact hmem.1

/-- Under `IsSortedPenaltyKernel ψ`, `Antitone lam`, `∀ i, 0 ≤ lam i`,
`IsWeaklyConvexPenalty ψ lam μ`, `0 < η < 1 / μ`, and `y ∈ nonnegAntitoneCone p`, the PAV output
`WithLp.toLp 2 (pavAlgo (weakChi ψ lam η y))` is the unique element of
`proxMapReal (sortedPenalty ψ lam) η y`. -/
theorem pavAlgo_weakChi_eq_unique {p : ℕ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {μ η : ℝ} (hwc : IsWeaklyConvexPenalty ψ lam μ)
    (hη0 : 0 < η) (hημ : η < 1 / μ) {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ nonnegAntitoneCone p) :
    proxMapReal (sortedPenalty ψ lam) η y =
      {WithLp.toLp 2 (pavAlgo (weakChi ψ lam η y))} := by
  have hmem := pavAlgo_weakChi_mem_proxMapReal hψ hlam_nn hwc hη0 hημ hy
  have hsub := subsingleton_proxMapReal_of_weaklyConvex hψ hlam_anti hlam_nn hwc hη0 hημ y
  ext x; exact ⟨fun hx ↦ hsub hx hmem, fun hx ↦ hx ▸ hmem⟩

/-- Full `ℝ^p` proximal formula in the weakly convex regime: for any `y : EuclideanSpace ℝ (Fin p)`
and any permutation `σ : Equiv.Perm (Fin p)` sorting `|y|` in non-increasing order,
`proxMapReal (sortedPenalty ψ lam) η y` is the singleton obtained by applying `pavAlgo` with
`weakChi` to `sortedAbs y`, inverting `σ`, and restoring the coordinate signs of `y`. -/
theorem proxMapReal_sortedPenalty_eq_sign_perm_pavAlgo_weakChi {p : ℕ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {μ η : ℝ} (hwc : IsWeaklyConvexPenalty ψ lam μ)
    (hη0 : 0 < η) (hημ : η < 1 / μ) (y : EuclideanSpace ℝ (Fin p))
    (σ : Equiv.Perm (Fin p)) (hσ : Antitone (fun i ↦ |y (σ i)|)) :
    proxMapReal (sortedPenalty ψ lam) η y =
      {signMul y (permVec σ⁻¹
        (WithLp.toLp 2 (pavAlgo (weakChi ψ lam η (WithLp.toLp 2 (sortedAbs y))))))} := by
  have hy_cone :
      (WithLp.toLp 2 (sortedAbs y) : EuclideanSpace ℝ (Fin p)) ∈ nonnegAntitoneCone p :=
    mem_nonnegAntitoneCone_iff.mpr ⟨sortedAbs_antitone y, sortedAbs_nonneg y⟩
  rw [proxMapReal_sortedPenalty_eq_sign_perm_sortedAbs hψ hlam_nn hη0 y σ hσ,
    pavAlgo_weakChi_eq_unique hψ hlam_anti hlam_nn hwc hη0 hημ hy_cone, Set.image_singleton]

end BlockPooling

end Papers.arxiv_2506_15315
