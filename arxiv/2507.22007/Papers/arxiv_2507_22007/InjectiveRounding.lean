module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Vojtěch Kaluža, "Extending Bilipschitz Mappings between Separated Nets",
arXiv:2507.22007 (Annales Fennici Mathematici 51(1), 2026, 237-260,
DOI: 10.54330/afm.181562), https://arxiv.org/abs/2507.22007. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2507_22007.Defs

import Papers.arxiv_2507_22007.SimultaneousSwitching
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Pi

/-!
# Injective Lattice Rounding Inside a Horizontal Slab

This module formalizes the injective rounding lemma (`inj_rounding`) for a finite family of
disjoint horizontal layers `X 1, …, X H` inside `ℝ^{d-1} × [1/2 + s, H + 1/2 - s]` whose union
`X` is `s`-separated (`d ≥ 2`, `H ≥ 1`, `0 < s ≤ 1/4`).

The proof builds a `2^8 * N^2 * H^2`-bi-Lipschitz self-homeomorphism `Ψ = Ω ∘ Ξ` of `ℝ^d` that
is the identity outside `ℝ^{d-1} × (1/2, H + 1/2)`, shifts each `x ∈ X m` horizontally by at
most `s^2`, and lands each `X m` inside `(N⁻¹ ℤ^{d-1} \ ℤ^{d-1}) × {m}`:

1. **Horizontal rounding (`Ξ`)**: partitions `ℝ^{d-1}` into cubes of side length
   `δ = s^2 / √(d - 1)`, bounds each fiber cardinality via disjoint coordinate cubes of side
   `s / √d` in `Fin d → ℝ`, counts scaled integer lattice points in each cube outside `ℤ^{d-1}`,
   selects fiberwise injections into `(N⁻¹ ℤ^{d-1} \ ℤ^{d-1})`, and applies
   `simultaneous_switching_of_le` with distortion constant `16`.
2. **Vertical alignment (`Ω`)**: uses the `N⁻¹`-separation of the injective horizontal images
   to swap each `Ξ x` vertically to height `m` via `simultaneous_switching_of_le` with distortion
   constant `16 * N^2 * H^2`.

## Main declarations

- `Papers.arxiv_2507_22007.inj_rounding`: injective bi-Lipschitz rounding of disjoint separated
  layers `X 1, …, X H` into `(N⁻¹ ℤ^{d-1} \ ℤ^{d-1}) × {m}`.

## Source correspondence

- `ddim_p.tex` (`arXiv:2507.22007`):
  `\label{lemma:inj_rounding}` (`inj_rounding`).

## Formalization Notes

None.
-/

public section

open CoarseSpace (euclideanIntLattice)
open Filter MeasureTheory Metric Set
open scoped NNReal

namespace Papers.arxiv_2507_22007

section ParameterBounds

private lemma param_N_bounds {d H N : ℕ} (hd : 2 ≤ d) (hH : 1 ≤ H) {s : ℝ}
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / 4)
    (hN : (2 * Real.sqrt d / s) ^ 3 * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ N) :
    1 ≤ N ∧ (512 : ℝ) ≤ N ∧ 1 / (2 * (N : ℝ)) < s := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt_ge : 1 ≤ Real.sqrt d := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ d)
  have hH_ge : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hexp_nonneg : (0 : ℝ) ≤ (1 : ℝ) / ((d : ℝ) - 1) :=
    div_nonneg zero_le_one (by linarith)
  have hHrpow_ge : 1 ≤ (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
    Real.one_le_rpow hH_ge hexp_nonneg
  have hratio_ge8 : 8 ≤ 2 * Real.sqrt d / s := by
    rw [le_div_iff₀ hs_pos]
    nlinarith
  have hratio_ge2s : 2 / s ≤ 2 * Real.sqrt d / s :=
    div_le_div_of_nonneg_right (by linarith) hs_pos.le
  have hN_512 : (512 : ℝ) ≤ (N : ℝ) := by
    have hpow : (512 : ℝ) ≤ (2 * Real.sqrt d / s) ^ 3 := by
      have : (8 : ℝ) ^ 3 = 512 := by norm_num
      rw [← this]
      exact pow_le_pow_left₀ (by positivity) hratio_ge8 3
    have hprod : (2 * Real.sqrt d / s) ^ 3 * 1 ≤
        (2 * Real.sqrt d / s) ^ 3 * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hHrpow_ge (by positivity)
    linarith
  have hN_ge1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hN_s : 8 / s ^ 3 ≤ (N : ℝ) := by
    have hpow : (2 / s) ^ 3 ≤ (2 * Real.sqrt d / s) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hratio_ge2s 3
    have hrew : (2 / s) ^ 3 = 8 / s ^ 3 := by ring
    have hprod : (2 * Real.sqrt d / s) ^ 3 * 1 ≤
        (2 * Real.sqrt d / s) ^ 3 * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hHrpow_ge (by positivity)
    linarith
  have hinv_lt_s : 1 / (2 * (N : ℝ)) < s := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hN_s hs_pos.le
    have hrew1 : 8 / s ^ 3 * s = 8 / s ^ 2 := by field_simp
    have hrew2 : (16 : ℝ) / s ^ 2 = 2 * (8 / s ^ 3 * s) := by rw [hrew1]; ring
    have h1 : 16 / s ^ 2 ≤ 2 * (N : ℝ) * s := by linarith
    have hs2 : s ^ 2 ≤ 1 / 16 := by nlinarith
    have h16 : (1 : ℝ) < 16 / s ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  exact ⟨hN_ge1, hN_512, hinv_lt_s⟩

end ParameterBounds

section FiberVolumeBound

private noncomputable def coordCube (d : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ioo (x i - s / (2 * Real.sqrt d)) (x i + s / (2 * Real.sqrt d))

private noncomputable def bigBox (d H : ℕ) (s δ : ℝ) (z : Fin (d - 1) → ℤ) :
    Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦
    if h : i.1 < d - 1 then
      Set.Ioo ((z ⟨i.1, h⟩ : ℝ) * δ - s / 2) (((z ⟨i.1, h⟩ : ℝ) + 1) * δ + s / 2)
    else
      Set.Ioo (1 / 2 : ℝ) ((H : ℝ) + 1 / 2)

private lemma coordCube_disjoint {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs_pos : 0 < s)
    {Xall : Set (EuclideanSpace ℝ (Fin d))} (hX_sep : Metric.IsSeparatedBy s Xall)
    {x x' : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Xall) (hx' : x' ∈ Xall) (hne : x ≠ x') :
    Disjoint (coordCube d s x) (coordCube d s x') := by
  refine Set.disjoint_left.mpr fun w hwx hwx' ↦ ?_
  have hd_pos : 0 < d := by omega
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  set ε : ℝ := s / (2 * Real.sqrt d)
  have hcoord : ∀ i : Fin d, dist (x i) (x' i) ^ 2 < (s / Real.sqrt d) ^ 2 := fun i ↦ by
    have hxi := hwx i (Set.mem_univ i)
    have hxi' := hwx' i (Set.mem_univ i)
    simp only [Set.mem_Ioo] at hxi hxi'
    have habs : |x i - x' i| < s / Real.sqrt d := by
      have h2ε : 2 * ε = s / Real.sqrt d := by dsimp [ε]; ring
      rw [← h2ε, abs_lt]
      constructor <;> linarith
    rw [Real.dist_eq]
    exact pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
  have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  have hsum_lt : dist x x' ^ 2 < s ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc ∑ i : Fin d, dist (x i) (x' i) ^ 2
      _ < ∑ _i : Fin d, (s / Real.sqrt d) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty hne_univ fun i _ ↦ hcoord i
      _ = (d : ℝ) * (s / Real.sqrt d) ^ 2 := by simp
      _ = s ^ 2 := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        field_simp
  have hsep : s ≤ dist x x' := hX_sep hx hx' hne
  nlinarith [dist_nonneg (x := x) (y := x')]

private lemma coordCube_subset_bigBox {d H : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs_pos : 0 < s)
    {Xall : Set (EuclideanSpace ℝ (Fin d))}
    (hX_slab : ∀ x ∈ Xall,
      lastCoord (by omega : 0 < d) x ∈ Set.Icc (1 / 2 + s) ((H : ℝ) + 1 / 2 - s))
    {δ : ℝ} (hδ_pos : 0 < δ) {z : Fin (d - 1) → ℤ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Xall) (hΦ : (fun i : Fin (d - 1) ↦ ⌊horizProj x i / δ⌋) = z) :
    coordCube d s x ⊆ bigBox d H s δ z := by
  intro w hw i _
  have hd_pos : 0 < d := by omega
  have hsqrt_ge : 1 ≤ Real.sqrt d := by
    simpa [Real.sqrt_one] using
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ d) : (1 : ℝ) ≤ d)
  have hε_le : s / (2 * Real.sqrt d) ≤ s / 2 := by
    have h2 : 2 ≤ 2 * Real.sqrt d := by linarith
    exact div_le_div_of_nonneg_left hs_pos.le (by positivity) h2
  have hε_lt : s / (2 * Real.sqrt d) < s := by linarith
  have hwi := hw i (Set.mem_univ i)
  simp only [Set.mem_Ioo] at hwi
  dsimp only [bigBox]
  by_cases hi : i.1 < d - 1
  · simp only [hi, ↓reduceDIte, Set.mem_Ioo]
    let i' : Fin (d - 1) := ⟨i.1, hi⟩
    have hxi : x i = horizProj x i' := rfl
    have hfl_eq : ⌊horizProj x i' / δ⌋ = z i' := congrFun hΦ i'
    have hlo : (z i' : ℝ) * δ ≤ horizProj x i' := by
      have h1 : (z i' : ℝ) ≤ horizProj x i' / δ := by
        rw [← hfl_eq]
        exact Int.floor_le (horizProj x i' / δ)
      exact (le_div_iff₀ hδ_pos).mp h1
    have hhi : horizProj x i' < ((z i' : ℝ) + 1) * δ := by
      have h1 : horizProj x i' / δ < (z i' : ℝ) + 1 := by
        rw [← hfl_eq]
        exact Int.lt_floor_add_one (horizProj x i' / δ)
      exact (div_lt_iff₀ hδ_pos).mp h1
    rw [hxi] at hwi
    constructor <;> linarith
  · simp only [hi, ↓reduceDIte, Set.mem_Ioo]
    have hi_val : i.1 = d - 1 := by have := i.isLt; omega
    have hi_eq : i = ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ := Fin.ext hi_val
    have hlast : x i = lastCoord hd_pos x := by rw [hi_eq, lastCoord_def]
    have hslab := hX_slab x hx
    simp only [Set.mem_Icc] at hslab
    rw [hlast] at hwi
    constructor <;> linarith [hslab.1, hslab.2]

private lemma fiber_finite_and_ncard_le {d H : ℕ} (hd : 2 ≤ d) (hH : 1 ≤ H)
    {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ 1 / 4)
    {Xall : Set (EuclideanSpace ℝ (Fin d))}
    (hX_slab : ∀ x ∈ Xall,
      lastCoord (by omega : 0 < d) x ∈ Set.Icc (1 / 2 + s) ((H : ℝ) + 1 / 2 - s))
    (hX_sep : Metric.IsSeparatedBy s Xall)
    (z : Fin (d - 1) → ℤ) :
    let δ := s ^ 2 / Real.sqrt ((d - 1 : ℕ) : ℝ)
    let fib := {x ∈ Xall | (fun i : Fin (d - 1) ↦ ⌊horizProj x i / δ⌋) = z}
    fib.Finite ∧ (fib.ncard : ℝ) ≤ 2 ^ (d - 1) * Real.sqrt d ^ d * (H : ℝ) / s := by
  intro δ fib
  have hd_pos : 0 < d := by omega
  have hd1_pos : 0 < d - 1 := by omega
  have hsqrt1_ge : 1 ≤ Real.sqrt ((d - 1 : ℕ) : ℝ) := by
    simpa [Real.sqrt_one] using
      Real.sqrt_le_sqrt (by exact_mod_cast hd1_pos : (1 : ℝ) ≤ (d - 1 : ℕ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_s2 : δ ≤ s ^ 2 := div_le_self (by positivity) hsqrt1_ge
  have hδs_le : δ + s ≤ 2 * s := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  have hbox_vol :
      volume (bigBox d H s δ z) ≤ ENNReal.ofReal ((2 * s) ^ (d - 1) * (H : ℝ)) := by
    let w : Fin d → ℝ := fun i ↦ if i.1 < d - 1 then δ + s else (H : ℝ)
    let a : Fin d → ℝ := fun i ↦ if h : i.1 < d - 1 then (z ⟨i.1, h⟩ : ℝ) * δ - s / 2 else 1 / 2
    let b : Fin d → ℝ :=
      fun i ↦ if h : i.1 < d - 1 then ((z ⟨i.1, h⟩ : ℝ) + 1) * δ + s / 2 else (H : ℝ) + 1 / 2
    have hbox_eq : bigBox d H s δ z = Set.univ.pi fun i ↦ Set.Ioo (a i) (b i) := by
      dsimp only [bigBox, a, b]
      congr 1; ext i; split_ifs <;> rfl
    have hvol_eq : volume (bigBox d H s δ z) = ∏ i : Fin d, ENNReal.ofReal (w i) := by
      rw [hbox_eq, Real.volume_pi_Ioo]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [a, b, w]
      by_cases hi : i.1 < d - 1
      · simp only [hi, ↓reduceDIte, ↓reduceIte]
        congr 1; ring
      · simp only [hi, ↓reduceDIte, ↓reduceIte]
        congr 1; ring
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w i := fun i _ ↦ by
      dsimp only [w]
      split_ifs
      · linarith
      · positivity
    have hprod_eq : ∏ i : Fin d, w i = (δ + s) ^ (d - 1) * (H : ℝ) := by
      have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
      rw [← Equiv.prod_comp (finCongr hd_eq), Fin.prod_univ_castSucc]
      have h1 : ∏ j : Fin (d - 1), w (finCongr hd_eq j.castSucc) = (δ + s) ^ (d - 1) := by
        calc ∏ j : Fin (d - 1), w (finCongr hd_eq j.castSucc)
          _ = ∏ _j : Fin (d - 1), (δ + s) := Finset.prod_congr rfl fun j _ ↦ by
            have hj : (finCongr hd_eq j.castSucc).1 < d - 1 := j.2
            dsimp only [w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
          _ = (δ + s) ^ (d - 1) := by simp
      have h2 : w (finCongr hd_eq (Fin.last (d - 1))) = (H : ℝ) := by
        have hnot : ¬ (finCongr hd_eq (Fin.last (d - 1))).1 < d - 1 := by simp
        dsimp only [w]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      rw [h1, h2]
    rw [hvol_eq, ← ENNReal.ofReal_prod_of_nonneg hw_nonneg, hprod_eq]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hδs_le (d - 1))
        (Nat.cast_nonneg H))
  have hfin_bound : ∀ S : Finset (EuclideanSpace ℝ (Fin d)), (S : Set _) ⊆ fib →
      (S.card : ℝ) * (s / Real.sqrt d) ^ d ≤ (2 * s) ^ (d - 1) * (H : ℝ) := by
    intro S hS_sub
    have hdisj : (S : Set _).PairwiseDisjoint (coordCube d s) := fun x hx y hy hne ↦
      coordCube_disjoint hd hs_pos hX_sep (hS_sub hx).1 (hS_sub hy).1 hne
    have hmeas : ∀ x ∈ S, MeasurableSet (coordCube d s x) := fun _ _ ↦
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hcube_vol : ∀ x, volume (coordCube d s x) = ENNReal.ofReal ((s / Real.sqrt d) ^ d) := by
      intro x
      dsimp only [coordCube]
      rw [Real.volume_pi_Ioo]
      have hterm : ∀ i : Fin d,
          ENNReal.ofReal (x i + s / (2 * Real.sqrt d) - (x i - s / (2 * Real.sqrt d))) =
            ENNReal.ofReal (s / Real.sqrt d) := fun i ↦ by
        congr 1; ring
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (ENNReal.ofReal_pow (by positivity) d).symm
    have hsub_box : (⋃ x ∈ S, coordCube d s x) ⊆ bigBox d H s δ z :=
      Set.iUnion₂_subset fun x hx ↦
        coordCube_subset_bigBox hd hs_pos hX_slab hδ_pos (hS_sub hx).1 (hS_sub hx).2
    have hmeas_le : ENNReal.ofReal ((S.card : ℝ) * (s / Real.sqrt d) ^ d) ≤
        ENNReal.ofReal ((2 * s) ^ (d - 1) * (H : ℝ)) := by
      calc ENNReal.ofReal ((S.card : ℝ) * (s / Real.sqrt d) ^ d)
        _ = ENNReal.ofReal (S.card : ℝ) * ENNReal.ofReal ((s / Real.sqrt d) ^ d) :=
          ENNReal.ofReal_mul (Nat.cast_nonneg _)
        _ = (S.card : ENNReal) * ENNReal.ofReal ((s / Real.sqrt d) ^ d) := by
          rw [ENNReal.ofReal_natCast]
        _ = ∑ x ∈ S, volume (coordCube d s x) := by
          simp_rw [hcube_vol, Finset.sum_const, nsmul_eq_mul]
        _ = volume (⋃ x ∈ S, coordCube d s x) := (measure_biUnion_finset hdisj hmeas).symm
        _ ≤ volume (bigBox d H s δ z) := measure_mono hsub_box
        _ ≤ ENNReal.ofReal ((2 * s) ^ (d - 1) * (H : ℝ)) := hbox_vol
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmeas_le
  have hfib_fin : fib.Finite := by
    by_contra hinf
    let K : ℕ := ⌊(2 * s) ^ (d - 1) * (H : ℝ) / (s / Real.sqrt d) ^ d⌋₊ + 1
    obtain ⟨S, hS_sub, hS_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq K
    have hK_le := hfin_bound S hS_sub
    rw [hS_card] at hK_le
    have hden_pos : 0 < (s / Real.sqrt d) ^ d := by positivity
    have hdiv_le : (K : ℝ) ≤ (2 * s) ^ (d - 1) * (H : ℝ) / (s / Real.sqrt d) ^ d :=
      (le_div_iff₀ hden_pos).mpr hK_le
    have hlt : (2 * s) ^ (d - 1) * (H : ℝ) / (s / Real.sqrt d) ^ d < (K : ℝ) := by
      dsimp only [K]
      push_cast
      exact Nat.lt_floor_add_one _
    linarith
  refine ⟨hfib_fin, ?_⟩
  have hS_bound := hfin_bound hfib_fin.toFinset (by simp)
  rw [← Set.ncard_eq_toFinset_card fib hfib_fin] at hS_bound
  have hden_pos : 0 < (s / Real.sqrt d) ^ d := by positivity
  have hdiv : (fib.ncard : ℝ) ≤ (2 * s) ^ (d - 1) * (H : ℝ) / (s / Real.sqrt d) ^ d :=
    (le_div_iff₀ hden_pos).mpr hS_bound
  have heq_rhs : (2 * s) ^ (d - 1) * (H : ℝ) / (s / Real.sqrt d) ^ d =
      2 ^ (d - 1) * Real.sqrt d ^ d * (H : ℝ) / s := by
    have hd_succ : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
    conv_lhs => rw [hd_succ]
    rw [div_pow, pow_succ s (d - 1), mul_pow]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hsq_ne : Real.sqrt d ^ (d - 1 + 1) ≠ 0 := pow_ne_zero _ hsqrt_pos.ne'
    rw [← hd_succ]
    field_simp
  exact hdiv.trans_eq heq_rhs

end FiberVolumeBound

section TargetGridBound

private def targetBox (d N : ℕ) (δ : ℝ) (z : Fin (d - 1) → ℤ) :
    Set (EuclideanSpace ℝ (Fin (d - 1))) :=
  {u ∈ scaledIntLattice (d - 1) N |
    ∀ i : Fin (d - 1), u i ∈ Set.Ico ((z i : ℝ) * δ) (((z i : ℝ) + 1) * δ)}

private lemma targetBox_finite {d N : ℕ} (hN_pos : 0 < N) (δ : ℝ) (z : Fin (d - 1) → ℤ) :
    (targetBox d N δ z).Finite := by
  let B : Finset (Fin (d - 1) → ℤ) :=
    Fintype.piFinset fun i : Fin (d - 1) ↦
      Finset.Icc ⌊(N : ℝ) * ((z i : ℝ) * δ)⌋ ⌊(N : ℝ) * (((z i : ℝ) + 1) * δ)⌋
  have hsub : targetBox d N δ z ⊆
      (fun k : Fin (d - 1) → ℤ ↦ ((N : ℝ)⁻¹) • WithLp.toLp 2 (fun i ↦ (k i : ℝ))) ''
        (B : Set (Fin (d - 1) → ℤ)) := by
    rintro u ⟨hu_lat, hu_box⟩
    rw [mem_scaledIntLattice_iff hN_pos] at hu_lat
    let k : Fin (d - 1) → ℤ := fun i ↦ ⌊(N : ℝ) * u i⌋
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    refine ⟨k, ?_, ?_⟩
    · rw [Finset.mem_coe]
      dsimp only [B]
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hui := hu_box i
      exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_left hui.1 hN_nonneg),
        Int.floor_mono (mul_le_mul_of_nonneg_left hui.2.le hN_nonneg)⟩
    · ext i
      rcases hu_lat i with ⟨n, hn⟩
      have hki : k i = n := by
        dsimp only [k]
        rw [hn, mul_div_cancel₀ _ hN_ne, Int.floor_intCast]
      simp [hki, hn, div_eq_inv_mul]
  exact (B.finite_toSet.image _).subset hsub

private lemma targetBox_inter_intLattice_subsingleton {d N : ℕ} {δ : ℝ} (hδ_lt : δ < 1)
    (z : Fin (d - 1) → ℤ) :
    (targetBox d N δ z ∩ euclideanIntLattice (d - 1)).Subsingleton := by
  rintro u ⟨⟨_, hu_box⟩, hu_int⟩ v ⟨⟨_, hv_box⟩, hv_int⟩
  ext i
  rcases hu_int i with ⟨m, hm⟩
  rcases hv_int i with ⟨n, hn⟩
  have hui := hu_box i
  have hvi := hv_box i
  have habs : |(m : ℝ) - (n : ℝ)| < 1 := by
    rw [← hm, ← hn, abs_lt]
    constructor <;> linarith [hui.1, hui.2, hvi.1, hvi.2]
  have hmn_lt : |m - n| < 1 := by exact_mod_cast habs
  rw [abs_lt] at hmn_lt
  have hmn : m = n := by omega
  rw [hm, hn, hmn]

private lemma targetBox_sdiff_ncard_ge {d N : ℕ} (hN_pos : 0 < N) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hδ_lt : δ < 1) (z : Fin (d - 1) → ℤ) :
    (⌊(N : ℝ) * δ⌋₊ : ℝ) ^ (d - 1) - 1 ≤
      ((targetBox d N δ z \ euclideanIntLattice (d - 1)).ncard : ℝ) := by
  let M₀ : ℕ := ⌊(N : ℝ) * δ⌋₊
  let k₀ : Fin (d - 1) → ℤ := fun i ↦ ⌈(N : ℝ) * (z i : ℝ) * δ⌉
  let φ : (Fin (d - 1) → Fin M₀) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun j ↦ WithLp.toLp 2 (fun i ↦ ((k₀ i + (j i : ℤ) : ℤ) : ℝ) / (N : ℝ))
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ heq
    ext i
    have hi : ((k₀ i + (j₁ i : ℤ) : ℤ) : ℝ) / (N : ℝ) =
        ((k₀ i + (j₂ i : ℤ) : ℤ) : ℝ) / (N : ℝ) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin (d - 1)) ↦ v i) heq
    have hcast : (k₀ i + (j₁ i : ℤ) : ℤ) = k₀ i + (j₂ i : ℤ) := by
      exact_mod_cast (div_left_inj₀ hN_real_pos.ne').mp hi
    omega
  have hφ_range : Set.range φ ⊆ targetBox d N δ z := by
    rintro _ ⟨j, rfl⟩
    refine ⟨(mem_scaledIntLattice_iff hN_pos).mpr fun i ↦ ⟨k₀ i + (j i : ℤ), rfl⟩, fun i ↦ ?_⟩
    change ((k₀ i + (j i : ℤ) : ℤ) : ℝ) / (N : ℝ) ∈ Set.Ico ((z i : ℝ) * δ) (((z i : ℝ) + 1) * δ)
    have hlo : (N : ℝ) * (z i : ℝ) * δ ≤ (k₀ i : ℝ) := Int.le_ceil _
    have hhi : (k₀ i : ℝ) < (N : ℝ) * (z i : ℝ) * δ + 1 := Int.ceil_lt_add_one _
    have hj_nonneg : (0 : ℝ) ≤ (j i : ℝ) := Nat.cast_nonneg _
    have hj_lt : (j i : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast (j i).isLt
    have hM₀_le : (M₀ : ℝ) ≤ (N : ℝ) * δ := Nat.floor_le (mul_nonneg hN_real_pos.le hδ_nonneg)
    refine ⟨(le_div_iff₀ hN_real_pos).mpr ?_, (div_lt_iff₀ hN_real_pos).mpr ?_⟩
    · push_cast; nlinarith
    · push_cast; nlinarith
  have hbox_fin := targetBox_finite hN_pos δ z
  have hcard_box : M₀ ^ (d - 1) ≤ (targetBox d N δ z).ncard := by
    have hnatcard : (Set.range φ).ncard = M₀ ^ (d - 1) := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ,
        Nat.card_fun, Nat.card_fin, Nat.card_fin]
    rw [← hnatcard]
    exact Set.ncard_le_ncard hφ_range hbox_fin
  have hinter_le : (targetBox d N δ z ∩ euclideanIntLattice (d - 1)).ncard ≤ 1 := by
    have hinter_fin := hbox_fin.inter_of_left (euclideanIntLattice (d - 1))
    rw [Set.ncard_eq_toFinset_card _ hinter_fin, Finset.card_le_one]
    intro a ha b hb
    exact targetBox_inter_intLattice_subsingleton hδ_lt z
      (hinter_fin.mem_toFinset.mp ha) (hinter_fin.mem_toFinset.mp hb)
  have hsum : (targetBox d N δ z ∩ euclideanIntLattice (d - 1)).ncard +
      (targetBox d N δ z \ euclideanIntLattice (d - 1)).ncard = (targetBox d N δ z).ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard
      (targetBox d N δ z) (euclideanIntLattice (d - 1)) hbox_fin
  have hle_real : ((M₀ ^ (d - 1) : ℕ) : ℝ) - 1 ≤
      ((targetBox d N δ z \ euclideanIntLattice (d - 1)).ncard : ℝ) := by
    have hnat : M₀ ^ (d - 1) ≤ (targetBox d N δ z \ euclideanIntLattice (d - 1)).ncard + 1 := by
      omega
    have hcast : ((M₀ ^ (d - 1) : ℕ) : ℝ) ≤
        ((targetBox d N δ z \ euclideanIntLattice (d - 1)).ncard : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  simpa [M₀] using hle_real

private lemma grid_count_ge_fiber_bound {d H N : ℕ} (hd : 2 ≤ d) (hH : 1 ≤ H)
    {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ 1 / 4)
    (hN : (2 * Real.sqrt d / s) ^ 3 * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ N) :
    let δ := s ^ 2 / Real.sqrt ((d - 1 : ℕ) : ℝ)
    2 ^ (d - 1) * Real.sqrt d ^ d * (H : ℝ) / s ≤ (⌊(N : ℝ) * δ⌋₊ : ℝ) ^ (d - 1) - 1 := by
  intro δ
  have hd_pos : 0 < d := by omega
  have hd1_pos : 0 < d - 1 := by omega
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hH_ge : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  have hsqrt1_pos : 0 < Real.sqrt ((d - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1_pos)
  have hsqrt1_le : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt d :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le d 1)
  have hδ_ge : s ^ 2 / Real.sqrt d ≤ δ :=
    div_le_div_of_nonneg_left (by positivity) hsqrt1_pos hsqrt1_le
  have hNδ_ge : (N : ℝ) * s ^ 2 / Real.sqrt d ≤ (N : ℝ) * δ := by
    have h := mul_le_mul_of_nonneg_left hδ_ge (Nat.cast_nonneg N)
    simpa [mul_div_assoc] using h
  have hNrpow_ge : (4 * (d : ℝ) / s) * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
      (N : ℝ) * s ^ 2 / (2 * Real.sqrt d) := by
    have hmul := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ s ^ 2 / (2 * Real.sqrt d))
    have hrew : ((2 * Real.sqrt d / s) ^ 3 * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) *
        (s ^ 2 / (2 * Real.sqrt d)) =
        (4 * (d : ℝ) / s) * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
      have hsq : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hsqrt_ne : Real.sqrt d ≠ 0 := hsqrt_pos.ne'
      field_simp
      nlinarith [hsq]
    have hmul' : ((2 * Real.sqrt d / s) ^ 3 * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) *
        (s ^ 2 / (2 * Real.sqrt d)) ≤ (N : ℝ) * s ^ 2 / (2 * Real.sqrt d) := by
      calc ((2 * Real.sqrt d / s) ^ 3 * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) *
            (s ^ 2 / (2 * Real.sqrt d))
        _ ≤ (N : ℝ) * (s ^ 2 / (2 * Real.sqrt d)) := hmul
        _ = (N : ℝ) * s ^ 2 / (2 * Real.sqrt d) := by ring
    linarith
  have hexp_nonneg : (0 : ℝ) ≤ (1 : ℝ) / ((d : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  have hHrpow_ge : 1 ≤ (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
    Real.one_le_rpow hH_ge hexp_nonneg
  have h4d_ge : 32 ≤ (4 * (d : ℝ) / s) * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
    have h4ds : 32 ≤ 4 * (d : ℝ) / s := by
      rw [le_div_iff₀ hs_pos]
      nlinarith
    nlinarith
  have htwice : (N : ℝ) * s ^ 2 / Real.sqrt d = 2 * ((N : ℝ) * s ^ 2 / (2 * Real.sqrt d)) := by
    ring
  have hNδ_ge64 : 64 ≤ (N : ℝ) * δ := by
    have h1 : 64 ≤ (N : ℝ) * s ^ 2 / Real.sqrt d := by linarith
    exact h1.trans hNδ_ge
  have hM₀_ge1 : (N : ℝ) * δ / 2 ≤ (⌊(N : ℝ) * δ⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) * δ)
    linarith
  have hM₀_ge2 :
      (4 * (d : ℝ) / s) * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ (⌊(N : ℝ) * δ⌋₊ : ℝ) := by
    linarith
  have hM₀_ge32 : (32 : ℝ) ≤ (⌊(N : ℝ) * δ⌋₊ : ℝ) := h4d_ge.trans hM₀_ge2
  have hM₀_pow_ge32 : 32 ≤ (⌊(N : ℝ) * δ⌋₊ : ℝ) ^ (d - 1) := by
    have hpow : (32 : ℝ) ^ (d - 1) ≤ (⌊(N : ℝ) * δ⌋₊ : ℝ) ^ (d - 1) :=
      pow_le_pow_left₀ (by norm_num) hM₀_ge32 (d - 1)
    have h32_le : (32 : ℝ) ≤ (32 : ℝ) ^ (d - 1) := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 32) hd1_pos
      simpa using h
    exact h32_le.trans hpow
  have hhalf_pow : (1 / 2 : ℝ) * (⌊(N : ℝ) * δ⌋₊ : ℝ) ^ (d - 1) ≤
      (⌊(N : ℝ) * δ⌋₊ : ℝ) ^ (d - 1) - 1 := by linarith
  have hpow_lower :
      (1 / 2 : ℝ) * ((4 * (d : ℝ) / s) * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ^ (d - 1) ≤
        (1 / 2 : ℝ) * (⌊(N : ℝ) * δ⌋₊ : ℝ) ^ (d - 1) := by
    gcongr
  have hrpow_pow :
      ((H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ^ (d - 1) = (H : ℝ) := by
    rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) (d - 1),
      ← Real.rpow_mul hH_pos.le]
    have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
    have hcast_d1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hcast_d1, one_div_mul_cancel hd1_ne, Real.rpow_one]
  have h4d_identity :
      4 * (d : ℝ) / s = (2 * Real.sqrt d) * (2 * Real.sqrt d / s) := by
    have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
    calc 4 * (d : ℝ) / s = 4 * (Real.sqrt d * Real.sqrt d) / s := by rw [hsq]
      _ = (2 * Real.sqrt d) * (2 * Real.sqrt d / s) := by ring
  have hratio_ge1 : 1 ≤ 2 * Real.sqrt d / s := by
    rw [le_div_iff₀ hs_pos]
    have hsqrt_ge : 1 ≤ Real.sqrt d := by
      simpa [Real.sqrt_one] using
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ d) : (1 : ℝ) ≤ d)
    nlinarith
  have hd1_sub : d - 1 = (d - 2) + 1 := by omega
  have halg : 2 ^ (d - 1) * Real.sqrt d ^ d * (H : ℝ) / s ≤
      (1 / 2 : ℝ) * ((4 * (d : ℝ) / s) * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ^ (d - 1) := by
    rw [mul_pow, hrpow_pow, h4d_identity, mul_pow]
    have hpow_ge1 : 1 ≤ (2 * Real.sqrt d / s) ^ (d - 2) := one_le_pow₀ hratio_ge1
    have hsplit : (2 * Real.sqrt d / s) ^ (d - 1) =
        (2 * Real.sqrt d / s) ^ (d - 2) * (2 * Real.sqrt d / s) := by
      rw [hd1_sub, pow_succ]
    have hstep : (1 / 2 : ℝ) * ((2 * Real.sqrt d) ^ (d - 1) * (2 * Real.sqrt d / s) ^ (d - 1) *
        (H : ℝ)) =
        (2 * Real.sqrt d) ^ (d - 1) * (2 * Real.sqrt d / s) ^ (d - 2) * (Real.sqrt d / s) *
          (H : ℝ) := by
      rw [hsplit]
      ring
    rw [hstep]
    have hle1 : (2 * Real.sqrt d) ^ (d - 1) * 1 * (Real.sqrt d / s) * (H : ℝ) ≤
        (2 * Real.sqrt d) ^ (d - 1) * (2 * Real.sqrt d / s) ^ (d - 2) * (Real.sqrt d / s) *
          (H : ℝ) := by
      gcongr
    have hd_succ : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
    have hsq_pow : Real.sqrt d ^ d = Real.sqrt d ^ (d - 1) * Real.sqrt d := by
      nth_rw 2 [hd_succ]
      rw [pow_succ]
    have hleft_eq : 2 ^ (d - 1) * Real.sqrt d ^ d * (H : ℝ) / s =
        (2 * Real.sqrt d) ^ (d - 1) * 1 * (Real.sqrt d / s) * (H : ℝ) := by
      rw [hsq_pow, mul_pow]
      ring
    rw [hleft_eq]
    exact hle1
  exact halg.trans (hpow_lower.trans hhalf_pow)

end TargetGridBound

section InjectionChoice

private lemma exists_injOn_of_ncard_le {α β : Type*} [Zero β] {A : Set α} {B : Set β}
    (hA : A.Finite) (hB : B.Finite) (hcard : A.ncard ≤ B.ncard) :
    ∃ ι : α → β, Set.MapsTo ι A B ∧ A.InjOn ι := by
  classical
  have hcard_fin : hA.toFinset.card ≤ hB.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card A hA, ← Set.ncard_eq_toFinset_card B hB]
  let eA := hA.toFinset.equivFin
  let eB := hB.toFinset.equivFin
  let ι : α → β := fun a ↦
    if ha : a ∈ hA.toFinset then (eB.symm (Fin.castLE hcard_fin (eA ⟨a, ha⟩))).1 else 0
  refine ⟨ι, fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ heq ↦ ?_⟩
  · have ha' : a ∈ hA.toFinset := hA.mem_toFinset.mpr ha
    simp only [ι, ha', ↓reduceDIte]
    exact hB.mem_toFinset.mp (eB.symm (Fin.castLE hcard_fin (eA ⟨a, ha'⟩))).2
  · have ha₁' : a₁ ∈ hA.toFinset := hA.mem_toFinset.mpr ha₁
    have ha₂' : a₂ ∈ hA.toFinset := hA.mem_toFinset.mpr ha₂
    simp only [ι, ha₁', ha₂', ↓reduceDIte] at heq
    have hsub := Subtype.ext heq
    have hcast := eB.symm.injective hsub
    have hfin := Fin.castLE_injective hcard_fin hcast
    exact congrArg Subtype.val (eA.injective hfin)

private lemma horizProj_segment_same_horiz {d : ℕ} (hd0 : 0 < d)
    (v : EuclideanSpace ℝ (Fin d)) (t₁ t₂ : ℝ) :
    horizProj ((1 - t₁) • v + t₁ • pairLast hd0 (horizProj v) t₂) = horizProj v := by
  ext i
  have hi : i.1 < d - 1 := i.2
  have h1 : horizProj ((1 - t₁) • v + t₁ • pairLast hd0 (horizProj v) t₂) i =
      (1 - t₁) * horizProj v i + t₁ * horizProj (pairLast hd0 (horizProj v) t₂) i := by
    rw [horizProj_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, horizProj_apply, horizProj_apply]
  rw [h1, horizProj_pairLast]
  ring

end InjectionChoice

section MainTheorem

/-- Injective lattice rounding: given `2 ≤ d`, `1 ≤ H`,
`0 < s ≤ 1 / 4`, `N ≥ (2 * √d / s) ^ 3 * H ^ (1 / (d - 1))`, and pairwise disjoint horizontal
layers `X 1, …, X H ⊆ ℝ^{d-1} × [1/2 + s, H + 1/2 - s]` whose union is `s`-separated, there
exists a bijective `(2^8 * N^2 * H^2, 2^8 * N^2 * H^2)`-bi-Lipschitz self-map `Ψ` of `ℝ^d`
that is the identity outside `ℝ^{d-1} × (1/2, H + 1/2)`, shifts each point of `⋃ m, X m`
horizontally by at most `s^2`, and maps each `X m` into `(N⁻¹ ℤ^{d-1} \ ℤ^{d-1}) × {m}`. -/
theorem inj_rounding {d H N : ℕ} (hd : 2 ≤ d) (hH : 1 ≤ H) {s : ℝ} (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / 4)
    (hN : (2 * Real.sqrt d / s) ^ 3 * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ N)
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hX_sub : ∀ m ∈ Set.Icc 1 H,
      X m ⊆ horizSlice (by omega : 0 < d) (Set.Icc (1 / 2 + s) ((H : ℝ) + 1 / 2 - s)))
    (hX_disj : Set.Pairwise (Set.Icc 1 H) fun m₁ m₂ ↦ Disjoint (X m₁) (X m₂))
    (hX_sep : Metric.IsSeparatedBy s (⋃ m ∈ Set.Icc 1 H, X m)) :
    ∃ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith (Real.toNNReal (2 ^ 8 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2))
        (Real.toNNReal (2 ^ 8 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2)) Ψ ∧
      Function.Bijective Ψ ∧
      (∀ x, lastCoord (by omega : 0 < d) x ∉ Set.Ioo (1 / 2 : ℝ) ((H : ℝ) + 1 / 2) →
        Ψ x = x) ∧
      (∀ m ∈ Set.Icc 1 H, ∀ x ∈ X m,
        horizProj (Ψ x) ∈ scaledIntLattice (d - 1) N \ euclideanIntLattice (d - 1) ∧
          lastCoord (by omega : 0 < d) (Ψ x) = m) ∧
      (∀ x ∈ ⋃ m ∈ Set.Icc 1 H, X m, dist (horizProj (Ψ x)) (horizProj x) ≤ s ^ 2) := by
  classical
  have hd0 : 0 < d := by omega
  have hd1_pos : 0 < d - 1 := by omega
  obtain ⟨hN_ge1, hN_512, hinvN_lt_s⟩ := param_N_bounds hd hH hs_pos hs_le hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  let Xall : Set (EuclideanSpace ℝ (Fin d)) := ⋃ m ∈ Set.Icc 1 H, X m
  have hXall_slab : ∀ x ∈ Xall,
      lastCoord hd0 x ∈ Set.Icc (1 / 2 + s) ((H : ℝ) + 1 / 2 - s) := by
    rintro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨m, hm, hxm⟩ := hx
    exact hX_sub m hm hxm
  let δ : ℝ := s ^ 2 / Real.sqrt ((d - 1 : ℕ) : ℝ)
  have hsqrt1_ge : 1 ≤ Real.sqrt ((d - 1 : ℕ) : ℝ) := by
    simpa [Real.sqrt_one] using
      Real.sqrt_le_sqrt (by exact_mod_cast hd1_pos : (1 : ℝ) ≤ (d - 1 : ℕ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by
    have hδ_le : δ ≤ s ^ 2 := div_le_self (by positivity) hsqrt1_ge
    nlinarith
  let Φ : EuclideanSpace ℝ (Fin d) → (Fin (d - 1) → ℤ) :=
    fun x i ↦ ⌊horizProj x i / δ⌋
  let fib : (Fin (d - 1) → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun z ↦ {x ∈ Xall | Φ x = z}
  have hfib_data : ∀ z : Fin (d - 1) → ℤ,
      (fib z).Finite ∧ (targetBox d N δ z \ euclideanIntLattice (d - 1)).Finite ∧
        (fib z).ncard ≤ (targetBox d N δ z \ euclideanIntLattice (d - 1)).ncard := by
    intro z
    obtain ⟨hfib_fin, hfib_le⟩ :=
      fiber_finite_and_ncard_le hd hH hs_pos hs_le hXall_slab hX_sep z
    have hbox_fin : (targetBox d N δ z \ euclideanIntLattice (d - 1)).Finite :=
      (targetBox_finite hN_ge1 δ z).sdiff
    have hbox_ge := targetBox_sdiff_ncard_ge hN_ge1 hδ_pos.le hδ_lt z
    have halg := grid_count_ge_fiber_bound hd hH hs_pos hs_le hN
    have hle :
        ((fib z).ncard : ℝ) ≤ ((targetBox d N δ z \ euclideanIntLattice (d - 1)).ncard : ℝ) :=
      hfib_le.trans (halg.trans hbox_ge)
    exact ⟨hfib_fin, hbox_fin, Nat.cast_le.mp hle⟩
  have hι_ex : ∀ z : Fin (d - 1) → ℤ,
      ∃ ι : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)),
        Set.MapsTo ι (fib z) (targetBox d N δ z \ euclideanIntLattice (d - 1)) ∧ (fib z).InjOn ι :=
    fun z ↦ exists_injOn_of_ncard_le (hfib_data z).1 (hfib_data z).2.1 (hfib_data z).2.2
  choose ι hι_maps hι_inj using hι_ex
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)) := fun x ↦ ι (Φ x) x
  have hg_box : ∀ x ∈ Xall, g x ∈ targetBox d N δ (Φ x) \ euclideanIntLattice (d - 1) :=
    fun x hx ↦ hι_maps (Φ x) ⟨hx, rfl⟩
  have hg_lat : ∀ x ∈ Xall, g x ∈ scaledIntLattice (d - 1) N \ euclideanIntLattice (d - 1) :=
    fun x hx ↦ ⟨(hg_box x hx).1.1, (hg_box x hx).2⟩
  have hg_inj : Xall.InjOn g := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hΦ_eq : Φ x₁ = Φ x₂ := by
      ext i
      have h1 := (hg_box x₁ hx₁).1.2 i
      have h2 := (hg_box x₂ hx₂).1.2 i
      rw [heq] at h1
      simp only [Set.mem_Ico] at h1 h2
      have hlt1 : (Φ x₁ i : ℝ) * δ < ((Φ x₂ i : ℝ) + 1) * δ := lt_of_le_of_lt h1.1 h2.2
      have hlt2 : (Φ x₂ i : ℝ) * δ < ((Φ x₁ i : ℝ) + 1) * δ := lt_of_le_of_lt h2.1 h1.2
      have hlt1' : (Φ x₁ i : ℝ) < (Φ x₂ i : ℝ) + 1 := (mul_lt_mul_iff_left₀ hδ_pos).mp hlt1
      have hlt2' : (Φ x₂ i : ℝ) < (Φ x₁ i : ℝ) + 1 := (mul_lt_mul_iff_left₀ hδ_pos).mp hlt2
      have h1' : Φ x₁ i < Φ x₂ i + 1 := by exact_mod_cast hlt1'
      have h2' : Φ x₂ i < Φ x₁ i + 1 := by exact_mod_cast hlt2'
      omega
    have heq' : ι (Φ x₁) x₁ = ι (Φ x₁) x₂ := by
      dsimp only [g] at heq
      rw [← hΦ_eq] at heq
      exact heq
    exact hι_inj (Φ x₁) ⟨hx₁, rfl⟩ ⟨hx₂, hΦ_eq.symm⟩ heq'
  have hg_dist : ∀ x ∈ Xall, dist (g x) (horizProj x) ≤ s ^ 2 := by
    intro x hx
    have hcoord : ∀ i : Fin (d - 1), dist (g x i) (horizProj x i) ^ 2 ≤ δ ^ 2 := fun i ↦ by
      have hg_i := (hg_box x hx).1.2 i
      have hx_lo : (Φ x i : ℝ) * δ ≤ horizProj x i :=
        (le_div_iff₀ hδ_pos).mp (Int.floor_le (horizProj x i / δ))
      have hx_hi : horizProj x i < ((Φ x i : ℝ) + 1) * δ :=
        (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one (horizProj x i / δ))
      simp only [Set.mem_Ico] at hg_i
      have habs : |g x i - horizProj x i| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Real.dist_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum : dist (g x) (horizProj x) ^ 2 ≤ (s ^ 2) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      calc ∑ i : Fin (d - 1), dist (g x i) (horizProj x i) ^ 2
        _ ≤ ∑ _i : Fin (d - 1), δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = ((d - 1 : ℕ) : ℝ) * δ ^ 2 := by simp
        _ = (s ^ 2) ^ 2 := by
          dsimp only [δ]
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg (d - 1))]
          have hd1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd1_pos.ne'
          field_simp
    nlinarith [dist_nonneg (x := g x) (y := horizProj x)]
  -- Part 1: Horizontal rounding map `Ξ`.
  let y₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ pairLast hd0 (g x) (lastCoord hd0 x)
  let r₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ if y₁ x = x then s ^ 2 / 2 else dist (y₁ x) x / 2
  have hy₁_dist : ∀ x ∈ Xall, dist (y₁ x) x ≤ s ^ 2 := fun x hx ↦ by
    conv_lhs => rhs; rw [← pairLast_horizProj_lastCoord hd0 x]
    rw [dist_pairLast_same_last]
    exact hg_dist x hx
  have hr₁_le_half : ∀ x ∈ Xall, r₁ x ≤ s ^ 2 / 2 := fun x hx ↦ by
    dsimp only [r₁]
    split_ifs
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (hy₁_dist x hx) (by norm_num)
  have hr₁_pos : ∀ x ∈ Xall, 0 < r₁ x := fun x hx ↦ by
    dsimp only [r₁]
    split_ifs with h
    · positivity
    · exact half_pos (dist_pos.mpr h)
  have hr₁_half : ∀ x ∈ Xall, y₁ x ≠ x → r₁ x / dist (y₁ x) x ≤ 1 / 2 := fun x _ hne ↦ by
    dsimp only [r₁]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    have hpos : 0 < dist (y₁ x) x := dist_pos.mpr hne
    have : dist (y₁ x) x / 2 / dist (y₁ x) x = 1 / 2 := by field_simp
    linarith
  have hr₁_M : ∀ x ∈ Xall, y₁ x ≠ x → 4 * dist (y₁ x) x ^ 2 / r₁ x ^ 2 ≤ (16 : ℝ) :=
    fun x _ hne ↦ by
      dsimp only [r₁]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      have hne0 : dist (y₁ x) x ≠ 0 := dist_ne_zero.mpr hne
      have : 4 * dist (y₁ x) x ^ 2 / (dist (y₁ x) x / 2) ^ 2 = 16 := by field_simp; ring
      linarith
  have htube₁_in_slab : ∀ x ∈ Xall, ∀ p ∈ Metric.thickening (r₁ x) (segment ℝ x (y₁ x)),
      lastCoord hd0 p ∈ Set.Ioo (1 / 2 : ℝ) ((H : ℝ) + 1 / 2) := by
    intro x hx p hp
    rw [mem_thickening_segment_iff] at hp
    obtain ⟨t, _, hdist⟩ := hp
    have hlast_seg : lastCoord hd0 ((1 - t) • x + t • y₁ x) = lastCoord hd0 x := by
      change (1 - t) * lastCoord hd0 x + t * lastCoord hd0 (y₁ x) = lastCoord hd0 x
      have hy_last : lastCoord hd0 (y₁ x) = lastCoord hd0 x := lastCoord_pairLast hd0 _ _
      rw [hy_last]
      ring
    have habs : |lastCoord hd0 p - lastCoord hd0 x| < s ^ 2 / 2 := by
      rw [← hlast_seg]
      exact (abs_lastCoord_sub_le hd0 p _).trans_lt (hdist.trans_le (hr₁_le_half x hx))
    have hslab := hXall_slab x hx
    simp only [Set.mem_Icc, Set.mem_Ioo] at hslab ⊢
    have hs2_lt : s ^ 2 / 2 < s := by nlinarith
    constructor <;> linarith [abs_lt.mp habs]
  have hdisj₁ : Xall.Pairwise fun x x' ↦
      Disjoint (Metric.thickening (r₁ x) (segment ℝ x (y₁ x)))
        (Metric.thickening (r₁ x') (segment ℝ x' (y₁ x'))) := by
    intro x hx x' hx' hne
    refine Set.disjoint_left.mpr fun p hp hp' ↦ ?_
    rw [mem_thickening_segment_iff] at hp hp'
    obtain ⟨t, ht, hdp⟩ := hp
    obtain ⟨t', ht', hdp'⟩ := hp'
    have hseg_dist : ∀ (u : EuclideanSpace ℝ (Fin d)) (tu : ℝ),
        u ∈ Xall → tu ∈ Set.Icc (0 : ℝ) 1 →
        dist p ((1 - tu) • u + tu • y₁ u) < r₁ u →
        dist (horizProj p) (horizProj u) < (3 / 2 : ℝ) * s ^ 2 ∧
          |lastCoord hd0 p - lastCoord hd0 u| < s ^ 2 / 2 := by
      intro u tu hu htu hdu
      let q := (1 - tu) • u + tu • y₁ u
      have hlast_q : lastCoord hd0 q = lastCoord hd0 u := by
        change (1 - tu) * lastCoord hd0 u + tu * lastCoord hd0 (y₁ u) = lastCoord hd0 u
        rw [lastCoord_pairLast]
        ring
      have hlast_lt : |lastCoord hd0 p - lastCoord hd0 u| < s ^ 2 / 2 := by
        rw [← hlast_q]
        exact (abs_lastCoord_sub_le hd0 p q).trans_lt (hdu.trans_le (hr₁_le_half u hu))
      have hq_dist : dist q u ≤ s ^ 2 := by
        have hsub : q - u = tu • (y₁ u - u) := by dsimp [q]; module
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg htu.1, ← dist_eq_norm]
        calc tu * dist (y₁ u) u ≤ 1 * dist (y₁ u) u :=
              mul_le_mul_of_nonneg_right htu.2 dist_nonneg
          _ = dist (y₁ u) u := one_mul _
          _ ≤ s ^ 2 := hy₁_dist u hu
      have hhoriz_lt : dist (horizProj p) (horizProj u) < (3 / 2 : ℝ) * s ^ 2 := by
        have htri := dist_triangle (horizProj p) (horizProj q) (horizProj u)
        have h1 : dist (horizProj p) (horizProj q) < s ^ 2 / 2 :=
          (dist_horizProj_le p q).trans_lt (hdu.trans_le (hr₁_le_half u hu))
        have h2 : dist (horizProj q) (horizProj u) ≤ s ^ 2 :=
          (dist_horizProj_le q u).trans hq_dist
        linarith
      exact ⟨hhoriz_lt, hlast_lt⟩
    obtain ⟨hh1, hv1⟩ := hseg_dist x t hx ht hdp
    obtain ⟨hh2, hv2⟩ := hseg_dist x' t' hx' ht' hdp'
    have hhoriz_xx' : dist (horizProj x) (horizProj x') < 3 * s ^ 2 := by
      have htri := dist_triangle (horizProj x) (horizProj p) (horizProj x')
      rw [dist_comm (horizProj x) (horizProj p)] at htri
      linarith
    have hlast_xx' : |lastCoord hd0 x - lastCoord hd0 x'| < s ^ 2 := by
      have htri : |lastCoord hd0 x - lastCoord hd0 x'| ≤
          |lastCoord hd0 p - lastCoord hd0 x| + |lastCoord hd0 p - lastCoord hd0 x'| := by
        rw [abs_sub_comm (lastCoord hd0 p) (lastCoord hd0 x)]
        exact abs_sub_le _ _ _
      linarith
    have hsep : s ≤ dist x x' := hX_sep hx hx' hne
    have htot := dist_le_horizProj_add_lastCoord hd0 x x'
    nlinarith
  obtain ⟨Ξ, hΞ_bi, hΞ_bij, hΞ_swap, hΞ_out⟩ :=
    simultaneous_switching_of_le hd Xall y₁ r₁ hr₁_pos hdisj₁ hr₁_half
      (by norm_num : (1 : ℝ) ≤ 16) hr₁_M
  have hΞ_outside : ∀ p, lastCoord hd0 p ∉ Set.Ioo (1 / 2 : ℝ) ((H : ℝ) + 1 / 2) → Ξ p = p := by
    intro p hp
    refine hΞ_out p ?_
    intro hmem
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨x, hx, hmem'⟩ := hmem
    rw [Set.mem_iUnion] at hmem'
    obtain ⟨_, htube⟩ := hmem'
    exact hp (htube₁_in_slab x hx p htube)
  -- Part 2: Vertical alignment map `Ω`.
  let eΞ := biLipschitzWith_toEquivEuclidean hΞ_bi
  let V : Set (EuclideanSpace ℝ (Fin d)) := Ξ '' Xall
  let levelOf : EuclideanSpace ℝ (Fin d) → ℕ :=
    fun x ↦ if h : ∃ m ∈ Set.Icc 1 H, x ∈ X m then h.choose else 1
  have hlevelOf_eq : ∀ {m : ℕ} {x : EuclideanSpace ℝ (Fin d)},
      m ∈ Set.Icc 1 H → x ∈ X m → levelOf x = m := by
    intro m x hm hx
    have hex : ∃ m' ∈ Set.Icc 1 H, x ∈ X m' := ⟨m, hm, hx⟩
    simp only [levelOf, hex, ↓reduceDIte]
    by_contra hne
    exact Set.disjoint_left.mp (hX_disj hex.choose_spec.1 hm hne) hex.choose_spec.2 hx
  have hlevelOf_mem : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Xall → levelOf x ∈ Set.Icc 1 H := by
    intro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨m, hm, hxm⟩ := hx
    rwa [hlevelOf_eq hm hxm]
  let y₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun v ↦ pairLast hd0 (horizProj v) (levelOf (eΞ.symm v) : ℝ)
  let r₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v ↦ if y₂ v = v then 1 / (2 * (N : ℝ))
      else min (1 / (2 * (N : ℝ))) (dist (y₂ v) v / 2)
  have hΞ_horiz : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Xall → horizProj (Ξ x) = g x :=
    fun hx ↦ by
      rw [(hΞ_swap _ hx).1]
      exact horizProj_pairLast hd0 _ _
  have hΞ_last : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Xall →
      lastCoord hd0 (Ξ x) = lastCoord hd0 x :=
    fun hx ↦ by
      rw [(hΞ_swap _ hx).1]
      exact lastCoord_pairLast hd0 _ _
  have hr₂_le_N : ∀ v, r₂ v ≤ 1 / (2 * (N : ℝ)) := fun v ↦ by
    dsimp only [r₂]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hr₂_pos : ∀ v ∈ V, 0 < r₂ v := fun v _ ↦ by
    dsimp only [r₂]
    split_ifs with h
    · positivity
    · exact lt_min (by positivity) (half_pos (dist_pos.mpr h))
  have hr₂_half : ∀ v ∈ V, y₂ v ≠ v → r₂ v / dist (y₂ v) v ≤ 1 / 2 := fun v _ hne ↦ by
    dsimp only [r₂]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    exact (div_le_div_of_nonneg_right (min_le_right _ _) dist_nonneg).trans_eq <| by
      have hne0 : dist (y₂ v) v ≠ 0 := dist_ne_zero.mpr hne
      field_simp
  have hy₂_dist_le_H : ∀ {v : EuclideanSpace ℝ (Fin d)}, v ∈ V → dist (y₂ v) v ≤ (H : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    have hex : eΞ.symm (Ξ x) = x := eΞ.symm_apply_apply x
    have hm := hlevelOf_mem hx
    simp only [Set.mem_Icc] at hm
    have hm1 : (1 : ℝ) ≤ (levelOf x : ℝ) := by exact_mod_cast hm.1
    have hmH : (levelOf x : ℝ) ≤ (H : ℝ) := by exact_mod_cast hm.2
    have hslab := hXall_slab x hx
    simp only [Set.mem_Icc] at hslab
    have heq : dist (y₂ (Ξ x)) (Ξ x) = |(levelOf x : ℝ) - lastCoord hd0 x| := by
      dsimp only [y₂]
      rw [hex]
      conv_lhs => rhs; rw [← pairLast_horizProj_lastCoord hd0 (Ξ x)]
      rw [dist_pairLast_same_horiz, hΞ_last hx]
    rw [heq, abs_le]
    constructor <;> linarith
  have hr₂_M : ∀ v ∈ V, y₂ v ≠ v →
      4 * dist (y₂ v) v ^ 2 / r₂ v ^ 2 ≤ 16 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
    intro v hv hne
    dsimp only [r₂]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    by_cases hmin : 1 / (2 * (N : ℝ)) ≤ dist (y₂ v) v / 2
    · rw [min_eq_left hmin]
      have hrew : 4 * dist (y₂ v) v ^ 2 / (1 / (2 * (N : ℝ))) ^ 2 =
          16 * (N : ℝ) ^ 2 * dist (y₂ v) v ^ 2 := by
        have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
        field_simp; ring
      rw [hrew]
      have hsq : dist (y₂ v) v ^ 2 ≤ (H : ℝ) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg (hy₂_dist_le_H hv) 2
      gcongr
    · push Not at hmin
      rw [min_eq_right hmin.le]
      have hne0 : dist (y₂ v) v ≠ 0 := dist_ne_zero.mpr hne
      have hrew : 4 * dist (y₂ v) v ^ 2 / (dist (y₂ v) v / 2) ^ 2 = 16 := by field_simp; ring
      rw [hrew]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
      have hNH : 1 ≤ (N : ℝ) * (H : ℝ) := by nlinarith
      nlinarith
  have hdisj₂ : V.Pairwise fun v v' ↦
      Disjoint (Metric.thickening (r₂ v) (segment ℝ v (y₂ v)))
        (Metric.thickening (r₂ v') (segment ℝ v' (y₂ v'))) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne
    have hxx' : x ≠ x' := fun h ↦ hne (by rw [h])
    have hg_ne : horizProj (Ξ x) ≠ horizProj (Ξ x') := by
      rw [hΞ_horiz hx, hΞ_horiz hx']
      exact fun h ↦ hxx' (hg_inj hx hx' h)
    have hsep_N : (N : ℝ)⁻¹ ≤ dist (horizProj (Ξ x)) (horizProj (Ξ x')) :=
      isSeparatedBy_scaledIntLattice hN_ge1 (hΞ_horiz hx ▸ (hg_lat x hx).1)
        (hΞ_horiz hx' ▸ (hg_lat x' hx').1) hg_ne
    refine Set.disjoint_left.mpr fun p hp hp' ↦ ?_
    have hhoriz_lt : ∀ (u : EuclideanSpace ℝ (Fin d)),
        p ∈ Metric.thickening (r₂ u) (segment ℝ u (y₂ u)) →
        dist (horizProj p) (horizProj u) < 1 / (2 * (N : ℝ)) := by
      intro u hu
      rw [mem_thickening_segment_iff] at hu
      obtain ⟨t, _, hdp⟩ := hu
      have hseg := horizProj_segment_same_horiz hd0 u t (levelOf (eΞ.symm u) : ℝ)
      rw [← hseg]
      exact (dist_horizProj_le p _).trans_lt (hdp.trans_le (hr₂_le_N u))
    have h1 := hhoriz_lt (Ξ x) hp
    have h2 := hhoriz_lt (Ξ x') hp'
    have htri := dist_triangle (horizProj (Ξ x)) (horizProj p) (horizProj (Ξ x'))
    rw [dist_comm (horizProj (Ξ x)) (horizProj p)] at htri
    have hinv_eq : 1 / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) = (N : ℝ)⁻¹ := by
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      field_simp; ring
    linarith
  have htube₂_in_slab : ∀ v ∈ V, ∀ p ∈ Metric.thickening (r₂ v) (segment ℝ v (y₂ v)),
      lastCoord hd0 p ∈ Set.Ioo (1 / 2 : ℝ) ((H : ℝ) + 1 / 2) := by
    rintro _ ⟨x, hx, rfl⟩ p hp
    rw [mem_thickening_segment_iff] at hp
    obtain ⟨t, ht, hdp⟩ := hp
    have hex : eΞ.symm (Ξ x) = x := eΞ.symm_apply_apply x
    have hm := hlevelOf_mem hx
    simp only [Set.mem_Icc] at hm
    have hm1 : 1 / 2 + s ≤ (levelOf x : ℝ) := by
      have : (1 : ℝ) ≤ (levelOf x : ℝ) := by exact_mod_cast hm.1
      linarith
    have hmH : (levelOf x : ℝ) ≤ (H : ℝ) + 1 / 2 - s := by
      have : (levelOf x : ℝ) ≤ (H : ℝ) := by exact_mod_cast hm.2
      linarith
    have hslab := hXall_slab x hx
    simp only [Set.mem_Icc] at hslab
    have hq_last : lastCoord hd0 ((1 - t) • Ξ x + t • y₂ (Ξ x)) =
        (1 - t) * lastCoord hd0 x + t * (levelOf x : ℝ) := by
      change (1 - t) * lastCoord hd0 (Ξ x) + t * lastCoord hd0 (y₂ (Ξ x)) = _
      dsimp only [y₂]
      rw [hΞ_last hx, hex, lastCoord_pairLast]
    have hq_lo : 1 / 2 + s ≤ lastCoord hd0 ((1 - t) • Ξ x + t • y₂ (Ξ x)) := by
      rw [hq_last]
      nlinarith [ht.1, ht.2, hslab.1, hm1]
    have hq_hi : lastCoord hd0 ((1 - t) • Ξ x + t • y₂ (Ξ x)) ≤ (H : ℝ) + 1 / 2 - s := by
      rw [hq_last]
      nlinarith [ht.1, ht.2, hslab.2, hmH]
    have habs : |lastCoord hd0 p - lastCoord hd0 ((1 - t) • Ξ x + t • y₂ (Ξ x))| < s :=
      (abs_lastCoord_sub_le hd0 p _).trans_lt ((hdp.trans_le (hr₂_le_N _)).trans hinvN_lt_s)
    simp only [Set.mem_Ioo]
    constructor <;> linarith [abs_lt.mp habs]
  have hM₂_ge1 : 1 ≤ 16 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    have hNH : 1 ≤ (N : ℝ) * (H : ℝ) := by nlinarith
    nlinarith
  obtain ⟨Ω, hΩ_bi, hΩ_bij, hΩ_swap, hΩ_out⟩ :=
    simultaneous_switching_of_le hd V y₂ r₂ hr₂_pos hdisj₂ hr₂_half hM₂_ge1 hr₂_M
  have hΩ_outside : ∀ p, lastCoord hd0 p ∉ Set.Ioo (1 / 2 : ℝ) ((H : ℝ) + 1 / 2) → Ω p = p := by
    intro p hp
    refine hΩ_out p ?_
    intro hmem
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨v, hv, hmem'⟩ := hmem
    rw [Set.mem_iUnion] at hmem'
    obtain ⟨_, htube⟩ := hmem'
    exact hp (htube₂_in_slab v hv p htube)
  -- Composition `Ψ := Ω ∘ Ξ`.
  refine ⟨Ω ∘ Ξ, ?_, hΩ_bij.comp hΞ_bij, ?_, ?_, ?_⟩
  · have hcomp := hΩ_bi.comp hΞ_bi
    have hC1 : Real.toNNReal 16 * Real.toNNReal (16 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2) =
        Real.toNNReal (2 ^ 8 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2) := by
      rw [← Real.toNNReal_mul (by norm_num)]
      congr 1
      ring
    have hC2 : Real.toNNReal (16 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2) * Real.toNNReal 16 =
        Real.toNNReal (2 ^ 8 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2) := by
      rw [mul_comm]
      exact hC1
    rwa [hC1, hC2] at hcomp
  · intro x hx
    simp only [Function.comp_apply, hΞ_outside x hx, hΩ_outside x hx]
  · intro m hm x hx
    have hx_all : x ∈ Xall := Set.mem_iUnion₂.mpr ⟨m, hm, hx⟩
    have hv : Ξ x ∈ V := ⟨x, hx_all, rfl⟩
    have hΨx : (Ω ∘ Ξ) x = pairLast hd0 (g x) (m : ℝ) := by
      rw [Function.comp_apply, (hΩ_swap (Ξ x) hv).1]
      dsimp only [y₂]
      have hex : eΞ.symm (Ξ x) = x := eΞ.symm_apply_apply x
      rw [hex, hlevelOf_eq hm hx, hΞ_horiz hx_all]
    rw [hΨx, horizProj_pairLast, lastCoord_pairLast]
    exact ⟨hg_lat x hx_all, rfl⟩
  · intro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨m, hm, hxm⟩ := hx
    have hx_all : x ∈ Xall := Set.mem_iUnion₂.mpr ⟨m, hm, hxm⟩
    have hv : Ξ x ∈ V := ⟨x, hx_all, rfl⟩
    have hΨ_horiz : horizProj ((Ω ∘ Ξ) x) = g x := by
      rw [Function.comp_apply, (hΩ_swap (Ξ x) hv).1]
      dsimp only [y₂]
      rw [horizProj_pairLast, hΞ_horiz hx_all]
    rw [hΨ_horiz]
    exact hg_dist x hx_all

end MainTheorem

end Papers.arxiv_2507_22007
