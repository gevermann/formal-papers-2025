module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Chavan, "Rigidity of Kobayashi
   isometries of a class of 2-dimensional Lempert manifolds", arXiv:2509.05480,
   https://arxiv.org/abs/2509.05480, DOI: https://doi.org/10.1007/s00013-026-02259-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05480.KosinskiZwonekDomain

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Extremal Holomorphic Discs and Path-Connectedness of Tridisc C-Sets

Constructive holomorphic disc parametrizations into `tridiscCSet α` (`M_α ⊆ 𝔻³`) under the strict
triangle-inequality hypothesis `FormsTriangleSides α` (`α : Fin 3 → ℂ`), together with
path-connectedness of `tridiscCSet α`, proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_05480.cSetPoly_comp_perm`,
  `Papers.arxiv_2509_05480.mem_tridiscCSet_comp_perm_iff`: coordinate-permutation invariance of
  `cSetPoly` and `tridiscCSet`.
- `Papers.arxiv_2509_05480.exists_holomorphicDisc_tridiscCSet_through`: through `0` and any point
  `w ∈ tridiscCSet α` (`w ≠ 0`), there is a holomorphic disc `φ : 𝔻 → M_α` with `φ 0 = 0` and
  `φ ‖w‖ = w`.
- `Papers.arxiv_2509_05480.exists_holomorphicDisc_tridiscCSet_deriv`: for every tangent vector
  `u : Fin 3 → ℂ` with `‖u‖ = 1` and `α 0 * u 0 + α 1 * u 1 + α 2 * u 2 = 0`, there is a
  holomorphic disc `φ : 𝔻 → M_α` with `φ 0 = 0` and `HasDerivAt φ u 0`.
- `Papers.arxiv_2509_05480.isPathConnected_tridiscCSet`: `tridiscCSet α` is path-connected.

## Source correspondence

In `main.tex` (`arXiv:2509.05480`), Section 1.2 (lines 134–137,
citing Kosiński–Zwonek `[Kos-Zwo 2021]` for the Lempert property and connectedness of
`D_{a,b} ≃ M_{(a,b,1)}`): proved constructively here from `FormsTriangleSides α`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05480

open Complex Metric Set TauCeti
open scoped ComplexConjugate Topology

/-! ### Permutation invariance of `cSetPoly` and `tridiscCSet` -/

/-- `cSetPoly` is invariant under simultaneous coordinate permutation of `α` and `z`. -/
theorem cSetPoly_comp_perm (σ : Equiv.Perm (Fin 3)) (α z : Fin 3 → ℂ) :
    cSetPoly (α ∘ σ) (z ∘ σ) = cSetPoly α z := by
  have h1 : ∑ i : Fin 3, α (σ i) * z (σ i) = ∑ i : Fin 3, α i * z i :=
    Equiv.sum_comp σ (fun i ↦ α i * z i)
  have h2 : ∑ i : Fin 3, starRingEnd ℂ (α (σ i)) * ∏ j ∈ Finset.univ.erase i, z (σ j) =
      ∑ i : Fin 3, starRingEnd ℂ (α i) * ∏ j ∈ Finset.univ.erase i, z j := by
    let f : Fin 3 → ℂ := fun k ↦ starRingEnd ℂ (α k) * ∏ j ∈ Finset.univ.erase k, z j
    rw [← Equiv.sum_comp σ f]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f]; congr 1
    rw [← Finset.prod_image (f := z) (g := σ) (fun a _ b _ h ↦ σ.injective h)]
    congr 1; ext x; rw [Finset.mem_image, Finset.mem_erase]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨fun h ↦ (Finset.mem_erase.mp ha).1 (σ.injective (hax.trans h)),
      Finset.mem_univ _⟩, fun hx ↦ ⟨σ.symm x, Finset.mem_erase.mpr
      ⟨fun h ↦ hx.1 (by simp [← h]), Finset.mem_univ _⟩, by simp⟩⟩
  have hid : ∀ β w : Fin 3 → ℂ, cSetPoly β w = (∑ i : Fin 3, β i * w i) -
      ∑ i : Fin 3, starRingEnd ℂ (β i) * ∏ j ∈ Finset.univ.erase i, w j := by
    intro β w
    rw [cSetPoly_def, Fin.sum_univ_three, Fin.sum_univ_three]
    have e0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    have e1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    have e2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    simp only [e0, e1, e2, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    ring
  rw [hid (α ∘ σ) (z ∘ σ), hid α z]
  simp only [Function.comp_apply] at h1 h2 ⊢; rw [h1, h2]

/-- Coordinate permutations map `tridiscCSet (α ∘ σ)` equivalently onto `tridiscCSet α`. -/
theorem mem_tridiscCSet_comp_perm_iff {σ : Equiv.Perm (Fin 3)} {α z : Fin 3 → ℂ} :
    z ∘ σ ∈ tridiscCSet (α ∘ σ) ↔ z ∈ tridiscCSet α := by
  simp only [mem_tridiscCSet_iff, mem_ball_zero_iff, cSetPoly_comp_perm, pi_norm_lt_iff zero_lt_one]
  exact and_congr ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩ Iff.rfl

/-! ### Auxiliary unit-circle intersection and reciprocal polynomial identities -/

private lemma exists_unit_circle_sub_norm_eq {w₀ w₁ : ℂ} {t : ℝ}
    (hw₀ : 0 < ‖w₀‖) (hw₁ : 0 < ‖w₁‖) (ht_lo : ‖w₀‖ - ‖w₁‖ < t) (ht_lo' : ‖w₁‖ - ‖w₀‖ < t)
    (ht_hi : t < ‖w₀‖ + ‖w₁‖) (ht_nn : 0 ≤ t) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖w₀ - ζ * w₁‖ = t := by
  let s : ℝ := (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 - t ^ 2) / (2 * ‖w₀‖ * ‖w₁‖)
  have hden_pos : 0 < 2 * ‖w₀‖ * ‖w₁‖ := by positivity
  have hs_lo : -1 < s := by
    rw [lt_div_iff₀ hden_pos]
    have hdiff : 0 < (‖w₀‖ + ‖w₁‖ - t) * (‖w₀‖ + ‖w₁‖ + t) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hs_hi : s < 1 := by
    rw [div_lt_iff₀ hden_pos]
    have h1 : 0 < t - (‖w₀‖ - ‖w₁‖) := by linarith
    have h2 : 0 < t + (‖w₀‖ - ‖w₁‖) := by linarith
    nlinarith [mul_pos h1 h2]
  have h1s : 0 < 1 - s ^ 2 := by nlinarith
  let e₀ : ℂ := w₀ / (‖w₀‖ : ℂ)
  let e₁ : ℂ := w₁ / (‖w₁‖ : ℂ)
  have he₀ : ‖e₀‖ = 1 := by
    dsimp only [e₀]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw₀.le, div_self hw₀.ne']
  have he₁ : ‖e₁‖ = 1 := by
    dsimp only [e₁]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw₁.le, div_self hw₁.ne']
  let u : ℂ := (s : ℂ) + Complex.I * ((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : u.re = s := by simp [u]
    have him : u.im = Real.sqrt (1 - s ^ 2) := by simp [u]
    rw [hre, him, Real.sq_sqrt h1s.le]; simp
  let ζ : ℂ := (e₀ / e₁) * u
  refine ⟨ζ, by simp [ζ, he₀, he₁, hu], ?_⟩
  have he₁_ne : e₁ ≠ 0 := norm_pos_iff.mp (by rw [he₁]; exact zero_lt_one)
  have hw_eq : w₀ - ζ * w₁ = e₀ * ((‖w₀‖ : ℂ) - (‖w₁‖ : ℂ) * u) := by
    have h0 : w₀ = e₀ * (‖w₀‖ : ℂ) := by
      dsimp only [e₀]; rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw₀.ne')]
    have h1 : w₁ = e₁ * (‖w₁‖ : ℂ) := by
      dsimp only [e₁]; rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw₁.ne')]
    calc w₀ - ((e₀ / e₁) * u) * w₁ = e₀ * (‖w₀‖ : ℂ) - ((e₀ / e₁) * u) * (e₁ * (‖w₁‖ : ℂ)) := by
          rw [← h0, ← h1]
      _ = e₀ * ((‖w₀‖ : ℂ) - (‖w₁‖ : ℂ) * u) := by field_simp [he₁_ne]
  rw [hw_eq, norm_mul, he₀, one_mul, ← Real.sqrt_sq ht_nn, Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  have hre2 : ((‖w₀‖ : ℂ) - (‖w₁‖ : ℂ) * u).re = ‖w₀‖ - ‖w₁‖ * s := by simp [u]
  have him2 : ((‖w₀‖ : ℂ) - (‖w₁‖ : ℂ) * u).im = -(‖w₁‖ * Real.sqrt (1 - s ^ 2)) := by simp [u]
  rw [hre2, him2, neg_sq, mul_pow, Real.sq_sqrt h1s.le]
  have hs_mul : 2 * ‖w₀‖ * ‖w₁‖ * s = ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 - t ^ 2 := by
    dsimp only [s]; field_simp [hden_pos.ne']
  linear_combination -hs_mul

private lemma norm_sq_one_sub_vs_sub {a b : ℂ} :
    ‖1 - starRingEnd ℂ a * b‖ ^ 2 - ‖b - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  simpa [mul_comm (starRingEnd ℂ a) b, mul_comm (1 - ‖b‖ ^ 2) (1 - ‖a‖ ^ 2)] using
    TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub b a

private lemma norm_sq_lin_rec_diff (ω n₁ n₀ ζ : ℂ) (hω : ‖ω‖ = 1) :
    ‖ω * (starRingEnd ℂ n₀ * ζ + starRingEnd ℂ n₁)‖ ^ 2 - ‖n₁ * ζ + n₀‖ ^ 2 =
      (1 - ‖ζ‖ ^ 2) * (‖n₁‖ ^ 2 - ‖n₀‖ ^ 2) := by
  rw [norm_mul, hω, one_mul]
  apply Complex.ofReal_injective
  have hns : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z ↦ (Complex.mul_conj' z).symm
  push_cast; simp only [hns]
  simp only [map_add, map_mul, Complex.conj_conj]; ring

private lemma norm_lin_rec_ne_and_le {ω n₁ n₀ : ℂ} (hω : ‖ω‖ = 1) (hn : ‖n₀‖ ≤ ‖n₁‖)
    (hn1 : n₁ ≠ 0) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ω * (starRingEnd ℂ n₀ * ζ + starRingEnd ℂ n₁) ≠ 0 ∧
      ‖(n₁ * ζ + n₀) / (ω * (starRingEnd ℂ n₀ * ζ + starRingEnd ℂ n₁))‖ ≤ 1 := by
  have h1 : 0 < 1 - ‖ζ‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg ζ) hζ two_ne_zero)
  have h2 : 0 ≤ ‖n₁‖ ^ 2 - ‖n₀‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg n₀) hn 2)
  have hdiff := norm_sq_lin_rec_diff ω n₁ n₀ ζ hω
  have hle : ‖n₁ * ζ + n₀‖ ^ 2 ≤ ‖ω * (starRingEnd ℂ n₀ * ζ + starRingEnd ℂ n₁)‖ ^ 2 := by
    nlinarith [mul_nonneg h1.le h2]
  have hne : ω * (starRingEnd ℂ n₀ * ζ + starRingEnd ℂ n₁) ≠ 0 := fun h0 ↦ by
    have heq0 : starRingEnd ℂ n₁ = -(starRingEnd ℂ n₀ * ζ) := by
      have hω_ne : ω ≠ 0 := norm_pos_iff.mp (by rw [hω]; exact zero_lt_one)
      linear_combination (mul_eq_zero.mp h0).resolve_left hω_ne
    have hn_eq : ‖n₁‖ = ‖n₀‖ * ‖ζ‖ := by
      simpa [Complex.norm_conj, norm_neg, norm_mul] using congrArg norm heq0
    have hn1_pos : 0 < ‖n₁‖ := norm_pos_iff.mpr hn1
    have : ‖n₁‖ < ‖n₁‖ := calc
      ‖n₁‖ = ‖n₀‖ * ‖ζ‖ := hn_eq
      _ ≤ ‖n₁‖ * ‖ζ‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg ζ)
      _ < ‖n₁‖ * 1 := mul_lt_mul_of_pos_left hζ hn1_pos
      _ = ‖n₁‖ := mul_one _
    exact lt_irrefl _ this
  refine ⟨hne, ?_⟩
  rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

private lemma norm_le_of_rec_linear_rel {ω n₁ n₀ c₂ : ℂ} {r : ℝ} (hω : ‖ω‖ = 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hc2 : ‖c₂‖ ≤ 1) (hnondeg : ¬ (n₁ = 0 ∧ n₀ = 0))
    (hrec : n₁ * (r : ℂ) + n₀ = c₂ * (ω * (starRingEnd ℂ n₀ * (r : ℂ) + starRingEnd ℂ n₁))) :
    n₁ ≠ 0 ∧ ‖n₀‖ ≤ ‖n₁‖ := by
  have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]
  have hdiff := norm_sq_lin_rec_diff ω n₁ n₀ (r : ℂ) hω
  rw [norm_mul, hω, one_mul, hrec, norm_mul, norm_mul, hω, one_mul, mul_pow, hr_norm] at hdiff
  have hsq2 : ‖c₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c₂]
  have hlhs : 0 ≤ ‖starRingEnd ℂ n₀ * (r : ℂ) + starRingEnd ℂ n₁‖ ^ 2 -
      ‖c₂‖ ^ 2 * ‖starRingEnd ℂ n₀ * (r : ℂ) + starRingEnd ℂ n₁‖ ^ 2 := by
    nlinarith [sq_nonneg ‖starRingEnd ℂ n₀ * (r : ℂ) + starRingEnd ℂ n₁‖]
  have h1r : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr0 hr1 two_ne_zero)
  have hn_le : ‖n₀‖ ≤ ‖n₁‖ := (sq_le_sq₀ (norm_nonneg n₀) (norm_nonneg n₁)).mp (by nlinarith)
  have hn1_ne : n₁ ≠ 0 := fun h0 ↦ hnondeg ⟨h0, norm_eq_zero.mp (by
    have := hn_le; rw [h0, norm_zero] at this; exact le_antisymm this (norm_nonneg _))⟩
  exact ⟨hn1_ne, hn_le⟩

private lemma rec_linear_c0_c1_solve {α : Fin 3 → ℂ} (hα : FormsTriangleSides α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {c : Fin 3 → ℂ} (hc0 : ‖c 0‖ = 1) (hc1 : ‖c 1‖ = 1)
    (hc2 : ‖c 2‖ ≤ 1)
    (hc_eq : α 0 * c 0 + α 1 * c 1 + α 2 * c 2 = (r : ℂ) *
      (starRingEnd ℂ (α 0) * c 1 * c 2 + starRingEnd ℂ (α 1) * c 0 * c 2 +
        starRingEnd ℂ (α 2) * c 0 * c 1)) :
    ∃ φ : ℂ → Fin 3 → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      Set.MapsTo φ (Metric.ball 0 1) (tridiscCSet α) ∧ φ 0 = 0 ∧
      φ (r : ℂ) = (r : ℂ) • c ∧ (r = 0 → HasDerivAt φ c 0) := by
  let γ : ℂ := α 0 * c 0 + α 1 * c 1
  let ω : ℂ := c 0 * c 1
  have hω : ‖ω‖ = 1 := by simp [ω, hc0, hc1]
  have hc0_conj : c 0 * starRingEnd ℂ (c 0) = 1 := by
    rw [Complex.mul_conj', hc0, Complex.ofReal_one, one_pow]
  have hc1_conj : c 1 * starRingEnd ℂ (c 1) = 1 := by
    rw [Complex.mul_conj', hc1, Complex.ofReal_one, one_pow]
  have hω_conj : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj', hω, Complex.ofReal_one, one_pow]
  have hconjγ : starRingEnd ℂ γ * ω =
      starRingEnd ℂ (α 0) * c 1 + starRingEnd ℂ (α 1) * c 0 := by
    dsimp only [γ, ω]; simp only [map_add, map_mul]
    linear_combination starRingEnd ℂ (α 0) * c 1 * hc0_conj +
      starRingEnd ℂ (α 1) * c 0 * hc1_conj
  let L_N : ℂ → ℂ := fun ζ ↦ (starRingEnd ℂ (α 2) * ω) * ζ + (-γ)
  let L_D : ℂ → ℂ := fun ζ ↦ ω * (starRingEnd ℂ (-γ) * ζ +
    starRingEnd ℂ (starRingEnd ℂ (α 2) * ω))
  have hLD_eq : ∀ ζ : ℂ, L_D ζ = α 2 - (starRingEnd ℂ (α 0) * c 1 +
      starRingEnd ℂ (α 1) * c 0) * ζ := fun ζ ↦ by
    dsimp only [L_D]
    rw [map_neg, map_mul, Complex.conj_conj, ← hconjγ]
    linear_combination α 2 * hω_conj
  have hrec : L_N (r : ℂ) = c 2 * L_D (r : ℂ) := by
    rw [hLD_eq (r : ℂ)]; dsimp only [L_N, γ, ω]
    linear_combination -hc_eq
  have ha2w_ne : starRingEnd ℂ (α 2) * ω ≠ 0 := by
    have ha2 := norm_pos_of_formsTriangleSides hα 2
    have hca2 : starRingEnd ℂ (α 2) ≠ 0 := norm_ne_zero_iff.mp (by simpa using ha2.ne')
    exact mul_ne_zero hca2 (norm_pos_iff.mp (by rw [hω]; exact zero_lt_one))
  have hγ_le : ‖γ‖ ≤ ‖α 2‖ := by
    have hnondeg : ¬ (starRingEnd ℂ (α 2) * ω = 0 ∧ -γ = 0) := fun ⟨h, _⟩ ↦ ha2w_ne h
    obtain ⟨_, hn_le⟩ := norm_le_of_rec_linear_rel hω hr0 hr1 hc2 hnondeg hrec
    simpa [norm_neg, norm_mul, Complex.norm_conj, hω] using hn_le
  have hLD_good : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, L_D ζ ≠ 0 ∧ ‖L_N ζ / L_D ζ‖ ≤ 1 :=
    fun ζ hζ ↦ by
      have hn : ‖-γ‖ ≤ ‖starRingEnd ℂ (α 2) * ω‖ := by
        simpa [norm_neg, norm_mul, Complex.norm_conj, hω] using hγ_le
      simpa [L_N, L_D] using norm_lin_rec_ne_and_le hω hn ha2w_ne (mem_ball_zero_iff.mp hζ)
  let g : ℂ → Fin 3 → ℂ := fun ζ ↦ ![c 0, c 1, L_N ζ / L_D ζ]
  let φ : ℂ → Fin 3 → ℂ := fun ζ ↦ ζ • g ζ
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    rw [differentiableOn_pi]; intro i; fin_cases i
    · exact differentiableOn_const _
    · exact differentiableOn_const _
    · exact ((differentiable_id.const_mul _).add_const _).differentiableOn.div
        (by
          rw [show L_D = fun ζ ↦ α 2 - (starRingEnd ℂ (α 0) * c 1 + starRingEnd ℂ (α 1) * c 0) * ζ
            from funext hLD_eq]
          exact ((differentiable_const _).sub ((differentiable_id).const_mul _)).differentiableOn)
        fun ζ hζ ↦ (hLD_good ζ hζ).1
  refine ⟨φ, differentiableOn_id.smul hg_diff, fun ζ hζ ↦ ?_, by simp [φ], ?_, fun hr ↦ ?_⟩
  · have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    refine mem_tridiscCSet_iff.mpr ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr
      fun i ↦ ?_), ?_⟩
    · fin_cases i
      · simp [φ, g, hc0, hζ1]
      · simp [φ, g, hc1, hζ1]
      · change ‖ζ * (L_N ζ / L_D ζ)‖ < 1
        rw [norm_mul]
        calc ‖ζ‖ * ‖L_N ζ / L_D ζ‖ ≤ ‖ζ‖ * 1 :=
              mul_le_mul_of_nonneg_left (hLD_good ζ hζ).2 (norm_nonneg ζ)
          _ < 1 := by linarith
    · rw [cSetPoly_def]
      have hd := (hLD_good ζ hζ).1
      have hld := hLD_eq ζ
      have h0 : (ζ • g ζ) 0 = ζ * c 0 := rfl
      have h1 : (ζ • g ζ) 1 = ζ * c 1 := rfl
      have h2 : (ζ • g ζ) 2 = ζ * (L_N ζ / L_D ζ) := rfl
      dsimp only [φ]; rw [h0, h1, h2]
      field_simp [hd]
      rw [hld]; dsimp only [L_N, γ, ω]; ring
  · have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
    refine funext fun i ↦ ?_
    fin_cases i
    · rfl
    · rfl
    · change (r : ℂ) * (L_N (r : ℂ) / L_D (r : ℂ)) = (r : ℂ) * c 2
      exact congrArg (fun x : ℂ ↦ (r : ℂ) * x) ((div_eq_iff (hLD_good (r : ℂ) hr_mem).1).mpr hrec)
  · have hg0_diff : DifferentiableAt ℂ g 0 :=
      hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hg0_eq : g 0 = c := by
      ext i; fin_cases i <;> try rfl
      change L_N 0 / L_D 0 = c 2
      have hLD0 : L_D 0 ≠ 0 := (hLD_good 0 (mem_ball_self zero_lt_one)).1
      rw [div_eq_iff hLD0]; rw [hr] at hrec; simpa only [Complex.ofReal_zero] using hrec
    rw [hasDerivAt_iff_tendsto_slope]
    exact ((hg0_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun ζ (hζ : ζ ≠ 0) ↦ by
        simp [slope, φ, vsub_eq_sub, sub_zero, smul_smul, inv_mul_cancel₀ hζ])).trans
      (by rw [hg0_eq])

private lemma c1_lt_poly_conj_ids {a₀ a₁ a₂ c₀ c₁ r u ζs : ℂ}
    (h1c0 : c₀ * starRingEnd ℂ c₀ = 1) (hu_conj : u * starRingEnd ℂ u = 1)
    (hζs_conj : ζs * starRingEnd ℂ ζs = 1) (hr_conj : starRingEnd ℂ r = r) :
    let A₂ : ℂ := starRingEnd ℂ a₂ * c₀ * (u - r * c₁)
    let A₁ : ℂ := starRingEnd ℂ a₂ * c₀ * (c₁ - r * u) -
      a₀ * c₀ * (starRingEnd ℂ c₁ * u - r) - a₁ * (u - r * c₁)
    let A₀ : ℂ := -(a₀ * c₀ * (1 - r * starRingEnd ℂ c₁ * u) + a₁ * (c₁ - r * u))
    let B₂ : ℂ := -(starRingEnd ℂ a₀ * (u - r * c₁) +
      starRingEnd ℂ a₁ * c₀ * (starRingEnd ℂ c₁ * u - r))
    let B₁ : ℂ := a₂ * (starRingEnd ℂ c₁ * u - r) - (starRingEnd ℂ a₀ * (c₁ - r * u) +
      starRingEnd ℂ a₁ * c₀ * (1 - r * starRingEnd ℂ c₁ * u))
    let B₀ : ℂ := a₂ * (1 - r * starRingEnd ℂ c₁ * u)
    B₀ = u * c₀ * starRingEnd ℂ A₂ ∧ B₁ = u * c₀ * starRingEnd ℂ A₁ ∧
      B₂ = u * c₀ * starRingEnd ℂ A₀ ∧
      B₂ * ζs ^ 2 + B₁ * ζs + B₀ =
        u * c₀ * ζs ^ 2 * starRingEnd ℂ (A₂ * ζs ^ 2 + A₁ * ζs + A₀) := by
  dsimp only
  have hB0 : a₂ * (1 - r * starRingEnd ℂ c₁ * u) =
      u * c₀ * starRingEnd ℂ (starRingEnd ℂ a₂ * c₀ * (u - r * c₁)) := by
    simp only [map_mul, map_sub, Complex.conj_conj, hr_conj]
    calc a₂ * (1 - r * starRingEnd ℂ c₁ * u)
        = a₂ * ((u * starRingEnd ℂ u) * (c₀ * starRingEnd ℂ c₀) -
            r * starRingEnd ℂ c₁ * u * (c₀ * starRingEnd ℂ c₀)) := by
          rw [hu_conj, h1c0]; ring
      _ = u * c₀ * (a₂ * starRingEnd ℂ c₀ * (starRingEnd ℂ u - r * starRingEnd ℂ c₁)) := by ring
  have hB1 : a₂ * (starRingEnd ℂ c₁ * u - r) - (starRingEnd ℂ a₀ * (c₁ - r * u) +
      starRingEnd ℂ a₁ * c₀ * (1 - r * starRingEnd ℂ c₁ * u)) =
      u * c₀ * starRingEnd ℂ (starRingEnd ℂ a₂ * c₀ * (c₁ - r * u) -
        a₀ * c₀ * (starRingEnd ℂ c₁ * u - r) - a₁ * (u - r * c₁)) := by
    simp only [map_sub, map_mul, Complex.conj_conj, hr_conj]
    calc a₂ * (starRingEnd ℂ c₁ * u - r) - (starRingEnd ℂ a₀ * (c₁ - r * u) +
          starRingEnd ℂ a₁ * c₀ * (1 - r * starRingEnd ℂ c₁ * u))
        = a₂ * (c₀ * starRingEnd ℂ c₀) * (starRingEnd ℂ c₁ * u - r * (u * starRingEnd ℂ u)) -
            (starRingEnd ℂ a₀ * (c₀ * starRingEnd ℂ c₀) * ((u * starRingEnd ℂ u) * c₁ - r * u) +
              starRingEnd ℂ a₁ * c₀ * ((u * starRingEnd ℂ u) - r * starRingEnd ℂ c₁ * u)) := by
          rw [hu_conj, h1c0]; ring
      _ = u * c₀ * (a₂ * starRingEnd ℂ c₀ * (starRingEnd ℂ c₁ - r * starRingEnd ℂ u) -
            starRingEnd ℂ a₀ * starRingEnd ℂ c₀ * (c₁ * starRingEnd ℂ u - r) -
            starRingEnd ℂ a₁ * (starRingEnd ℂ u - r * starRingEnd ℂ c₁)) := by ring
  have hB2 : -(starRingEnd ℂ a₀ * (u - r * c₁) +
      starRingEnd ℂ a₁ * c₀ * (starRingEnd ℂ c₁ * u - r)) =
      u * c₀ * starRingEnd ℂ (-(a₀ * c₀ * (1 - r * starRingEnd ℂ c₁ * u) + a₁ * (c₁ - r * u))) := by
    simp only [map_neg, map_add, map_mul, map_sub, map_one, Complex.conj_conj, hr_conj]
    calc -(starRingEnd ℂ a₀ * (u - r * c₁) + starRingEnd ℂ a₁ * c₀ * (starRingEnd ℂ c₁ * u - r))
        = -(starRingEnd ℂ a₀ * (c₀ * starRingEnd ℂ c₀) * (u - r * c₁ * (u * starRingEnd ℂ u)) +
            starRingEnd ℂ a₁ * c₀ * (starRingEnd ℂ c₁ * u - r * (u * starRingEnd ℂ u))) := by
          rw [hu_conj, h1c0]; ring
      _ = u * c₀ * (-(starRingEnd ℂ a₀ * starRingEnd ℂ c₀ * (1 - r * c₁ * starRingEnd ℂ u) +
            starRingEnd ℂ a₁ * (starRingEnd ℂ c₁ - r * starRingEnd ℂ u))) := by ring
  refine ⟨hB0, hB1, hB2, ?_⟩
  set X₂ := starRingEnd ℂ (starRingEnd ℂ a₂ * c₀ * (u - r * c₁))
  set X₁ := starRingEnd ℂ (starRingEnd ℂ a₂ * c₀ * (c₁ - r * u) -
    a₀ * c₀ * (starRingEnd ℂ c₁ * u - r) - a₁ * (u - r * c₁))
  set X₀ := starRingEnd ℂ (-(a₀ * c₀ * (1 - r * starRingEnd ℂ c₁ * u) + a₁ * (c₁ - r * u)))
  calc (-(starRingEnd ℂ a₀ * (u - r * c₁) + starRingEnd ℂ a₁ * c₀ * (starRingEnd ℂ c₁ * u - r))) *
          ζs ^ 2 +
        (a₂ * (starRingEnd ℂ c₁ * u - r) - (starRingEnd ℂ a₀ * (c₁ - r * u) +
          starRingEnd ℂ a₁ * c₀ * (1 - r * starRingEnd ℂ c₁ * u))) * ζs +
        a₂ * (1 - r * starRingEnd ℂ c₁ * u)
      = u * c₀ * (X₀ * ζs ^ 2 + X₁ * ζs * (ζs * starRingEnd ℂ ζs) +
          X₂ * (ζs * starRingEnd ℂ ζs) ^ 2) := by
        rw [hB0, hB1, hB2, hζs_conj]; ring
    _ = u * c₀ * ζs ^ 2 * (X₂ * starRingEnd ℂ ζs ^ 2 + X₁ * starRingEnd ℂ ζs + X₀) := by ring
    _ = u * c₀ * ζs ^ 2 * starRingEnd ℂ (starRingEnd ℂ a₂ * c₀ * (u - r * c₁) * ζs ^ 2 +
          (starRingEnd ℂ a₂ * c₀ * (c₁ - r * u) - a₀ * c₀ * (starRingEnd ℂ c₁ * u - r) -
            a₁ * (u - r * c₁)) * ζs +
          -(a₀ * c₀ * (1 - r * starRingEnd ℂ c₁ * u) + a₁ * (c₁ - r * u))) := by
        dsimp only [X₂, X₁, X₀]; simp only [map_add, map_mul, map_pow]

private lemma c1_lt_rec_fac {A₂ A₁ A₀ B₂ B₁ B₀ u c₀ ζs ζ : ℂ}
    (hζs_conj : ζs * starRingEnd ℂ ζs = 1)
    (hN0 : A₂ * ζs ^ 2 + A₁ * ζs + A₀ = 0)
    (hB0 : B₀ = u * c₀ * starRingEnd ℂ A₂)
    (hB1 : B₁ = u * c₀ * starRingEnd ℂ A₁)
    (hB2 : B₂ = u * c₀ * starRingEnd ℂ A₀) :
    let n₁ : ℂ := A₂
    let n₀ : ℂ := A₁ + A₂ * ζs
    let ω : ℂ := -u * c₀ * starRingEnd ℂ ζs
    (ζ - ζs) * (n₁ * ζ + n₀) = A₂ * ζ ^ 2 + A₁ * ζ + A₀ ∧
      (ζ - ζs) * (ω * (starRingEnd ℂ n₀ * ζ + starRingEnd ℂ n₁)) =
        B₂ * ζ ^ 2 + B₁ * ζ + B₀ := by
  dsimp only; refine ⟨by linear_combination -hN0, ?_⟩
  rw [hB0, hB1, hB2]
  have hc0 : starRingEnd ℂ A₀ = -(starRingEnd ℂ A₂ * (starRingEnd ℂ ζs) ^ 2 +
      starRingEnd ℂ A₁ * starRingEnd ℂ ζs) := by
    have hc := congrArg (starRingEnd ℂ) hN0
    simp only [map_add, map_mul, map_pow, map_zero] at hc
    linear_combination hc
  rw [hc0]; simp only [map_add, map_mul]
  calc (ζ - ζs) * (-u * c₀ * starRingEnd ℂ ζs *
          ((starRingEnd ℂ A₁ + starRingEnd ℂ A₂ * starRingEnd ℂ ζs) * ζ + starRingEnd ℂ A₂))
      = -(u * c₀ * (starRingEnd ℂ A₂ * starRingEnd ℂ ζs ^ 2 +
            starRingEnd ℂ A₁ * starRingEnd ℂ ζs)) * ζ ^ 2 +
          u * c₀ * starRingEnd ℂ A₁ * (ζs * starRingEnd ℂ ζs) * ζ +
          u * c₀ * starRingEnd ℂ A₂ * (ζs * starRingEnd ℂ ζs) -
          u * c₀ * starRingEnd ℂ A₂ * ζ * starRingEnd ℂ ζs * (1 - ζs * starRingEnd ℂ ζs) := by
        ring
    _ = u * c₀ * -(starRingEnd ℂ A₂ * starRingEnd ℂ ζs ^ 2 +
            starRingEnd ℂ A₁ * starRingEnd ℂ ζs) * ζ ^ 2 +
          u * c₀ * starRingEnd ℂ A₁ * ζ + u * c₀ * starRingEnd ℂ A₂ := by
        rw [hζs_conj]; ring

private lemma exists_c1_lt_disc_params {α : Fin 3 → ℂ} (hα : FormsTriangleSides α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {c₀ c₁ : ℂ} (hc0 : ‖c₀‖ = 1) (hc1 : ‖c₁‖ < 1) :
    ∃ ζs u vs : ℂ, ‖ζs‖ = 1 ∧ ‖u‖ = 1 ∧ ‖vs‖ = 1 ∧
      1 - (r : ℂ) * ζs ≠ 0 ∧
      ζs * starRingEnd ℂ (α 0) * vs = α 2 - ζs * (starRingEnd ℂ (α 1) * c₀) ∧
      ((u - (r : ℂ) * c₁) * ζs + (c₁ - (r : ℂ) * u)) =
        vs * ((starRingEnd ℂ c₁ * u - (r : ℂ)) * ζs + (1 - (r : ℂ) * starRingEnd ℂ c₁ * u)) := by
  have hα_pos := norm_pos_of_formsTriangleSides hα
  have hα_tri := formsTriangleSides_finThree_iff.mp hα
  rw [formsTriangleSides_iff] at hα_tri
  have hw₁_norm : ‖starRingEnd ℂ (α 1) * c₀‖ = ‖α 1‖ := by
    rw [norm_mul, Complex.norm_conj, hc0, mul_one]
  obtain ⟨ζs, hζs, hζs_eq⟩ := exists_unit_circle_sub_norm_eq (hα_pos 2)
    (by rw [hw₁_norm]; exact hα_pos 1)
    (by rw [hw₁_norm]; linarith [hα_tri.2.2])
    (by rw [hw₁_norm]; linarith [hα_tri.2.1])
    (by rw [hw₁_norm]; linarith [hα_tri.1]) (norm_nonneg (α 0))
  have hζs_ne : ζs ≠ 0 := norm_pos_iff.mp (by rw [hζs]; exact zero_lt_one)
  have hca0_ne : starRingEnd ℂ (α 0) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [Complex.norm_conj]; exact (hα_pos 0).ne')
  let vs : ℂ := (α 2 - ζs * (starRingEnd ℂ (α 1) * c₀)) / (ζs * starRingEnd ℂ (α 0))
  have hvs : ‖vs‖ = 1 := by
    dsimp only [vs]; rw [norm_div, hζs_eq, norm_mul, hζs, one_mul, Complex.norm_conj,
      div_self (hα_pos 0).ne']
  have hrζ_ne : 1 - (r : ℂ) * ζs ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := congrArg norm h
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hζs, mul_one] at this
    linarith
  let ms : ℂ := (ζs - (r : ℂ)) / (1 - (r : ℂ) * ζs)
  have hms : ‖ms‖ = 1 := by
    have hdiff := norm_sq_one_sub_vs_sub (a := (r : ℂ)) (b := ζs)
    simp only [Complex.conj_ofReal, Complex.norm_real, Real.norm_of_nonneg hr0, hζs, one_pow,
      sub_self, mul_zero, sub_eq_zero] at hdiff
    dsimp only [ms]; rw [norm_div, div_eq_one_iff_eq (norm_pos_iff.mpr hrζ_ne).ne']
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hdiff).symm
  have h1cv_ne : 1 - starRingEnd ℂ c₁ * vs ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hvs.le hc1
  let ys : ℂ := (vs - c₁) / (1 - starRingEnd ℂ c₁ * vs)
  have hys : ‖ys‖ = 1 := by
    have hdiff := norm_sq_one_sub_vs_sub (a := c₁) (b := vs)
    rw [hvs, one_pow, sub_self, mul_zero, sub_eq_zero] at hdiff
    dsimp only [ys]; rw [norm_div, div_eq_one_iff_eq (norm_pos_iff.mpr h1cv_ne).ne']
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hdiff).symm
  let u : ℂ := ys / ms
  have hu : ‖u‖ = 1 := by dsimp only [u]; rw [norm_div, hys, hms, div_one]
  refine ⟨ζs, u, vs, hζs, hu, hvs, hrζ_ne, ?_, ?_⟩
  · dsimp only [vs]; rw [mul_div_cancel₀ _ (mul_ne_zero hζs_ne hca0_ne)]
  · have hum : u * ms = ys :=
      div_mul_cancel₀ ys (norm_ne_zero_iff.mp (by rw [hms]; exact one_ne_zero))
    have hq_eq : (starRingEnd ℂ c₁ * u - (r : ℂ)) * ζs + (1 - (r : ℂ) * starRingEnd ℂ c₁ * u) =
        (1 - (r : ℂ) * ζs) * (1 + starRingEnd ℂ c₁ * ys) := by
      rw [← hum]; dsimp only [ms]; field_simp [hrζ_ne]; ring
    have hp_eq : (u - (r : ℂ) * c₁) * ζs + (c₁ - (r : ℂ) * u) =
        (1 - (r : ℂ) * ζs) * (ys + c₁) := by
      rw [← hum]; dsimp only [ms]; field_simp [hrζ_ne]; ring
    rw [hp_eq, hq_eq, mul_left_comm]
    congr 1
    have hys_mul : ys * (1 - starRingEnd ℂ c₁ * vs) = vs - c₁ := div_mul_cancel₀ _ h1cv_ne
    have hy1 : (ys + c₁) * (1 - starRingEnd ℂ c₁ * vs) = vs * (1 - (‖c₁‖ : ℂ) ^ 2) := by
      calc (ys + c₁) * (1 - starRingEnd ℂ c₁ * vs)
          = ys * (1 - starRingEnd ℂ c₁ * vs) + c₁ * (1 - starRingEnd ℂ c₁ * vs) := by ring
        _ = (vs - c₁) + c₁ - vs * (c₁ * starRingEnd ℂ c₁) := by rw [hys_mul]; ring
        _ = vs * (1 - (‖c₁‖ : ℂ) ^ 2) := by rw [Complex.mul_conj']; ring
    have hy2 : (1 + starRingEnd ℂ c₁ * ys) * (1 - starRingEnd ℂ c₁ * vs) =
        1 - (‖c₁‖ : ℂ) ^ 2 := by
      calc (1 + starRingEnd ℂ c₁ * ys) * (1 - starRingEnd ℂ c₁ * vs)
          = (1 - starRingEnd ℂ c₁ * vs) + starRingEnd ℂ c₁ * (ys * (1 - starRingEnd ℂ c₁ * vs)) :=
            by ring
        _ = 1 - (c₁ * starRingEnd ℂ c₁) := by rw [hys_mul]; ring
        _ = 1 - (‖c₁‖ : ℂ) ^ 2 := by rw [Complex.mul_conj']
    exact mul_right_cancel₀ h1cv_ne (by rw [hy1, mul_assoc, hy2])

private lemma c1_lt_cSetPoly_cancel {a₀ a₁ a₂ c₀ p₁ q₁ ln ld d N D ζ : ℂ}
    (hd_ne : d ≠ 0) (hq_ne : q₁ ≠ 0) (hld_ne : ld ≠ 0)
    (hN : d * ln = N) (hD : d * ld = D)
    (hNe : N = -(a₀ * c₀ * q₁ + a₁ * p₁) + ζ * starRingEnd ℂ a₂ * c₀ * p₁)
    (hDe : D = a₂ * q₁ - ζ * (starRingEnd ℂ a₀ * p₁ + starRingEnd ℂ a₁ * c₀ * q₁)) :
    a₀ * (ζ * c₀) + a₁ * (ζ * (p₁ / q₁)) + a₂ * (ζ * (ln / ld)) -
      (starRingEnd ℂ a₀ * (ζ * (p₁ / q₁)) * (ζ * (ln / ld)) +
        starRingEnd ℂ a₁ * (ζ * c₀) * (ζ * (ln / ld)) +
        starRingEnd ℂ a₂ * (ζ * c₀) * (ζ * (p₁ / q₁))) = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero hq_ne hld_ne)
  rw [mul_zero]
  have hid : q₁ * ld * (a₀ * (ζ * c₀) + a₁ * (ζ * (p₁ / q₁)) + a₂ * (ζ * (ln / ld)) -
        (starRingEnd ℂ a₀ * (ζ * (p₁ / q₁)) * (ζ * (ln / ld)) +
          starRingEnd ℂ a₁ * (ζ * c₀) * (ζ * (ln / ld)) +
          starRingEnd ℂ a₂ * (ζ * c₀) * (ζ * (p₁ / q₁)))) =
      ζ * (ln * D - ld * N) := by
    rw [hDe, hNe]; field_simp [hq_ne, hld_ne]; ring
  have h0 : ln * D - ld * N = 0 :=
    mul_left_cancel₀ hd_ne (by rw [mul_zero]; linear_combination D * hN - N * hD)
  rw [hid, h0, mul_zero]

private lemma rec_linear_c1_lt_solve {α : Fin 3 → ℂ} (hα : FormsTriangleSides α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {c : Fin 3 → ℂ} (hc0 : ‖c 0‖ = 1) (hc1 : ‖c 1‖ < 1)
    (hc2 : ‖c 2‖ ≤ 1)
    (hc_eq : α 0 * c 0 + α 1 * c 1 + α 2 * c 2 = (r : ℂ) *
      (starRingEnd ℂ (α 0) * c 1 * c 2 + starRingEnd ℂ (α 1) * c 0 * c 2 +
        starRingEnd ℂ (α 2) * c 0 * c 1)) :
    ∃ φ : ℂ → Fin 3 → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      Set.MapsTo φ (Metric.ball 0 1) (tridiscCSet α) ∧ φ 0 = 0 ∧
      φ (r : ℂ) = (r : ℂ) • c ∧ (r = 0 → HasDerivAt φ c 0) := by
  have hα_pos := norm_pos_of_formsTriangleSides hα
  have hα_tri := formsTriangleSides_finThree_iff.mp hα
  rw [formsTriangleSides_iff] at hα_tri
  obtain ⟨ζs, u, vs, hζs, hu, _, _, hvs_eq, hp_vs⟩ :=
    exists_c1_lt_disc_params hα hr0 hr1 hc0 hc1
  have hζs_ne : ζs ≠ 0 := norm_pos_iff.mp (by rw [hζs]; exact zero_lt_one)
  let p₁ : ℂ → ℂ := fun ζ ↦ (u - (r : ℂ) * c 1) * ζ + (c 1 - (r : ℂ) * u)
  let q₁ : ℂ → ℂ := fun ζ ↦ (starRingEnd ℂ (c 1) * u - (r : ℂ)) * ζ +
    (1 - (r : ℂ) * starRingEnd ℂ (c 1) * u)
  have hq₁_good : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → q₁ ζ ≠ 0 ∧ ‖p₁ ζ / q₁ ζ‖ ≤ 1 := fun ζ hζ ↦ by
    have h1rζ_ne : 1 - (r : ℂ) * ζ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have := congrArg norm h
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at this
      nlinarith [norm_nonneg ζ]
    let mζ : ℂ := (ζ - (r : ℂ)) / (1 - (r : ℂ) * ζ)
    have hmζ_sq : 1 - ‖mζ‖ ^ 2 =
        (1 - r ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 - (r : ℂ) * ζ‖ ^ 2 := by
      have hd := norm_sq_one_sub_vs_sub (a := (r : ℂ)) (b := ζ)
      rw [Complex.conj_ofReal, Complex.norm_real, Real.norm_of_nonneg hr0] at hd
      dsimp only [mζ]; rw [norm_div, div_pow]
      have hpos : 0 < ‖1 - (r : ℂ) * ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1rζ_ne)
      rw [one_sub_div hpos.ne', hd]
    have hmζ_le : ‖mζ‖ ≤ 1 := by
      have h1 : 0 ≤ 1 - ‖mζ‖ ^ 2 := by
        rw [hmζ_sq]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr (by nlinarith))
          (sub_nonneg.mpr (by nlinarith [norm_nonneg ζ]))) (sq_nonneg _)
      nlinarith [norm_nonneg mζ]
    have hden_ne : 1 + starRingEnd ℂ (c 1) * u * mζ ≠ 0 := by
      have h1 : ‖-(u * mζ)‖ ≤ 1 := by rw [norm_neg, norm_mul, hu, one_mul]; exact hmζ_le
      simpa [map_neg, neg_mul, sub_neg_eq_add, mul_assoc] using
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one h1 hc1
    have hq₁_eq : q₁ ζ = (1 - (r : ℂ) * ζ) * (1 + starRingEnd ℂ (c 1) * u * mζ) := by
      dsimp only [q₁, mζ]; field_simp [h1rζ_ne]; ring
    have hp₁_eq : p₁ ζ = (1 - (r : ℂ) * ζ) * (u * mζ + c 1) := by
      dsimp only [p₁, mζ]; field_simp [h1rζ_ne]; ring
    have hq₁_ne : q₁ ζ ≠ 0 := by rw [hq₁_eq]; exact mul_ne_zero h1rζ_ne hden_ne
    have hdiv_eq : p₁ ζ / q₁ ζ = (u * mζ + c 1) / (1 + starRingEnd ℂ (c 1) * u * mζ) := by
      rw [hp₁_eq, hq₁_eq, mul_div_mul_left _ _ h1rζ_ne]
    have hdiff_b : ‖1 + starRingEnd ℂ (c 1) * u * mζ‖ ^ 2 - ‖u * mζ + c 1‖ ^ 2 =
        (1 - ‖c 1‖ ^ 2) * (1 - ‖mζ‖ ^ 2) := by
      have hd := norm_sq_one_sub_vs_sub (a := -c 1) (b := u * mζ)
      simpa [norm_neg, sub_neg_eq_add, norm_mul, hu, one_mul, mul_assoc] using hd
    refine ⟨hq₁_ne, ?_⟩
    rw [hdiv_eq, norm_div, div_le_one (norm_pos_iff.mpr hden_ne)]
    have hpos : 0 ≤ (1 - ‖c 1‖ ^ 2) * (1 - ‖mζ‖ ^ 2) :=
      mul_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg (c 1)]))
        (sub_nonneg.mpr (by nlinarith [norm_nonneg mζ]))
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hpq_r : p₁ (r : ℂ) = ((1 - r ^ 2 : ℝ) : ℂ) * c 1 ∧
      q₁ (r : ℂ) = ((1 - r ^ 2 : ℝ) : ℂ) := by
    dsimp only [p₁, q₁]; push_cast; constructor <;> ring
  have h1c0 : c 0 * starRingEnd ℂ (c 0) = 1 := by
    rw [Complex.mul_conj', hc0, Complex.ofReal_one, one_pow]
  have hu_conj : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj', hu, Complex.ofReal_one, one_pow]
  have hζs_conj : ζs * starRingEnd ℂ ζs = 1 := by
    rw [Complex.mul_conj', hζs, Complex.ofReal_one, one_pow]
  let A₂ : ℂ := starRingEnd ℂ (α 2) * c 0 * (u - (r : ℂ) * c 1)
  let A₁ : ℂ := starRingEnd ℂ (α 2) * c 0 * (c 1 - (r : ℂ) * u) -
    α 0 * c 0 * (starRingEnd ℂ (c 1) * u - (r : ℂ)) - α 1 * (u - (r : ℂ) * c 1)
  let A₀ : ℂ := -(α 0 * c 0 * (1 - (r : ℂ) * starRingEnd ℂ (c 1) * u) + α 1 * (c 1 - (r : ℂ) * u))
  let B₂ : ℂ := -(starRingEnd ℂ (α 0) * (u - (r : ℂ) * c 1) +
    starRingEnd ℂ (α 1) * c 0 * (starRingEnd ℂ (c 1) * u - (r : ℂ)))
  let B₁ : ℂ := α 2 * (starRingEnd ℂ (c 1) * u - (r : ℂ)) -
    (starRingEnd ℂ (α 0) * (c 1 - (r : ℂ) * u) +
      starRingEnd ℂ (α 1) * c 0 * (1 - (r : ℂ) * starRingEnd ℂ (c 1) * u))
  let B₀ : ℂ := α 2 * (1 - (r : ℂ) * starRingEnd ℂ (c 1) * u)
  have hN_eval : ∀ ζ : ℂ, A₂ * ζ ^ 2 + A₁ * ζ + A₀ =
      -(α 0 * c 0 * q₁ ζ + α 1 * p₁ ζ) + ζ * starRingEnd ℂ (α 2) * c 0 * p₁ ζ := fun ζ ↦ by
    dsimp only [A₂, A₁, A₀, p₁, q₁]; ring
  have hD_eval : ∀ ζ : ℂ, B₂ * ζ ^ 2 + B₁ * ζ + B₀ =
      α 2 * q₁ ζ - ζ * (starRingEnd ℂ (α 0) * p₁ ζ + starRingEnd ℂ (α 1) * c 0 * q₁ ζ) :=
    fun ζ ↦ by dsimp only [B₂, B₁, B₀, p₁, q₁]; ring
  obtain ⟨hB₀, hB₁, hB₂, hD_conj_N⟩ :=
    c1_lt_poly_conj_ids h1c0 hu_conj hζs_conj (Complex.conj_ofReal r)
  have hD0 : B₂ * ζs ^ 2 + B₁ * ζs + B₀ = 0 := by
    rw [hD_eval]
    have hps : p₁ ζs = vs * q₁ ζs := hp_vs
    rw [hps]; linear_combination -q₁ ζs * hvs_eq
  have huc_ne : u * c 0 * ζs ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (norm_pos_iff.mp (by rw [hu]; exact zero_lt_one))
      (norm_pos_iff.mp (by rw [hc0]; exact zero_lt_one))) (pow_ne_zero 2 hζs_ne)
  have hN0 : A₂ * ζs ^ 2 + A₁ * ζs + A₀ = 0 := by
    change B₂ * ζs ^ 2 + B₁ * ζs + B₀ =
      u * c 0 * ζs ^ 2 * starRingEnd ℂ (A₂ * ζs ^ 2 + A₁ * ζs + A₀) at hD_conj_N
    rw [hD0] at hD_conj_N
    exact (starRingEnd ℂ).injective
      (by simpa using (mul_eq_zero.mp hD_conj_N.symm).resolve_left huc_ne)
  let n₁ : ℂ := A₂
  let n₀ : ℂ := A₁ + A₂ * ζs
  let ω : ℂ := -u * c 0 * starRingEnd ℂ ζs
  have hω : ‖ω‖ = 1 := by simp [ω, hu, hc0, hζs]
  let L_N : ℂ → ℂ := fun ζ ↦ n₁ * ζ + n₀
  let L_D : ℂ → ℂ := fun ζ ↦ ω * (starRingEnd ℂ n₀ * ζ + starRingEnd ℂ n₁)
  have hfac : ∀ ζ : ℂ, (ζ - ζs) * L_N ζ = A₂ * ζ ^ 2 + A₁ * ζ + A₀ ∧
      (ζ - ζs) * L_D ζ = B₂ * ζ ^ 2 + B₁ * ζ + B₀ := fun ζ ↦
    c1_lt_rec_fac hζs_conj hN0 hB₀ hB₁ hB₂
  have hN_nondeg : ¬ (n₁ = 0 ∧ n₀ = 0) := fun ⟨hn1, hn0⟩ ↦ by
    have hD_all : ∀ ζ : ℂ, B₂ * ζ ^ 2 + B₁ * ζ + B₀ = 0 := fun ζ ↦ by
      rw [← (hfac ζ).2]; simp [L_D, hn1, hn0]
    let e₂ : ℂ := α 2 / (‖α 2‖ : ℂ)
    let e₁ : ℂ := (starRingEnd ℂ (α 1) * c 0) / (‖α 1‖ : ℂ)
    have he₂ : ‖e₂‖ = 1 := by
      dsimp only [e₂]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hα_pos 2).le,
        div_self (hα_pos 2).ne']
    have hw₁_norm : ‖starRingEnd ℂ (α 1) * c 0‖ = ‖α 1‖ := by
      rw [norm_mul, Complex.norm_conj, hc0, mul_one]
    have he₁ : ‖e₁‖ = 1 := by
      dsimp only [e₁]; rw [norm_div, hw₁_norm, Complex.norm_real,
        Real.norm_of_nonneg (hα_pos 1).le, div_self (hα_pos 1).ne']
    let ζ₁ : ℂ := -(e₂ / e₁)
    have hζ₁ : ‖ζ₁‖ = 1 := by simp [ζ₁, he₂, he₁]
    have hbig : ‖α 2 - ζ₁ * (starRingEnd ℂ (α 1) * c 0)‖ = ‖α 2‖ + ‖α 1‖ := by
      have he₁_ne : e₁ ≠ 0 := norm_pos_iff.mp (by rw [he₁]; exact zero_lt_one)
      have hsub : α 2 - ζ₁ * (starRingEnd ℂ (α 1) * c 0) =
          e₂ * (((‖α 2‖ + ‖α 1‖ : ℝ) : ℂ)) := by
        have h2 : α 2 = e₂ * (‖α 2‖ : ℂ) := by
          dsimp only [e₂]; rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hα_pos 2).ne')]
        have h1 : starRingEnd ℂ (α 1) * c 0 = e₁ * (‖α 1‖ : ℂ) := by
          dsimp only [e₁]; rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hα_pos 1).ne')]
        calc α 2 - (-(e₂ / e₁)) * (starRingEnd ℂ (α 1) * c 0)
            = e₂ * (‖α 2‖ : ℂ) + (e₂ / e₁) * (e₁ * (‖α 1‖ : ℂ)) := by rw [← h2, ← h1]; ring
          _ = e₂ * (((‖α 2‖ + ‖α 1‖ : ℝ) : ℂ)) := by push_cast; field_simp [he₁_ne]
      rw [hsub, norm_mul, he₂, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hq₁_ne := (hq₁_good ζ₁ hζ₁.le).1
    have hpq_le := (hq₁_good ζ₁ hζ₁.le).2
    have hD1 := hD_all ζ₁; rw [hD_eval] at hD1
    have hzero : α 2 - ζ₁ * (starRingEnd ℂ (α 1) * c 0) =
        ζ₁ * (starRingEnd ℂ (α 0) * (p₁ ζ₁ / q₁ ζ₁)) := by
      apply mul_right_cancel₀ hq₁_ne
      calc (α 2 - ζ₁ * (starRingEnd ℂ (α 1) * c 0)) * q₁ ζ₁
          = ζ₁ * (starRingEnd ℂ (α 0) * p₁ ζ₁) := by linear_combination hD1
        _ = (ζ₁ * (starRingEnd ℂ (α 0) * (p₁ ζ₁ / q₁ ζ₁))) * q₁ ζ₁ := by field_simp [hq₁_ne]
    have hnorm_eq := congrArg norm hzero
    rw [hbig, norm_mul, hζ₁, one_mul, norm_mul, Complex.norm_conj] at hnorm_eq
    have hle_a0 : ‖α 0‖ * ‖p₁ ζ₁ / q₁ ζ₁‖ ≤ ‖α 0‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hpq_le
    linarith [hα_tri.1]
  have hr_sub_ne : (r : ℂ) - ζs ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := congrArg norm h
    rw [Complex.norm_real, Real.norm_of_nonneg hr0, hζs] at this
    linarith
  have hrec : L_N (r : ℂ) = c 2 * L_D (r : ℂ) := by
    apply mul_left_cancel₀ hr_sub_ne
    rw [(hfac (r : ℂ)).1, hN_eval (r : ℂ), mul_left_comm ((r : ℂ) - ζs) (c 2) (L_D (r : ℂ)),
      (hfac (r : ℂ)).2, hD_eval (r : ℂ), hpq_r.1, hpq_r.2]
    have h2 : (((1 - r ^ 2 : ℝ) : ℂ)) * (-(α 0 * c 0 + α 1 * c 1) +
        (r : ℂ) * starRingEnd ℂ (α 2) * c 0 * c 1) =
        c 2 * ((((1 - r ^ 2 : ℝ) : ℂ)) * (α 2 - (r : ℂ) * (starRingEnd ℂ (α 0) * c 1 +
          starRingEnd ℂ (α 1) * c 0))) := by
      push_cast; linear_combination -((1 - (r : ℂ) ^ 2)) * hc_eq
    linear_combination h2
  obtain ⟨hn1_ne, hn_le⟩ := norm_le_of_rec_linear_rel hω hr0 hr1 hc2 hN_nondeg hrec
  have hLD_good : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, L_D ζ ≠ 0 ∧ ‖L_N ζ / L_D ζ‖ ≤ 1 :=
    fun ζ hζ ↦ norm_lin_rec_ne_and_le hω hn_le hn1_ne (mem_ball_zero_iff.mp hζ)
  let g : ℂ → Fin 3 → ℂ := fun ζ ↦ ![c 0, p₁ ζ / q₁ ζ, L_N ζ / L_D ζ]
  let φ : ℂ → Fin 3 → ℂ := fun ζ ↦ ζ • g ζ
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    rw [differentiableOn_pi]; intro i; fin_cases i
    · exact differentiableOn_const _
    · exact (((differentiable_id.const_mul _).add_const _).differentiableOn).div
        (((differentiable_id.const_mul _).add_const _).differentiableOn)
        fun ζ hζ ↦ (hq₁_good ζ (mem_ball_zero_iff.mp hζ).le).1
    · exact (((differentiable_id.const_mul _).add_const _).differentiableOn).div
        ((((differentiable_id.const_mul _).add_const _).const_mul _).differentiableOn)
        fun ζ hζ ↦ (hLD_good ζ hζ).1
  refine ⟨φ, differentiableOn_id.smul hg_diff, fun ζ hζ ↦ ?_, by simp [φ], ?_, fun hr ↦ ?_⟩
  · have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hq_ne := (hq₁_good ζ hζ1.le).1
    have hpq_le := (hq₁_good ζ hζ1.le).2
    have hld_ne := (hLD_good ζ hζ).1
    have hln_le := (hLD_good ζ hζ).2
    refine mem_tridiscCSet_iff.mpr ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr
      fun i ↦ ?_), ?_⟩
    · fin_cases i
      · change ‖ζ * c 0‖ < 1; rw [norm_mul, hc0, mul_one]; exact hζ1
      · change ‖ζ * (p₁ ζ / q₁ ζ)‖ < 1
        rw [norm_mul]
        calc ‖ζ‖ * ‖p₁ ζ / q₁ ζ‖ ≤ ‖ζ‖ * 1 := mul_le_mul_of_nonneg_left hpq_le (norm_nonneg ζ)
          _ < 1 := by linarith
      · change ‖ζ * (L_N ζ / L_D ζ)‖ < 1
        rw [norm_mul]
        calc ‖ζ‖ * ‖L_N ζ / L_D ζ‖ ≤ ‖ζ‖ * 1 := mul_le_mul_of_nonneg_left hln_le (norm_nonneg ζ)
          _ < 1 := by linarith
    · have hζ_ne : ζ - ζs ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        rw [h, hζs] at hζ1; exact lt_irrefl 1 hζ1
      rw [cSetPoly_def]
      have h0 : φ ζ 0 = ζ * c 0 := rfl
      have h1 : φ ζ 1 = ζ * (p₁ ζ / q₁ ζ) := rfl
      have h2 : φ ζ 2 = ζ * (L_N ζ / L_D ζ) := rfl
      rw [h0, h1, h2]
      exact c1_lt_cSetPoly_cancel hζ_ne hq_ne hld_ne (hfac ζ).1 (hfac ζ).2 (hN_eval ζ) (hD_eval ζ)
  · have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
    have hr_le : ‖(r : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1.le
    have hq_r : q₁ (r : ℂ) ≠ 0 := (hq₁_good (r : ℂ) hr_le).1
    refine funext fun i ↦ ?_
    fin_cases i
    · rfl
    · change (r : ℂ) * (p₁ (r : ℂ) / q₁ (r : ℂ)) = (r : ℂ) * c 1
      exact congrArg (fun x : ℂ ↦ (r : ℂ) * x)
        ((div_eq_iff hq_r).mpr (by rw [hpq_r.1, hpq_r.2]; ring))
    · change (r : ℂ) * (L_N (r : ℂ) / L_D (r : ℂ)) = (r : ℂ) * c 2
      exact congrArg (fun x : ℂ ↦ (r : ℂ) * x)
        ((div_eq_iff (hLD_good (r : ℂ) hr_mem).1).mpr hrec)
  · have hg0_diff : DifferentiableAt ℂ g 0 :=
      hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hg0_eq : g 0 = c := by
      ext i; fin_cases i
      · rfl
      · change p₁ 0 / q₁ 0 = c 1
        have hq0 : q₁ 0 ≠ 0 := (hq₁_good 0 (by simp only [norm_zero, zero_le_one])).1
        rw [div_eq_iff hq0]; rw [hr] at hpq_r
        simp only [Complex.ofReal_zero, sq, zero_mul, sub_zero, Complex.ofReal_one, one_mul]
          at hpq_r
        rw [hpq_r.1, hpq_r.2, mul_one]
      · change L_N 0 / L_D 0 = c 2
        have hd0 : L_D 0 ≠ 0 := (hLD_good 0 (mem_ball_self zero_lt_one)).1
        rw [div_eq_iff hd0]; rw [hr] at hrec; simpa only [Complex.ofReal_zero] using hrec
    rw [hasDerivAt_iff_tendsto_slope]
    exact ((hg0_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun ζ (hζ : ζ ≠ 0) ↦ by
        simp [slope, φ, vsub_eq_sub, sub_zero, smul_smul, inv_mul_cancel₀ hζ])).trans
      (by rw [hg0_eq])

private lemma exists_holomorphicDisc_tridiscCSet_unit_coord {α : Fin 3 → ℂ}
    (hα : FormsTriangleSides α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {c : Fin 3 → ℂ}
    (hc0 : ‖c 0‖ = 1) (hc1 : ‖c 1‖ ≤ 1) (hc2 : ‖c 2‖ ≤ 1)
    (hc_eq : α 0 * c 0 + α 1 * c 1 + α 2 * c 2 = (r : ℂ) *
      (starRingEnd ℂ (α 0) * c 1 * c 2 + starRingEnd ℂ (α 1) * c 0 * c 2 +
        starRingEnd ℂ (α 2) * c 0 * c 1)) :
    ∃ φ : ℂ → Fin 3 → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      Set.MapsTo φ (Metric.ball 0 1) (tridiscCSet α) ∧ φ 0 = 0 ∧
      φ (r : ℂ) = (r : ℂ) • c ∧ (r = 0 → HasDerivAt φ c 0) := by
  rcases hc1.eq_or_lt with hc1_eq | hc1_lt
  · exact rec_linear_c0_c1_solve hα hr0 hr1 hc0 hc1_eq hc2 hc_eq
  · exact rec_linear_c1_lt_solve hα hr0 hr1 hc0 hc1_lt hc2 hc_eq

/-- Through `0` and any nonzero point `w ∈ tridiscCSet α` (`r = ‖w‖`), there exists a holomorphic
disc `φ : ℂ → Fin 3 → ℂ` landing in `tridiscCSet α` with `φ 0 = 0` and `φ (‖w‖ : ℂ) = w`. -/
theorem exists_holomorphicDisc_tridiscCSet_through {α : Fin 3 → ℂ} (hα : FormsTriangleSides α)
    {w : Fin 3 → ℂ} (hw : w ∈ tridiscCSet α) (hw0 : w ≠ 0) :
    ∃ φ : ℂ → Fin 3 → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      Set.MapsTo φ (Metric.ball 0 1) (tridiscCSet α) ∧ φ 0 = 0 ∧ φ (‖w‖ : ℂ) = w := by
  let r : ℝ := ‖w‖
  have hr0 : 0 < r := norm_pos_iff.mpr hw0
  have hr1 : r < 1 := mem_ball_zero_iff.mp (mem_tridiscCSet_iff.mp hw).1
  obtain ⟨i₀, _, hi₀⟩ := (Finset.univ : Finset (Fin 3)).exists_max_image (fun i ↦ ‖w i‖)
    Finset.univ_nonempty
  have hwi₀ : ‖w i₀‖ = r := le_antisymm (norm_le_pi_norm w i₀)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ hi₀ j (Finset.mem_univ j))
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
  let c : Fin 3 → ℂ := (r : ℂ)⁻¹ • (w ∘ σ)
  have hc0 : ‖c 0‖ = 1 := by
    dsimp only [c, σ]; simp only [Pi.smul_apply, Function.comp_apply, Equiv.swap_apply_left,
      smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le, hwi₀]
    exact inv_mul_cancel₀ hr0.ne'
  have hc_le : ∀ j : Fin 3, ‖c j‖ ≤ 1 := fun j ↦ by
    dsimp only [c]
    rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0, mul_one]
    exact norm_le_pi_norm w (σ j)
  have hCw : cSetPoly (α ∘ σ) (w ∘ σ) = 0 := by
    rw [cSetPoly_comp_perm]; exact (mem_tridiscCSet_iff.mp hw).2
  have hw_eq : w ∘ σ = (r : ℂ) • c := by
    ext j
    simp only [Function.comp_apply, Pi.smul_apply, c, smul_eq_mul]
    rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr0.ne')]
  have hc_eq : (α ∘ σ) 0 * c 0 + (α ∘ σ) 1 * c 1 + (α ∘ σ) 2 * c 2 = (r : ℂ) *
      (starRingEnd ℂ ((α ∘ σ) 0) * c 1 * c 2 + starRingEnd ℂ ((α ∘ σ) 1) * c 0 * c 2 +
        starRingEnd ℂ ((α ∘ σ) 2) * c 0 * c 1) := by
    rw [hw_eq, cSetPoly_def] at hCw
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne')
    simp only [Pi.smul_apply, smul_eq_mul] at hCw
    linear_combination hCw
  obtain ⟨ψ, hψ_diff, hψ_maps, hψ0, hψr, -⟩ := exists_holomorphicDisc_tridiscCSet_unit_coord
    ((formsTriangleSides_comp_perm σ).mpr hα) hr0.le hr1 hc0 (hc_le 1) (hc_le 2) hc_eq
  let φ : ℂ → Fin 3 → ℂ := fun ζ j ↦ ψ ζ (σ.symm j)
  refine ⟨φ, ?_, fun ζ hζ ↦ ?_, by ext j; simp [φ, hψ0], ?_⟩
  · rw [differentiableOn_pi]; intro j; exact (differentiableOn_pi.mp hψ_diff) (σ.symm j)
  · have hmem := hψ_maps hζ
    have hcomp : φ ζ ∘ σ = ψ ζ := by ext j; simp [φ]
    exact mem_tridiscCSet_comp_perm_iff.mp (hcomp ▸ hmem)
  · ext j
    have h1 := congrArg (fun f : Fin 3 → ℂ ↦ f (σ.symm j)) hψr
    dsimp only [φ]
    rw [h1, Pi.smul_apply, smul_eq_mul,
      show (r : ℂ) * c (σ.symm j) = ((r : ℂ) • c) (σ.symm j) from rfl,
      ← hw_eq, Function.comp_apply, σ.apply_symm_apply]

/-- For every unit tangent vector `u : Fin 3 → ℂ` tangent to `tridiscCSet α` at `0` (`‖u‖ = 1` and
`α 0 * u 0 + α 1 * u 1 + α 2 * u 2 = 0`), there exists a holomorphic disc `φ : ℂ → Fin 3 → ℂ`
landing in `tridiscCSet α` with `φ 0 = 0` and `HasDerivAt φ u 0`. -/
theorem exists_holomorphicDisc_tridiscCSet_deriv {α : Fin 3 → ℂ} (hα : FormsTriangleSides α)
    {u : Fin 3 → ℂ} (hu : ‖u‖ = 1) (hu_tan : α 0 * u 0 + α 1 * u 1 + α 2 * u 2 = 0) :
    ∃ φ : ℂ → Fin 3 → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      Set.MapsTo φ (Metric.ball 0 1) (tridiscCSet α) ∧ φ 0 = 0 ∧ HasDerivAt φ u 0 := by
  obtain ⟨i₀, _, hi₀⟩ := (Finset.univ : Finset (Fin 3)).exists_max_image (fun i ↦ ‖u i‖)
    Finset.univ_nonempty
  have hui₀ : ‖u i₀‖ = 1 := by
    rw [← hu]; exact le_antisymm (norm_le_pi_norm u i₀)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ hi₀ j (Finset.mem_univ j))
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
  let c : Fin 3 → ℂ := u ∘ σ
  have hc0 : ‖c 0‖ = 1 := by simp [c, σ, hui₀]
  have hc_le : ∀ j : Fin 3, ‖c j‖ ≤ 1 := fun j ↦ (norm_le_pi_norm u (σ j)).trans_eq hu
  have hsum : (α ∘ σ) 0 * c 0 + (α ∘ σ) 1 * c 1 + (α ∘ σ) 2 * c 2 = 0 := by
    have hcomp : ∑ i : Fin 3, (α ∘ σ) i * c i = ∑ i : Fin 3, α i * u i :=
      Equiv.sum_comp σ (fun i ↦ α i * u i)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hcomp
    exact hcomp.trans hu_tan
  obtain ⟨ψ, hψ_diff, hψ_maps, hψ0, -, hψ_deriv⟩ := exists_holomorphicDisc_tridiscCSet_unit_coord
    ((formsTriangleSides_comp_perm σ).mpr hα) le_rfl zero_lt_one hc0 (hc_le 1) (hc_le 2)
    (by simp only [Complex.ofReal_zero, zero_mul]; exact hsum)
  let P : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (R := ℂ) (σ.symm j)
  let φ : ℂ → Fin 3 → ℂ := P ∘ ψ
  refine ⟨φ, P.differentiable.comp_differentiableOn hψ_diff, fun ζ hζ ↦ ?_,
    by ext j; simp [φ, P, hψ0], ?_⟩
  · have hcomp : φ ζ ∘ σ = ψ ζ := by ext j; simp [φ, P]
    exact mem_tridiscCSet_comp_perm_iff.mp (hcomp ▸ hψ_maps hζ)
  · have hP_c : P c = u := by ext j; simp [P, c]
    simpa [φ, hP_c] using P.hasFDerivAt.comp_hasDerivAt 0 (hψ_deriv rfl)

/-- Under `FormsTriangleSides α`, the tridisc C-set `tridiscCSet α` is path-connected. -/
theorem isPathConnected_tridiscCSet {α : Fin 3 → ℂ} (hα : FormsTriangleSides α) :
    IsPathConnected (tridiscCSet α) := by
  refine ⟨0, zero_mem_tridiscCSet α, fun {w} hw ↦ ?_⟩
  by_cases hw0 : w = 0
  · subst hw0; exact JoinedIn.refl (zero_mem_tridiscCSet α)
  · obtain ⟨φ, hφ_diff, hφ_maps, hφ0, hφw⟩ := exists_holomorphicDisc_tridiscCSet_through hα hw hw0
    have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hr_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp (mem_tridiscCSet_iff.mp hw).1
    have hmem : ∀ t : unitInterval, (((t : ℝ) * ‖w‖ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg t.2.1 hr_pos.le)]
      exact (mul_le_of_le_one_left hr_pos.le t.2.2).trans_lt hr_lt
    have hcont : Continuous fun t : unitInterval ↦ φ (((t : ℝ) * ‖w‖ : ℝ) : ℂ) :=
      hφ_diff.continuousOn.comp_continuous (by fun_prop) hmem
    refine ⟨⟨⟨fun t ↦ φ (((t : ℝ) * ‖w‖ : ℝ) : ℂ), hcont⟩, by simp [hφ0], by simp [hφw]⟩,
      fun t ↦ hφ_maps (hmem t)⟩

end Papers.arxiv_2509_05480
