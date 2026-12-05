module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying-ying Sun, Da-jun Zhang, Frank Nijhoff,
   "Elliptic solutions of the lattice CKP equation and its elliptic direct linearisation
   scheme", arXiv:2511.18300 (v1), https://arxiv.org/abs/2511.18300v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.HeckeTrick
public import Papers.arxiv_2511_18300.EllipticSolitonSolutions

import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Order.Compact

/-!
# Non-Degenerate Lemniscatic One-Soliton Witness for the Lattice CKP Equation

This module constructs an explicit, non-degenerate $1$-soliton solution on the lemniscatic lattice
`PeriodPair.lemniscatic` ($\omega_1 = 1$, $\omega_2 = i$), proving that every hypothesis of
`isEllipticLatticeCKP_oneSoliton` and `isLatticeCKP_oneSoliton_gauge` is jointly inhabited with
everywhere nonzero `solitonF` and non-constant `solitonTau`.

## Main results

* `Papers.arxiv_2511_18300.lemniscatic_weierstrassSigma_conj`: reflection symmetry
  $\overline{\sigma_{\mathrm{lemniscatic}}(\overline{z})} = \sigma_{\mathrm{lemniscatic}}(z)$.
* `Papers.arxiv_2511_18300.oneSoliton_lemniscatic_small_a`,
  `Papers.arxiv_2511_18300.oneSoliton_lemniscatic_witness`: concrete non-degenerate
  $1$-soliton solution family on `PeriodPair.lemniscatic` satisfying `IsEllipticLatticeCKP`,
  `IsLatticeCKP`, universal nonvanishing of $f_{n,m,l}$, and non-constancy
  $\tau_{0,0,0} \neq \tau_{1,0,0}$.

## Source correspondence

* `Ell-CKP.tex`:
  - Section 4 (`\eqref{eq:tausol}`): concrete $N = 1$ realization of the elliptic soliton
    solutions of `\eqref{eq:CKP-tau-f}` and `\eqref{eq:CKP}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex PeriodPair
open scoped Real Topology

namespace Papers.arxiv_2511_18300

/-! ### Conjugation symmetry and shift bounds on `PeriodPair.lemniscatic` -/

private lemma lemniscatic_notMem_of_im_div (x y : ℝ) (hy : ∀ k : ℤ, y ≠ k) :
    ((x : ℂ) + (y : ℂ) * Complex.I) ∉ PeriodPair.lemniscatic.lattice := by
  intro hmem
  rw [PeriodPair.mem_lattice] at hmem
  rcases hmem with ⟨m, n, hmn⟩
  have him := congrArg Complex.im hmn
  simp [PeriodPair.lemniscatic_ω₁, PeriodPair.lemniscatic_ω₂] at him
  exact hy n him.symm

private lemma jacobiOddTheta_I_conj (z : ℂ) :
    star (UpperHalfPlane.I.jacobiOddTheta (star z)) = UpperHalfPlane.I.jacobiOddTheta z := by
  have hs := UpperHalfPlane.hasSum_jacobiOddTheta UpperHalfPlane.I (star z)
  have hstar : HasSum
      (fun n : ℤ ↦
        star (cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (UpperHalfPlane.I : ℂ) +
          2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (star z + 1 / 2))))
      (star (UpperHalfPlane.I.jacobiOddTheta (star z))) :=
    hs.map (Complex.conjAe.toLinearMap) Complex.continuous_conj
  let f : ℤ → ℂ := fun n ↦
    cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (UpperHalfPlane.I : ℂ) +
      2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (z + 1 / 2))
  have hterm : ∀ n : ℤ, f (-n - 1) =
      star (cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (UpperHalfPlane.I : ℂ) +
        2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (star z + 1 / 2))) := by
    intro n
    simp only [star_def, f]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, UpperHalfPlane.coe_I,
      map_div₀, map_one, map_ofNat, map_intCast, Complex.conj_conj,
      Int.cast_sub, Int.cast_neg, Int.cast_one]
    ring
  have hreidx : HasSum (fun n : ℤ ↦ f (-n - 1)) (UpperHalfPlane.I.jacobiOddTheta z) := by
    have he := (Equiv.subLeft (-1 : ℤ)).hasSum_iff.mpr
      (UpperHalfPlane.hasSum_jacobiOddTheta UpperHalfPlane.I z)
    refine he.congr_fun fun n ↦ ?_
    simp [f, Equiv.subLeft_apply, sub_eq_add_neg, add_comm]
  have hstar' : HasSum (fun n : ℤ ↦ f (-n - 1))
      (star (UpperHalfPlane.I.jacobiOddTheta (star z))) :=
    hstar.congr_fun hterm
  exact hstar'.unique hreidx

private lemma deriv_jacobiOddTheta_I_zero_conj :
    star (deriv UpperHalfPlane.I.jacobiOddTheta 0) = deriv UpperHalfPlane.I.jacobiOddTheta 0 := by
  have hderiv : HasDerivAt UpperHalfPlane.I.jacobiOddTheta
      (deriv UpperHalfPlane.I.jacobiOddTheta 0) 0 :=
    (UpperHalfPlane.differentiable_jacobiOddTheta UpperHalfPlane.I 0).hasDerivAt
  have hlim : Filter.Tendsto
      (fun t : ℝ ↦ ((t : ℂ))⁻¹ * (UpperHalfPlane.I.jacobiOddTheta t -
        UpperHalfPlane.I.jacobiOddTheta 0))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (𝓝 (deriv UpperHalfPlane.I.jacobiOddTheta 0)) := by
    have hreal : Filter.Tendsto (Complex.ofReal : ℝ → ℂ)
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using Complex.ofReal_inj.ne.mpr ht
    have h := hderiv.tendsto_slope_zero.comp hreal
    refine h.congr fun t ↦ ?_
    simp [smul_eq_mul, UpperHalfPlane.jacobiOddTheta_zero]
  have hreal_val : ∀ t : ℝ,
      star (UpperHalfPlane.I.jacobiOddTheta (t : ℂ)) =
        UpperHalfPlane.I.jacobiOddTheta (t : ℂ) := fun t ↦ by
    simpa [star_def, Complex.conj_ofReal] using jacobiOddTheta_I_conj (t : ℂ)
  have hstar_lim : Filter.Tendsto
      (fun t : ℝ ↦ star (((t : ℂ))⁻¹ * (UpperHalfPlane.I.jacobiOddTheta t -
        UpperHalfPlane.I.jacobiOddTheta 0)))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (𝓝 (star (deriv UpperHalfPlane.I.jacobiOddTheta 0))) :=
    (Complex.continuous_conj.continuousAt.tendsto.comp hlim)
  have hstar_eq : Filter.Tendsto
      (fun t : ℝ ↦ ((t : ℂ))⁻¹ * (UpperHalfPlane.I.jacobiOddTheta t -
        UpperHalfPlane.I.jacobiOddTheta 0))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (𝓝 (star (deriv UpperHalfPlane.I.jacobiOddTheta 0))) := by
    refine hstar_lim.congr fun t ↦ ?_
    simp only [star_mul, UpperHalfPlane.jacobiOddTheta_zero, sub_zero, star_inv₀, star_def,
      Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) (UpperHalfPlane.I.jacobiOddTheta ↑t) =
        star (UpperHalfPlane.I.jacobiOddTheta ↑t) from rfl, hreal_val t, mul_comm]
  exact (tendsto_nhds_unique hstar_eq hlim)

/-- Conjugation symmetry of the lemniscatic Weierstrass $\sigma$-function:
$\overline{\sigma_{\mathrm{lemniscatic}}(\overline{z})} = \sigma_{\mathrm{lemniscatic}}(z)$. -/
theorem lemniscatic_weierstrassSigma_conj (z : ℂ) :
    star (PeriodPair.lemniscatic.weierstrassSigma (star z)) =
      PeriodPair.lemniscatic.weierstrassSigma z := by
  have hσ_eq : PeriodPair.lemniscatic.weierstrassSigma =
      UpperHalfPlane.I.periodPair.weierstrassSigma :=
    PeriodPair.weierstrassSigma_eq_of_lattice_eq PeriodPair.lemniscatic_lattice_eq_periodPair_I
  have hformula : ∀ w : ℂ, UpperHalfPlane.I.periodPair.weierstrassSigma w =
      cexp ((π : ℂ) / 2 * w ^ 2) *
        (UpperHalfPlane.I.jacobiOddTheta w / deriv UpperHalfPlane.I.jacobiOddTheta 0) := by
    intro w
    rw [UpperHalfPlane.weierstrassSigma_periodPair_eq UpperHalfPlane.I w,
      EisensteinSeries.G2_I, UpperHalfPlane.deriv_jacobiOddTheta_zero]
    ring
  rw [hσ_eq, hformula (star z), hformula z]
  simp only [star_mul, star_div₀, star_def, ← Complex.exp_conj]
  rw [show (starRingEnd ℂ) (UpperHalfPlane.I.jacobiOddTheta ((starRingEnd ℂ) z)) =
      star (UpperHalfPlane.I.jacobiOddTheta (star z)) from rfl,
    show (starRingEnd ℂ) (deriv UpperHalfPlane.I.jacobiOddTheta 0) =
      star (deriv UpperHalfPlane.I.jacobiOddTheta 0) from rfl,
    deriv_jacobiOddTheta_I_zero_conj, jacobiOddTheta_I_conj]
  have hexp : (starRingEnd ℂ) ((π : ℂ) / 2 * (starRingEnd ℂ) z ^ 2) = (π : ℂ) / 2 * z ^ 2 := by
    simp only [map_mul, map_div₀, Complex.conj_ofReal, map_ofNat, map_pow, Complex.conj_conj]
  rw [hexp, mul_comm]

private lemma lemniscatic_norm_ckpLeftFactor_eq_one {p : ℝ} {r : ℝ}
    (hp : (p : ℂ) ∉ PeriodPair.lemniscatic.lattice)
    (hr : ((r : ℂ) * Complex.I) ∉ PeriodPair.lemniscatic.lattice)
    (hpr : ((p : ℂ) + (r : ℂ) * Complex.I) ∉ PeriodPair.lemniscatic.lattice)
    (hpnr : ((p : ℂ) - (r : ℂ) * Complex.I) ∉ PeriodPair.lemniscatic.lattice) :
    ‖ckpLeftFactor PeriodPair.lemniscatic (p : ℂ) ((r : ℂ) * Complex.I)‖ = 1 := by
  set L := PeriodPair.lemniscatic
  set κ : ℂ := (r : ℂ) * Complex.I
  have hκ_star : star κ = -κ := by
    simp [κ, Complex.conj_ofReal, Complex.conj_I]
  have hp_star : star (p : ℂ) = (p : ℂ) := by
    simp [Complex.conj_ofReal]
  have hstar_Phi : star (lamePhi L (p : ℂ) κ) = lamePhi L (p : ℂ) (-κ) := by
    simp only [lamePhi_def, star_div₀, star_mul]
    have h1 : star (L.weierstrassSigma ((p : ℂ) + κ)) = L.weierstrassSigma ((p : ℂ) + -κ) := by
      have harg : star ((p : ℂ) + -κ) = (p : ℂ) + κ := by
        rw [star_add, hp_star, star_neg, hκ_star, neg_neg]
      rw [← harg]
      exact lemniscatic_weierstrassSigma_conj ((p : ℂ) + -κ)
    have h2 : star (L.weierstrassSigma (p : ℂ)) = L.weierstrassSigma (p : ℂ) := by
      simpa [hp_star] using lemniscatic_weierstrassSigma_conj (p : ℂ)
    have h3 : star (L.weierstrassSigma κ) = L.weierstrassSigma (-κ) := by
      have h := lemniscatic_weierstrassSigma_conj (-κ)
      simpa [hκ_star] using h
    rw [h1, h2, h3, mul_comm (L.weierstrassSigma (-κ))]
  have hκ_notMem : κ ∉ L.lattice := hr
  have hnκ_notMem : -κ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hr
  have hPhi_ne : lamePhi L (p : ℂ) (-κ) ≠ 0 := by
    apply lamePhi_ne_zero L hp hnκ_notMem
    simpa [sub_eq_add_neg] using hpnr
  have hPhi_pos_ne : lamePhi L (p : ℂ) κ ≠ 0 := lamePhi_ne_zero L hp hκ_notMem hpr
  have hstar_L :
      star (ckpLeftFactor L (p : ℂ) κ) * ckpLeftFactor L (p : ℂ) κ = 1 := by
    rw [ckpLeftFactor_def, star_div₀, hstar_Phi]
    have hstar_neg : star (lamePhi L (p : ℂ) (-κ)) = lamePhi L (p : ℂ) κ := by
      have h := congrArg star hstar_Phi
      simpa [star_star] using h.symm
    rw [hstar_neg]
    field_simp [hPhi_ne, hPhi_pos_ne]
  have hnsq : ‖ckpLeftFactor L (p : ℂ) κ‖ ^ 2 = 1 := by
    have hnorm : (‖ckpLeftFactor L (p : ℂ) κ‖ ^ 2 : ℂ) =
        star (ckpLeftFactor L (p : ℂ) κ) * ckpLeftFactor L (p : ℂ) κ := by
      rw [mul_comm, star_def, Complex.mul_conj']
    rw [hstar_L] at hnorm
    exact_mod_cast hnorm
  nlinarith [norm_nonneg (ckpLeftFactor L (p : ℂ) κ)]

private lemma lemniscatic_lamePhi_add_int_norm (z κ : ℂ) (k : ℤ) (hκ_re : κ.re = 0) :
    ‖lamePhi PeriodPair.lemniscatic (z + (k : ℂ)) κ‖ = ‖lamePhi PeriodPair.lemniscatic z κ‖ := by
  have hσ_eq : PeriodPair.lemniscatic.weierstrassSigma =
      UpperHalfPlane.I.periodPair.weierstrassSigma :=
    PeriodPair.weierstrassSigma_eq_of_lattice_eq PeriodPair.lemniscatic_lattice_eq_periodPair_I
  have hshift : ∀ w : ℂ,
      PeriodPair.lemniscatic.weierstrassSigma (w + (k : ℂ)) =
        (-1 : ℂ) ^ k * cexp ((π : ℂ) * (k : ℂ) * (w + (k : ℂ) / 2)) *
          PeriodPair.lemniscatic.weierstrassSigma w := by
    intro w
    rw [hσ_eq]
    have h := UpperHalfPlane.I.periodPair.weierstrassSigma_add_int_mul_add_int_mul w 0 k
    have hη := UpperHalfPlane.quasiPeriod_I_one_and_coe.1
    have hω₂ : UpperHalfPlane.I.periodPair.ω₂ = 1 := UpperHalfPlane.periodPair_ω₂ UpperHalfPlane.I
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at h
    have hη' : UpperHalfPlane.I.periodPair.quasiPeriod
        ⟨UpperHalfPlane.I.periodPair.ω₂, UpperHalfPlane.I.periodPair.ω₂_mem_lattice⟩ = π := by
      have hsub : (⟨UpperHalfPlane.I.periodPair.ω₂, UpperHalfPlane.I.periodPair.ω₂_mem_lattice⟩ :
          UpperHalfPlane.I.periodPair.lattice) =
          ⟨1, UpperHalfPlane.I.one_mem_lattice_periodPair⟩ := Subtype.ext hω₂
      rw [hsub, hη]
    rw [hη'] at h
    simp only [hω₂, mul_one] at h
    rw [h, mul_comm (k : ℂ) (π : ℂ)]
  simp only [lamePhi_def]
  rw [show z + (k : ℂ) + κ = (z + κ) + (k : ℂ) by ring, hshift (z + κ), hshift z]
  by_cases hσ0 : PeriodPair.lemniscatic.weierstrassSigma z = 0
  · simp [hσ0]
  by_cases hσk : PeriodPair.lemniscatic.weierstrassSigma κ = 0
  · simp [hσk]
  have hexp_ne : cexp ((π : ℂ) * (k : ℂ) * (z + (k : ℂ) / 2)) ≠ 0 := Complex.exp_ne_zero _
  have hm1_ne : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  have hratio : ((-1 : ℂ) ^ k * cexp ((π : ℂ) * (k : ℂ) * (z + κ + (k : ℂ) / 2)) *
        PeriodPair.lemniscatic.weierstrassSigma (z + κ)) /
      ((-1 : ℂ) ^ k * cexp ((π : ℂ) * (k : ℂ) * (z + (k : ℂ) / 2)) *
        PeriodPair.lemniscatic.weierstrassSigma z *
        PeriodPair.lemniscatic.weierstrassSigma κ) =
      cexp ((π : ℂ) * (k : ℂ) * κ) *
        (PeriodPair.lemniscatic.weierstrassSigma (z + κ) /
          (PeriodPair.lemniscatic.weierstrassSigma z *
            PeriodPair.lemniscatic.weierstrassSigma κ)) := by
    have hexp_split : cexp ((π : ℂ) * (k : ℂ) * (z + κ + (k : ℂ) / 2)) =
        cexp ((π : ℂ) * (k : ℂ) * κ) * cexp ((π : ℂ) * (k : ℂ) * (z + (k : ℂ) / 2)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp_split]
    field_simp [hm1_ne, hexp_ne, hσ0, hσk]
  rw [hratio, norm_mul, Complex.norm_exp]
  have hre_zero : ((π : ℂ) * (k : ℂ) * κ).re = 0 := by
    have : ((π : ℂ) * (k : ℂ) * κ) = (((Real.pi * (k : ℝ) : ℝ) : ℂ) * κ) := by push_cast; ring
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hκ_re]
    simp
  rw [hre_zero, Real.exp_zero, one_mul]

private lemma exists_bound_lemniscatic_lamePhi_strip (κ : ℂ)
    (hκ : κ ∉ PeriodPair.lemniscatic.lattice) (hκ_re : κ.re = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ‖lamePhi PeriodPair.lemniscatic ((t : ℂ) + Complex.I / 3) κ‖ ≤ M := by
  let S : Set ℂ := (fun t : ℝ ↦ (t : ℂ) + Complex.I / 3) '' Set.Icc (-1 : ℝ) (1 : ℝ)
  have hS_compact : IsCompact S :=
    isCompact_Icc.image (Complex.continuous_ofReal.add continuous_const)
  have hS_ne : S.Nonempty := ⟨Complex.I / 3, ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩⟩
  have hcont : ContinuousOn (fun w : ℂ ↦ ‖lamePhi PeriodPair.lemniscatic w κ‖) S := by
    refine ContinuousOn.norm ?_
    intro w hw
    rcases hw with ⟨t, _, rfl⟩
    have hw_notMem : (t : ℂ) + Complex.I / 3 ∉ PeriodPair.lemniscatic.lattice := by
      have h := lemniscatic_notMem_of_im_div t (1 / 3 : ℝ) (fun k hk ↦ by
        have hk' : (3 : ℝ) * (k : ℝ) = 1 := by linarith
        have hk'_int : (3 : ℤ) * k = 1 := by exact_mod_cast hk'
        omega)
      rw [show (t : ℂ) + Complex.I / 3 = (t : ℂ) + ((1 / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact h
    have ha1 : AnalyticAt ℂ (fun u ↦ PeriodPair.lemniscatic.weierstrassSigma (u + κ))
        ((t : ℂ) + Complex.I / 3) :=
      (PeriodPair.lemniscatic.analyticAt_weierstrassSigma _).comp
        (analyticAt_id.add analyticAt_const)
    have ha2 : AnalyticAt ℂ PeriodPair.lemniscatic.weierstrassSigma ((t : ℂ) + Complex.I / 3) :=
      PeriodPair.lemniscatic.analyticAt_weierstrassSigma _
    have hne : PeriodPair.lemniscatic.weierstrassSigma ((t : ℂ) + Complex.I / 3) *
        PeriodPair.lemniscatic.weierstrassSigma κ ≠ 0 :=
      mul_ne_zero
        (mt (PeriodPair.lemniscatic.weierstrassSigma_eq_zero_iff _).mp hw_notMem)
        (mt (PeriodPair.lemniscatic.weierstrassSigma_eq_zero_iff _).mp hκ)
    exact (ha1.continuousAt.div (ha2.continuousAt.mul continuousAt_const) hne).continuousWithinAt
  obtain ⟨w0, hw0, hmax⟩ := hS_compact.exists_isMaxOn hS_ne hcont
  refine ⟨‖lamePhi PeriodPair.lemniscatic w0 κ‖, norm_nonneg _, fun t ↦ ?_⟩
  let k : ℤ := -round t
  have hk_bound : |t + (k : ℝ)| ≤ 1 / 2 := by
    dsimp [k]
    rw [Int.cast_neg, ← sub_eq_add_neg]
    exact abs_sub_round t
  have hw_mem : ((t + (k : ℝ) : ℝ) : ℂ) + Complex.I / 3 ∈ S :=
    ⟨t + (k : ℝ), ⟨by linarith [(abs_le.mp hk_bound).1],
      by linarith [(abs_le.mp hk_bound).2]⟩, rfl⟩
  have hle := hmax hw_mem
  have heq : ‖lamePhi PeriodPair.lemniscatic ((t : ℂ) + Complex.I / 3) κ‖ =
      ‖lamePhi PeriodPair.lemniscatic (((t + (k : ℝ) : ℝ) : ℂ) + Complex.I / 3) κ‖ := by
    have := lemniscatic_lamePhi_add_int_norm ((t : ℂ) + Complex.I / 3) κ k hκ_re
    rw [← this]
    congr 2
    push_cast
    ring
  rw [heq]
  exact hle

private lemma lemniscatic_rat_notMem (q : ℚ) (hq : q.den ≠ 1) :
    (q : ℂ) ∉ PeriodPair.lemniscatic.lattice := by
  have h := (PeriodPair.lemniscatic.mul_ω₁_add_mul_ω₂_mem_lattice (α := q) (β := 0)).not.mpr
    (by simp [hq])
  simpa [PeriodPair.lemniscatic_ω₁] using h

private lemma lemniscatic_rat_cast_notMem (z : ℂ) (q : ℚ) (hq : q.den ≠ 1) (hz : z = (q : ℂ)) :
    z ∉ PeriodPair.lemniscatic.lattice := by
  rw [hz]
  exact lemniscatic_rat_notMem q hq

private lemma lemniscatic_imag_rat_notMem (q : ℚ) (hq : q.den ≠ 1) :
    ((q : ℂ) * Complex.I) ∉ PeriodPair.lemniscatic.lattice := by
  have h := (PeriodPair.lemniscatic_I_mul_mem_lattice (q : ℂ)).not.mp
    (lemniscatic_rat_notMem q hq)
  simpa [mul_comm] using h

private lemma lemniscatic_imag_rat_cast_notMem (z : ℂ) (q : ℚ) (hq : q.den ≠ 1)
    (hz : z = (q : ℂ) * Complex.I) :
    z ∉ PeriodPair.lemniscatic.lattice := by
  rw [hz]
  exact lemniscatic_imag_rat_notMem q hq

private lemma lemniscatic_mix_rat_notMem (qx qy : ℚ) (hqy : qy.den ≠ 1) :
    ((qx : ℂ) + (qy : ℂ) * Complex.I) ∉ PeriodPair.lemniscatic.lattice :=
  lemniscatic_notMem_of_im_div qx qy (fun k hk ↦ by
    have : qy = k := by exact_mod_cast hk
    simp [this] at hqy)

private lemma lemniscatic_mix_rat_cast_notMem (z : ℂ) (qx qy : ℚ) (hqy : qy.den ≠ 1)
    (hz : z = (qx : ℂ) + (qy : ℂ) * Complex.I) :
    z ∉ PeriodPair.lemniscatic.lattice := by
  rw [hz]
  exact lemniscatic_mix_rat_notMem qx qy hqy

private lemma lemniscatic_real_add_third_I_notMem (x : ℝ) :
    ((x : ℂ) + Complex.I / 3) ∉ PeriodPair.lemniscatic.lattice := by
  have h := lemniscatic_notMem_of_im_div x (1 / 3) (fun k hk ↦ by
    have h1 : (3 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (3 : ℝ) * (k : ℝ) = 1)
    omega)
  rwa [show ((x : ℂ) + ((1 / 3 : ℝ) : ℂ) * Complex.I) = (x : ℂ) + Complex.I / 3 by
    push_cast; ring] at h

private lemma lemniscatic_real_add_eight_fifteen_I_notMem (x : ℝ) :
    ((x : ℂ) + Complex.I * (8 / 15)) ∉ PeriodPair.lemniscatic.lattice := by
  have h := lemniscatic_notMem_of_im_div x (8 / 15) (fun k hk ↦ by
    have h1 : (15 : ℤ) * k = 8 := by exact_mod_cast (by linarith : (15 : ℝ) * (k : ℝ) = 8)
    omega)
  rwa [show ((x : ℂ) + ((8 / 15 : ℝ) : ℂ) * Complex.I) = (x : ℂ) + Complex.I * (8 / 15) by
    push_cast; ring] at h

private lemma lemniscatic_ckpParam_eq (n m l : ℤ) :
    ckpParam (Complex.I / 3) (1 / 8) (1 / 4) (3 / 8) n m l =
      (((-(2 * n : ℝ) * (1 / 8) - (2 * m : ℝ) * (1 / 4) - (2 * l : ℝ) * (3 / 8)) : ℝ) : ℂ) +
        Complex.I / 3 := by
  rw [ckpParam_def]
  push_cast
  ring

private lemma lemniscatic_kappa0_notMem :
    (Complex.I / 5) ∉ PeriodPair.lemniscatic.lattice :=
  lemniscatic_imag_rat_cast_notMem _ (1 / 5) (by norm_num) (by push_cast; ring)

private lemma lemniscatic_two_kappa0_notMem :
    (2 * (Complex.I / 5)) ∉ PeriodPair.lemniscatic.lattice :=
  lemniscatic_imag_rat_cast_notMem _ (2 / 5) (by norm_num) (by push_cast; ring)

private lemma lemniscatic_kappa0_sub_delta_notMem :
    (Complex.I / 5 - 1 / 8 : ℂ) ∉ PeriodPair.lemniscatic.lattice :=
  lemniscatic_mix_rat_cast_notMem _ (-1 / 8) (1 / 5) (by norm_num) (by push_cast; ring)

private lemma lemniscatic_oneSoliton_cauchy_norm_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n m l : ℤ,
      ‖solitonPWF PeriodPair.lemniscatic (1 / 8) (1 / 4) (3 / 8) (Complex.I / 5) 1 n m l ^ 2 *
        lamePhi PeriodPair.lemniscatic
          (ckpParam (Complex.I / 3) (1 / 8) (1 / 4) (3 / 8) n m l) (2 * (Complex.I / 5))‖ ≤ M := by
  let L := PeriodPair.lemniscatic
  let δ : ℂ := 1 / 8
  let ε : ℂ := 1 / 4
  let ν : ℂ := 3 / 8
  let κ0 : ℂ := Complex.I / 5
  have hδ : δ ∉ L.lattice := lemniscatic_rat_cast_notMem _ (1 / 8) (by norm_num) (by norm_num [δ])
  have hε : ε ∉ L.lattice := lemniscatic_rat_cast_notMem _ (1 / 4) (by norm_num) (by norm_num [ε])
  have hν : ν ∉ L.lattice := lemniscatic_rat_cast_notMem _ (3 / 8) (by norm_num) (by norm_num [ν])
  have hκ : κ0 ∉ L.lattice := lemniscatic_kappa0_notMem
  have h2κ : 2 * κ0 ∉ L.lattice := lemniscatic_two_kappa0_notMem
  have hκδ : κ0 - δ ∉ L.lattice := lemniscatic_kappa0_sub_delta_notMem
  have hκnδ : κ0 + δ ∉ L.lattice :=
    lemniscatic_mix_rat_cast_notMem _ (1 / 8) (1 / 5) (by norm_num)
      (by dsimp [κ0, δ]; push_cast; ring)
  have hκε : κ0 - ε ∉ L.lattice :=
    lemniscatic_mix_rat_cast_notMem _ (-1 / 4) (1 / 5) (by norm_num)
      (by dsimp [κ0, ε]; push_cast; ring)
  have hκnε : κ0 + ε ∉ L.lattice :=
    lemniscatic_mix_rat_cast_notMem _ (1 / 4) (1 / 5) (by norm_num)
      (by dsimp [κ0, ε]; push_cast; ring)
  have hκν : κ0 - ν ∉ L.lattice :=
    lemniscatic_mix_rat_cast_notMem _ (-3 / 8) (1 / 5) (by norm_num)
      (by dsimp [κ0, ν]; push_cast; ring)
  have hκnν : κ0 + ν ∉ L.lattice :=
    lemniscatic_mix_rat_cast_notMem _ (3 / 8) (1 / 5) (by norm_num)
      (by dsimp [κ0, ν]; push_cast; ring)
  have hκ_imag : ((1 / 5 : ℝ) : ℂ) * Complex.I = κ0 := by dsimp [κ0]; push_cast; ring
  have hL_δ : ‖ckpLeftFactor L δ κ0‖ = 1 := by
    have hδ_real : ((1 / 8 : ℝ) : ℂ) = δ := by norm_num [δ]
    rw [← hδ_real, ← hκ_imag]
    refine lemniscatic_norm_ckpLeftFactor_eq_one (p := 1 / 8) (r := 1 / 5) ?_ ?_ ?_ ?_
    · rw [hδ_real]; exact hδ
    · rw [hκ_imag]; exact hκ
    · rw [hδ_real, hκ_imag, add_comm]; exact hκnδ
    · rw [hδ_real, hκ_imag]
      intro hz
      apply hκδ
      rw [← L.lattice.neg_mem_iff, show -(κ0 - δ) = δ - κ0 by ring]
      exact hz
  have hL_ε : ‖ckpLeftFactor L ε κ0‖ = 1 := by
    have hε_real : ((1 / 4 : ℝ) : ℂ) = ε := by norm_num [ε]
    rw [← hε_real, ← hκ_imag]
    refine lemniscatic_norm_ckpLeftFactor_eq_one (p := 1 / 4) (r := 1 / 5) ?_ ?_ ?_ ?_
    · rw [hε_real]; exact hε
    · rw [hκ_imag]; exact hκ
    · rw [hε_real, hκ_imag, add_comm]; exact hκnε
    · rw [hε_real, hκ_imag]
      intro hz
      apply hκε
      rw [← L.lattice.neg_mem_iff, show -(κ0 - ε) = ε - κ0 by ring]
      exact hz
  have hL_ν : ‖ckpLeftFactor L ν κ0‖ = 1 := by
    have hν_real : ((3 / 8 : ℝ) : ℂ) = ν := by norm_num [ν]
    rw [← hν_real, ← hκ_imag]
    refine lemniscatic_norm_ckpLeftFactor_eq_one (p := 3 / 8) (r := 1 / 5) ?_ ?_ ?_ ?_
    · rw [hν_real]; exact hν
    · rw [hκ_imag]; exact hκ
    · rw [hν_real, hκ_imag, add_comm]; exact hκnν
    · rw [hν_real, hκ_imag]
      intro hz
      apply hκν
      rw [← L.lattice.neg_mem_iff, show -(κ0 - ν) = ν - κ0 by ring]
      exact hz
  have hPWF_norm : ∀ n m l : ℤ, ‖solitonPWF L δ ε ν κ0 1 n m l‖ = 1 := fun n m l ↦ by
    rw [solitonPWF_def]
    simp [norm_zpow, hL_δ, hL_ε, hL_ν]
  have h2κ_re : (2 * κ0).re = 0 := by simp [κ0]
  obtain ⟨M, hM_nonneg, hM_bound⟩ := exists_bound_lemniscatic_lamePhi_strip (2 * κ0) h2κ h2κ_re
  refine ⟨M, hM_nonneg, fun n m l ↦ ?_⟩
  rw [norm_mul, norm_pow, hPWF_norm, one_pow, one_mul, lemniscatic_ckpParam_eq]
  exact hM_bound _

/-- Parameterized small-coupling elliptic $1$-soliton family on `PeriodPair.lemniscatic`
with $\xi_0 = i / 3$, $\delta = 1 / 8$, $\varepsilon = 1 / 4$, $\nu = 3 / 8$, $\kappa = i / 5$,
$\rho_0 = 1$: there exists $a_0 > 0$ such that for all $a \in \mathbb{C}$ with
$0 < \|a\| < a_0$, `solitonF` and `solitonGaugeF` solve `\eqref{eq:CKP-tau-f}` and
`\eqref{eq:CKP}` with `IsUnit (1 + A * M).det` everywhere on $\mathbb{Z}^3$. -/
theorem oneSoliton_lemniscatic_small_a :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℂ, 0 < ‖a‖ → ‖a‖ < a₀ →
      let L := PeriodPair.lemniscatic
      let ξ₀ : ℂ := Complex.I / 3
      let δ : ℂ := 1 / 8
      let ε : ℂ := 1 / 4
      let ν : ℂ := 3 / 8
      let κ : Fin 1 → ℂ := fun _ ↦ Complex.I / 5
      let ρ₀ : Fin 1 → ℂ := fun _ ↦ 1
      let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ a
      IsEllipticLatticeCKP L δ ε ν (solitonF L ξ₀ δ ε ν κ ρ₀ A) ∧
      IsLatticeCKP (solitonGaugeF L ξ₀ δ ε ν κ ρ₀ A) ∧
      (∀ n m l : ℤ,
        IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det) := by
  let L := PeriodPair.lemniscatic
  let ξ₀ : ℂ := Complex.I / 3
  let δ : ℂ := 1 / 8
  let ε : ℂ := 1 / 4
  let ν : ℂ := 3 / 8
  let κ0 : ℂ := Complex.I / 5
  have hδ : δ ∉ L.lattice := lemniscatic_rat_cast_notMem _ (1 / 8) (by norm_num) (by norm_num [δ])
  have hε : ε ∉ L.lattice := lemniscatic_rat_cast_notMem _ (1 / 4) (by norm_num) (by norm_num [ε])
  have hν : ν ∉ L.lattice := lemniscatic_rat_cast_notMem _ (3 / 8) (by norm_num) (by norm_num [ν])
  have h2δ : 2 * δ ∉ L.lattice :=
    lemniscatic_rat_cast_notMem _ (1 / 4) (by norm_num) (by norm_num [δ])
  have h2ε : 2 * ε ∉ L.lattice :=
    lemniscatic_rat_cast_notMem _ (1 / 2) (by norm_num) (by norm_num [ε])
  have h2ν : 2 * ν ∉ L.lattice :=
    lemniscatic_rat_cast_notMem _ (3 / 4) (by norm_num) (by norm_num [ν])
  have hεδ : ε + δ ∉ L.lattice :=
    lemniscatic_rat_cast_notMem _ (3 / 8) (by norm_num) (by norm_num [ε, δ])
  have hενδ : ε - δ ∉ L.lattice :=
    lemniscatic_rat_cast_notMem _ (1 / 8) (by norm_num) (by norm_num [ε, δ])
  have hνδ : ν + δ ∉ L.lattice :=
    lemniscatic_rat_cast_notMem _ (1 / 2) (by norm_num) (by norm_num [ν, δ])
  have hνnδ : ν - δ ∉ L.lattice :=
    lemniscatic_rat_cast_notMem _ (1 / 4) (by norm_num) (by norm_num [ν, δ])
  have hεν : ε + ν ∉ L.lattice :=
    lemniscatic_rat_cast_notMem _ (5 / 8) (by norm_num) (by norm_num [ε, ν])
  have hνε : ν - ε ∉ L.lattice :=
    lemniscatic_rat_cast_notMem _ (1 / 8) (by norm_num) (by norm_num [ε, ν])
  have hξ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l ∉ L.lattice := fun n m l ↦ by
    change ckpParam (Complex.I / 3) (1 / 8) (1 / 4) (3 / 8) n m l ∉ PeriodPair.lemniscatic.lattice
    rw [lemniscatic_ckpParam_eq]
    exact lemniscatic_real_add_third_I_notMem _
  have hξ_shift : ∀ (q : ℚ) (n m l : ℤ), ckpParam ξ₀ δ ε ν n m l + (q : ℂ) ∉ L.lattice := by
    intro q n m l
    change ckpParam (Complex.I / 3) (1 / 8) (1 / 4) (3 / 8) n m l + (q : ℂ) ∉
      PeriodPair.lemniscatic.lattice
    rw [lemniscatic_ckpParam_eq]
    have h := lemniscatic_real_add_third_I_notMem (-(2 * n : ℝ) * (1 / 8) - (2 * m : ℝ) * (1 / 4) -
      (2 * l : ℝ) * (3 / 8) + (q : ℝ))
    rwa [show (((-(2 * n : ℝ) * (1 / 8) - (2 * m : ℝ) * (1 / 4) -
        (2 * l : ℝ) * (3 / 8) + (q : ℝ)) : ℝ) : ℂ) + Complex.I / 3 =
      (((-(2 * n : ℝ) * (1 / 8) - (2 * m : ℝ) * (1 / 4) -
        (2 * l : ℝ) * (3 / 8) : ℝ) : ℂ) + Complex.I / 3 + (q : ℂ)) by push_cast; ring] at h
  have hξδ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l - δ = ckpParam ξ₀ δ ε ν n m l + ((-1 / 8 : ℚ) : ℂ) by
      dsimp [δ]; push_cast; ring]
    exact hξ_shift (-1 / 8) n m l
  have hξε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ε ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l - ε = ckpParam ξ₀ δ ε ν n m l + ((-1 / 4 : ℚ) : ℂ) by
      dsimp [ε]; push_cast; ring]
    exact hξ_shift (-1 / 4) n m l
  have hξν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ν ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l - ν = ckpParam ξ₀ δ ε ν n m l + ((-3 / 8 : ℚ) : ℂ) by
      dsimp [ν]; push_cast; ring]
    exact hξ_shift (-3 / 8) n m l
  have hξδε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ε ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l - δ + ε = ckpParam ξ₀ δ ε ν n m l + ((1 / 8 : ℚ) : ℂ) by
      dsimp [δ, ε]; push_cast; ring]
    exact hξ_shift (1 / 8) n m l
  have hξδν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ν ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l - δ + ν = ckpParam ξ₀ δ ε ν n m l + ((1 / 4 : ℚ) : ℂ) by
      dsimp [δ, ν]; push_cast; ring]
    exact hξ_shift (1 / 4) n m l
  have hξεν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε + ν ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l + ε + ν = ckpParam ξ₀ δ ε ν n m l + ((5 / 8 : ℚ) : ℂ) by
      dsimp [ε, ν]; push_cast; ring]
    exact hξ_shift (5 / 8) n m l
  have hξpε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l + ε = ckpParam ξ₀ δ ε ν n m l + ((1 / 4 : ℚ) : ℂ) by
      dsimp [ε]; push_cast; ring]
    exact hξ_shift (1 / 4) n m l
  have hξpν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ν ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l + ν = ckpParam ξ₀ δ ε ν n m l + ((3 / 8 : ℚ) : ℂ) by
      dsimp [ν]; push_cast; ring]
    exact hξ_shift (3 / 8) n m l
  have hξεν_sub : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ε + ν ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l - ε + ν = ckpParam ξ₀ δ ε ν n m l + ((1 / 8 : ℚ) : ℂ) by
      dsimp [ε, ν]; push_cast; ring]
    exact hξ_shift (1 / 8) n m l
  have hκ : κ0 ∉ L.lattice := lemniscatic_kappa0_notMem
  have h2κ : 2 * κ0 ∉ L.lattice := lemniscatic_two_kappa0_notMem
  have hκδ : κ0 - δ ∉ L.lattice := lemniscatic_kappa0_sub_delta_notMem
  have hκnδ : κ0 + δ ∉ L.lattice :=
    lemniscatic_mix_rat_cast_notMem _ (1 / 8) (1 / 5) (by norm_num)
      (by dsimp [κ0, δ]; push_cast; ring)
  have hκε : κ0 - ε ∉ L.lattice :=
    lemniscatic_mix_rat_cast_notMem _ (-1 / 4) (1 / 5) (by norm_num)
      (by dsimp [κ0, ε]; push_cast; ring)
  have hκnε : κ0 + ε ∉ L.lattice :=
    lemniscatic_mix_rat_cast_notMem _ (1 / 4) (1 / 5) (by norm_num)
      (by dsimp [κ0, ε]; push_cast; ring)
  have hκν : κ0 - ν ∉ L.lattice :=
    lemniscatic_mix_rat_cast_notMem _ (-3 / 8) (1 / 5) (by norm_num)
      (by dsimp [κ0, ν]; push_cast; ring)
  have hκnν : κ0 + ν ∉ L.lattice :=
    lemniscatic_mix_rat_cast_notMem _ (3 / 8) (1 / 5) (by norm_num)
      (by dsimp [κ0, ν]; push_cast; ring)
  have hξκ_shift : ∀ (q : ℚ) (n m l : ℤ),
      ckpParam ξ₀ δ ε ν n m l + (q : ℂ) + κ0 ∉ L.lattice := by
    intro q n m l
    change ckpParam (Complex.I / 3) (1 / 8) (1 / 4) (3 / 8) n m l + (q : ℂ) + κ0 ∉
      PeriodPair.lemniscatic.lattice
    rw [lemniscatic_ckpParam_eq]
    have h := lemniscatic_real_add_eight_fifteen_I_notMem (-(2 * n : ℝ) * (1 / 8) -
      (2 * m : ℝ) * (1 / 4) - (2 * l : ℝ) * (3 / 8) + (q : ℝ))
    rwa [show (((-(2 * n : ℝ) * (1 / 8) - (2 * m : ℝ) * (1 / 4) -
        (2 * l : ℝ) * (3 / 8) + (q : ℝ)) : ℝ) : ℂ) + Complex.I * (8 / 15) =
      (((-(2 * n : ℝ) * (1 / 8) - (2 * m : ℝ) * (1 / 4) -
        (2 * l : ℝ) * (3 / 8) : ℝ) : ℂ) + Complex.I / 3 + (q : ℂ) + κ0) by
      dsimp [κ0]; push_cast; ring] at h
  have hξκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + κ0 ∉ L.lattice := fun n m l ↦ by
    simpa using hξκ_shift 0 n m l
  have hξδκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + κ0 ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l - δ + κ0 = ckpParam ξ₀ δ ε ν n m l + ((-1 / 8 : ℚ) : ℂ) + κ0
      by dsimp [δ]; push_cast; ring]
    exact hξκ_shift (-1 / 8) n m l
  have hξεκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ε + κ0 ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l - ε + κ0 = ckpParam ξ₀ δ ε ν n m l + ((-1 / 4 : ℚ) : ℂ) + κ0
      by dsimp [ε]; push_cast; ring]
    exact hξκ_shift (-1 / 4) n m l
  have hξνκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ν + κ0 ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l - ν + κ0 = ckpParam ξ₀ δ ε ν n m l + ((-3 / 8 : ℚ) : ℂ) + κ0
      by dsimp [ν]; push_cast; ring]
    exact hξκ_shift (-3 / 8) n m l
  have hξpεκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε + κ0 ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l + ε + κ0 = ckpParam ξ₀ δ ε ν n m l + ((1 / 4 : ℚ) : ℂ) + κ0
      by dsimp [ε]; push_cast; ring]
    exact hξκ_shift (1 / 4) n m l
  have hξpνκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ν + κ0 ∉ L.lattice := fun n m l ↦ by
    rw [show ckpParam ξ₀ δ ε ν n m l + ν + κ0 = ckpParam ξ₀ δ ε ν n m l + ((3 / 8 : ℚ) : ℂ) + κ0
      by dsimp [ν]; push_cast; ring]
    exact hξκ_shift (3 / 8) n m l
  obtain ⟨M, hM_nonneg, hM_bound⟩ := lemniscatic_oneSoliton_cauchy_norm_bound
  refine ⟨1 / (M + 1), by positivity, fun a _ ha_lt ↦ ?_⟩
  have hdet : ∀ n m l : ℤ,
      IsUnit (1 + a * (solitonPWF L δ ε ν κ0 1 n m l ^ 2 *
        lamePhi L (ckpParam ξ₀ δ ε ν n m l) (2 * κ0))) := by
    intro n m l
    refine IsUnit.mk0 _ ?_
    have hnorm_lt : ‖a * (solitonPWF L δ ε ν κ0 1 n m l ^ 2 *
        lamePhi L (ckpParam ξ₀ δ ε ν n m l) (2 * κ0))‖ < 1 := by
      have hm := hM_bound n m l
      calc ‖a * (solitonPWF L δ ε ν κ0 1 n m l ^ 2 *
            lamePhi L (ckpParam ξ₀ δ ε ν n m l) (2 * κ0))‖
          = ‖a‖ * ‖solitonPWF L δ ε ν κ0 1 n m l ^ 2 *
            lamePhi L (ckpParam ξ₀ δ ε ν n m l) (2 * κ0)‖ := norm_mul _ _
        _ ≤ ‖a‖ * M := mul_le_mul_of_nonneg_left hm (norm_nonneg _)
        _ < (1 / (M + 1)) * (M + 1) := by
            have h1 : ‖a‖ * M ≤ ‖a‖ * (M + 1) := by nlinarith [norm_nonneg a]
            have h2 : ‖a‖ * (M + 1) < (1 / (M + 1)) * (M + 1) :=
              mul_lt_mul_of_pos_right ha_lt (by positivity)
            linarith
        _ = 1 := by field_simp
    intro heq
    have hnorm1 : ‖a * (solitonPWF L δ ε ν κ0 1 n m l ^ 2 *
        lamePhi L (ckpParam ξ₀ δ ε ν n m l) (2 * κ0))‖ = 1 := by
      have : a * (solitonPWF L δ ε ν κ0 1 n m l ^ 2 *
          lamePhi L (ckpParam ξ₀ δ ε ν n m l) (2 * κ0)) = -1 := by
        linear_combination heq
      rw [this, norm_neg, norm_one]
    linarith
  have hdet_mat : ∀ n m l : ℤ,
      IsUnit (1 + (Matrix.of fun _ _ : Fin 1 ↦ a) *
        solitonCauchyMatrix L ξ₀ δ ε ν (fun _ ↦ κ0) (fun _ ↦ 1) n m l).det := by
    intro n m l
    have heq : (1 + (Matrix.of fun _ _ : Fin 1 ↦ a) *
        solitonCauchyMatrix L ξ₀ δ ε ν (fun _ ↦ κ0) (fun _ ↦ 1) n m l).det =
        1 + a * (solitonPWF L δ ε ν κ0 1 n m l ^ 2 *
          lamePhi L (ckpParam ξ₀ δ ε ν n m l) (2 * κ0)) := by
      simp only [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        Fin.sum_univ_one, Matrix.of_apply, solitonCauchyMatrix_def, show κ0 + κ0 = 2 * κ0 by ring]
      ring
    rw [heq]
    exact hdet n m l
  exact ⟨isEllipticLatticeCKP_oneSoliton L ξ₀ δ ε ν κ0 1 a
      hδ hε hν h2δ h2ε h2ν hεδ hενδ hνδ hνnδ hεν hνε
      hξ hξδ hξε hξν hξδε hξδν hξεν hξpε hξpν hξεν_sub
      hκ hκδ hκnδ hκε hκnε hκν hκnν h2κ
      hξκ hξδκ hξεκ hξνκ hξpεκ hξpνκ hdet,
    isLatticeCKP_oneSoliton_gauge L ξ₀ δ ε ν κ0 1 a
      hδ hε hν h2δ h2ε h2ν hεδ hενδ hνδ hνnδ hεν hνε
      hξ hξδ hξε hξν hξδε hξδν hξεν hξpε hξpν hξεν_sub
      hκ hκδ hκnδ hκε hκnε hκν hκnν h2κ
      hξκ hξδκ hξεκ hξνκ hξpεκ hξpνκ hdet,
    hdet_mat⟩

/-- Non-degenerate elliptic $1$-soliton witness on `PeriodPair.lemniscatic` ($\omega_1 = 1$,
$\omega_2 = i$), with parameters $\xi_0 = i / 3$, $\delta = 1 / 8$, $\varepsilon = 1 / 4$,
$\nu = 3 / 8$, $\kappa = i / 5$, $\rho_0 = 1$, and an explicit positive rational coupling constant
$a > 0$ guaranteeing `IsUnit (1 + A * M).det` and universal nonvanishing of $f_{n,m,l}$ alongside
non-constancy $\tau_{0,0,0} \neq \tau_{1,0,0}$. -/
theorem oneSoliton_lemniscatic_witness :
    ∃ (a : ℝ), 0 < a ∧
      let L := PeriodPair.lemniscatic
      let ξ₀ : ℂ := Complex.I / 3
      let δ : ℂ := 1 / 8
      let ε : ℂ := 1 / 4
      let ν : ℂ := 3 / 8
      let κ : Fin 1 → ℂ := fun _ ↦ Complex.I / 5
      let ρ₀ : Fin 1 → ℂ := fun _ ↦ 1
      let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (a : ℂ)
      let f := solitonF L ξ₀ δ ε ν κ ρ₀ A
      let F := solitonGaugeF L ξ₀ δ ε ν κ ρ₀ A
      let tau := solitonTau L ξ₀ δ ε ν κ ρ₀ A
      IsEllipticLatticeCKP L δ ε ν f ∧
      IsLatticeCKP F ∧
      (∀ n m l : ℤ, f n m l ≠ 0) ∧
      tau 0 0 0 ≠ tau 1 0 0 := by
  let L := PeriodPair.lemniscatic
  let ξ₀ : ℂ := Complex.I / 3
  let δ : ℂ := 1 / 8
  let ε : ℂ := 1 / 4
  let ν : ℂ := 3 / 8
  let κ0 : ℂ := Complex.I / 5
  obtain ⟨a₀, ha₀_pos, hsmall⟩ := oneSoliton_lemniscatic_small_a
  let a : ℝ := a₀ / 2
  have ha_pos : 0 < a := by positivity
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have ha_norm_pos : 0 < ‖(a : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    exact ha_pos
  have ha_norm_lt : ‖(a : ℂ)‖ < a₀ := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    dsimp [a]
    linarith
  obtain ⟨hsol, hgauge, hdet_mat⟩ := hsmall (a : ℂ) ha_norm_pos ha_norm_lt
  have hδ : δ ∉ L.lattice := lemniscatic_rat_cast_notMem _ (1 / 8) (by norm_num) (by norm_num [δ])
  have h2δ : 2 * δ ∉ L.lattice :=
    lemniscatic_rat_cast_notMem _ (1 / 4) (by norm_num) (by norm_num [δ])
  have hξ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l ∉ L.lattice := fun n m l ↦ by
    change ckpParam (Complex.I / 3) (1 / 8) (1 / 4) (3 / 8) n m l ∉ PeriodPair.lemniscatic.lattice
    rw [lemniscatic_ckpParam_eq]
    exact lemniscatic_real_add_third_I_notMem _
  have hξδκ : ckpParam ξ₀ δ ε ν 0 0 0 - δ + κ0 ∉ L.lattice := by
    change ckpParam (Complex.I / 3) (1 / 8) (1 / 4) (3 / 8) 0 0 0 - δ + κ0 ∉
      PeriodPair.lemniscatic.lattice
    rw [lemniscatic_ckpParam_eq]
    have h := lemniscatic_real_add_eight_fifteen_I_notMem (-(2 * (0 : ℤ) : ℝ) * (1 / 8) -
      (2 * (0 : ℤ) : ℝ) * (1 / 4) - (2 * (0 : ℤ) : ℝ) * (3 / 8) + ((-1 / 8 : ℚ) : ℝ))
    rwa [show (((-(2 * (0 : ℤ) : ℝ) * (1 / 8) - (2 * (0 : ℤ) : ℝ) * (1 / 4) -
        (2 * (0 : ℤ) : ℝ) * (3 / 8) + ((-1 / 8 : ℚ) : ℝ)) : ℝ) : ℂ) +
        Complex.I * (8 / 15) =
      (((-(2 * (0 : ℤ) : ℝ) * (1 / 8) - (2 * (0 : ℤ) : ℝ) * (1 / 4) -
        (2 * (0 : ℤ) : ℝ) * (3 / 8) : ℝ) : ℂ) + Complex.I / 3 - δ + κ0) by
      dsimp [δ, κ0]; push_cast; ring] at h
  have hκ : κ0 ∉ L.lattice := lemniscatic_kappa0_notMem
  have h2κ : 2 * κ0 ∉ L.lattice := lemniscatic_two_kappa0_notMem
  have hκδ : κ0 - δ ∉ L.lattice := lemniscatic_kappa0_sub_delta_notMem
  have hf_ne : ∀ n m l : ℤ,
      solitonF L ξ₀ δ ε ν (fun _ : Fin 1 ↦ κ0) (fun _ : Fin 1 ↦ 1)
        (Matrix.of fun _ _ : Fin 1 ↦ (a : ℂ)) n m l ≠ 0 := by
    intro n m l
    rw [solitonF_def]
    exact mul_ne_zero (mt (L.weierstrassSigma_eq_zero_iff _).mp (hξ n m l)) (hdet_mat n m l).ne_zero
  have htau_nonconst :
      solitonTau L ξ₀ δ ε ν (fun _ : Fin 1 ↦ κ0) (fun _ ↦ 1)
        (Matrix.of fun _ _ : Fin 1 ↦ (a : ℂ)) 0 0 0 ≠
      solitonTau L ξ₀ δ ε ν (fun _ : Fin 1 ↦ κ0) (fun _ ↦ 1)
        (Matrix.of fun _ _ : Fin 1 ↦ (a : ℂ)) 1 0 0 := by
    have hτ_eval : ∀ n m l : ℤ,
        solitonTau L ξ₀ δ ε ν (fun _ : Fin 1 ↦ κ0) (fun _ ↦ 1)
          (Matrix.of fun _ _ : Fin 1 ↦ (a : ℂ)) n m l =
          1 + (a : ℂ) * (solitonPWF L δ ε ν κ0 1 n m l ^ 2 *
            lamePhi L (ckpParam ξ₀ δ ε ν n m l) (2 * κ0)) := by
      intro n m l
      simp only [solitonTau_def, Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, solitonCauchyMatrix_def,
        show κ0 + κ0 = 2 * κ0 by ring]
      ring
    rw [hτ_eval 0 0 0, hτ_eval 1 0 0]
    intro heq
    have hprod_eq :
        solitonPWF L δ ε ν κ0 1 0 0 0 ^ 2 * lamePhi L (ckpParam ξ₀ δ ε ν 0 0 0) (2 * κ0) =
          solitonPWF L δ ε ν κ0 1 1 0 0 ^ 2 * lamePhi L (ckpParam ξ₀ δ ε ν 1 0 0) (2 * κ0) := by
      apply mul_left_cancel₀ ha_ne
      linear_combination heq
    have hσ0 : L.weierstrassSigma ξ₀ ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (by simpa [ckpParam_def] using hξ 0 0 0)
    have hσ1 : L.weierstrassSigma (ξ₀ - 2 * δ) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (by simpa [ckpParam_def] using hξ 1 0 0)
    have hσ2κ : L.weierstrassSigma (2 * κ0) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp h2κ
    have hσ2δ : L.weierstrassSigma (2 * δ) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp h2δ
    have hσ_mid : L.weierstrassSigma (ξ₀ - δ + κ0) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (by simpa [ckpParam_def] using hξδκ)
    have hσ_δnκ : L.weierstrassSigma (δ - κ0) ≠ 0 := by
      intro hz
      apply hκδ
      rw [← L.lattice.neg_mem_iff, show -(κ0 - δ) = δ - κ0 by ring]
      exact (L.weierstrassSigma_eq_zero_iff _).mp hz
    have hσ_δ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
    have hσ_κ : L.weierstrassSigma κ0 ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ
    have hpwf0 : solitonPWF L δ ε ν κ0 1 0 0 0 = 1 := by simp [solitonPWF_def]
    have hpwf1 : solitonPWF L δ ε ν κ0 1 1 0 0 = ckpLeftFactor L δ κ0 := by
      simp [solitonPWF_def]
    have hckp0 : ckpParam ξ₀ δ ε ν 0 0 0 = ξ₀ := by simp [ckpParam_def]
    have hckp1 : ckpParam ξ₀ δ ε ν 1 0 0 = ξ₀ - 2 * δ := by simp [ckpParam_def]
    rw [hpwf0, hpwf1, hckp0, hckp1, one_pow, one_mul] at hprod_eq
    have hL_eq : ckpLeftFactor L δ κ0 =
        -(L.weierstrassSigma (δ + κ0) / L.weierstrassSigma (δ - κ0)) := by
      rw [ckpLeftFactor_def, lamePhi_def, lamePhi_def, show δ + -κ0 = δ - κ0 by ring,
        L.weierstrassSigma_neg]
      field_simp [hσ_δ, hσ_κ, hσ_δnκ]
    have hexpand :
        L.weierstrassSigma (ξ₀ + 2 * κ0) / (L.weierstrassSigma ξ₀ * L.weierstrassSigma (2 * κ0)) =
          (L.weierstrassSigma (δ + κ0) / L.weierstrassSigma (δ - κ0)) ^ 2 *
            (L.weierstrassSigma (ξ₀ - 2 * δ + 2 * κ0) /
              (L.weierstrassSigma (ξ₀ - 2 * δ) * L.weierstrassSigma (2 * κ0))) := by
      rw [hL_eq, lamePhi_def, lamePhi_def] at hprod_eq
      convert hprod_eq using 1
      ring
    have hcross : L.weierstrassSigma (ξ₀ + 2 * κ0) * L.weierstrassSigma (ξ₀ - 2 * δ) *
          L.weierstrassSigma (δ - κ0) ^ 2 -
        L.weierstrassSigma (ξ₀ - 2 * δ + 2 * κ0) * L.weierstrassSigma ξ₀ *
          L.weierstrassSigma (δ + κ0) ^ 2 = 0 := by
      field_simp [hσ0, hσ1, hσ2κ, hσ_δnκ] at hexpand
      linear_combination hexpand
    have hrie := L.weierstrassSigma_riemann_addition (ξ₀ - δ + κ0) (δ + κ0) (κ0 - δ) 0
    have hrie' :
        L.weierstrassSigma (ξ₀ + 2 * κ0) * L.weierstrassSigma (ξ₀ - 2 * δ) *
            L.weierstrassSigma (δ - κ0) ^ 2 -
          L.weierstrassSigma (ξ₀ - 2 * δ + 2 * κ0) * L.weierstrassSigma ξ₀ *
            L.weierstrassSigma (δ + κ0) ^ 2 +
          L.weierstrassSigma (ξ₀ - δ + κ0) ^ 2 * L.weierstrassSigma (2 * κ0) *
            L.weierstrassSigma (2 * δ) = 0 := by
      rw [show (ξ₀ - δ + κ0) + (δ + κ0) = ξ₀ + 2 * κ0 by ring,
        show (ξ₀ - δ + κ0) - (δ + κ0) = ξ₀ - 2 * δ by ring,
        show (κ0 - δ) + 0 = -(δ - κ0) by ring,
        show (κ0 - δ) - 0 = -(δ - κ0) by ring,
        show (ξ₀ - δ + κ0) + (κ0 - δ) = ξ₀ - 2 * δ + 2 * κ0 by ring,
        show (ξ₀ - δ + κ0) - (κ0 - δ) = ξ₀ by ring,
        show (δ + κ0) + 0 = δ + κ0 by ring,
        show (δ + κ0) - 0 = δ + κ0 by ring,
        show (ξ₀ - δ + κ0) + 0 = ξ₀ - δ + κ0 by ring,
        show (ξ₀ - δ + κ0) - 0 = ξ₀ - δ + κ0 by ring,
        show (δ + κ0) + (κ0 - δ) = 2 * κ0 by ring,
        show (δ + κ0) - (κ0 - δ) = 2 * δ by ring,
        L.weierstrassSigma_neg] at hrie
      linear_combination hrie
    have hzero : L.weierstrassSigma (ξ₀ - δ + κ0) ^ 2 * L.weierstrassSigma (2 * κ0) *
        L.weierstrassSigma (2 * δ) = 0 := by
      linear_combination hrie' - hcross
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hσ_mid) hσ2κ) hσ2δ hzero
  exact ⟨a, ha_pos, hsol, hgauge, hf_ne, htau_nonconst⟩

end Papers.arxiv_2511_18300

end
