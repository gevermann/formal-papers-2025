module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wan, Heng Zhang, "Observable sets
   for Schrödinger equations on combinatorial graphs", arXiv:2511.10358,
   https://arxiv.org/abs/2511.10358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2511_10358.Defs
public import Papers.arxiv_2511_10358.LatticesAndDensity

import PaperLib.Analysis.Fourier.DuffinSchaeffer
import PaperLib.Analysis.Semigroups.MillerHautus
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Logvinenko–Sereda Proof of the Half-Thickness Criterion (`arXiv:2511.10358`)

Formalizes the Fourier/Logvinenko–Sereda analysis of Zhiqiang Wan and Heng Zhang (*Observable sets
for Schrödinger equations on combinatorial graphs*, `arXiv:2511.10358`) under standard Lean axioms,
proving unconditionally that every `(1 / 2)`-thick subset `E ⊂ ℤ` is observable at some (and every)
positive time for the free discrete Schrödinger equation on `ℤ`:
`lpToCircleL2`, `lpToCircleL2_def`, `fourierCoeff_lpToCircleL2`, `lpToCircleL2_eq_iff`,
`lpToCircleL2_graphLaplacianCLM`, `discrete_logvinenko_sereda`, `multiplier_cover_addCircle`,
`half_lt_lowerBeurlingDensity_of_isThickZ_half`, `halfThickZ_observable_free_schrodinger`, and
`halfThickZ_observableAtAnyTime_free_schrodinger`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Real

namespace Papers.arxiv_2511_10358

scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Isometric Fourier transform on `ℤ` and Laplacian multiplier -/

section FourierOnZ

/-- Isometric Fourier transform `ℓ²(ℤ, ℂ) ≃ₗᵢ[ℂ] L²(AddCircle (2π), haarAddCircle)`. -/
@[expose] def lpToCircleL2 :
    lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  fourierBasis.repr.symm

theorem lpToCircleL2_def : lpToCircleL2 = fourierBasis.repr.symm := rfl

theorem fourierCoeff_lpToCircleL2 (f : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    fourierCoeff (lpToCircleL2 f : AddCircle (2 * Real.pi) → ℂ) n = f n := by
  rw [← fourierBasis_repr]; exact congr_fun (congrArg (fun g : lp (fun _ : ℤ ↦ ℂ) 2 ↦ (g : ℤ → ℂ))
    (fourierBasis.repr.apply_symm_apply f)) n

theorem lpToCircleL2_eq_iff (f : lp (fun _ : ℤ ↦ ℂ) 2)
    (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) :
    lpToCircleL2 f = u ↔ ∀ n : ℤ, f n = fourierCoeff (u : AddCircle (2 * Real.pi) → ℂ) n := by
  refine ⟨fun h n ↦ h ▸ (fourierCoeff_lpToCircleL2 f n).symm, fun h ↦ ?_⟩
  exact lpToCircleL2.symm.injective (by ext n; simpa [lpToCircleL2, fourierBasis_repr] using h n)

private lemma fourier_two_pi_coe (n : ℤ) (t : ℝ) :
    fourier (T := 2 * Real.pi) n (t : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) := by
  rw [fourier_coe_apply]; congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

private lemma fourier_one_coe_re (x : ℝ) :
    (fourier (T := 2 * Real.pi) 1 (x : AddCircle (2 * Real.pi))).re = Real.cos x := by
  rw [fourier_two_pi_coe, show Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) = (x : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

private lemma two_cos_out_eq_fourier (θ : AddCircle (2 * Real.pi)) :
    ((2 * Real.cos (Quotient.out (s := QuotientAddGroup.leftRel _) θ) - 2 : ℝ) : ℂ) =
      fourier (T := 2 * Real.pi) 1 θ + fourier (T := 2 * Real.pi) (-1) θ - 2 := by
  let r : ℝ := Quotient.out (s := QuotientAddGroup.leftRel _) θ
  have hre : (fourier (T := 2 * Real.pi) 1 θ).re = Real.cos r := by
    conv_lhs => rw [← Quotient.out_eq (s := QuotientAddGroup.leftRel _) θ]
    exact fourier_one_coe_re r
  rw [fourier_neg, Complex.add_conj, hre]; push_cast; ring

private lemma memLp_mult_cos_sub_two (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) :
    MemLp (fun θ : AddCircle (2 * Real.pi) ↦
      ((2 * Real.cos (Quotient.out (s := QuotientAddGroup.leftRel _) θ) - 2 : ℝ) : ℂ) * u θ)
      2 AddCircle.haarAddCircle := by
  let m : AddCircle (2 * Real.pi) → ℂ :=
    fun θ ↦ fourier (T := 2 * Real.pi) 1 θ + fourier (T := 2 * Real.pi) (-1) θ - 2
  rw [show (fun θ : AddCircle (2 * Real.pi) ↦
      ((2 * Real.cos (Quotient.out (s := QuotientAddGroup.leftRel _) θ) - 2 : ℝ) : ℂ) * u θ) =
      fun θ ↦ m θ * u θ from funext fun θ ↦ by rw [two_cos_out_eq_fourier]]
  have hm_cont : Continuous m := ((fourier (T := 2 * Real.pi) 1).continuous.add
    (fourier (T := 2 * Real.pi) (-1)).continuous).sub continuous_const
  refine ((Lp.memLp u).norm.const_mul 4).mono'
    (hm_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) (.of_forall fun θ ↦ ?_)
  have h1 : ‖fourier (T := 2 * Real.pi) 1 θ‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have h2 : ‖fourier (T := 2 * Real.pi) (-1) θ‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have hm_le : ‖m θ‖ ≤ 4 := (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans_eq
    (by rw [h1, h2]; norm_num))
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)

private lemma fourierCoeff_two_cos_sub_two
    (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) (n : ℤ) :
    fourierCoeff (fun θ : AddCircle (2 * Real.pi) ↦
      ((2 * Real.cos (Quotient.out (s := QuotientAddGroup.leftRel _) θ) - 2 : ℝ) : ℂ) * u θ) n =
      fourierCoeff (u : AddCircle (2 * Real.pi) → ℂ) (n + 1) +
        fourierCoeff (u : AddCircle (2 * Real.pi) → ℂ) (n - 1) -
        2 * fourierCoeff (u : AddCircle (2 * Real.pi) → ℂ) n := by
  have hu_int := (Lp.memLp u).integrable one_le_two
  have hint (k : ℤ) : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      fourier (T := 2 * Real.pi) (-k) θ * u θ) AddCircle.haarAddCircle := by
    simpa [smul_eq_mul] using hu_int.fourier_smul (-k)
  have hint_add : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      fourier (T := 2 * Real.pi) (-(n - 1)) θ * u θ +
        fourier (T := 2 * Real.pi) (-(n + 1)) θ * u θ) AddCircle.haarAddCircle :=
    (hint (n - 1)).add (hint (n + 1))
  have heq_int : (fun θ : AddCircle (2 * Real.pi) ↦ fourier (T := 2 * Real.pi) (-n) θ •
        (((2 * Real.cos (Quotient.out (s := QuotientAddGroup.leftRel _) θ) - 2 : ℝ) : ℂ) *
          u θ)) = fun θ ↦ (fourier (T := 2 * Real.pi) (-(n - 1)) θ * u θ +
      fourier (T := 2 * Real.pi) (-(n + 1)) θ * u θ) - 2 * (fourier (T := 2 * Real.pi) (-n) θ *
      u θ) := by
    ext θ; rw [two_cos_out_eq_fourier, smul_eq_mul]
    have hm1 : fourier (T := 2 * Real.pi) (-n) θ * fourier (T := 2 * Real.pi) 1 θ =
        fourier (T := 2 * Real.pi) (-(n - 1)) θ := by
      rw [← fourier_add, show (-n : ℤ) + 1 = -(n - 1) by ring]
    have hm2 : fourier (T := 2 * Real.pi) (-n) θ * fourier (T := 2 * Real.pi) (-1) θ =
        fourier (T := 2 * Real.pi) (-(n + 1)) θ := by
      rw [← fourier_add, show (-n : ℤ) + (-1) = -(n + 1) by ring]
    linear_combination (u θ) * hm1 + (u θ) * hm2
  rw [fourierCoeff, heq_int, integral_sub hint_add ((hint n).const_mul 2),
    integral_add (hint (n - 1)) (hint (n + 1)), integral_const_mul]
  simp only [fourierCoeff, smul_eq_mul]; ring

/-- Fourier multiplier representation of the 1D discrete Laplacian `Δ_disc` on `ℤ`:
`lpToCircleL2 (Δ_disc f) θ = (2 cos θ - 2) (lpToCircleL2 f) θ` a.e. -/
theorem lpToCircleL2_graphLaplacianCLM (f : lp (fun _ : ℤ ↦ ℂ) 2) :
    (lpToCircleL2 (graphLaplacianCLM lattice1Graph boundedDegree_lattice1Graph f) :
      AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun θ ↦ ((2 * Real.cos (Quotient.out (s := QuotientAddGroup.leftRel _) θ) - 2 : ℝ) : ℂ) *
        lpToCircleL2 f θ := by
  let hmem := memLp_mult_cos_sub_two (lpToCircleL2 f)
  suffices heq : lpToCircleL2 (graphLaplacianCLM lattice1Graph boundedDegree_lattice1Graph f) =
      hmem.toLp by rw [heq]; exact hmem.coeFn_toLp
  rw [lpToCircleL2_eq_iff]; intro n
  rw [fourierCoeff_congr_ae hmem.coeFn_toLp, fourierCoeff_two_cos_sub_two,
    fourierCoeff_lpToCircleL2, fourierCoeff_lpToCircleL2, fourierCoeff_lpToCircleL2,
    graphLaplacianCLM_apply, graphLaplacianFun_lattice1Graph]

end FourierOnZ

/-! ### 2. Discrete Logvinenko–Sereda inequality -/

section DiscreteLS

private lemma exists_uniform_block_sequence {E : Set ℤ} {σ : ℝ} (hσ0 : 0 < σ)
    (hd : σ < lowerBeurlingDensity E) :
    ∃ (M Q : ℕ) (n : ℤ → ℤ),
      0 < M ∧ 0 < Q ∧ σ * (M : ℝ) < (Q : ℝ) ∧ StrictMono n ∧ (∀ j : ℤ, n j ∈ E) ∧
      ∀ j : ℤ, |(n j : ℝ) - (j : ℝ) * ((M : ℝ) / (Q : ℝ))| ≤ (M : ℝ) := by
  classical
  obtain ⟨σ', hσ_lt, R₀, _, hbd⟩ := lt_lowerBeurlingDensity_iff.mp hd
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * R₀ + 1); obtain ⟨N₂, hN₂⟩ := exists_nat_gt (σ' / (σ' - σ))
  let M : ℕ := max 2 (max N₁ N₂); have hM2 : 2 ≤ M := le_max_left _ _
  let R : ℝ := ((M : ℝ) - 1) / 2
  have hR_ge : R₀ ≤ R := by
    have hN₁_le : (N₁ : ℝ) ≤ M := by exact_mod_cast (le_max_left N₁ N₂).trans (le_max_right 2 _)
    dsimp only [R]; linarith
  have hσM : σ * (M : ℝ) < σ' * ((M : ℝ) - 1) := by
    have h1 : σ' / (σ' - σ) < (M : ℝ) :=
      hN₂.trans_le (by exact_mod_cast (le_max_right N₁ N₂).trans (le_max_right 2 _))
    nlinarith [(div_lt_iff₀ (sub_pos.mpr hσ_lt)).mp h1]
  let Q : ℕ := Nat.ceil (σ' * ((M : ℝ) - 1))
  have hσM_lt_Q : σ * (M : ℝ) < (Q : ℝ) := hσM.trans_le (Nat.le_ceil _)
  have hQ_pos : 0 < Q := by exact_mod_cast (by positivity : (0 : ℝ) < σ * (M : ℝ)).trans hσM_lt_Q
  let B : ℤ → Finset ℤ := fun k ↦
    (Finset.Icc (k * (M : ℤ)) ((k + 1) * (M : ℤ) - 1)).filter (· ∈ E)
  have hB_card (k : ℤ) : Q ≤ (B k).card := by
    let x : ℝ := (k : ℝ) * (M : ℝ) + ((M : ℝ) - 1) / 2
    have h2R : 0 < 2 * R := by dsimp only [R]; linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM2]
    have hcnt_ge : σ' * ((M : ℝ) - 1) ≤ (beurlingCount E x R : ℝ) := by
      have h1 := (le_div_iff₀ h2R).mp (hbd R hR_ge x); dsimp only [R] at h1; linarith
    have hx1 : x - R = ((k * (M : ℤ) : ℤ) : ℝ) := by dsimp only [x, R]; push_cast; ring
    have hx2 : x + R = (((k + 1) * (M : ℤ) - 1 : ℤ) : ℝ) := by dsimp only [x, R]; push_cast; ring
    rw [← show beurlingCount E x R = (B k).card by
      rw [beurlingCount_eq_ncard, ← Set.ncard_coe_finset (B k)]; congr 1; ext z
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred, Set.mem_Icc,
        hx1, hx2, Int.cast_le]; exact and_comm]
    exact Nat.ceil_le.mpr hcnt_ge
  let b : ℤ → Fin Q → ℤ := fun k r ↦ (B k).orderEmbOfFin rfl (Fin.castLE (hB_card k) r)
  have hb_mem (k : ℤ) (r : Fin Q) : b k r ∈ B k :=
    (B k).orderEmbOfFin_mem rfl (Fin.castLE (hB_card k) r)
  have hb_mono (k : ℤ) : StrictMono (b k) := fun _ _ hp ↦ (B k).orderEmbOfFin rfl |>.strictMono hp
  have hQ0 : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
  let r : ℤ → Fin Q := fun j ↦ ⟨(j % (Q : ℤ)).toNat, by
    have := Int.emod_nonneg j hQ0.ne'; have := Int.emod_lt_of_pos j hQ0; omega⟩
  let n : ℤ → ℤ := fun j ↦ b (j / (Q : ℤ)) (r j)
  refine ⟨M, Q, n, by omega, hQ_pos, hσM_lt_Q, ?_,
    fun j ↦ (Finset.mem_filter.mp (hb_mem (j / (Q : ℤ)) (r j))).2, ?_⟩
  · intro j₁ j₂ hj
    have hdiv1 := Int.mul_ediv_add_emod j₁ Q; have hdiv2 := Int.mul_ediv_add_emod j₂ Q
    have hr1_0 := Int.emod_nonneg j₁ hQ0.ne'; have hr1_lt := Int.emod_lt_of_pos j₁ hQ0
    have hr2_0 := Int.emod_nonneg j₂ hQ0.ne'; have hr2_lt := Int.emod_lt_of_pos j₂ hQ0
    rcases lt_trichotomy (j₁ / (Q : ℤ)) (j₂ / (Q : ℤ)) with hk | hk | hk
    · have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hb_mem (j₁ / (Q : ℤ)) (r j₁))).1).2
      have hm2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hb_mem (j₂ / (Q : ℤ)) (r j₂))).1).1
      have : (j₁ / (Q : ℤ) + 1) * (M : ℤ) ≤ (j₂ / (Q : ℤ)) * (M : ℤ) := by nlinarith
      dsimp only [n]; omega
    · have : j₁ % (Q : ℤ) < j₂ % (Q : ℤ) := by nlinarith
      change b (j₁ / (Q : ℤ)) (r j₁) < b (j₂ / (Q : ℤ)) (r j₂)
      rw [hk]; exact hb_mono (j₂ / (Q : ℤ)) (Fin.mk_lt_mk.mpr (by omega))
    · exfalso; have : (Q : ℤ) ≤ (Q : ℤ) * (j₁ / (Q : ℤ) - j₂ / (Q : ℤ)) := by nlinarith
      linarith
  · intro j; let q : ℤ := j / (Q : ℤ)
    have hdiv := Int.mul_ediv_add_emod j Q
    have hr0 := Int.emod_nonneg j hQ0.ne'; have hrlt := Int.emod_lt_of_pos j hQ0
    have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp (hb_mem q (r j))).1
    have hn1 : (q : ℝ) * (M : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hIcc.1
    have hn2 : (n j : ℝ) ≤ ((q : ℝ) + 1) * (M : ℝ) := by
      exact_mod_cast (by change b q (r j) ≤ (q + 1) * (M : ℤ); omega : n j ≤ (q + 1) * (M : ℤ))
    have hQpos_r : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
    have hrem_0 : 0 ≤ ((j % (Q : ℤ) : ℤ) : ℝ) * ((M : ℝ) / (Q : ℝ)) :=
      mul_nonneg (by exact_mod_cast hr0) (by positivity)
    have hrem_bd : ((j % (Q : ℤ) : ℤ) : ℝ) * ((M : ℝ) / (Q : ℝ)) ≤ (M : ℝ) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hrlt.le :
        ((j % (Q : ℤ) : ℤ) : ℝ) ≤ (Q : ℝ)) (by positivity)).trans_eq (by field_simp [hQpos_r.ne'])
    rw [show (j : ℝ) * ((M : ℝ) / (Q : ℝ)) = (q : ℝ) * (M : ℝ) +
        ((j % (Q : ℤ) : ℤ) : ℝ) * ((M : ℝ) / (Q : ℝ)) by
      rw [show (j : ℝ) = (Q : ℝ) * (q : ℝ) + ((j % (Q : ℤ) : ℤ) : ℝ) from by
        exact_mod_cast hdiv.symm, add_mul]; congr 1; field_simp [hQpos_r.ne']]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma lp_norm_sq_circle_eq_integral
    (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) :
    ‖u‖ ^ 2 = ∫ θ : AddCircle (2 * Real.pi), ‖u θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (.of_forall fun θ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u θ))

private lemma integral_Ioc_pi_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : AddCircle (2 * Real.pi) → E) :
    ∫ θ in Set.Ioc (-Real.pi) Real.pi, F (θ : AddCircle (2 * Real.pi)) =
      (2 * Real.pi) • ∫ b : AddCircle (2 * Real.pi), F b ∂AddCircle.haarAddCircle := by
  have hpre := AddCircle.integral_preimage (2 * Real.pi) (-Real.pi) F
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hpre
  rw [hpre, AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
    ENNReal.toReal_ofReal Real.two_pi_pos.le]

private lemma shiftCircle_fourierCoeff (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)))
    (θ₀ : ℝ) :
    ∃ u_shift : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)),
      ((u_shift : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun θ ↦ u (θ + (θ₀ : AddCircle (2 * Real.pi)))) ∧
      ∀ m : ℤ, fourierCoeff (u_shift : AddCircle (2 * Real.pi) → ℂ) m =
        Complex.exp (Complex.I * (θ₀ : ℂ) * (m : ℂ)) *
          fourierCoeff (u : AddCircle (2 * Real.pi) → ℂ) m := by
  have hmem := (Lp.memLp u).comp_measurePreserving
    (measurePreserving_add_right AddCircle.haarAddCircle (θ₀ : AddCircle (2 * Real.pi)))
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, fun m ↦ ?_⟩
  rw [fourierCoeff_congr_ae hmem.coeFn_toLp, fourierCoeff, fourierCoeff]
  dsimp only [Function.comp_def]
  let F : AddCircle (2 * Real.pi) → ℂ :=
    fun θ ↦ fourier (T := 2 * Real.pi) (-m) (θ - (θ₀ : AddCircle (2 * Real.pi))) • u θ
  rw [show (∫ θ : AddCircle (2 * Real.pi),
        fourier (T := 2 * Real.pi) (-m) θ • u (θ + (θ₀ : AddCircle (2 * Real.pi)))
          ∂AddCircle.haarAddCircle) = ∫ θ : AddCircle (2 * Real.pi), F θ ∂AddCircle.haarAddCircle
      by simpa [F, add_sub_cancel_right] using
        integral_add_right_eq_self (μ := AddCircle.haarAddCircle) F (θ₀ : AddCircle (2 * Real.pi))]
  have hfac (θ : AddCircle (2 * Real.pi)) : F θ =
      Complex.exp (Complex.I * (θ₀ : ℂ) * (m : ℂ)) * (fourier (T := 2 * Real.pi) (-m) θ • u θ) := by
    dsimp only [F]; rw [sub_eq_add_neg, smul_eq_mul, smul_eq_mul]
    have hadd : fourier (T := 2 * Real.pi) (-m) (θ + -(θ₀ : AddCircle (2 * Real.pi))) =
        fourier (T := 2 * Real.pi) (-m) θ *
          fourier (T := 2 * Real.pi) (-m) ((-θ₀ : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [← AddCircle.coe_neg, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]; rfl
    have hexp : fourier (T := 2 * Real.pi) (-m) ((-θ₀ : ℝ) : AddCircle (2 * Real.pi)) =
        Complex.exp (Complex.I * (θ₀ : ℂ) * (m : ℂ)) := by
      rw [fourier_two_pi_coe]; congr 1; push_cast; ring
    rw [hadd, hexp]; ring
  simp_rw [hfac, integral_const_mul]

/-- **Discrete Logvinenko–Sereda inequality**:
if `0 < a < 2π` and `a / (2π) < d⁻(E)`, then there exists `C_LS > 0` depending only on `E` and `a`
such that every `f ∈ ℓ²(ℤ)` whose Fourier transform vanishes a.e. outside an interval of length
`a` on `AddCircle (2π)` satisfies `‖f‖^2 ≤ C_LS * ‖1_E f‖^2`. -/
theorem discrete_logvinenko_sereda (E : Set ℤ) (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 2 * Real.pi)
    (hd : a / (2 * Real.pi) < lowerBeurlingDensity E) :
    ∃ C_LS : ℝ, 0 < C_LS ∧ ∀ (θ₀ : ℝ) (f : lp (fun _ : ℤ ↦ ℂ) 2),
      (∀ᵐ θ : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle,
        θ ∉ (QuotientAddGroup.mk '' Set.Icc (θ₀ - a / 2) (θ₀ + a / 2)) →
          (lpToCircleL2 f : AddCircle (2 * Real.pi) → ℂ) θ = 0) →
      ‖f‖ ^ 2 ≤ C_LS * ‖obsProj E f‖ ^ 2 := by
  let σ : ℝ := a / (2 * Real.pi); have hσ0 : 0 < σ := div_pos ha₀ Real.two_pi_pos
  obtain ⟨M, Q, n, hM_pos, hQ_pos, hσM_lt_Q, hn_mono, hn_mem, hn_dev⟩ :=
    exists_uniform_block_sequence hσ0 hd
  let L : ℝ := σ * (M : ℝ); let ε : ℝ := σ * (M : ℝ) / (Q : ℝ)
  let x : ℤ → ℝ := fun j ↦ σ * (n j : ℝ)
  have hx_dens : Fourier.IsUniformDensitySeq σ L ε x := by
    rw [Fourier.isUniformDensitySeq_iff]
    refine ⟨fun j k hjk ↦ ?_, fun j ↦ ?_⟩
    · have habs : (1 : ℝ) ≤ |(n j : ℝ) - (n k : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (hn_mono.injective.ne hjk))
      dsimp only [x]; rw [← mul_sub, abs_mul, abs_of_pos hσ0]
      exact le_mul_of_one_le_right hσ0.le habs
    · dsimp only [x, L, ε]
      rw [show σ * (n j : ℝ) - (j : ℝ) * (σ * (M : ℝ) / (Q : ℝ)) =
        σ * ((n j : ℝ) - (j : ℝ) * ((M : ℝ) / (Q : ℝ))) by ring, abs_mul, abs_of_pos hσ0]
      exact mul_le_mul_of_nonneg_left (hn_dev j) hσ0.le
  obtain ⟨A, _, hA_pos, _, hframe⟩ := Fourier.exists_frame_bounds_duffinSchaeffer (L := L) hσ0
    (by positivity) (by positivity) ((div_lt_one (by exact_mod_cast hQ_pos)).mpr hσM_lt_Q)
  have hframe_x := (InnerProductSpace.isHilbertFrame_iff.mp (hframe x hx_dens)).2.2
  let C_LS : ℝ := (σ⁻¹ * (2 * Real.pi)) / A
  refine ⟨C_LS, by positivity, fun θ₀ f hsupp ↦ ?_⟩
  let gFun : ℤ → ℂ := fun m ↦ Complex.exp (Complex.I * (θ₀ : ℂ) * (m : ℂ)) * f m
  have hg_norm_pt (m : ℤ) : ‖gFun m‖ = ‖f m‖ := by
    dsimp only [gFun]; rw [norm_mul, Complex.norm_exp, show (Complex.I * (θ₀ : ℂ) * (m : ℂ)).re = 0
      by simp [Complex.mul_re], Real.exp_zero, one_mul]
  let g : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨gFun, Memℓp.mono' f.2 fun m ↦ (hg_norm_pt m).le⟩
  have hg_norm : ‖g‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum g, lp_norm_sq_eq_tsum f]
    exact tsum_congr fun m ↦ by change ‖gFun m‖ ^ 2 = ‖f m‖ ^ 2; rw [hg_norm_pt]
  obtain ⟨u_shift, hu_ae, hu_coeff⟩ := shiftCircle_fourierCoeff (lpToCircleL2 f) θ₀
  have hu_eq : lpToCircleL2 g = u_shift := by
    rw [lpToCircleL2_eq_iff]; intro m; rw [hu_coeff m, fourierCoeff_lpToCircleL2 f m]
  have hu_supp_zero : ∀ᵐ θ : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle,
      θ ∉ (QuotientAddGroup.mk '' Set.Icc (-a / 2) (a / 2)) →
        (lpToCircleL2 g : AddCircle (2 * Real.pi) → ℂ) θ = 0 := by
    have h1 := (measurePreserving_add_right AddCircle.haarAddCircle
      (θ₀ : AddCircle (2 * Real.pi))).quasiMeasurePreserving.tendsto_ae.eventually hsupp
    filter_upwards [h1, show (lpToCircleL2 g : AddCircle (2 * Real.pi) → ℂ) =ᵐ[
      AddCircle.haarAddCircle] fun θ ↦ (lpToCircleL2 f : AddCircle (2 * Real.pi) → ℂ)
        (θ + (θ₀ : AddCircle (2 * Real.pi))) from hu_eq ▸ hu_ae] with θ h1θ h2θ hnot
    rw [h2θ]; exact h1θ fun ⟨s, hs, hsq⟩ ↦ hnot ⟨s - θ₀, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      by change ((s - θ₀ : ℝ) : AddCircle (2 * Real.pi)) = θ
         rw [AddCircle.coe_sub, hsq, add_sub_cancel_right]⟩
  let v : AddCircle (2 * Real.pi) → ℂ := (lpToCircleL2 g : AddCircle (2 * Real.pi) → ℂ)
  have hmp_mk : MeasurePreserving ((↑) : ℝ → AddCircle (2 * Real.pi))
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) (volume : Measure (AddCircle (2 * Real.pi))) :=
    by simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  have hv_real_mem := (MeasureTheory.memLp_haarAddCircle_iff.mp
    (Lp.memLp (lpToCircleL2 g))).comp_measurePreserving hmp_mk
  have hv_real_int : Integrable (fun θ : ℝ ↦ v (θ : AddCircle (2 * Real.pi)))
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by simp⟩
    hv_real_mem.integrable one_le_two
  let w₀ := Set.indicator (Set.Ioc (-Real.pi) Real.pi) (fun θ ↦ v (θ : AddCircle (2 * Real.pi)))
  let w₁ := Set.indicator (Set.Icc (-a / 2) (a / 2)) (fun θ ↦ v (θ : AddCircle (2 * Real.pi)))
  have hsub_Ioc : Set.Icc (-a / 2) (a / 2) ⊆ Set.Ioc (-Real.pi) Real.pi := fun θ hθ ↦
    ⟨by linarith [hθ.1, ha₁], by linarith [hθ.2, ha₁]⟩
  have hw₀_ae : w₀ =ᵐ[volume] w₁ := by
    have hvol_ae : ∀ᵐ θ : AddCircle (2 * Real.pi) ∂(volume : Measure (AddCircle (2 * Real.pi))),
        θ ∉ (QuotientAddGroup.mk '' Set.Icc (-a / 2) (a / 2)) → v θ = 0 := by
      rw [ae_iff, AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, mul_eq_zero]
      exact Or.inr (ae_iff.mp hu_supp_zero)
    have hreal_ae := hmp_mk.quasiMeasurePreserving.tendsto_ae.eventually hvol_ae
    rw [ae_restrict_iff' measurableSet_Ioc] at hreal_ae
    filter_upwards [hreal_ae] with θ hθ
    by_cases hIoc : θ ∈ Set.Ioc (-Real.pi) Real.pi
    · by_cases hIcc : θ ∈ Set.Icc (-a / 2) (a / 2)
      · simp [w₀, w₁, hIoc, hIcc]
      · have hnot_img : (θ : AddCircle (2 * Real.pi)) ∉
            (QuotientAddGroup.mk '' Set.Icc (-a / 2) (a / 2)) := by
          rintro ⟨s, hs, hsq⟩
          have hIoc_eq : Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) =
              Set.Ioc (-Real.pi) Real.pi := by rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
          exact hIcc ((AddCircle.coe_eq_coe_iff_of_mem_Ioc (hIoc_eq ▸ hsub_Ioc hs)
            (hIoc_eq ▸ hIoc)).mp hsq ▸ hs)
        simp [w₀, w₁, hIoc, hIcc, hθ hIoc hnot_img]
    · simp [w₀, w₁, hIoc, show θ ∉ Set.Icc (-a / 2) (a / 2) from fun h ↦ hIoc (hsub_Ioc h)]
  have hw₁_int : Integrable w₁ volume :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr hv_real_int).congr hw₀_ae
  have hw₀_sq_int : Integrable (fun θ : ℝ ↦ ‖w₀ θ‖ ^ 2) volume := by
    rw [show (fun θ : ℝ ↦ ‖w₀ θ‖ ^ 2) = Set.indicator (Set.Ioc (-Real.pi) Real.pi)
        (fun θ ↦ ‖v (θ : AddCircle (2 * Real.pi))‖ ^ 2) from funext fun θ ↦ by
      by_cases h : θ ∈ Set.Ioc (-Real.pi) Real.pi <;> simp [w₀, h]]
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      ((memLp_two_iff_integrable_sq_norm hv_real_mem.aestronglyMeasurable).mp hv_real_mem)
  have hw₁_sq_int : Integrable (fun θ : ℝ ↦ ‖w₁ θ‖ ^ 2) volume :=
    hw₀_sq_int.congr (hw₀_ae.mono fun θ h ↦ by dsimp only; rw [h])
  let u₀ : ℝ → ℂ := fun s ↦ w₁ (σ * s)
  have hu₀_mem : MemLp u₀ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    (memLp_two_iff_integrable_sq_norm
      ((hw₁_int.comp_mul_left' hσ0.ne').aestronglyMeasurable.restrict)).mpr
      (hw₁_sq_int.comp_mul_left' hσ0.ne').integrableOn
  let uLp : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := hu₀_mem.toLp u₀
  have huLp_ae : (uLp : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] u₀ :=
    hu₀_mem.coeFn_toLp
  have hu₀_zero_outside (s : ℝ) (hs : s ∉ Set.Icc (-Real.pi) Real.pi) : u₀ s = 0 := by
    have hmem : σ * s ∈ Set.Icc (-a / 2) (a / 2) ↔ s ∈ Set.Icc (-Real.pi) Real.pi := by
      rw [Set.mem_Icc, Set.mem_Icc, show -a / 2 = σ * (-Real.pi) by dsimp only [σ]; field_simp
        [Real.two_pi_pos.ne'], show a / 2 = σ * Real.pi by dsimp only [σ]; field_simp
        [Real.two_pi_pos.ne'], mul_le_mul_iff_of_pos_left hσ0, mul_le_mul_iff_of_pos_left hσ0]
    simp [u₀, w₁, mt hmem.mp hs]
  have huLp_norm_sq : ‖uLp‖ ^ 2 = σ⁻¹ * (2 * Real.pi) * ‖f‖ ^ 2 := by
    have h1 : ‖uLp‖ ^ 2 = ∫ s : ℝ, ‖u₀ s‖ ^ 2 :=
      calc ‖uLp‖ ^ 2 = ∫ s in Set.Icc (-Real.pi) Real.pi, ‖u₀ s‖ ^ 2 := by
            rw [(inner_self_eq_norm_sq (𝕜 := ℂ) uLp).symm, L2.inner_def,
              ← integral_re (L2.integrable_inner uLp uLp)]
            exact integral_congr_ae (huLp_ae.mono fun s hs ↦ by
              dsimp only; rw [hs, inner_self_eq_norm_sq])
        _ = ∫ s : ℝ, ‖u₀ s‖ ^ 2 := setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
            rw [hu₀_zero_outside s hs, norm_zero, zero_pow two_ne_zero]
    have hsc := Measure.integral_comp_mul_left (fun θ : ℝ ↦ ‖w₁ θ‖ ^ 2) σ
    rw [abs_inv, abs_of_pos hσ0, smul_eq_mul] at hsc
    have hcongr : ∫ θ : ℝ, ‖w₁ θ‖ ^ 2 = ∫ θ : ℝ, ‖w₀ θ‖ ^ 2 :=
      integral_congr_ae (hw₀_ae.symm.mono fun θ h ↦ by dsimp only; rw [h])
    have hind : (fun θ : ℝ ↦ ‖w₀ θ‖ ^ 2) = Set.indicator (Set.Ioc (-Real.pi) Real.pi)
        (fun θ ↦ ‖v (θ : AddCircle (2 * Real.pi))‖ ^ 2) := funext fun θ ↦ by
      by_cases h : θ ∈ Set.Ioc (-Real.pi) Real.pi <;> simp [w₀, h]
    rw [h1, hsc, hcongr, hind, integral_indicator measurableSet_Ioc,
      integral_Ioc_pi_circle (fun b ↦ ‖v b‖ ^ 2), smul_eq_mul,
      ← lp_norm_sq_circle_eq_integral (lpToCircleL2 g), lpToCircleL2.norm_map, hg_norm]; ring
  have hinner_eq (j : ℤ) : ⟪Fourier.expIccPiLp (x j), uLp⟫_ℂ =
      ((σ⁻¹ * (2 * Real.pi) : ℝ) : ℂ) * g (n j) := by
    rw [Fourier.inner_expIccPiLp_eq_integral]
    have hae : (∫ s in Set.Icc (-Real.pi) Real.pi,
          Complex.exp (-Complex.I * (x j : ℂ) * (s : ℂ)) * uLp s) =
        ∫ s : ℝ, Complex.exp (-Complex.I * (n j : ℂ) * ((σ * s : ℝ) : ℂ)) * w₁ (σ * s) :=
      calc ∫ s in Set.Icc (-Real.pi) Real.pi,
              Complex.exp (-Complex.I * (x j : ℂ) * (s : ℂ)) * uLp s
          = ∫ s in Set.Icc (-Real.pi) Real.pi,
              Complex.exp (-Complex.I * (x j : ℂ) * (s : ℂ)) * u₀ s :=
            integral_congr_ae (huLp_ae.mono fun s hs ↦ by dsimp only; rw [hs])
        _ = ∫ s : ℝ, Complex.exp (-Complex.I * (x j : ℂ) * (s : ℂ)) * u₀ s :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
              rw [hu₀_zero_outside s hs, mul_zero]
        _ = ∫ s : ℝ, Complex.exp (-Complex.I * (n j : ℂ) * ((σ * s : ℝ) : ℂ)) * w₁ (σ * s) :=
            integral_congr_ae (.of_forall fun s ↦ by dsimp only [x, u₀]; congr 2; push_cast; ring)
    have hsc := Measure.integral_comp_mul_left
      (fun θ : ℝ ↦ Complex.exp (-Complex.I * (n j : ℂ) * (θ : ℂ)) * w₁ θ) σ
    rw [abs_inv, abs_of_pos hσ0, Complex.real_smul] at hsc
    have hcongr : ∫ θ : ℝ, Complex.exp (-Complex.I * (n j : ℂ) * (θ : ℂ)) * w₁ θ =
        ∫ θ : ℝ, Complex.exp (-Complex.I * (n j : ℂ) * (θ : ℂ)) * w₀ θ :=
      integral_congr_ae (hw₀_ae.symm.mono fun θ h ↦ by dsimp only; rw [h])
    have hind : (fun θ : ℝ ↦ Complex.exp (-Complex.I * (n j : ℂ) * (θ : ℂ)) * w₀ θ) =
        Set.indicator (Set.Ioc (-Real.pi) Real.pi) (fun θ ↦ fourier (T := 2 * Real.pi) (-n j)
          (θ : AddCircle (2 * Real.pi)) * v (θ : AddCircle (2 * Real.pi))) := funext fun θ ↦ by
      by_cases h : θ ∈ Set.Ioc (-Real.pi) Real.pi
      · simp only [w₀, Set.indicator_of_mem h, fourier_two_pi_coe]; congr 2; push_cast; ring
      · simp [w₀, h]
    have h4 : ∫ b : AddCircle (2 * Real.pi), fourier (T := 2 * Real.pi) (-n j) b * v b
        ∂AddCircle.haarAddCircle = g (n j) := by
      simpa [v, fourierCoeff, smul_eq_mul] using fourierCoeff_lpToCircleL2 g (n j)
    rw [hae, hsc, hcongr, hind, integral_indicator measurableSet_Ioc,
      integral_Ioc_pi_circle (fun b ↦ fourier (T := 2 * Real.pi) (-n j) b * v b),
      Complex.real_smul, h4]; push_cast; ring
  have hlow := (hframe_x uLp).2.1
  rw [huLp_norm_sq] at hlow; simp_rw [hinner_eq] at hlow
  have hnorm_term (j : ℤ) : ‖((σ⁻¹ * (2 * Real.pi) : ℝ) : ℂ) * g (n j)‖ ^ 2 =
      (σ⁻¹ * (2 * Real.pi)) ^ 2 * ‖f (n j)‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      show ‖g (n j)‖ = ‖f (n j)‖ from hg_norm_pt (n j)]
  simp_rw [hnorm_term, tsum_mul_left] at hlow
  have hsum_obs : Summable (fun m : ℤ ↦ ‖obsProj E f m‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (obsProj E f).2.summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have htsum_le : ∑' j : ℤ, ‖f (n j)‖ ^ 2 ≤ ‖obsProj E f‖ ^ 2 := by
    rw [norm_obsProj_sq_eq_tsum,
      show (fun j : ℤ ↦ ‖f (n j)‖ ^ 2) = (fun m : ℤ ↦ ‖obsProj E f m‖ ^ 2) ∘ n from
        funext fun j ↦ by dsimp only [Function.comp_def]; rw [obsProj_apply_mem (hn_mem j)]]
    exact tsum_comp_le_tsum_of_inj hsum_obs (fun _ ↦ sq_nonneg _) hn_mono.injective
  have hscale_le : A * (σ⁻¹ * (2 * Real.pi)) * ‖f‖ ^ 2 ≤
      (σ⁻¹ * (2 * Real.pi)) ^ 2 * ‖obsProj E f‖ ^ 2 :=
    (show A * (σ⁻¹ * (2 * Real.pi)) * ‖f‖ ^ 2 = A * (σ⁻¹ * (2 * Real.pi) * ‖f‖ ^ 2) by
      ring).trans_le (hlow.trans (mul_le_mul_of_nonneg_left htsum_le (sq_nonneg _)))
  rw [show C_LS * ‖obsProj E f‖ ^ 2 = ((σ⁻¹ * (2 * Real.pi)) ^ 2 * ‖obsProj E f‖ ^ 2) /
      (A * (σ⁻¹ * (2 * Real.pi))) by
    dsimp only [C_LS]; field_simp [hA_pos.ne', hσ0.ne', Real.two_pi_pos.ne']]
  exact (le_div_iff₀' (by positivity : 0 < A * (σ⁻¹ * (2 * Real.pi)))).mpr hscale_le

end DiscreteLS

/-! ### 3. Uniform one-interval multiplier cover -/

section MultiplierCover

private lemma cos_out_eq_cos {t : ℝ} :
    Real.cos (Quotient.out (s := QuotientAddGroup.leftRel _) (t : AddCircle (2 * Real.pi))) =
      Real.cos t := by
  let r : ℝ := Quotient.out (s := QuotientAddGroup.leftRel _) (t : AddCircle (2 * Real.pi))
  have h1 := congrArg (fun θ ↦ (fourier (T := 2 * Real.pi) 1 θ).re)
    (Quotient.out_eq (s := QuotientAddGroup.leftRel _) (t : AddCircle (2 * Real.pi)))
  rwa [fourier_one_coe_re r, fourier_one_coe_re t] at h1

/-- **Uniform one-interval localization of the multiplier**:
for `a ∈ (π, 2π)`, there exists `ρ_a > 0` such that for every `λ : ℝ`, outside some interval of
length `a` on `AddCircle (2π)`, `|2 cos θ - 2 - λ| ≥ ρ_a`. -/
theorem multiplier_cover_addCircle (a : ℝ) (ha₀ : Real.pi < a) (ha₁ : a < 2 * Real.pi) :
    ∃ ρ_a : ℝ, 0 < ρ_a ∧ ∀ lam : ℝ, ∃ θ₀ : ℝ, ∀ θ : AddCircle (2 * Real.pi),
      θ ∉ (QuotientAddGroup.mk '' Set.Icc (θ₀ - a / 2) (θ₀ + a / 2)) →
        ρ_a ≤ |2 * Real.cos (Quotient.out (s := QuotientAddGroup.leftRel _) θ) - 2 - lam| := by
  let ρ_a : ℝ := -2 * Real.cos (a / 2)
  have hcos_neg : Real.cos (a / 2) < 0 := Real.cos_pi_div_two ▸ Real.strictAntiOn_cos
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  refine ⟨ρ_a, by dsimp only [ρ_a]; linarith, fun lam ↦ ?_⟩
  by_cases hlam : -2 ≤ lam
  · refine ⟨0, fun θ hθ ↦ ?_⟩
    have himg := AddCircle.coe_image_Icc_eq (2 * Real.pi) (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at himg
    obtain ⟨t, ht, rfl⟩ := himg ▸ Set.mem_univ θ
    have ht_not : t ∉ Set.Icc (-a / 2) (a / 2) := fun h ↦
      hθ ⟨t, ⟨by linarith [h.1], by linarith [h.2]⟩, rfl⟩
    have habs_gt : a / 2 < |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht_not
      rcases ht_not with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hcos_le : Real.cos t < Real.cos (a / 2) := Real.cos_abs t ▸ Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨abs_nonneg t, abs_le.mpr ht⟩ habs_gt
    rw [cos_out_eq_cos]
    exact (show ρ_a < lam - (2 * Real.cos t - 2) by dsimp only [ρ_a]; linarith).le.trans
      (by rw [abs_sub_comm]; exact le_abs_self _)
  · refine ⟨Real.pi, fun θ hθ ↦ ?_⟩
    have himg := AddCircle.coe_image_Icc_eq (2 * Real.pi) 0; rw [zero_add] at himg
    obtain ⟨t, ht, rfl⟩ := himg ▸ Set.mem_univ θ
    have ht_not : t ∉ Set.Icc (Real.pi - a / 2) (Real.pi + a / 2) := fun h ↦ hθ ⟨t, h, rfl⟩
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht_not
    have hcos_gt : -Real.cos (a / 2) < Real.cos t := by
      rw [← Real.cos_pi_sub (a / 2)]
      rcases ht_not with h1 | h2
      · exact Real.strictAntiOn_cos ⟨ht.1, by linarith⟩ ⟨by linarith, by linarith⟩ h1
      · rw [← Real.cos_two_pi_sub t]
        exact Real.strictAntiOn_cos ⟨by linarith [ht.2], by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith)
    rw [cos_out_eq_cos]; exact (show ρ_a < (2 * Real.cos t - 2) - lam by
      dsimp only [ρ_a]; linarith [lt_of_not_ge hlam]).le.trans (le_abs_self _)

end MultiplierCover

/-! ### 4. Half-thickness implies observability -/

section HalfThickObservability

/-- Every `(1 / 2)`-thick set `E ⊂ ℤ` has lower Beurling density strictly greater than `1 / 2`. -/
theorem half_lt_lowerBeurlingDensity_of_isThickZ_half {E : Set ℤ}
    (hE : IsThickZ (1 / 2 : ℝ) E) : (1 / 2 : ℝ) < lowerBeurlingDensity E := by
  classical
  obtain ⟨L, _, hL_card⟩ := hE
  have hcard_int (m : ℤ) : L + 1 ≤ (localWindow E m L).card := by
    have h2 : (L : ℝ) + 1 / 2 ≤ ((localWindow E m L).card : ℝ) := by linarith [hL_card m]
    by_contra hlt
    have hle : ((localWindow E m L).card : ℝ) ≤ L := by
      exact_mod_cast Nat.lt_succ_iff.mp (not_le.mp hlt)
    linarith
  let σ' : ℝ := ((L : ℝ) + 3 / 4) / (2 * (L : ℝ) + 1)
  have hden_pos : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
  have hσ'_gt : (1 / 2 : ℝ) < σ' := by rw [div_lt_div_iff₀ (by norm_num) hden_pos]; linarith
  let R₀ : ℝ := 4 * ((L : ℝ) + 1) ^ 2
  refine lt_lowerBeurlingDensity_iff.mpr
    ⟨σ', hσ'_gt, R₀, by positivity, fun R hR x ↦ ?_⟩
  let W : ℤ := ⌊x + R⌋ - ⌈x - R⌉ + 1
  have hW_real : 2 * R - 1 ≤ (W : ℝ) := by
    have := Int.sub_one_lt_floor (x + R); have := Int.ceil_lt_add_one (x - R)
    dsimp only [W]; push_cast; linarith
  have hW_ge_one : 1 ≤ W := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ L from Nat.cast_nonneg L]
    exact_mod_cast (by nlinarith : (0 : ℝ) < (W : ℝ))
  let step : ℕ := 2 * L + 1
  have hstep_z : (step : ℤ) = 2 * (L : ℤ) + 1 := by dsimp only [step]; push_cast; rfl
  let K : ℕ := W.toNat / step
  let m : ℕ → ℤ := fun k ↦ ⌈x - R⌉ + (L : ℤ) + (k : ℤ) * (step : ℤ)
  let S_fin : Finset ℤ := (Finset.Icc (⌈x - R⌉ : ℤ) (⌊x + R⌋ : ℤ)).filter (· ∈ E)
  have hsub : ∀ k ∈ Finset.range K, localWindow E (m k) L ⊆ S_fin := fun k hk z hz ↦ by
    rw [Finset.mem_range] at hk; rw [mem_localWindow] at hz; rw [Finset.mem_filter, Finset.mem_Icc]
    have hk_step : ((k : ℤ) + 1) * (2 * (L : ℤ) + 1) ≤ W := by
      have h2 : (((k + 1) * step : ℕ) : ℤ) ≤ (W.toNat : ℤ) := by
        exact_mod_cast (Nat.mul_le_mul_right step (Nat.succ_le_of_lt hk)).trans
          (Nat.div_mul_le_self W.toNat step)
      rwa [Int.toNat_of_nonneg (by omega), Nat.cast_mul, Nat.cast_add, Nat.cast_one, hstep_z] at h2
    have : (0 : ℤ) ≤ (k : ℤ) * (2 * (L : ℤ) + 1) := by positivity
    dsimp only [m] at hz; rw [hstep_z] at hz
    exact ⟨⟨by linarith [hz.1], by dsimp only [W] at hk_step; linarith [hz.2.1]⟩, hz.2.2⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) (fun k ↦ localWindow E (m k) L) := by
    intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hz₁ hz₂
    rw [mem_localWindow] at hz₁ hz₂; dsimp only [m] at hz₁ hz₂; rw [hstep_z] at hz₁ hz₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (k₁ : ℤ) + 1 ≤ (k₂ : ℤ) := by exact_mod_cast hlt
      nlinarith
    · have : (k₂ : ℤ) + 1 ≤ (k₁ : ℤ) := by exact_mod_cast hlt
      nlinarith
  have hbeurl_ge : K * (L + 1) ≤ beurlingCount E x R := by
    rw [← show S_fin.card = beurlingCount E x R by
      rw [beurlingCount_eq_ncard, ← Set.ncard_coe_finset S_fin]; congr 1; ext z
      simp only [S_fin, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred,
        Set.mem_Icc, Int.ceil_le, Int.le_floor]; exact and_comm]
    calc K * (L + 1) = ∑ _k ∈ Finset.range K, (L + 1) := by simp [mul_comm]
      _ ≤ ∑ k ∈ Finset.range K, (localWindow E (m k) L).card :=
          Finset.sum_le_sum fun k _ ↦ hcard_int (m k)
      _ = ((Finset.range K).biUnion fun k ↦ localWindow E (m k) L).card :=
          (Finset.card_biUnion (fun k₁ hk₁ k₂ hk₂ hne ↦ hdisj hk₁ hk₂ hne)).symm
      _ ≤ S_fin.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)
  have hK_low : (2 * R - 1) / (2 * (L : ℝ) + 1) - 1 ≤ (K : ℝ) := by
    have hW_lt : (W : ℝ) < ((K : ℝ) + 1) * (2 * (L : ℝ) + 1) := by
      have hnat : W.toNat < (K + 1) * step := by
        simpa [K, step, Nat.add_mul] using Nat.lt_div_mul_add (a := W.toNat) (Nat.succ_pos (2 * L))
      have hreal : ((W.toNat : ℕ) : ℝ) < (((K + 1) * step : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [show ((W.toNat : ℕ) : ℝ) = (W : ℝ) by exact_mod_cast Int.toNat_of_nonneg (by omega)]
        at hreal
      dsimp only [step] at hreal; push_cast at hreal; linarith
    linarith [(div_lt_iff₀ hden_pos).mpr (hW_real.trans_lt hW_lt)]
  have hmul_low : σ' * (2 * R) ≤ (K : ℝ) * ((L : ℝ) + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hK_low (by positivity : (0 : ℝ) ≤ (L : ℝ) + 1)
    have halg : σ' * (2 * R) = ((2 * R - 1) / (2 * (L : ℝ) + 1) - 1) * ((L : ℝ) + 1) +
        ((2 * (L : ℝ) + 2) * ((L : ℝ) + 1) - R / 2) / (2 * (L : ℝ) + 1) := by
      dsimp only [σ']; field_simp [hden_pos.ne']; ring
    have hnonpos : ((2 * (L : ℝ) + 2) * ((L : ℝ) + 1) - R / 2) / (2 * (L : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by dsimp only [R₀] at hR; linarith) hden_pos.le
    linarith
  exact (le_div_iff₀ (mul_pos two_pos (lt_of_lt_of_le (by positivity) hR))).mpr
    (hmul_low.trans (by exact_mod_cast hbeurl_ge))

/-- **Half-thickness implies observability at some positive time**: every `(1 / 2)`-thick set
`E ⊂ ℤ` is observable at some time `T > 0` for the free discrete Schrödinger equation on `ℤ`,
proved via `discrete_logvinenko_sereda`, `multiplier_cover_addCircle`, and Miller's Hautus
criterion. -/
theorem halfThickZ_observable_free_schrodinger {E : Set ℤ} (hE : IsThickZ (1 / 2 : ℝ) E) :
    ObservableAtSomeTime lattice1Graph boundedDegree_lattice1Graph
      (0 : ℤ → ℝ) bounded_zero_potential E := by
  have hd := half_lt_lowerBeurlingDensity_of_isThickZ_half hE
  let d' : ℝ := min (lowerBeurlingDensity E) 1
  have hd'_gt : (1 / 2 : ℝ) < d' := lt_min hd (by norm_num)
  have hd'_le1 : d' ≤ 1 := min_le_right _ _
  let a : ℝ := (Real.pi + 2 * Real.pi * d') / 2
  have ha_pi : Real.pi < a := by dsimp only [a]; nlinarith [Real.pi_pos]
  have ha_2pi_d' : a < 2 * Real.pi * d' := by dsimp only [a]; nlinarith [Real.pi_pos]
  have ha1 : a < 2 * Real.pi := ha_2pi_d'.trans_le (by nlinarith [Real.pi_pos])
  have hd_a : a / (2 * Real.pi) < lowerBeurlingDensity E :=
    ((div_lt_iff₀ Real.two_pi_pos).mpr (mul_comm d' (2 * Real.pi) ▸ ha_2pi_d')).trans_le
      (min_le_left _ _)
  obtain ⟨C_LS, hC_LS, hLS⟩ := discrete_logvinenko_sereda E a (Real.pi_pos.trans ha_pi) ha1 hd_a
  obtain ⟨ρ_a, hρ_a, hcov⟩ := multiplier_cover_addCircle a ha_pi ha1
  let Δ := graphLaplacianCLM lattice1Graph boundedDegree_lattice1Graph
  let H :=
    schrodingerOp lattice1Graph boundedDegree_lattice1Graph (0 : ℤ → ℝ) bounded_zero_potential
  have hH_sa : IsSelfAdjoint H := isSelfAdjoint_schrodingerOp _ _ _ _
  have hH_eq : H = -Δ := by ext1 f; ext x; simp [H, Δ, schrodingerOp_apply]
  let M : ℝ := (1 + 2 * C_LS) / ρ_a ^ 2; let m : ℝ := 2 * C_LS
  have hhautus (f : lp (fun _ : ℤ ↦ ℂ) 2) (lam : ℝ) :
      ‖f‖ ^ 2 ≤ M * ‖H f - (lam : ℂ) • f‖ ^ 2 + m * ‖obsProj E f‖ ^ 2 := by
    obtain ⟨θ₀, hθ₀⟩ := hcov (-lam)
    let J : Set (AddCircle (2 * Real.pi)) :=
      QuotientAddGroup.mk '' Set.Icc (θ₀ - a / 2) (θ₀ + a / 2)
    have hJ_meas : MeasurableSet J :=
      (isCompact_Icc.image (AddCircle.continuous_mk' (2 * Real.pi))).isClosed.measurableSet
    let u := lpToCircleL2 f
    have hu₁_mem := (Lp.memLp u).indicator hJ_meas.nullMeasurableSet
    have hu₂_mem := (Lp.memLp u).indicator hJ_meas.compl.nullMeasurableSet
    let u₁ := hu₁_mem.toLp _; let u₂ := hu₂_mem.toLp _
    have hu₁_ae : (u₁ : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
        Set.indicator J u := hu₁_mem.coeFn_toLp
    have hu₂_ae : (u₂ : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
        Set.indicator Jᶜ u := hu₂_mem.coeFn_toLp
    let f₁ := lpToCircleL2.symm u₁; let f₂ := lpToCircleL2.symm u₂
    have hf_sum : f₁ + f₂ = f := by
      have hu_sum : u₁ + u₂ = u := by
        ext1; filter_upwards [Lp.coeFn_add u₁ u₂, hu₁_ae, hu₂_ae] with θ h h1 h2
        rw [h, Pi.add_apply, h1, h2]; by_cases hθ : θ ∈ J <;> simp [hθ]
      dsimp only [f₁, f₂]; rw [← map_add, hu_sum]; exact lpToCircleL2.symm_apply_apply f
    have h_inner : ⟪u₁, u₂⟫_ℂ = 0 := by
      rw [L2.inner_def, integral_congr_ae (show (fun θ : AddCircle (2 * Real.pi) ↦ ⟪u₁ θ, u₂ θ⟫_ℂ)
        =ᵐ[AddCircle.haarAddCircle] fun _ ↦ 0 by
          filter_upwards [hu₁_ae, hu₂_ae] with θ h1 h2; rw [h1, h2]
          by_cases hθ : θ ∈ J <;> simp [hθ]), integral_zero]
    have hpyth : ‖f‖ ^ 2 = ‖f₁‖ ^ 2 + ‖f₂‖ ^ 2 := by
      have hf_in : ⟪f₁, f₂⟫_ℂ = 0 := by
        dsimp only [f₁, f₂]; rw [lpToCircleL2.symm.inner_map_map, h_inner]
      linarith [hf_sum ▸ norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero f₁ f₂ hf_in]
    have hf₁_ls : ‖f₁‖ ^ 2 ≤ C_LS * ‖obsProj E f₁‖ ^ 2 := hLS θ₀ f₁ (by
      have hae : (lpToCircleL2 f₁ : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
          Set.indicator J (u : AddCircle (2 * Real.pi) → ℂ) := by
        dsimp only [f₁]; rw [lpToCircleL2.apply_symm_apply]; exact hu₁_ae
      filter_upwards [hae] with θ hθ hnot; rw [hθ, Set.indicator_of_notMem hnot])
    have hobs_tri : ‖obsProj E f₁‖ ^ 2 ≤ 2 * ‖obsProj E f‖ ^ 2 + 2 * ‖f₂‖ ^ 2 := by
      have hnorm : ‖obsProj E f₁‖ ≤ ‖obsProj E f‖ + ‖f₂‖ := by
        rw [show f₁ = f - f₂ from eq_sub_of_add_eq hf_sum, map_sub]
        exact (norm_sub_le _ _).trans (add_le_add_right (norm_obsProj_le E f₂) _)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2, sq_nonneg (‖obsProj E f‖ - ‖f₂‖)]
    have hf₂_res : ‖f₂‖ ^ 2 ≤ (1 / ρ_a ^ 2) * ‖H f - (lam : ℂ) • f‖ ^ 2 := by
      have hH_norm : ‖H f - (lam : ℂ) • f‖ = ‖Δ f - ((-lam : ℝ) : ℂ) • f‖ := by
        rw [hH_eq, neg_apply, ← norm_neg, Complex.ofReal_neg]; congr 1; module
      have hH_ae : (lpToCircleL2 (Δ f - ((-lam : ℝ) : ℂ) • f) : AddCircle (2 * Real.pi) → ℂ)
          =ᵐ[AddCircle.haarAddCircle] fun θ ↦
          ((2 * Real.cos (Quotient.out (s := QuotientAddGroup.leftRel _) θ) - 2 - (-lam) : ℝ) :
            ℂ) * u θ := by
        rw [map_sub, map_smul]
        filter_upwards [Lp.coeFn_sub (lpToCircleL2 (Δ f)) (((-lam : ℝ) : ℂ) • lpToCircleL2 f),
          Lp.coeFn_smul ((-lam : ℝ) : ℂ) (lpToCircleL2 f),
          lpToCircleL2_graphLaplacianCLM f] with θ h1 h2 hm
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, hm, smul_eq_mul]; dsimp only [u]; push_cast; ring
      have hu₂_norm : ‖f₂‖ ^ 2 =
          ∫ θ : AddCircle (2 * Real.pi), ‖u₂ θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
        dsimp only [f₂]; rw [lpToCircleL2.symm.norm_map, lp_norm_sq_circle_eq_integral]
      have hres_norm : ‖Δ f - ((-lam : ℝ) : ℂ) • f‖ ^ 2 =
          ∫ θ : AddCircle (2 * Real.pi), ‖(lpToCircleL2 (Δ f - ((-lam : ℝ) : ℂ) • f) :
            AddCircle (2 * Real.pi) → ℂ) θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
        rw [← lpToCircleL2.norm_map, lp_norm_sq_circle_eq_integral]
      have hpt_le : (fun θ : AddCircle (2 * Real.pi) ↦ ‖u₂ θ‖ ^ 2)
          ≤ᵐ[AddCircle.haarAddCircle] fun θ ↦ (1 / ρ_a ^ 2) *
            ‖(lpToCircleL2 (Δ f - ((-lam : ℝ) : ℂ) • f) :
              AddCircle (2 * Real.pi) → ℂ) θ‖ ^ 2 := by
        filter_upwards [hu₂_ae, hH_ae] with θ h2 hHθ; rw [h2, hHθ]
        by_cases hθ : θ ∈ J
        · rw [Set.indicator_of_notMem (by simp [hθ]), norm_zero, zero_pow two_ne_zero]; positivity
        · rw [Set.indicator_of_mem hθ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
            one_div, ← mul_le_mul_iff_of_pos_left (sq_pos_of_pos hρ_a),
            mul_inv_cancel_left₀ (sq_pos_of_pos hρ_a).ne']
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ_a.le (hθ₀ θ hθ) 2) (sq_nonneg _)
      rw [hH_norm, hu₂_norm, hres_norm, ← integral_const_mul]
      exact integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u₂)).mp (Lp.memLp u₂))
        (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
          (Lp.memLp (lpToCircleL2 (Δ f - ((-lam : ℝ) : ℂ) • f)))).const_mul _) hpt_le
    calc ‖f‖ ^ 2 = ‖f₁‖ ^ 2 + ‖f₂‖ ^ 2 := hpyth
      _ ≤ C_LS * (2 * ‖obsProj E f‖ ^ 2 + 2 * ‖f₂‖ ^ 2) + ‖f₂‖ ^ 2 := by
          gcongr; exact hf₁_ls.trans (mul_le_mul_of_nonneg_left hobs_tri hC_LS.le)
      _ = (1 + 2 * C_LS) * ‖f₂‖ ^ 2 + 2 * C_LS * ‖obsProj E f‖ ^ 2 := by ring
      _ ≤ (1 + 2 * C_LS) * ((1 / ρ_a ^ 2) * ‖H f - (lam : ℂ) • f‖ ^ 2) +
            2 * C_LS * ‖obsProj E f‖ ^ 2 := by gcongr
      _ = M * ‖H f - (lam : ℂ) • f‖ ^ 2 + m * ‖obsProj E f‖ ^ 2 := by dsimp only [M, m]; ring
  obtain ⟨T, hT, κ, hκ, hbd⟩ := (SemigroupObservability.isExactObservableAt_ofBoundedExp_iff_hautus
    hH_sa (obsProj E)).mpr ⟨M, m, by positivity, by positivity, hhautus⟩
  exact ⟨T, hT, κ, hκ, fun u₀ ↦ hbd u₀⟩

/-- Every `(1 / 2)`-thick subset `E ⊂ ℤ` is observable at every positive time `T > 0` for the free
discrete Schrödinger equation on `ℤ`. -/
theorem halfThickZ_observableAtAnyTime_free_schrodinger {E : Set ℤ}
    (hE : IsThickZ (1 / 2 : ℝ) E) :
    ObservableAtAnyTime lattice1Graph boundedDegree_lattice1Graph
      (0 : ℤ → ℝ) bounded_zero_potential E :=
  observableAtAnyTime_of_observableAtSomeTime lattice1Graph boundedDegree_lattice1Graph
    (0 : ℤ → ℝ) bounded_zero_potential (halfThickZ_observable_free_schrodinger hE)

end HalfThickObservability

end Papers.arxiv_2511_10358

end
