module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.ConeDichotomy
public import Papers.arxiv_2507_02096.BiInfiniteJacobi
public import Papers.arxiv_2507_02096.StandardBlocksAlignment

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Nonreciprocal Saxon--Hutner Bandgap Theorem

Formalization of Theorem 4.1 (`\label{thm:saxonhutner}`, `main.tex:486-496`) of Ammari, Barandun,
Thalhammer, and Uhlmann, *Competing edge and bulk localisation in non-reciprocal disordered
systems* (`arXiv:2507.02096v2`): the inhomogeneous bi-infinite $\ell^2(\mathbb{Z})$ lower bound
from projective cone conjugation and the nonreciprocal Saxon--Hutner bandgap theorem for
$\mathcal{V}^{1/2}\mathcal{J}^\gamma\mathcal{V}^{1/2}$, proved under standard Lean
axioms.

## Main declarations

- `saxon_hutner_bandgap_complex`, `saxon_hutner_bandgap`,
  `saxon_hutner_bandgap_of_connectedComponentIn`: Theorem 4.1,
  proving $\lambda \notin \sigma(\mathcal{V}^{1/2}\mathcal{J}^\gamma\mathcal{V}^{1/2})$
  whenever the sink fixed points lie in a common connected component of
  $\mathbb{R}\mathbb{P}^1 \setminus S$.
- `standardBlocks_sharedBandgap_notMem_spectrum`: corollary showing every frequency in the shared
  bandgap of `standardBlocks gamma` lies outside the real spectrum of
  $\mathcal{V}^{1/2}\mathcal{J}^\gamma\mathcal{V}^{1/2}$ for every
  $\chi \in \mathbb{L}_2(\mathbb{Z})$.

## Source correspondence

- `\label{thm:saxonhutner}`: Section 4.1 (`main.tex:486-496`).

## Formalization notes

Theorem 4.1 (`\label{thm:saxonhutner}`, `main.tex:491`) prints $|\mathrm{tr}\,P_{B_d}(\lambda)|
> 2$ without the tilde, whereas `main.tex:475` defines the block bandgap via
`blockSymmPropMat` ($\tilde{P}_{B_d}(\lambda)$); see `BlockBandgap.lean` and
`exists_abs_trace_blockPropMat_gt_two_and_inBlockPassBand`. Here `saxon_hutner_bandgap` takes
`SharedBandgap` in terms of `blockSymmPropMat`.
-/

public section

noncomputable section

open scoped BigOperators Matrix ENNReal LinearAlgebra.Projectivization InnerProductSpace

namespace Papers.arxiv_2507_02096

/-! ### Inhomogeneous Bi-Infinite State Vector Recurrence and Lower Bound -/

private lemma exp_half_mul_sqrt_zeta_neg' (z : ℝ) :
    Real.exp ((1 / 2 : ℝ) * z) * Real.sqrt (zeta (-z)) = Real.sqrt (zeta z) := by
  have hsq : (Real.exp ((1 / 2 : ℝ) * z) * Real.sqrt (zeta (-z))) ^ 2 =
      Real.sqrt (zeta z) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (zeta_pos _).le, Real.sq_sqrt (zeta_pos _).le,
      zeta_neg_eq_exp_mul_zeta, ← mul_assoc, ← Real.exp_add,
      show (2 : ℕ) * ((1 / 2 : ℝ) * z) + -z = 0 by ring, Real.exp_zero, one_mul]
  exact (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq

private def biInfStateVec {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (u : ℤ → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  let wi := (biInfiniteSpeed blocks chi i / Real.sqrt (biInfiniteEll blocks chi i)) * u i
  let wprev := (biInfiniteSpeed blocks chi (i - 1) /
    Real.sqrt (biInfiniteEll blocks chi (i - 1))) * u (i - 1)
  let betai := Real.sqrt (zeta (-biInfiniteGamma blocks chi i * biInfiniteEll blocks chi i))
  let alphaprev := Real.sqrt (zeta (biInfiniteGamma blocks chi (i - 1) *
    biInfiniteEll blocks chi (i - 1)))
  ![betai * wi, (betai * wi - alphaprev * wprev) / biInfiniteSpacing blocks chi (i - 1)]

private lemma biInfStateVec_step {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (lambda : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    let fi := biInfiniteWeightedOffDiagSeq blocks chi i * u (i + 1) +
      (biInfiniteWeightedDiagSeq blocks chi i - lambda) * u i +
      biInfiniteWeightedOffDiagSeq blocks chi (i - 1) * u (i - 1)
    let alphai := Real.sqrt (zeta (biInfiniteGamma blocks chi i * biInfiniteEll blocks chi i))
    biInfStateVec blocks chi u (i + 1) =
      (symmPropMat (biInfiniteSpeed blocks chi i) (biInfiniteEll blocks chi i)
        (biInfiniteSpacing blocks chi i) (biInfiniteGamma blocks chi i) lambda).mulVec
        (biInfStateVec blocks chi u i) +
      (-(Real.sqrt (biInfiniteEll blocks chi i) /
          (alphai * biInfiniteSpeed blocks chi i)) * fi) •
        ![biInfiniteSpacing blocks chi i, 1] := by
  intro fi alphai
  dsimp [biInfStateVec, fi, alphai]
  rw [biInfiniteWeightedOffDiagSeq_def, biInfiniteWeightedOffDiagSeq_def,
    biInfiniteWeightedDiagSeq_def, biInfiniteSymmOffDiag_def, biInfiniteSymmOffDiag_def,
    biInfiniteSymmDiag_def]
  have hi1_sub : i + 1 - 1 = i := by ring
  have hi_sub1 : i - 1 + 1 = i := by ring
  simp only [hi1_sub, hi_sub1, symmPropMat_def, propMat_def, Real.sqrt_mul (zeta_pos _).le,
    Matrix.smul_mulVec]
  set ell_i := biInfiniteEll blocks chi i; set ell_n := biInfiniteEll blocks chi (i + 1)
  set ell_p := biInfiniteEll blocks chi (i - 1)
  set sp_i := biInfiniteSpacing blocks chi i; set sp_p := biInfiniteSpacing blocks chi (i - 1)
  set v_i := biInfiniteSpeed blocks chi i; set v_n := biInfiniteSpeed blocks chi (i + 1)
  set v_p := biInfiniteSpeed blocks chi (i - 1); set gam_i := biInfiniteGamma blocks chi i
  set alpha_i := Real.sqrt (zeta (gam_i * ell_i)); set beta_i := Real.sqrt (zeta (-gam_i * ell_i))
  set beta_n := Real.sqrt (zeta (-biInfiniteGamma blocks chi (i + 1) * ell_n))
  set alpha_p := Real.sqrt (zeta (biInfiniteGamma blocks chi (i - 1) * ell_p))
  have hell_i : 0 < ell_i := biInfiniteEll_pos blocks chi i
  have hell_n : 0 < ell_n := biInfiniteEll_pos blocks chi (i + 1)
  have hell_p : 0 < ell_p := biInfiniteEll_pos blocks chi (i - 1)
  have hsp_i : sp_i ≠ 0 := (biInfiniteSpacing_pos blocks chi i).ne'
  have hsp_p : sp_p ≠ 0 := (biInfiniteSpacing_pos blocks chi (i - 1)).ne'
  have hv_i : v_i ≠ 0 := (biInfiniteSpeed_pos blocks chi i).ne'
  have hbeta_i : beta_i ≠ 0 := (Real.sqrt_pos.mpr (zeta_pos _)).ne'
  have hsq_i : Real.sqrt ell_i ≠ 0 := (Real.sqrt_pos.mpr hell_i).ne'
  have hsq_n : Real.sqrt ell_n ≠ 0 := (Real.sqrt_pos.mpr hell_n).ne'
  have hsq_p : Real.sqrt ell_p ≠ 0 := (Real.sqrt_pos.mpr hell_p).ne'
  set E := Real.exp ((1 / 2 : ℝ) * gam_i * ell_i)
  have hE_ne : E ≠ 0 := Real.exp_ne_zero _
  have hE_beta : alpha_i = E * beta_i := by
    dsimp [E, beta_i, alpha_i]
    rw [show (1 / 2 : ℝ) * gam_i * ell_i = (1 / 2 : ℝ) * (gam_i * ell_i) by ring,
      show -gam_i * ell_i = -(gam_i * ell_i) by ring]
    exact (exp_half_mul_sqrt_zeta_neg' (gam_i * ell_i)).symm
  have hexp_neg : Real.exp (-gam_i * ell_i) = E⁻¹ * E⁻¹ := by
    dsimp [E]; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hz_pos_sq : zeta (gam_i * ell_i) = alpha_i ^ 2 := (Real.sq_sqrt (zeta_pos _).le).symm
  have hz_neg_sq : zeta (-gam_i * ell_i) = beta_i ^ 2 := (Real.sq_sqrt (zeta_pos _).le).symm
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_one]
  rw [hz_pos_sq, hz_neg_sq, hE_beta, hexp_neg]
  constructor <;>
    · field_simp [hE_ne, hbeta_i, hv_i, hsp_i, hsp_p, hsq_i, hsq_n, hsq_p, hell_i.ne']
      ring_nf; simp only [Real.sq_sqrt hell_i.le]; ring

private lemma summable_blockSum {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) {g : ℤ → ℝ} (hg0 : ∀ i, 0 ≤ g i) (hg : Summable g) :
    Summable (fun m : ℤ ↦
        ∑ k : Fin (blocks (chi m)).len, g (signedBlockOffset blocks chi m + (k : ℕ))) ∧
      ∑' m : ℤ,
        (∑ k : Fin (blocks (chi m)).len, g (signedBlockOffset blocks chi m + (k : ℕ))) ≤
          ∑' i : ℤ, g i := by
  let φ : (Σ m : ℤ, Fin (blocks (chi m)).len) → ℤ :=
    fun p ↦ signedBlockOffset blocks chi p.1 + (p.2 : ℕ)
  have hφ_inj : Function.Injective φ := fun p q h ↦ by
    simpa [φ, locateBiInfiniteResonator_offset_add] using
      congrArg (locateBiInfiniteResonator blocks chi) h
  have hbound : ∀ s : Finset ℤ,
      ∑ m ∈ s, ∑ k : Fin (blocks (chi m)).len,
          g (signedBlockOffset blocks chi m + (k : ℕ)) ≤ ∑' i : ℤ, g i := fun s ↦ by
    let t := s.sigma fun m ↦ (Finset.univ : Finset (Fin (blocks (chi m)).len))
    calc ∑ m ∈ s, ∑ k : Fin (blocks (chi m)).len, g (signedBlockOffset blocks chi m + (k : ℕ))
        = ∑ p ∈ t, g (φ p) := Finset.sum_sigma' s _ _
      _ = ∑ i ∈ t.image φ, g i := (Finset.sum_image (fun p _ q _ h ↦ hφ_inj h)).symm
      _ ≤ ∑' i : ℤ, g i := hg.sum_le_tsum _ fun i _ ↦ hg0 i
  have hnn : 0 ≤ fun m : ℤ ↦
      ∑ k : Fin (blocks (chi m)).len, g (signedBlockOffset blocks chi m + (k : ℕ)) :=
    fun m ↦ Finset.sum_nonneg fun k _ ↦ hg0 _
  exact ⟨summable_of_sum_le hnn hbound, Real.tsum_le_of_sum_le hnn hbound⟩

private lemma tsum_le_tsum_blockSum {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) {g : ℤ → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hsumB : Summable (fun m : ℤ ↦
      ∑ k : Fin (blocks (chi m)).len, g (signedBlockOffset blocks chi m + (k : ℕ)))) :
    ∑' i : ℤ, g i ≤
      ∑' m : ℤ, ∑ k : Fin (blocks (chi m)).len, g (signedBlockOffset blocks chi m + (k : ℕ)) := by
  let ψ : ℤ → (Σ m : ℤ, Fin (blocks (chi m)).len) := locateBiInfiniteResonator blocks chi
  let φ : (Σ m : ℤ, Fin (blocks (chi m)).len) → ℤ :=
    fun p ↦ signedBlockOffset blocks chi p.1 + (p.2 : ℕ)
  have hψ_inj : Function.Injective ψ := fun i j h ↦ by
    have hi := locateBiInfiniteResonator_spec blocks chi i
    have hj := locateBiInfiniteResonator_spec blocks chi j
    dsimp [ψ] at h; rw [hi, hj, h]
  refine Real.tsum_le_of_sum_le hg0 fun s ↦ ?_
  let Mset : Finset ℤ := s.image fun i ↦ (ψ i).1
  let t := Mset.sigma fun m ↦ (Finset.univ : Finset (Fin (blocks (chi m)).len))
  have hsub : s.image ψ ⊆ t := by
    rintro p hp; rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hi, Finset.mem_univ _⟩
  calc ∑ i ∈ s, g i
      = ∑ i ∈ s, g (φ (ψ i)) := Finset.sum_congr rfl fun i _ ↦ by
          dsimp [φ, ψ]; rw [← locateBiInfiniteResonator_spec blocks chi i]
    _ = ∑ p ∈ s.image ψ, g (φ p) :=
        (Finset.sum_image (f := fun p ↦ g (φ p)) fun i _ j _ h ↦ hψ_inj h).symm
    _ ≤ ∑ p ∈ t, g (φ p) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg0 _
    _ = ∑ m ∈ Mset, ∑ k : Fin (blocks (chi m)).len,
          g (signedBlockOffset blocks chi m + (k : ℕ)) := Finset.sum_sigma Mset _ _
    _ ≤ ∑' m : ℤ, ∑ k : Fin (blocks (chi m)).len,
          g (signedBlockOffset blocks chi m + (k : ℕ)) :=
        hsumB.sum_le_tsum Mset fun m _ ↦ Finset.sum_nonneg fun k _ ↦ hg0 _

private lemma block_state_prop_bound {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (lambda M_step : ℝ) (hM : 2 ≤ M_step)
    (hstep_bd : ∀ d : Fin D, ∀ k : Fin (blocks d).len,
      matNorm1 ((blocks d).chain.symmPropMatAt k lambda) ≤ M_step ∧
      Real.sqrt ((blocks d).chain.ell k) /
        (Real.sqrt (zeta ((blocks d).chain.gamma k * (blocks d).chain.ell k)) *
          (blocks d).chain.speed k) * ((blocks d).chain.spacing k + 1) ≤ M_step)
    (u : ℤ → ℝ) (m : ℤ) (r : ℕ) (hr : r ≤ (blocks (chi m)).len) :
    let f := fun i : ℤ ↦ biInfiniteWeightedOffDiagSeq blocks chi i * u (i + 1) +
      (biInfiniteWeightedDiagSeq blocks chi i - lambda) * u i +
      biInfiniteWeightedOffDiagSeq blocks chi (i - 1) * u (i - 1)
    let im := signedBlockOffset blocks chi m
    vecNorm1 (biInfStateVec blocks chi u (im + r) -
        ((blocks (chi m)).chain.symmPropPrefix lambda r).mulVec
          (biInfStateVec blocks chi u im)) ≤
      (2 * M_step) ^ (r + 1) * ∑ k : Fin (blocks (chi m)).len, |f (im + (k : ℕ))| ∧
    vecNorm1 (((blocks (chi m)).chain.symmPropPrefix lambda r).mulVec
        (biInfStateVec blocks chi u im)) ≤
      M_step ^ r * vecNorm1 (biInfStateVec blocks chi u im) := by
  intro f im
  induction r with
  | zero =>
    simp only [ResonatorChain.symmPropPrefix_zero, Matrix.one_mulVec, Nat.cast_zero, add_zero,
      sub_self, vecNorm1_def, Pi.zero_apply, abs_zero, pow_zero, one_mul]
    exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), le_rfl⟩
  | succ r ih =>
    have hr_lt : r < (blocks (chi m)).len := Nat.lt_of_succ_le hr
    let kr : Fin (blocks (chi m)).len := ⟨r, hr_lt⟩
    obtain ⟨herr_r, hhom_r⟩ := ih hr_lt.le
    obtain ⟨hP_norm, hforce⟩ := hstep_bd (chi m) kr
    have hkr_eq : r = (kr : ℕ) := rfl
    have hP_eq : symmPropMat (biInfiniteSpeed blocks chi (im + (r : ℕ)))
        (biInfiniteEll blocks chi (im + (r : ℕ))) (biInfiniteSpacing blocks chi (im + (r : ℕ)))
        (biInfiniteGamma blocks chi (im + (r : ℕ))) lambda =
        (blocks (chi m)).chain.symmPropMatAt kr lambda := by
      rw [hkr_eq]; simp [im, ResonatorChain.symmPropMatAt_def]
    have hforce' : Real.sqrt (biInfiniteEll blocks chi (im + (r : ℕ))) /
        (Real.sqrt (zeta (biInfiniteGamma blocks chi (im + (r : ℕ)) *
          biInfiniteEll blocks chi (im + (r : ℕ)))) * biInfiniteSpeed blocks chi (im + (r : ℕ))) *
        (biInfiniteSpacing blocks chi (im + (r : ℕ)) + 1) ≤ M_step := by
      rw [hkr_eq]; simpa only [im, biInfiniteEll_offset_add, biInfiniteGamma_offset_add,
        biInfiniteSpeed_offset_add, biInfiniteSpacing_offset_add] using hforce
    rw [ResonatorChain.symmPropPrefix_succ]; simp only [hr_lt, ↓reduceDIte]
    set Pr := (blocks (chi m)).chain.symmPropPrefix lambda r
    set Mat := (blocks (chi m)).chain.symmPropMatAt kr lambda
    constructor
    · rw [show im + ((r + 1 : ℕ) : ℤ) = (im + (r : ℕ)) + 1 by push_cast; ring,
        biInfStateVec_step blocks chi lambda u (im + (r : ℕ)), hP_eq]
      set g_vec := (-(Real.sqrt (biInfiniteEll blocks chi (im + (r : ℕ))) /
        (Real.sqrt (zeta (biInfiniteGamma blocks chi (im + (r : ℕ)) *
          biInfiniteEll blocks chi (im + (r : ℕ)))) * biInfiniteSpeed blocks chi (im + (r : ℕ)))) *
        f (im + (r : ℕ))) • ![biInfiniteSpacing blocks chi (im + (r : ℕ)), 1]
      set diff := biInfStateVec blocks chi u (im + (r : ℕ)) -
        Pr.mulVec (biInfStateVec blocks chi u im)
      rw [show Mat.mulVec (biInfStateVec blocks chi u (im + (r : ℕ))) + g_vec -
            (Mat * Pr).mulVec (biInfStateVec blocks chi u im) = Mat.mulVec diff + g_vec by
        dsimp [diff]; rw [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]; abel]
      have htri := vecNorm1_add_le (Mat.mulVec diff) g_vec
      have h1 := (vecNorm1_mulVec_le Mat diff).trans
        (mul_le_mul_of_nonneg_right hP_norm (vecNorm1_nonneg diff))
      have hg_norm : vecNorm1 g_vec ≤ M_step * |f (im + (r : ℕ))| := by
        dsimp [g_vec]; simp only [vecNorm1_def, Pi.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, abs_mul, abs_neg]
        rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (biInfiniteSpeed_pos _ _ _).le)),
          abs_of_pos (biInfiniteSpacing_pos _ _ _)]
        nlinarith [abs_nonneg (f (im + (r : ℕ)))]
      have hf_le : |f (im + (r : ℕ))| ≤ ∑ k : Fin (blocks (chi m)).len, |f (im + (k : ℕ))| :=
        Finset.single_le_sum (f := fun k : Fin (blocks (chi m)).len ↦ |f (im + (k : ℕ))|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ kr)
      have hsum_nn : 0 ≤ ∑ k : Fin (blocks (chi m)).len, |f (im + (k : ℕ))| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hpow_step : M_step * (2 * M_step) ^ (r + 1) + M_step ≤ (2 * M_step) ^ (r + 2) := by
        have : 1 ≤ (2 * M_step) ^ (r + 1) := one_le_pow₀ (by linarith)
        rw [pow_succ' (2 * M_step) (r + 1)]; nlinarith
      nlinarith
    · rw [← Matrix.mulVec_mulVec, pow_succ']
      have hstep := (vecNorm1_mulVec_le Mat (Pr.mulVec (biInfStateVec blocks chi u im))).trans
        (mul_le_mul_of_nonneg_right hP_norm (vecNorm1_nonneg _))
      nlinarith [mul_le_mul_of_nonneg_left hhom_r (by linarith : 0 ≤ M_step)]

private lemma stateVec_norm_bounds {D : ℕ} (d0 : Fin D) (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) :
    ∃ c_u C_U : ℝ, 0 < c_u ∧ ∀ (u : ℤ → ℝ) (i : ℤ),
      c_u * |u i| ≤ vecNorm1 (biInfStateVec blocks chi u i) ∧
      vecNorm1 (biInfStateVec blocks chi u i) ≤ C_U * (|u i| + |u (i - 1)|) := by
  let huniv : (Finset.univ : Finset (Fin D)).Nonempty := ⟨d0, Finset.mem_univ d0⟩
  let wB (d : Fin D) (k : Fin (blocks d).len) : ℝ :=
    Real.sqrt (zeta (-(blocks d).chain.gamma k * (blocks d).chain.ell k)) *
      (blocks d).chain.speed k / Real.sqrt ((blocks d).chain.ell k)
  let wA (d : Fin D) (k : Fin (blocks d).len) : ℝ :=
    Real.sqrt (zeta ((blocks d).chain.gamma k * (blocks d).chain.ell k)) *
      (blocks d).chain.speed k / Real.sqrt ((blocks d).chain.ell k)
  let c_u : ℝ := Finset.univ.inf' huniv fun d ↦
    Finset.univ.inf' ⟨⟨0, (blocks d).len_pos⟩, Finset.mem_univ _⟩ (wB d)
  have hc_u_pos : 0 < c_u := (Finset.lt_inf'_iff huniv).mpr fun d _ ↦
    (Finset.lt_inf'_iff _).mpr fun k _ ↦ div_pos
      (mul_pos (Real.sqrt_pos.mpr (zeta_pos _)) ((blocks d).chain.speed_pos k))
      (Real.sqrt_pos.mpr ((blocks d).chain.ell_pos k))
  let blkMax (d : Fin D) : ℝ :=
    Finset.univ.sup' ⟨⟨0, (blocks d).len_pos⟩, Finset.mem_univ _⟩ fun k ↦ max (wB d k) (wA d k)
  let A_max : ℝ := Finset.univ.sup' huniv blkMax
  let sp_min : ℝ := Finset.univ.inf' huniv fun d ↦
    Finset.univ.inf' ⟨⟨0, (blocks d).len_pos⟩, Finset.mem_univ _⟩ (blocks d).chain.spacing
  have hsp_min : 0 < sp_min := (Finset.lt_inf'_iff huniv).mpr fun d _ ↦
    (Finset.lt_inf'_iff _).mpr fun k _ ↦ (blocks d).chain.spacing_pos k
  refine ⟨c_u, A_max * (1 + 1 / sp_min), hc_u_pos, fun u i ↦ ?_⟩
  set p := locateBiInfiniteResonator blocks chi i
  set q := locateBiInfiniteResonator blocks chi (i - 1)
  set c1 := Real.sqrt (zeta (-biInfiniteGamma blocks chi i * biInfiniteEll blocks chi i)) *
    (biInfiniteSpeed blocks chi i / Real.sqrt (biInfiniteEll blocks chi i))
  set c2 := Real.sqrt (zeta (biInfiniteGamma blocks chi (i - 1) *
    biInfiniteEll blocks chi (i - 1))) *
    (biInfiniteSpeed blocks chi (i - 1) / Real.sqrt (biInfiniteEll blocks chi (i - 1)))
  have hc1_eq : c1 = wB (chi p.1) p.2 := by
    dsimp [c1, wB]; rw [biInfiniteGamma_def, biInfiniteEll_def, biInfiniteSpeed_def]; ring
  have hc2_eq : c2 = wA (chi q.1) q.2 := by
    dsimp [c2, wA]; rw [biInfiniteGamma_def, biInfiniteEll_def, biInfiniteSpeed_def]; ring
  have hc_le : c_u ≤ c1 := hc1_eq ▸
    (Finset.inf'_le _ (Finset.mem_univ (chi p.1))).trans (Finset.inf'_le _ (Finset.mem_univ p.2))
  have hc1_le : c1 ≤ A_max := hc1_eq ▸ (le_max_left _ _).trans
    ((Finset.le_sup' (f := fun k ↦ max (wB (chi p.1) k) (wA (chi p.1) k))
      (Finset.mem_univ p.2)).trans (Finset.le_sup' blkMax (Finset.mem_univ (chi p.1))))
  have hc2_le : c2 ≤ A_max := hc2_eq ▸ (le_max_right _ _).trans
    ((Finset.le_sup' (f := fun k ↦ max (wB (chi q.1) k) (wA (chi q.1) k))
      (Finset.mem_univ q.2)).trans (Finset.le_sup' blkMax (Finset.mem_univ (chi q.1))))
  have hsp_ge : sp_min ≤ biInfiniteSpacing blocks chi (i - 1) := by
    rw [biInfiniteSpacing_def]
    exact (Finset.inf'_le _ (Finset.mem_univ _)).trans (Finset.inf'_le _ (Finset.mem_univ q.2))
  have hc1_nn : 0 ≤ c1 := mul_nonneg (Real.sqrt_nonneg _)
    (div_nonneg (biInfiniteSpeed_pos _ _ _).le (Real.sqrt_nonneg _))
  have hc2_nn : 0 ≤ c2 := mul_nonneg (Real.sqrt_nonneg _)
    (div_nonneg (biInfiniteSpeed_pos _ _ _).le (Real.sqrt_nonneg _))
  have hsp_pos : 0 < biInfiniteSpacing blocks chi (i - 1) := biInfiniteSpacing_pos _ _ _
  have hvec : biInfStateVec blocks chi u i =
      ![c1 * u i, (c1 * u i - c2 * u (i - 1)) / biInfiniteSpacing blocks chi (i - 1)] := by
    ext k; fin_cases k <;> (simp [biInfStateVec, c1, c2]; ring)
  simp only [hvec, vecNorm1_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have habs1 : |c1 * u i| = c1 * |u i| := by rw [abs_mul, abs_of_nonneg hc1_nn]
  have habs2 : |c2 * u (i - 1)| = c2 * |u (i - 1)| := by rw [abs_mul, abs_of_nonneg hc2_nn]
  constructor
  · rw [habs1]; refine (mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)).trans ?_
    linarith [abs_nonneg ((c1 * u i - c2 * u (i - 1)) / biInfiniteSpacing blocks chi (i - 1))]
  · have hnum : |c1 * u i - c2 * u (i - 1)| ≤ A_max * (|u i| + |u (i - 1)|) := (abs_sub _ _).trans
      (by rw [habs1, habs2]; nlinarith [abs_nonneg (u i), abs_nonneg (u (i - 1))])
    have hA_nn : 0 ≤ A_max := hc1_nn.trans hc1_le
    have hdiv : |(c1 * u i - c2 * u (i - 1)) / biInfiniteSpacing blocks chi (i - 1)| ≤
        (A_max / sp_min) * (|u i| + |u (i - 1)|) := by
      rw [abs_div, abs_of_pos hsp_pos, div_le_iff₀ hsp_pos]
      calc |c1 * u i - c2 * u (i - 1)| ≤ A_max * (|u i| + |u (i - 1)|) := hnum
        _ = (A_max / sp_min) * (|u i| + |u (i - 1)|) * sp_min := by field_simp [hsp_min.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hsp_ge
            (mul_nonneg (div_nonneg hA_nn hsp_min.le) (by positivity))
    rw [habs1]; have hA1 : c1 * |u i| ≤ A_max * (|u i| + |u (i - 1)|) := by
      nlinarith [abs_nonneg (u i), abs_nonneg (u (i - 1))]
    rw [show A_max * (1 + 1 / sp_min) * (|u i| + |u (i - 1)|) =
      A_max * (|u i| + |u (i - 1)|) + (A_max / sp_min) * (|u i| + |u (i - 1)|) by ring]; linarith

private lemma sq_add_le_two_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma real_jacobi_l2_lower_bound {D : ℕ}
    (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D) (lambda : ℝ)
    (G : Matrix (Fin 2) (Fin 2) ℝ) (sgn : Fin D → ℝ) (B : Fin D → Matrix (Fin 2) (Fin 2) ℝ)
    (hG_det : G.det ≠ 0)
    (hB : ∀ d : Fin D, (sgn d = 1 ∨ sgn d = -1) ∧ (B d).det = 1 ∧
      (∀ i j : Fin 2, 0 < B d i j) ∧ G⁻¹ * blockSymmPropMat (blocks d) lambda * G = sgn d • B d) :
    ∃ K_real : ℝ, 0 < K_real ∧ ∀ u : ℤ → ℝ,
      let f := fun i : ℤ ↦ biInfiniteWeightedOffDiagSeq blocks chi i * u (i + 1) +
        (biInfiniteWeightedDiagSeq blocks chi i - lambda) * u i +
        biInfiniteWeightedOffDiagSeq blocks chi (i - 1) * u (i - 1)
      Summable (fun i : ℤ ↦ u i ^ 2) → Summable (fun i : ℤ ↦ f i ^ 2) →
      ∑' i : ℤ, u i ^ 2 ≤ K_real * ∑' i : ℤ, f i ^ 2 := by
  classical
  let d0 : Fin D := chi 0
  let huniv : (Finset.univ : Finset (Fin D)).Nonempty := ⟨d0, Finset.mem_univ d0⟩
  have hG_unit : IsUnit G.det := IsUnit.mk0 _ hG_det
  obtain ⟨c_u, C_U, hc_u_pos, hstate_bd⟩ := stateVec_norm_bounds d0 blocks chi
  let siteBound (d : Fin D) (k : Fin (blocks d).len) : ℝ :=
    max (matNorm1 ((blocks d).chain.symmPropMatAt k lambda))
      (Real.sqrt ((blocks d).chain.ell k) /
        (Real.sqrt (zeta ((blocks d).chain.gamma k * (blocks d).chain.ell k)) *
          (blocks d).chain.speed k) * ((blocks d).chain.spacing k + 1))
  let blkStep (d : Fin D) : ℝ :=
    max 2 (Finset.univ.sup' ⟨⟨0, (blocks d).len_pos⟩, Finset.mem_univ _⟩ (siteBound d))
  let M_step : ℝ := Finset.univ.sup' huniv blkStep
  have hM_ge : 2 ≤ M_step :=
    (le_max_left 2 _).trans (Finset.le_sup' blkStep (Finset.mem_univ d0))
  have hstep_bd : ∀ (d : Fin D) (k : Fin (blocks d).len),
      matNorm1 ((blocks d).chain.symmPropMatAt k lambda) ≤ M_step ∧
      Real.sqrt ((blocks d).chain.ell k) /
        (Real.sqrt (zeta ((blocks d).chain.gamma k * (blocks d).chain.ell k)) *
          (blocks d).chain.speed k) * ((blocks d).chain.spacing k + 1) ≤ M_step := fun d k ↦
    ⟨((le_max_left _ _).trans ((Finset.le_sup' (siteBound d) (Finset.mem_univ k)).trans
      (le_max_right 2 _))).trans (Finset.le_sup' blkStep (Finset.mem_univ d)),
     ((le_max_right _ _).trans ((Finset.le_sup' (siteBound d) (Finset.mem_univ k)).trans
      (le_max_right 2 _))).trans (Finset.le_sup' blkStep (Finset.mem_univ d))⟩
  let L_max : ℕ := Finset.univ.sup' huniv fun d ↦ (blocks d).len
  have hL_le : ∀ d : Fin D, (blocks d).len ≤ L_max := fun d ↦
    Finset.le_sup' (fun d ↦ (blocks d).len) (Finset.mem_univ d)
  obtain ⟨C_dich, hC_dich_nn, hC_dich⟩ :=
    biInfinite_dichotomy_tsum_uniform d0 (fun d ↦ (hB d).2.1) (fun d ↦ (hB d).2.2.1)
  let K_F : ℝ := (matNorm1 G⁻¹ * (2 * M_step) ^ (L_max + 1)) ^ 2 * (L_max : ℝ)
  let C_1 : ℝ := 2 * (L_max : ℝ) * (M_step ^ L_max * matNorm1 G) ^ 2
  let C_2 : ℝ := 2 * (L_max : ℝ) ^ 2 * ((2 * M_step) ^ (L_max + 1)) ^ 2
  let K_real : ℝ := (C_1 * C_dich * K_F + C_2) / c_u ^ 2 + 1
  have hK_real_pos : 0 < K_real := by
    have := matNorm1_nonneg G; have := matNorm1_nonneg G⁻¹; have : 0 < c_u ^ 2 := by positivity
    dsimp [K_real, C_1, C_2, K_F]; positivity
  have hreal_bound : ∀ u : ℤ → ℝ,
      let f := fun i : ℤ ↦ biInfiniteWeightedOffDiagSeq blocks chi i * u (i + 1) +
        (biInfiniteWeightedDiagSeq blocks chi i - lambda) * u i +
        biInfiniteWeightedOffDiagSeq blocks chi (i - 1) * u (i - 1)
      Summable (fun i : ℤ ↦ u i ^ 2) → Summable (fun i : ℤ ↦ f i ^ 2) →
      ∑' i : ℤ, u i ^ 2 ≤ K_real * ∑' i : ℤ, f i ^ 2 := fun u hu_sum hf_sum ↦ by
    let f := fun i : ℤ ↦ biInfiniteWeightedOffDiagSeq blocks chi i * u (i + 1) +
      (biInfiniteWeightedDiagSeq blocks chi i - lambda) * u i +
      biInfiniteWeightedOffDiagSeq blocks chi (i - 1) * u (i - 1)
    let X (m : ℤ) : Fin 2 → ℝ :=
      G⁻¹.mulVec (biInfStateVec blocks chi u (signedBlockOffset blocks chi m))
    let E (m : ℤ) : Fin 2 → ℝ :=
      biInfStateVec blocks chi u (signedBlockOffset blocks chi (m + 1)) -
        (blockSymmPropMat (blocks (chi m)) lambda).mulVec
          (biInfStateVec blocks chi u (signedBlockOffset blocks chi m))
    let F (m : ℤ) : Fin 2 → ℝ := G⁻¹.mulVec (E m)
    have hstep_XF : ∀ m : ℤ, (sgn (chi m) = 1 ∨ sgn (chi m) = -1) ∧
        X (m + 1) = sgn (chi m) • (B (chi m)).mulVec (X m) + F m := fun m ↦ by
      refine ⟨(hB (chi m)).1, ?_⟩
      calc G⁻¹.mulVec (biInfStateVec blocks chi u (signedBlockOffset blocks chi (m + 1)))
          = G⁻¹.mulVec ((blockSymmPropMat (blocks (chi m)) lambda).mulVec
              (biInfStateVec blocks chi u (signedBlockOffset blocks chi m)) + E m) := by
              dsimp [E]; rw [add_sub_cancel]
        _ = (G⁻¹ * blockSymmPropMat (blocks (chi m)) lambda * G).mulVec (X m) + F m := by
              dsimp [X, F]; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG_unit,
                Matrix.mul_one]
        _ = _ := by rw [(hB (chi m)).2.2.2, Matrix.smul_mulVec]
    have hsumX : Summable (fun m : ℤ ↦ vecNorm1 (X m) ^ 2) := by
      have hinj1 := (signedBlockOffset_strictMono blocks chi).injective
      have hinj2 : Function.Injective (fun m : ℤ ↦ signedBlockOffset blocks chi m - 1) :=
        fun _ _ h ↦ hinj1 (sub_left_inj.mp h)
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
        (((hu_sum.comp_injective hinj1).add (hu_sum.comp_injective hinj2)).mul_left
          (2 * (matNorm1 G⁻¹ * C_U) ^ 2))
      have h1 : vecNorm1 (X m) ≤ (matNorm1 G⁻¹ * C_U) *
          (|u (signedBlockOffset blocks chi m)| + |u (signedBlockOffset blocks chi m - 1)|) :=
        (vecNorm1_mulVec_le _ _).trans (by
          have := (hstate_bd u (signedBlockOffset blocks chi m)).2
          nlinarith [matNorm1_nonneg G⁻¹])
      have hsq : vecNorm1 (X m) ^ 2 ≤ (matNorm1 G⁻¹ * C_U) ^ 2 *
          (2 * |u (signedBlockOffset blocks chi m)| ^ 2 +
            2 * |u (signedBlockOffset blocks chi m - 1)| ^ 2) :=
        (pow_le_pow_left₀ (vecNorm1_nonneg _) h1 2).trans (by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (sq_add_le_two_sq _ _) (sq_nonneg _))
      dsimp only [Function.comp_apply]
      exact hsq.trans_eq (by rw [sq_abs, sq_abs]; ring)
    have hcs_fin : ∀ (m : ℤ) (g : Fin (blocks (chi m)).len → ℝ),
        (∑ k : Fin (blocks (chi m)).len, g k) ^ 2 ≤
          (L_max : ℝ) * ∑ k : Fin (blocks (chi m)).len, g k ^ 2 := fun m g ↦ by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (blocks (chi m)).len))
        (fun _ ↦ (1 : ℝ)) g
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hL_le (chi m)))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hF_pw : ∀ m : ℤ, vecNorm1 (F m) ^ 2 ≤
        K_F * ∑ k : Fin (blocks (chi m)).len, f (signedBlockOffset blocks chi m + (k : ℕ)) ^ 2 :=
      fun m ↦ by
      have hprop := (block_state_prop_bound blocks chi lambda M_step hM_ge hstep_bd u m
        (blocks (chi m)).len le_rfl).1
      rw [← signedBlockOffset_add_one blocks chi m, ← ResonatorChain.totalSymmPropMat_def,
        ← blockSymmPropMat_def] at hprop
      have hpow_le : (2 * M_step) ^ ((blocks (chi m)).len + 1) ≤ (2 * M_step) ^ (L_max + 1) :=
        pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right (hL_le (chi m)) 1)
      have hsum_nn : 0 ≤ ∑ k : Fin (blocks (chi m)).len,
          |f (signedBlockOffset blocks chi m + (k : ℕ))| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hF1 : vecNorm1 (F m) ≤ (matNorm1 G⁻¹ * (2 * M_step) ^ (L_max + 1)) *
          ∑ k : Fin (blocks (chi m)).len, |f (signedBlockOffset blocks chi m + (k : ℕ))| :=
        (vecNorm1_mulVec_le G⁻¹ (E m)).trans
          ((mul_le_mul_of_nonneg_left hprop (matNorm1_nonneg _)).trans
            (by nlinarith [matNorm1_nonneg G⁻¹, mul_le_mul_of_nonneg_right hpow_le hsum_nn]))
      have hcs := hcs_fin m (fun k ↦ |f (signedBlockOffset blocks chi m + (k : ℕ))|)
      simp only [sq_abs] at hcs
      have hF_sq : vecNorm1 (F m) ^ 2 ≤ (matNorm1 G⁻¹ * (2 * M_step) ^ (L_max + 1)) ^ 2 *
          ((L_max : ℝ) * ∑ k : Fin (blocks (chi m)).len,
            f (signedBlockOffset blocks chi m + (k : ℕ)) ^ 2) :=
        (pow_le_pow_left₀ (vecNorm1_nonneg _) hF1 2).trans
          (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
      exact hF_sq.trans_eq (by dsimp [K_F]; ring)
    obtain ⟨hsumB_f, htsumB_f⟩ := summable_blockSum blocks chi (fun _ ↦ sq_nonneg _) hf_sum
    have hsumF : Summable (fun m : ℤ ↦ vecNorm1 (F m) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hF_pw (hsumB_f.mul_left K_F)
    have htsumF : ∑' m : ℤ, vecNorm1 (F m) ^ 2 ≤ K_F * ∑' i : ℤ, f i ^ 2 := by
      have h1 : ∑' m : ℤ, vecNorm1 (F m) ^ 2 ≤ K_F * ∑' m : ℤ, ∑ k : Fin (blocks (chi m)).len,
            f (signedBlockOffset blocks chi m + (k : ℕ)) ^ 2 := by
        simpa [tsum_mul_left] using hsumF.tsum_le_tsum hF_pw (hsumB_f.mul_left K_F)
      have hKF_nn : 0 ≤ K_F := by have := matNorm1_nonneg G⁻¹; dsimp [K_F]; positivity
      exact h1.trans (mul_le_mul_of_nonneg_left htsumB_f hKF_nn)
    have hdich : ∑' m : ℤ, vecNorm1 (X m) ^ 2 ≤ C_dich * (K_F * ∑' i : ℤ, f i ^ 2) :=
      (hC_dich hstep_XF hsumX hsumF).trans (mul_le_mul_of_nonneg_left htsumF hC_dich_nn)
    have hblk_u : ∀ m : ℤ, c_u ^ 2 * ∑ k : Fin (blocks (chi m)).len,
            u (signedBlockOffset blocks chi m + (k : ℕ)) ^ 2 ≤ C_1 * vecNorm1 (X m) ^ 2 +
          C_2 * ∑ r : Fin (blocks (chi m)).len,
            f (signedBlockOffset blocks chi m + (r : ℕ)) ^ 2 := fun m ↦ by
      set im := signedBlockOffset blocks chi m
      have hX_norm : vecNorm1 (biInfStateVec blocks chi u im) ≤ matNorm1 G * vecNorm1 (X m) := by
        rw [show biInfStateVec blocks chi u im = G.mulVec (X m) from by
          dsimp [X, im]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_unit,
            Matrix.one_mulVec]]
        exact vecNorm1_mulVec_le G (X m)
      have hsite : ∀ k : Fin (blocks (chi m)).len, (c_u * |u (im + (k : ℕ))|) ^ 2 ≤
          2 * (M_step ^ L_max * matNorm1 G) ^ 2 * vecNorm1 (X m) ^ 2 +
            2 * ((2 * M_step) ^ (L_max + 1)) ^ 2 * (L_max : ℝ) *
              ∑ r : Fin (blocks (chi m)).len, f (im + (r : ℕ)) ^ 2 := fun k ↦ by
        obtain ⟨herr_k, hhom_k⟩ :=
          block_state_prop_bound blocks chi lambda M_step hM_ge hstep_bd u m k k.2.le
        set w := ((blocks (chi m)).chain.symmPropPrefix lambda k).mulVec
          (biInfStateVec blocks chi u im)
        have htri := vecNorm1_add_le (biInfStateVec blocks chi u (im + (k : ℕ)) - w) w
        rw [sub_add_cancel] at htri
        have hM_le : M_step ^ (k : ℕ) ≤ M_step ^ L_max :=
          pow_le_pow_right₀ (by linarith) (Nat.le_trans k.2.le (hL_le (chi m)))
        have h2M_le : (2 * M_step) ^ ((k : ℕ) + 1) ≤ (2 * M_step) ^ (L_max + 1) :=
          pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right (k.2.le.trans (hL_le _)) 1)
        have hsum_nn : 0 ≤ ∑ r : Fin (blocks (chi m)).len, |f (im + (r : ℕ))| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hhom' : M_step ^ (k : ℕ) * vecNorm1 (biInfStateVec blocks chi u im) ≤
            (M_step ^ L_max * matNorm1 G) * vecNorm1 (X m) :=
          (mul_le_mul hM_le hX_norm (vecNorm1_nonneg _) (by positivity)).trans_eq
            (mul_assoc _ _ _).symm
        have herr' := mul_le_mul_of_nonneg_right h2M_le hsum_nn
        have hcu_lin : c_u * |u (im + (k : ℕ))| ≤ (M_step ^ L_max * matNorm1 G) * vecNorm1 (X m) +
            (2 * M_step) ^ (L_max + 1) * ∑ r : Fin (blocks (chi m)).len, |f (im + (r : ℕ))| := by
          have := (hstate_bd u (im + (k : ℕ))).1; linarith
        have hsq1 := (pow_le_pow_left₀ (by positivity) hcu_lin 2).trans (sq_add_le_two_sq _ _)
        have hcs := hcs_fin m (fun r ↦ |f (im + (r : ℕ))|); simp only [sq_abs] at hcs
        have : 0 ≤ 2 * ((2 * M_step) ^ (L_max + 1)) ^ 2 := by positivity
        rw [mul_pow, mul_pow] at hsq1; nlinarith [hsq1, hcs]
      have hsum_k : c_u ^ 2 * ∑ k : Fin (blocks (chi m)).len, u (im + (k : ℕ)) ^ 2 ≤
          ((blocks (chi m)).len : ℝ) *
            (2 * (M_step ^ L_max * matNorm1 G) ^ 2 * vecNorm1 (X m) ^ 2 +
              2 * ((2 * M_step) ^ (L_max + 1)) ^ 2 * (L_max : ℝ) *
                ∑ r : Fin (blocks (chi m)).len, f (im + (r : ℕ)) ^ 2) := by
        calc c_u ^ 2 * ∑ k : Fin (blocks (chi m)).len, u (im + (k : ℕ)) ^ 2
            = ∑ k : Fin (blocks (chi m)).len, (c_u * |u (im + (k : ℕ))|) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, sq_abs]
          _ ≤ ∑ _k : Fin (blocks (chi m)).len, _ := Finset.sum_le_sum fun k _ ↦ hsite k
          _ = _ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hlen : ((blocks (chi m)).len : ℝ) ≤ L_max := Nat.cast_le.mpr (hL_le (chi m))
      have hbox_nn : 0 ≤ 2 * (M_step ^ L_max * matNorm1 G) ^ 2 * vecNorm1 (X m) ^ 2 +
          2 * ((2 * M_step) ^ (L_max + 1)) ^ 2 * (L_max : ℝ) *
            ∑ r : Fin (blocks (chi m)).len, f (im + (r : ℕ)) ^ 2 := by
        have : 0 ≤ ∑ r : Fin (blocks (chi m)).len, f (im + (r : ℕ)) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        positivity
      exact hsum_k.trans ((mul_le_mul_of_nonneg_right hlen hbox_nn).trans_eq (by
        dsimp [C_1, C_2]; ring))
    obtain ⟨hsumB_u, _⟩ := summable_blockSum blocks chi (fun _ ↦ sq_nonneg _) hu_sum
    have htsum_u_le := tsum_le_tsum_blockSum blocks chi (fun _ ↦ sq_nonneg _) hsumB_u
    have hts := (hsumB_u.mul_left (c_u ^ 2)).tsum_le_tsum hblk_u
      ((hsumX.mul_left C_1).add (hsumB_f.mul_left C_2))
    rw [tsum_mul_left, (hsumX.mul_left C_1).tsum_add (hsumB_f.mul_left C_2),
      tsum_mul_left, tsum_mul_left] at hts
    have hC1_nn : 0 ≤ C_1 := by have := matNorm1_nonneg G; dsimp [C_1]; positivity
    have hC2_nn : 0 ≤ C_2 := by dsimp [C_2]; positivity
    have hcomb : c_u ^ 2 * ∑' i : ℤ, u i ^ 2 ≤ (C_1 * C_dich * K_F + C_2) * ∑' i : ℤ, f i ^ 2 := by
      have := mul_le_mul_of_nonneg_left htsum_u_le (sq_nonneg c_u)
      have := mul_le_mul_of_nonneg_left hdich hC1_nn
      have := mul_le_mul_of_nonneg_left htsumB_f hC2_nn
      linarith
    have hf_tsum_nn : 0 ≤ ∑' i : ℤ, f i ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    have hcu2 : 0 < c_u ^ 2 := sq_pos_of_pos hc_u_pos
    calc ∑' i : ℤ, u i ^ 2
        ≤ (C_1 * C_dich * K_F + C_2) / c_u ^ 2 * ∑' i : ℤ, f i ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hcu2]; linarith
      _ ≤ K_real * ∑' i : ℤ, f i ^ 2 := by dsimp [K_real]; nlinarith
  exact ⟨K_real, hK_real_pos, hreal_bound⟩

private lemma exists_lower_bound_infiniteSymmWeightedJacobi {D : ℕ}
    (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D) (lambda : ℝ)
    (G : Matrix (Fin 2) (Fin 2) ℝ) (sgn : Fin D → ℝ) (B : Fin D → Matrix (Fin 2) (Fin 2) ℝ)
    (hG_det : G.det ≠ 0)
    (hB : ∀ d : Fin D, (sgn d = 1 ∨ sgn d = -1) ∧ (B d).det = 1 ∧
      (∀ i j : Fin 2, 0 < B d i j) ∧ G⁻¹ * blockSymmPropMat (blocks d) lambda * G = sgn d • B d) :
    ∃ c : ℝ, 0 < c ∧ ∀ ψ : lp (fun _ : ℤ ↦ ℂ) 2,
      c * ‖ψ‖ ≤ ‖(infiniteSymmWeightedJacobi blocks chi -
        (lambda : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) ψ‖ := by
  obtain ⟨K_real, hK_real_pos, hreal_bound⟩ :=
    real_jacobi_l2_lower_bound blocks chi lambda G sgn B hG_det hB
  refine ⟨1 / Real.sqrt K_real, by positivity, fun ψ ↦ ?_⟩
  set A := infiniteSymmWeightedJacobi blocks chi
  set φ := (A - (lambda : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) ψ
  let u_re : ℤ → ℝ := fun i ↦ (ψ i).re
  let u_im : ℤ → ℝ := fun i ↦ (ψ i).im
  let f_re := fun i : ℤ ↦ biInfiniteWeightedOffDiagSeq blocks chi i * u_re (i + 1) +
    (biInfiniteWeightedDiagSeq blocks chi i - lambda) * u_re i +
    biInfiniteWeightedOffDiagSeq blocks chi (i - 1) * u_re (i - 1)
  let f_im := fun i : ℤ ↦ biInfiniteWeightedOffDiagSeq blocks chi i * u_im (i + 1) +
    (biInfiniteWeightedDiagSeq blocks chi i - lambda) * u_im i +
    biInfiniteWeightedOffDiagSeq blocks chi (i - 1) * u_im (i - 1)
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2real : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hnorm_sum : ∀ w : lp (fun _ : ℤ ↦ ℂ) 2,
      Summable (fun i : ℤ ↦ (w i).re ^ 2) ∧ Summable (fun i : ℤ ↦ (w i).im ^ 2) ∧
      ‖w‖ ^ 2 = (∑' i : ℤ, (w i).re ^ 2) + ∑' i : ℤ, (w i).im ^ 2 := fun w ↦ by
    have hsw : Summable (fun i : ℤ ↦ ‖w i‖ ^ 2) := by
      simpa [h2real] using (lp.memℓp w).summable hp2
    have hre : Summable (fun i : ℤ ↦ (w i).re ^ 2) := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun i ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith) hsw
    have him : Summable (fun i : ℤ ↦ (w i).im ^ 2) := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun i ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith) hsw
    have hnw : ‖w‖ ^ 2 = ∑' i : ℤ, ‖w i‖ ^ 2 := by simpa [h2real] using lp.norm_rpow_eq_tsum hp2 w
    have hsplit : (fun i : ℤ ↦ ‖w i‖ ^ 2) = fun i ↦ (w i).re ^ 2 + (w i).im ^ 2 := by
      ext i; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    exact ⟨hre, him, by rw [hnw, hsplit, hre.tsum_add him]⟩
  have hφ_coord : ∀ i : ℤ, (φ i).re = f_re i ∧ (φ i).im = f_im i := fun i ↦ by
    have h1 : φ i = A ψ i - (lambda : ℂ) * ψ i := rfl
    have hval : φ i = (biInfiniteWeightedOffDiagSeq blocks chi i : ℂ) * ψ (i + 1) +
        ((biInfiniteWeightedDiagSeq blocks chi i - lambda : ℝ) : ℂ) * ψ i +
        (biInfiniteWeightedOffDiagSeq blocks chi (i - 1) : ℂ) * ψ (i - 1) := by
      rw [h1, show A = infiniteSymmWeightedJacobi blocks chi from rfl,
        infiniteSymmWeightedJacobi_apply, Complex.ofReal_sub]; ring
    rw [hval]; simp [f_re, f_im, u_re, u_im]
  obtain ⟨hψ_re, hψ_im, hψ_norm⟩ := hnorm_sum ψ; obtain ⟨hφ_re, hφ_im, hφ_norm⟩ := hnorm_sum φ
  have hre_sum : Summable (fun i : ℤ ↦ f_re i ^ 2) :=
    (show (fun i ↦ f_re i ^ 2) = fun i ↦ (φ i).re ^ 2 from
      funext fun i ↦ by rw [(hφ_coord i).1]) ▸ hφ_re
  have him_sum : Summable (fun i : ℤ ↦ f_im i ^ 2) :=
    (show (fun i ↦ f_im i ^ 2) = fun i ↦ (φ i).im ^ 2 from
      funext fun i ↦ by rw [(hφ_coord i).2]) ▸ hφ_im
  have hre_le := hreal_bound u_re hψ_re hre_sum; have him_le := hreal_bound u_im hψ_im him_sum
  have hre_tsum : ∑' i : ℤ, f_re i ^ 2 = ∑' i : ℤ, (φ i).re ^ 2 :=
    tsum_congr fun i ↦ by rw [(hφ_coord i).1]
  have him_tsum : ∑' i : ℤ, f_im i ^ 2 = ∑' i : ℤ, (φ i).im ^ 2 :=
    tsum_congr fun i ↦ by rw [(hφ_coord i).2]
  have hsq_norm : ‖ψ‖ ^ 2 ≤ K_real * ‖φ‖ ^ 2 := by
    rw [hψ_norm, hφ_norm, ← hre_tsum, ← him_tsum]; linarith
  have hsq_c : (1 / Real.sqrt K_real * ‖ψ‖) ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hK_real_pos.le, one_div, ← div_eq_inv_mul,
      div_le_iff₀ hK_real_pos]; linarith
  nlinarith [norm_nonneg ψ, norm_nonneg φ, Real.sqrt_pos.mpr hK_real_pos]

/-! ### Theorem 4.1: Nonreciprocal Saxon--Hutner Bandgap Theorem -/

/-- Complex spectral statement of Theorem 4.1: if $\lambda$ lies in the
shared bandgap of a finite block family and all sink fixed points lie in a single connected
subset $C \subseteq \mathbb{R}\mathbb{P}^1 \setminus \{s(\tilde{P}_{B_d}(\lambda))\}$, then
$(\lambda : \mathbb{C}) \notin \sigma(\mathcal{V}^{1/2}\mathcal{J}^\gamma\mathcal{V}^{1/2})$.
-/
theorem saxon_hutner_bandgap_complex {D : ℕ} (hD : 0 < D)
    (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D) (lambda : ℝ)
    (hgap : SharedBandgap blocks lambda)
    {C : Set (ℙ ℝ (Fin 2 → ℝ))} (hC_conn : IsConnected C)
    (hC_disj : C ⊆ (Set.range fun d : Fin D ↦ sourceFixedPoint (blocks d) lambda (hgap d))ᶜ)
    (hC_sink : ∀ d : Fin D, sinkFixedPoint (blocks d) lambda (hgap d) ∈ C) :
    (lambda : ℂ) ∉ spectrum ℂ (infiniteSymmWeightedJacobi blocks chi) := by
  let d0 : Fin D := ⟨0, hD⟩
  obtain ⟨G, sgn, B, hG_det, hB⟩ :=
    exists_conj_pos_sl_of_sink_connected d0 blocks lambda hgap hC_conn hC_disj hC_sink
  obtain ⟨c, hc_pos, hbound⟩ :=
    exists_lower_bound_infiniteSymmWeightedJacobi blocks chi lambda G sgn B hG_det hB
  set A := infiniteSymmWeightedJacobi blocks chi
  set T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := A - (lambda : ℂ) • 1
  have hT_sa : IsSelfAdjoint T := by
    have hA_sa := isSelfAdjoint_infiniteSymmWeightedJacobi blocks chi
    rw [IsSelfAdjoint, star_sub, hA_sa.star_eq, star_smul, star_one, Complex.star_def,
      Complex.conj_ofReal]
  have hunit : IsUnit T := isUnit_of_isSelfAdjoint_of_forall_le_norm hT_sa hc_pos hbound
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
  have hneg : (lambda : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) - A = -T := by
    dsimp [T]; abel
  rw [hneg]; exact hunit.neg

/-- Theorem 4.1: if $\lambda$ lies in the shared bandgap of
$B_0, \dots, B_{D-1}$ and all sink fixed points $u(\tilde{P}_{B_d}(\lambda))$ lie in a connected
subset $C \subseteq \mathbb{R}\mathbb{P}^1 \setminus \{s(\tilde{P}_{B_d}(\lambda))\}$, then
$\lambda \notin \sigma(\mathcal{V}^{1/2}\mathcal{J}^\gamma\mathcal{V}^{1/2})$ for every
bi-infinite disorder sequence $\chi \in \mathbb{L}_D(\mathbb{Z})$. -/
theorem saxon_hutner_bandgap {D : ℕ} (hD : 0 < D)
    (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D) (lambda : ℝ)
    (hgap : SharedBandgap blocks lambda)
    {C : Set (ℙ ℝ (Fin 2 → ℝ))} (hC_conn : IsConnected C)
    (hC_disj : C ⊆ (Set.range fun d : Fin D ↦ sourceFixedPoint (blocks d) lambda (hgap d))ᶜ)
    (hC_sink : ∀ d : Fin D, sinkFixedPoint (blocks d) lambda (hgap d) ∈ C) :
    lambda ∉ spectrum ℝ (infiniteSymmWeightedJacobi blocks chi) := by
  intro hmem
  have hmemC : (lambda : ℂ) ∈ spectrum ℂ (infiniteSymmWeightedJacobi blocks chi) := by
    rw [spectrum_complex_infiniteSymmWeightedJacobi]; exact ⟨lambda, hmem, rfl⟩
  exact saxon_hutner_bandgap_complex hD blocks chi lambda hgap hC_conn hC_disj hC_sink hmemC

/-- Equivalent `connectedComponentIn` formulation of Theorem 4.1. -/
theorem saxon_hutner_bandgap_of_connectedComponentIn {D : ℕ} (hD : 0 < D)
    (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D) (lambda : ℝ)
    (hgap : SharedBandgap blocks lambda)
    (hmem : ∀ d : Fin D, sinkFixedPoint (blocks d) lambda (hgap d) ∈
      (Set.range fun d' : Fin D ↦ sourceFixedPoint (blocks d') lambda (hgap d'))ᶜ)
    (hcomp : ∀ d₁ d₂ : Fin D,
      connectedComponentIn
          (Set.range fun d' : Fin D ↦ sourceFixedPoint (blocks d') lambda (hgap d'))ᶜ
          (sinkFixedPoint (blocks d₁) lambda (hgap d₁)) =
        connectedComponentIn
          (Set.range fun d' : Fin D ↦ sourceFixedPoint (blocks d') lambda (hgap d'))ᶜ
          (sinkFixedPoint (blocks d₂) lambda (hgap d₂))) :
    lambda ∉ spectrum ℝ (infiniteSymmWeightedJacobi blocks chi) := by
  obtain ⟨C, hC_conn, hC_disj, hC_sink⟩ :=
    (sinkFixedPoint_same_connectedComponent_iff hD blocks lambda hgap).mpr ⟨hmem, hcomp⟩
  exact saxon_hutner_bandgap hD blocks chi lambda hgap hC_conn hC_disj hC_sink

/-- Corollary of the nonreciprocal Saxon--Hutner bandgap theorem:
every frequency in the shared bandgap of `standardBlocks gamma` lies outside the real spectrum of
$\mathcal{V}^{1/2}\mathcal{J}^\gamma\mathcal{V}^{1/2}$ for every bi-infinite sequence
$\chi \in \mathbb{L}_2(\mathbb{Z})$. -/
theorem standardBlocks_sharedBandgap_notMem_spectrum (gamma : ℝ) (chi : BiInfiniteBlockSeq 2)
    (lambda : ℝ) (hgap : SharedBandgap (standardBlocks gamma) lambda) :
    lambda ∉ spectrum ℝ (infiniteSymmWeightedJacobi (standardBlocks gamma) chi) := by
  obtain ⟨C, hC_conn, hC_disj, hC_sink⟩ := standardBlocks_source_sink_aligned gamma lambda hgap
  exact saxon_hutner_bandgap zero_lt_two (standardBlocks gamma) chi lambda hgap
    hC_conn hC_disj hC_sink

end Papers.arxiv_2507_02096
