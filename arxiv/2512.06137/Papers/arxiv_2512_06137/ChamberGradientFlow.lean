module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06137.ChamberSubmersion
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Boundary Continuity, Infinite-Depth Metrics, and Gradient Flow Pushforward

Continuous extension of `g^N_σ` to the closed singular-value chamber `svChamber d`,
non-differentiability of `singularValues` across repeated singular values, infinite-depth limits
`N g^N_σ → g^∞_σ` and `N g^N → g^∞` (Remark 1.4), and coordinate gradient flow equations and
pushforward under `σ : (𝔐_reg, g^N) → (𝒮_d^∘, g^N_σ)` (Lemma 2.5) (`arXiv:2512.06137v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06137.continuousOn_chamberMetricBilin_svChamber`,
  `Papers.arxiv_2512_06137.continuousOn_chamberMetric_svChamber`,
  `Papers.arxiv_2512_06137.not_differentiableAt_singularValues_one`: boundary extension of
  `g^N_σ` and non-differentiability of ordered singular values at `1` (`2 ≤ d`).
* `Papers.arxiv_2512_06137.chamberMetricInf`, `Papers.arxiv_2512_06137.dlnMetricInfWeight`,
  `Papers.arxiv_2512_06137.dlnMetricInf`,
  `Papers.arxiv_2512_06137.tendsto_mul_chamberMetric`,
  `Papers.arxiv_2512_06137.tendsto_mul_dlnMetric`,
  `Papers.arxiv_2512_06137.dlnMetricInf_eq_of_isFullSVD`: infinite-depth limiting Riemannian
  metrics `g^∞_σ` and `g^∞`.
* `Papers.arxiv_2512_06137.mgradient_posOrthantManifold_coord`,
  `Papers.arxiv_2512_06137.mgradient_svChamberManifold_coord`,
  `Papers.arxiv_2512_06137.neg_mgradient_freeEnergyChamber_coord`,
  `Papers.arxiv_2512_06137.diagonal_neg_mgradient_freeEnergyChamber`,
  `Papers.arxiv_2512_06137.mfderiv_mgradient_regular_comp`,
  `Papers.arxiv_2512_06137.mfderiv_mgradient_regular_comp_singularValues`: gradient flow
  coordinate equations and Riemannian gradient pushforward under `σ`.

## Source correspondence

* Section 1 (`\label{subsec:results}`, `chen_kotwal_menon-v2.tex`, lines 296–309): Remark 1.4.
* Section 2 (`\label{sec:geometry}`, `chen_kotwal_menon-v2.tex`, lines 555–625): Remark after
  Lemma 2.3 (`\label{lem:SV-submersion}`) and Subsection 2.4 (Lemma 2.5
  `\label{lem:GF-pushforward}`, Eqs. `\label{eq:flow}`, `\label{eq:gradflow-matrix}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Bundle Filter Function Manifold Matrix TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix.Norms.Frobenius Topology

/-! ### 1. Boundary Continuity and Non-Smoothness Across Coincidences -/

/-- Continuous extension of `chamberMetricBilin N d` from `𝒮_d^∘` to all of `svChamber d`. -/
theorem continuousOn_chamberMetricBilin_svChamber (N d : ℕ) :
    ContinuousOn (chamberMetricBilin N d) (svChamber d) :=
  (contDiffOn_chamberMetricBilin N d (k := 1)).continuousOn.mono
    fun _ h ↦ mem_posOrthantOpen_iff.mpr (mem_svChamber_iff.mp h).2

/-- Continuous extension of `chamberMetric N d · v w` from `𝒮_d^∘` to all of `svChamber d`. -/
theorem continuousOn_chamberMetric_svChamber (N d : ℕ) (v w : Fin d → ℝ) :
    ContinuousOn (fun σ : Fin d → ℝ ↦ chamberMetric N d σ v w) (svChamber d) :=
  (((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
    (ContinuousLinearMap.apply ℝ ((Fin d → ℝ) →L[ℝ] ℝ) v).continuous).comp_continuousOn
      (continuousOn_chamberMetricBilin_svChamber N d)).congr
    fun σ _ ↦ (chamberMetricBilin_apply N d σ v w).symm

private lemma permMatrix_mem_orthogonalGroup {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm.permMatrix ℝ σ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix]
  change σ.toPEquiv.toMatrix * (σ⁻¹).toPEquiv.toMatrix = 1
  rw [PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp [Matrix.submatrix_apply, PEquiv.toMatrix_apply, Matrix.one_apply, Equiv.Perm.inv_def]

/-- Non-smoothness across repeated singular values (Remark after Lemma 2.3): for `2 ≤ d`, the
ordered top singular value `X ↦ singularValues X ⟨0, _⟩` is not Fréchet differentiable at `1`. -/
theorem not_differentiableAt_singularValues_one {d : ℕ} (hd : 2 ≤ d) :
    ¬ DifferentiableAt ℝ
      (fun X : Matrix (Fin d) (Fin d) ℝ ↦ singularValues X ⟨0, by omega⟩) 1 := by
  intro hdiff
  let i₀ : Fin d := ⟨0, by omega⟩
  let iLast : Fin d := ⟨d - 1, by omega⟩
  have hi₀_ne : i₀ ≠ iLast := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [i₀, iLast] at hv; omega
  let γ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ 1 + t • Matrix.single i₀ i₀ (1 : ℝ)
  have hγ0 : γ 0 = 1 := by simp [γ]
  have hγ_diag :
      ∀ t : ℝ, γ t = Matrix.diagonal (fun i : Fin d ↦ if i = i₀ then 1 + t else 1) := by
    intro t; ext a b
    simp only [γ, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; by_cases ha : a = i₀ <;> simp [ha, eq_comm]
    · simp [hab, show ¬ (i₀ = a ∧ i₀ = b) from fun h ↦ hab (h.1.symm.trans h.2)]
  have hγ_nonneg : ∀ t : ℝ, 0 ≤ t → singularValues (γ t) i₀ = 1 + t := fun t ht ↦ by
    rw [hγ_diag t, singularValues_diagonal]
    · simp
    · intro a b hab; by_cases hb : b = i₀
      · have ha : a = i₀ :=
          Fin.ext (by have := congrArg Fin.val hb; dsimp [i₀] at *; omega)
        simp [ha, hb]
      · by_cases ha : a = i₀ <;> simp [ha, hb, ht]
    · intro i; split_ifs <;> linarith
  have hγ_nonpos : ∀ t : ℝ, -1 < t → t ≤ 0 → singularValues (γ t) i₀ = 1 := fun t ht1 ht0 ↦ by
    let σ_perm := Equiv.swap i₀ iLast
    let s : Fin d → ℝ := fun k ↦ if k = iLast then 1 + t else 1
    have hdiag_eq :
        γ t = σ_perm.permMatrix ℝ * Matrix.diagonal s * (σ_perm.permMatrix ℝ)ᵀ := by
      rw [hγ_diag t, Matrix.transpose_permMatrix]
      change Matrix.diagonal (fun i ↦ if i = i₀ then 1 + t else 1) =
        σ_perm.toPEquiv.toMatrix * Matrix.diagonal s * (σ_perm.symm).toPEquiv.toMatrix
      rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm]
      ext a b
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, s, σ_perm, Equiv.swap_apply_eq_iff]
    rw [hdiag_eq, singularValues_orthogonal_mul (permMatrix_mem_orthogonalGroup σ_perm)
      (by rw [Matrix.transpose_permMatrix]; exact permMatrix_mem_orthogonalGroup σ_perm⁻¹),
      singularValues_diagonal]
    · dsimp only [s]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hi₀_ne h)
    · intro a b hab; by_cases ha : a = iLast
      · have hb : b = iLast := by
          have := congrArg Fin.val ha; have hlt := b.2; dsimp [iLast] at *
          exact Fin.ext (by omega)
        simp [s, ha, hb]
      · by_cases hb : b = iLast <;> simp [s, ha, hb, ht0]
    · intro i; dsimp only [s]; split_ifs <;> linarith
  have hg_deriv : HasDerivAt (fun t : ℝ ↦ singularValues (γ t) i₀)
      (fderiv ℝ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ singularValues X i₀) 1
        (Matrix.single i₀ i₀ (1 : ℝ))) 0 := by
    have hd1 :
        DifferentiableAt ℝ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ singularValues X i₀) (γ 0) :=
      by rwa [hγ0]
    have hγ_d : HasDerivAt γ (Matrix.single i₀ i₀ (1 : ℝ)) 0 := by
      simpa [γ] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single i₀ i₀ (1 : ℝ))).const_add
          (1 : Matrix (Fin d) (Fin d) ℝ)
    simpa only [Function.comp_def, hγ0] using hd1.hasFDerivAt.comp_hasDerivAt 0 hγ_d
  set c := fderiv ℝ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ singularValues X i₀) 1
    (Matrix.single i₀ i₀ (1 : ℝ))
  have hg0 : singularValues (γ 0) i₀ = 1 := by simpa using hγ_nonneg 0 le_rfl
  let seqPos : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hseq0 : Tendsto seqPos atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by dsimp [seqPos]; push_cast; ring
  have hlim : ∀ (s : ℕ → ℝ), Tendsto s atTop (𝓝 0) → (∀ n, s n ≠ 0) → ∀ v : ℝ,
      (∀ n, (s n)⁻¹ • (singularValues (γ (s n)) i₀ - singularValues (γ 0) i₀) = v) → c = v :=
    fun s hs0 hs_ne v hval ↦ tendsto_nhds_unique
      ((hg_deriv.tendsto_slope_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        _ hs0 (Filter.Eventually.of_forall hs_ne))).congr fun n ↦ by
          dsimp [Function.comp_def]; rw [zero_add, ← smul_eq_mul, hval n]) tendsto_const_nhds
  have hc1 : c = 1 := hlim seqPos hseq0 (fun n ↦ by dsimp [seqPos]; positivity) 1 fun n ↦ by
    have hpos : 0 < seqPos n := by dsimp [seqPos]; positivity
    rw [hγ_nonneg (seqPos n) hpos.le, hg0, smul_eq_mul, add_sub_cancel_left,
      inv_mul_cancel₀ hpos.ne']
  have hc0 : c = 0 := hlim (fun n ↦ -seqPos n) (by simpa using hseq0.neg)
    (fun n ↦ neg_ne_zero.mpr (by dsimp [seqPos]; positivity)) 0 fun n ↦ by
      have hpos : 0 < seqPos n := by dsimp [seqPos]; positivity
      have hle1 : seqPos n < 1 := by
        dsimp [seqPos]; rw [div_lt_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [hγ_nonpos (-seqPos n) (by linarith) (by linarith), hg0, sub_self, smul_zero]
  linarith [hc1.symm.trans hc0]

/-! ### 2. Infinite-Depth Metric Limits (`Remark 1.4`) -/

private lemma tendsto_sum_finset {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset α) {f : α → ℕ → β} {l : α → β}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_rpow_two_div_nat_sub_two {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun N : ℕ ↦ a ^ ((2 : ℝ) / (N : ℝ) - 2)) atTop (𝓝 (a ^ (-2 : ℝ))) :=
  (Real.continuousAt_const_rpow ha).tendsto.comp <| by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sub
      (tendsto_const_nhds (x := (2 : ℝ)))

/-- Infinite-depth limiting chamber metric `g^∞_σ(v, w) = ∑_{i=1}^d σ_i^{-2} v_i w_i`
(Remark 1.4, Eq. `\label{eq:g-infty-sigma}`). -/
def chamberMetricInf (d : ℕ) (σ v w : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (σ i) ^ (-2 : ℝ) * v i * w i

/-- Definitional expansion of `chamberMetricInf`. -/
theorem chamberMetricInf_def (d : ℕ) (σ v w : Fin d → ℝ) :
    chamberMetricInf d σ v w = ∑ i : Fin d, (σ i) ^ (-2 : ℝ) * v i * w i := by rfl

/-- Infinite-depth rescaled limit `N g^N_σ(v, w) → g^∞_σ(v, w)` as `N → ∞` on `(0, ∞)^d`
(Remark 1.4, lines 296–309). -/
theorem tendsto_mul_chamberMetric (d : ℕ) {σ : Fin d → ℝ} (hpos : ∀ i : Fin d, 0 < σ i)
    (v w : Fin d → ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * chamberMetric N d σ v w)
      atTop (𝓝 (chamberMetricInf d σ v w)) := by
  have hterm : ∀ i : Fin d,
      Tendsto (fun N : ℕ ↦ (N : ℝ) * (((N : ℝ)⁻¹ * σ i ^ ((2 : ℝ) / N - 2)) * v i * w i))
        atTop (𝓝 ((σ i) ^ (-2 : ℝ) * v i * w i)) := fun i ↦ by
    refine (((tendsto_rpow_two_div_nat_sub_two (hpos i).ne').mul
      (tendsto_const_nhds (x := v i))).mul (tendsto_const_nhds (x := w i))).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc σ i ^ ((2 : ℝ) / N - 2) * v i * w i
        = ((N : ℝ) * (N : ℝ)⁻¹) * (σ i ^ ((2 : ℝ) / N - 2) * v i * w i) := by
          rw [mul_inv_cancel₀ hN0, one_mul]
      _ = (N : ℝ) * (((N : ℝ)⁻¹ * σ i ^ ((2 : ℝ) / N - 2)) * v i * w i) := by ring
  rw [chamberMetricInf_def]
  exact (tendsto_sum_finset Finset.univ fun i _ ↦ hterm i).congr fun N ↦ by
    rw [chamberMetric_def, Finset.mul_sum]

/-- Infinite-depth SVD metric weight: `a^{-2}` when `a = b`, and
`(log(a^2) - log(b^2)) / (a^2 - b^2)` when `a ≠ b`. -/
def dlnMetricInfWeight (a b : ℝ) : ℝ :=
  if a = b then a ^ (-2 : ℝ) else (Real.log (a ^ 2) - Real.log (b ^ 2)) / (a ^ 2 - b ^ 2)

/-- Definitional expansion of `dlnMetricInfWeight`. -/
theorem dlnMetricInfWeight_def (a b : ℝ) :
    dlnMetricInfWeight a b =
      if a = b then a ^ (-2 : ℝ) else (Real.log (a ^ 2) - Real.log (b ^ 2)) / (a ^ 2 - b ^ 2) := by
  rfl

@[simp]
theorem dlnMetricInfWeight_self (a : ℝ) : dlnMetricInfWeight a a = a ^ (-2 : ℝ) := by
  simp [dlnMetricInfWeight_def]

theorem dlnMetricInfWeight_of_ne {a b : ℝ} (hab : a ≠ b) :
    dlnMetricInfWeight a b = (Real.log (a ^ 2) - Real.log (b ^ 2)) / (a ^ 2 - b ^ 2) := by
  simp [dlnMetricInfWeight_def, hab]

/-- Infinite-depth limiting matrix Riemannian metric `g^∞_X(Z₁, Z₂)` on `GL (Fin d) ℝ`
(Remark 1.4, line 307). -/
def dlnMetricInf (d : ℕ) (X : GL (Fin d) ℝ)
    (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let D := Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)
  let σ := singularValues (X : Matrix (Fin d) (Fin d) ℝ)
  ∑ k : Fin d, ∑ l : Fin d,
    dlnMetricInfWeight (σ k) (σ l) *
      (D.Uᵀ * Z₁ * D.V) k l * (D.Uᵀ * Z₂ * D.V) k l

/-- Definitional expansion of `dlnMetricInf`. -/
theorem dlnMetricInf_def (d : ℕ) (X : GL (Fin d) ℝ) (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricInf d X Z₁ Z₂ =
      let D := Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)
      let σ := singularValues (X : Matrix (Fin d) (Fin d) ℝ)
      ∑ k : Fin d, ∑ l : Fin d,
        dlnMetricInfWeight (σ k) (σ l) *
          (D.Uᵀ * Z₁ * D.V) k l * (D.Uᵀ * Z₂ * D.V) k l := by rfl

private lemma rpow_one_div_sq_props {x : ℝ} (hx : 0 < x) {N : ℕ} (hN0 : (N : ℝ) ≠ 0) :
    (x ^ ((1 : ℝ) / N)) ^ 2 = (x ^ 2) ^ ((1 : ℝ) / N) ∧ (x ^ ((1 : ℝ) / N)) ^ (2 * N) = x ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hx.le]; congr 1; ring
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    have hexp : (1 : ℝ) / (N : ℝ) * ((2 * N : ℕ) : ℝ) = (2 : ℕ) := by push_cast; field_simp [hN0]
    rw [hexp, Real.rpow_natCast]

private lemma tendsto_natCast_div_phiN {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / phiN N (a ^ ((1 : ℝ) / N)) (b ^ ((1 : ℝ) / N)))
      atTop (𝓝 (dlnMetricInfWeight a b)) := by
  by_cases hab : a = b
  · subst hab; rw [dlnMetricInfWeight_self]
    refine (tendsto_rpow_two_div_nat_sub_two ha.ne').congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [phiN_diag hN]
    have hpow : (a ^ ((1 : ℝ) / N)) ^ (2 * N - 2) = a ^ (2 - (2 : ℝ) / N) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
      congr 1; rw [Nat.cast_sub (by omega : 2 ≤ 2 * N)]; push_cast; field_simp [hN0]
    rw [hpow, div_mul_eq_div_div, div_self hN0, one_div, ← Real.rpow_neg ha.le]; congr 1; ring
  · rw [dlnMetricInfWeight_of_ne hab]
    have hderiv : ∀ x : ℝ, 0 < x →
        Tendsto (fun N : ℕ ↦ (N : ℝ) * (x ^ ((1 : ℝ) / N) - 1)) atTop (𝓝 (Real.log x)) := by
      intro x hx
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t * Real.log x)) (Real.log x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log x)).exp
      have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ inv_pos.mpr (Nat.cast_pos.mpr hN))
      refine (hd.tendsto_slope_zero_right.comp hinv).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N _
      simp only [Function.comp_apply, Real.rpow_def_of_pos hx, smul_eq_mul, inv_inv,
        zero_add, zero_mul, Real.exp_zero, one_div]
      rw [mul_comm ((N : ℝ)⁻¹) (Real.log x)]
    have hlim_num : Tendsto (fun N : ℕ ↦
        (N : ℝ) * ((a ^ 2) ^ ((1 : ℝ) / N) - (b ^ 2) ^ ((1 : ℝ) / N)))
        atTop (𝓝 (Real.log (a ^ 2) - Real.log (b ^ 2))) := by
      convert (hderiv (a ^ 2) (sq_pos_of_pos ha)).sub (hderiv (b ^ 2) (sq_pos_of_pos hb)) using 1
      ext N; ring
    have hsq_ne : a ^ 2 ≠ b ^ 2 := fun h ↦ hab ((sq_eq_sq₀ ha.le hb.le).mp h)
    refine (hlim_num.div_const (a ^ 2 - b ^ 2)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨hx2, hx2N⟩ := rpow_one_div_sq_props ha hN0
    obtain ⟨hy2, hy2N⟩ := rpow_one_div_sq_props hb hN0
    have hxy2 : (a ^ ((1 : ℝ) / N)) ^ 2 ≠ (b ^ ((1 : ℝ) / N)) ^ 2 := by
      rw [hx2, hy2]
      exact fun heq ↦ hsq_ne ((Real.rpow_left_inj (sq_pos_of_pos ha).le (sq_pos_of_pos hb).le
        (one_div_ne_zero hN0)).mp heq)
    rw [phiN_eq_div N hxy2, hx2N, hy2N, hx2, hy2, div_div_eq_mul_div]

private lemma tendsto_mul_dlnMetric_isFullSVD (d : ℕ) {X : GL (Fin d) ℝ}
    {D : Matrix.FullSVD d d} (hD : D.IsFullSVD (X : Matrix (Fin d) (Fin d) ℝ))
    (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * dlnMetric N d X Z₁ Z₂) atTop
      (𝓝 (∑ k : Fin d, ∑ l : Fin d,
        dlnMetricInfWeight (singularValues (X : Matrix (Fin d) (Fin d) ℝ) k)
          (singularValues (X : Matrix (Fin d) (Fin d) ℝ) l) *
          (D.Uᵀ * Z₁ * D.V) k l * (D.Uᵀ * Z₂ * D.V) k l)) := by
  let σ := singularValues (X : Matrix (Fin d) (Fin d) ℝ)
  have hpos : ∀ k : Fin d, 0 < σ k := singularValues_pos_of_gl X
  have hterm : ∀ k l : Fin d,
      Tendsto (fun N : ℕ ↦ (N : ℝ) * ((phiN N (σ k ^ ((1 : ℝ) / N)) (σ l ^ ((1 : ℝ) / N)))⁻¹ *
        (D.Uᵀ * Z₁ * D.V) k l * (D.Uᵀ * Z₂ * D.V) k l))
        atTop (𝓝 (dlnMetricInfWeight (σ k) (σ l) *
          (D.Uᵀ * Z₁ * D.V) k l * (D.Uᵀ * Z₂ * D.V) k l)) := fun k l ↦ by
    refine (((tendsto_natCast_div_phiN (hpos k) (hpos l)).mul
      (tendsto_const_nhds (x := (D.Uᵀ * Z₁ * D.V) k l))).mul
      (tendsto_const_nhds (x := (D.Uᵀ * Z₂ * D.V) k l))).congr fun N ↦ ?_
    rw [div_eq_mul_inv]; ring
  refine (tendsto_sum_finset Finset.univ fun k _ ↦
    tendsto_sum_finset Finset.univ fun l _ ↦ hterm k l).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [dlnMetric_svd_eq_of_isFullSVD hN hD Z₁ Z₂]; dsimp only [σ]; simp_rw [Finset.mul_sum]

/-- Infinite-depth rescaled limit `N g^N_X(Z₁, Z₂) → g^∞_X(Z₁, Z₂)` as `N → ∞` on `GL (Fin d) ℝ`
(Remark 1.4, line 307). -/
theorem tendsto_mul_dlnMetric (d : ℕ) (X : GL (Fin d) ℝ)
    (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * dlnMetric N d X Z₁ Z₂)
      atTop (𝓝 (dlnMetricInf d X Z₁ Z₂)) :=
  tendsto_mul_dlnMetric_isFullSVD d (Matrix.isFullSVD_canonicalFullSVD _) Z₁ Z₂

/-- SVD-basis expression of `dlnMetricInf d X Z₁ Z₂` in any full SVD `D` of `X`. -/
theorem dlnMetricInf_eq_of_isFullSVD (d : ℕ) {X : GL (Fin d) ℝ}
    {D : Matrix.FullSVD d d} (hD : D.IsFullSVD (X : Matrix (Fin d) (Fin d) ℝ))
    (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricInf d X Z₁ Z₂ =
      ∑ k : Fin d, ∑ l : Fin d,
        dlnMetricInfWeight (singularValues (X : Matrix (Fin d) (Fin d) ℝ) k)
          (singularValues (X : Matrix (Fin d) (Fin d) ℝ) l) *
          (D.Uᵀ * Z₁ * D.V) k l * (D.Uᵀ * Z₂ * D.V) k l :=
  tendsto_nhds_unique (tendsto_mul_dlnMetric d X Z₁ Z₂)
    (tendsto_mul_dlnMetric_isFullSVD d hD Z₁ Z₂)

/-! ### 3. Gradient Flow Pushforward on the Chamber (Lemma 2.5, Eqs. `\label{eq:flow}`,
`\label{eq:gradflow-matrix}`) -/

private lemma mvfderiv_pullback_open_withMetric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : Opens E)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : U ↦ TangentSpace 𝓘(ℝ, E) x))
    (f : E → ℝ) (p : TauCeti.WithMetric g) (hf : DifferentiableAt ℝ f p.ofWithMetric.1)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) (f ∘ (Subtype.val : U → E) ∘ TauCeti.WithMetric.ofWithMetric) p v =
      fderiv ℝ f p.ofWithMetric.1 (tangentSpaceCastModel 𝓘(ℝ, E) p v) := by
  have hsub : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) p.ofWithMetric :=
    (contMDiff_subtype_val (n := ∞) (U := U) p.ofWithMetric).mdifferentiableAt (by simp)
  change mvfderiv 𝓘(ℝ, E) ((f ∘ (Subtype.val : U → E)) ∘ TauCeti.WithMetric.ofWithMetric) p v = _
  rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hf hsub,
    TauCeti.Manifold.mvfderiv_subtype_val_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]; rfl

private lemma mgradient_chamberOpen_coord {N d : ℕ} (hN : 1 ≤ N) (U : Opens (Fin d → ℝ))
    (hU : (U : Set (Fin d → ℝ)) ⊆ (posOrthantOpen d : Set (Fin d → ℝ)))
    (gMetric : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : U ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ))
    (hg_inner : ∀ (q : TauCeti.WithMetric gMetric) (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) q),
      ⟪v, w⟫_ℝ = chamberMetric N d q.ofWithMetric.1
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) q v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) q w))
    {f : (Fin d → ℝ) → ℝ} (p : TauCeti.WithMetric gMetric)
    (hf : DifferentiableAt ℝ f p.ofWithMetric.1) (i : Fin d) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (f ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p) i =
      (N : ℝ) * (p.ofWithMetric.1 i) ^ (2 - (2 : ℝ) / N) *
        fderiv ℝ f p.ofWithMetric.1 (Pi.single i 1) := by
  let σ₀ := p.ofWithMetric.1
  have hσ₀ : ∀ k : Fin d, 0 < σ₀ k := mem_posOrthantOpen_iff.mp (hU p.ofWithMetric.2)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : Fin d → ℝ :=
    fun k ↦ (N : ℝ) * (σ₀ k) ^ (2 - (2 : ℝ) / N) * fderiv ℝ f σ₀ (Pi.single k 1)
  have hw : (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p).symm g =
      TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (f ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p := by
    rw [TauCeti.Manifold.eq_mgradient_iff]
    intro v
    rw [hg_inner p _ v, ContinuousLinearEquiv.apply_symm_apply, chamberMetric_def,
      mvfderiv_pullback_open_withMetric U _ f p hf v]
    let ξ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v
    have hξ : ξ = ∑ k : Fin d, ξ k • Pi.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_rhs => rw [show tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v = ξ from rfl, hξ, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]; dsimp only [g, σ₀, ξ]
    have hexp : σ₀ k ^ ((2 : ℝ) / N - 2) * σ₀ k ^ (2 - (2 : ℝ) / N) = 1 := by
      rw [← Real.rpow_add (hσ₀ k), show (2 : ℝ) / N - 2 + (2 - (2 : ℝ) / N) = 0 by ring,
        Real.rpow_zero]
    calc ((N : ℝ)⁻¹ * σ₀ k ^ ((2 : ℝ) / N - 2)) *
          ((N : ℝ) * σ₀ k ^ (2 - (2 : ℝ) / N) * fderiv ℝ f σ₀ (Pi.single k 1)) * ξ k
        = ((N : ℝ)⁻¹ * (N : ℝ)) * (σ₀ k ^ ((2 : ℝ) / N - 2) * σ₀ k ^ (2 - (2 : ℝ) / N)) *
            (ξ k * fderiv ℝ f σ₀ (Pi.single k 1)) := by ring
      _ = ξ k * fderiv ℝ f σ₀ (Pi.single k 1) := by
          rw [inv_mul_cancel₀ hN0, hexp, one_mul, one_mul]
  rw [← hw, ContinuousLinearEquiv.apply_symm_apply]

/-- Coordinate formula for the Riemannian gradient `TauCeti.Manifold.mgradient` on
`PosOrthantManifold N d hN`: `(grad f σ)_i = N σ_i^{2 - 2/N} ∂_{σ_i} f(σ)`. -/
theorem mgradient_posOrthantManifold_coord {N d : ℕ} (hN : 1 ≤ N)
    {f : (Fin d → ℝ) → ℝ} (p : PosOrthantManifold N d hN)
    (hf : DifferentiableAt ℝ f p.ofWithMetric.1) (i : Fin d) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (f ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p) i =
      (N : ℝ) * (p.ofWithMetric.1 i) ^ (2 - (2 : ℝ) / N) *
        fderiv ℝ f p.ofWithMetric.1 (Pi.single i 1) :=
  mgradient_chamberOpen_coord hN (posOrthantOpen d) (fun _ h ↦ h)
    (posOrthantRiemannianMetric N d hN) (inner_posOrthantManifold hN) p hf i

/-- Coordinate formula for the Riemannian gradient `TauCeti.Manifold.mgradient` on
`SvChamberManifold N d hN`: `(grad f σ)_i = N σ_i^{2 - 2/N} ∂_{σ_i} f(σ)`. -/
theorem mgradient_svChamberManifold_coord {N d : ℕ} (hN : 1 ≤ N)
    {f : (Fin d → ℝ) → ℝ} (p : SvChamberManifold N d hN)
    (hf : DifferentiableAt ℝ f p.ofWithMetric.1) (i : Fin d) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (f ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p) i =
      (N : ℝ) * (p.ofWithMetric.1 i) ^ (2 - (2 : ℝ) / N) *
        fderiv ℝ f p.ofWithMetric.1 (Pi.single i 1) :=
  mgradient_chamberOpen_coord hN (svChamberOpenManifold d)
    (fun _ h ↦ svChamberOpen_subset_posOrthant d (mem_svChamberOpenManifold_iff.mp h))
    (svChamberRiemannianMetric N d hN) (inner_svChamberManifold hN) p hf i

/-- **Lemma 2.5** (`\label{lem:GF-pushforward}`, Eq. `\label{eq:flow}`): Negative Riemannian
gradient vector field `-grad_{g^N_σ} F_β(σ)` in coordinates on `(𝒮_d^∘, g^N_σ)`:
`(-grad_{g^N_σ} F_β(σ))_i = -N σ_i^{2 - 2/N} ∂_{σ_i} F_β(σ)`. -/
theorem neg_mgradient_freeEnergyChamber_coord {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (β : ℝ) (p : SvChamberManifold N d hN)
    (hf : DifferentiableAt ℝ (freeEnergyChamber E N d β) p.ofWithMetric.1) (i : Fin d) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p
      (-TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (freeEnergyChamber E N d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p) i =
      -(N : ℝ) * (p.ofWithMetric.1 i) ^ (2 - (2 : ℝ) / N) *
        fderiv ℝ (freeEnergyChamber E N d β) p.ofWithMetric.1 (Pi.single i 1) := by
  rw [map_neg, Pi.neg_apply, mgradient_svChamberManifold_coord hN p hf i]; ring

private lemma posSemidefRpow_diagonal_of_pos {d : ℕ} (r : ℝ) {σ : Fin d → ℝ}
    (hpos : ∀ i : Fin d, 0 < σ i) :
    Matrix.posSemidefRpow r (Matrix.diagonal σ) = Matrix.diagonal (fun i ↦ σ i ^ r) := by
  have hdiag : Matrix.diagonal σ =
      (1 : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ (Real.sqrt (σ i)) ^ 2) *
        (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    congr 1; funext i; exact (Real.sq_sqrt (hpos i).le).symm
  rw [hdiag, posSemidefRpow_orthogonal_conj_diagonal_sq (Submonoid.one_mem _)
    (fun i ↦ Real.sqrt_pos.mpr (hpos i)) r, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  congr 1; funext i
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hpos i).le]; congr 1; ring

/-- Matrix form of the chamber gradient flow (Eq. `\label{eq:gradflow-matrix}`):
`diag(-grad_{g^N_σ} F_β(σ)) = -N Σ^{2 - 2/N} diag(∂_{σ_i} F_β(σ))`. -/
theorem diagonal_neg_mgradient_freeEnergyChamber {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (β : ℝ) (p : SvChamberManifold N d hN)
    (hf : DifferentiableAt ℝ (freeEnergyChamber E N d β) p.ofWithMetric.1) :
    Matrix.diagonal (fun i : Fin d ↦ tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p
      (-TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (freeEnergyChamber E N d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p) i) =
      -(N : ℝ) • (Matrix.posSemidefRpow (2 - (2 : ℝ) / N) (Matrix.diagonal p.ofWithMetric.1) *
        Matrix.diagonal (fun i : Fin d ↦
          fderiv ℝ (freeEnergyChamber E N d β) p.ofWithMetric.1 (Pi.single i 1))) := by
  rw [posSemidefRpow_diagonal_of_pos (2 - (2 : ℝ) / N)
    (mem_svChamberOpen_iff.mp (mem_svChamberOpenManifold_iff.mp p.ofWithMetric.2)).2,
    Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, neg_mgradient_freeEnergyChamber_coord hN β p hf i]; ring
  · simp [hij]

/-- Riemannian gradient pushforward under `regularSingularValuesMap N d hN` for any differentiable
chamber function `g : (Fin d → ℝ) → ℝ`. -/
theorem mfderiv_mgradient_regular_comp {N d : ℕ} (hN : 1 ≤ N)
    (g : (Fin d → ℝ) → ℝ) (X : RegularMatricesManifold N d hN)
    (hg : DifferentiableAt ℝ g (singularValues X.ofWithMetric.1)) :
    mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
      (regularSingularValuesMap N d hN) X
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        ((g ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) ∘
          regularSingularValuesMap N d hN) X) =
      TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (g ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
        (regularSingularValuesMap N d hN X) := by
  have hdom : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      ((Subtype.val : svChamberOpenManifold d → (Fin d → ℝ)) ∘ TauCeti.WithMetric.ofWithMetric)
      (regularSingularValuesMap N d hN X) :=
    ((contMDiff_subtype_val (n := ∞) (U := svChamberOpenManifold d)
      (regularSingularValuesMap N d hN X).ofWithMetric).mdifferentiableAt (by simp)).comp
      (regularSingularValuesMap N d hN X)
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric _).mdifferentiableAt
  have hg' : DifferentiableAt ℝ g (regularSingularValuesMap N d hN X).ofWithMetric.1 := by
    rwa [ofWithMetric_regularSingularValuesMap hN X]
  exact (isRiemannianSubmersion_regularSingularValuesMap N d hN).mfderiv_mgradient_comp
    (hg'.mdifferentiableAt.comp (regularSingularValuesMap N d hN X) hdom)

/-- Pushforward of the matrix free-energy Riemannian gradient on `(𝔐_reg, g^N)` under the
singular-value submersion `σ` equals the chamber free-energy Riemannian gradient on `(𝒮_d^∘, g^N_σ)`
(Subsection 2.4). -/
theorem mfderiv_mgradient_regular_comp_singularValues {E : SpectralEnergy} {N d : ℕ}
    (hN : 1 ≤ N) (β : ℝ) (X : RegularMatricesManifold N d hN)
    (hf : DifferentiableAt ℝ (freeEnergyChamber E N d β) (singularValues X.ofWithMetric.1)) :
    mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
      (regularSingularValuesMap N d hN) X
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        (freeEnergyMatrix E N d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) X) =
      TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (freeEnergyChamber E N d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
        (regularSingularValuesMap N d hN X) := by
  have hcomp :
      ((freeEnergyChamber E N d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) ∘
        regularSingularValuesMap N d hN) =
      (freeEnergyMatrix E N d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) :=
    funext fun Y ↦ by
      dsimp only [Function.comp_apply]
      rw [ofWithMetric_regularSingularValuesMap]
      exact (freeEnergyMatrix_eq_freeEnergyChamber E N d β Y.ofWithMetric.1).symm
  rw [← hcomp]
  exact mfderiv_mgradient_regular_comp hN (freeEnergyChamber E N d β) X hf

end Papers.arxiv_2512_06137
