module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.FeedbackEdgeDynamics

import Mathlib.Tactic.Positivity

/-!
# Copy-Symmetric Sector Reduction and Non-Bloch Skin Conjugation

This module formalizes the 4-component copy-symmetric invariant subspace reduction of the
four-layer stacked-QSH tight-binding model `stackedQshRealSpaceOBC`, exact onsite
diagonalization (`m0Mat`, `pMat`, `pInvMat`, `dOnsite`), non-Bloch skin similarity conjugation of
each onsite sector to a real symmetric anisotropic adjacency matrix `siteAdjMat`, and $\ell_\infty$
edge-dominance stability (`edgeOccupationRatioOn_embedSym_pos_of_close`) under standard Lean
axioms:

1. **Copy-symmetric subspace embedding**:
   - `embedSymIdx`, `embedSym`, `embedSym_def`, `embedSym_apply`,
     `norm_sq_toSiteState_embedSym`, `embedSym_ne_zero`.
2. **Exact onsite diagonalization & invariant subspace**:
   - `ω₁`, `ω₂`, `ω₁_ω₂_bounds`, `m0Mat`, `pMat`, `pMat_def`, `pMat_zero_zero`, `pInvMat`,
     `dOnsite`, `dOnsite_apply`, `pInvMat_mul_pMat`, `pInvMat_mul_m0Mat_mul_pMat`, `hPlusMat`,
     `stackedQshRealSpaceOBC_mulVec_embedSym`.
3. **Non-Bloch skin similarity & $\ell_\infty$ edge-dominance stability**:
   - `r0Skin`, `r1Skin`, `s0Scale`, `s1Scale`, `b0Eff`, `b1Eff`, `r0Skin_pos`, `r1Skin_pos`,
     `s0Scale_pos`, `s1Scale_pos`, `r0Skin_sq`, `b0Eff_close`, `b1Eff_close`, `siteAdjMat`,
     `siteAdjMat_apply`, `liftP`, `liftP_apply`, `liftP_mul`, `liftP_one`, `vConjMat`,
     `liftP_conj_hPlusMat`, `blockSkinRatio`, `blockScaleC`, `blockA`, `blockB`,
     `blockSkinRatio_pos`, `diagBlock_skin_conj`, `edgeOccupationRatioOn_embedSym_pos_of_close`.

## Source correspondence

* `arxiv_v3.tex` (`arXiv:2507.17295v3`):
  * Copy-symmetric invariant-sector reduction and non-Bloch skin conjugation supporting the
    real-space bulk-to-edge witnesses for Main text Figs. 2 & 4 and Fig. 5 / Supp. Mat.
    Section S11.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped Matrix

section CopySymmetricSector

/-- Index map projecting the 8-component stacked-QSH basis onto its 4-component copy-symmetric
subspace (`0,6 ↦ 0`, `1,7 ↦ 1`, `2,4 ↦ 2`, `3,5 ↦ 3`). -/
@[expose] def embedSymIdx : Fin 8 → Fin 4
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 1

/-- Copy-symmetric embedding of a 4-component real-space wavefunction into the 8-component
stacked-QSH Hilbert space. -/
def embedSym {S : Finset (ℤ × ℤ)} (v : S × Fin 4 → ℂ) : S × Fin 8 → ℂ :=
  fun (r, a) ↦ v (r, embedSymIdx a)

/-- Definitional expansion of `embedSym`. -/
theorem embedSym_def {S : Finset (ℤ × ℤ)} (v : S × Fin 4 → ℂ) :
    embedSym v = fun (r, a) ↦ v (r, embedSymIdx a) := by rfl

/-- Coordinatewise evaluation of `embedSym`. -/
@[simp]
theorem embedSym_apply {S : Finset (ℤ × ℤ)} (v : S × Fin 4 → ℂ) (r : S) (a : Fin 8) :
    embedSym v (r, a) = v (r, embedSymIdx a) := by rfl

/-- Site norm-squared of an embedded copy-symmetric state doubles the 4-component site
norm-squared. -/
theorem norm_sq_toSiteState_embedSym {S : Finset (ℤ × ℤ)} (v : S × Fin 4 → ℂ) (r : S) :
    ‖toSiteState S (embedSym v) r‖ ^ 2 = 2 * ∑ b : Fin 4, ‖v (r, b)‖ ^ 2 := by
  rw [norm_sq_toSiteState, Fin.sum_univ_eight, Fin.sum_univ_four]
  simp only [embedSym, embedSymIdx]; ring

/-- Injectivity of `embedSym` at zero. -/
theorem embedSym_ne_zero {S : Finset (ℤ × ℤ)} {v : S × Fin 4 → ℂ} (hv : v ≠ 0) :
    embedSym v ≠ 0 := fun h0 ↦ hv <| by
  ext ⟨r, b⟩; fin_cases b
  · exact congrFun h0 (r, 0)
  · exact congrFun h0 (r, 1)
  · exact congrFun h0 (r, 2)
  · exact congrFun h0 (r, 3)

/-- Leading onsite frequency $\omega_1 = \sqrt{31824}$ for the anti-parallel stacked-QSH witness. -/
noncomputable def ω₁ : ℝ := Real.sqrt 31824

/-- Subleading onsite frequency $\omega_2 = \sqrt{18616}$ for the anti-parallel stacked-QSH
witness. -/
noncomputable def ω₂ : ℝ := Real.sqrt 18616

private lemma ω₁_pos : 0 < ω₁ := Real.sqrt_pos.mpr (by norm_num)

private lemma ω₂_pos : 0 < ω₂ := Real.sqrt_pos.mpr (by norm_num)

private lemma ω₂_lt_ω₁ : ω₂ < ω₁ := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Strict positivity and ordering $0 < \omega_2 < \omega_1$. -/
theorem ω₁_ω₂_bounds : 0 < ω₂ ∧ ω₂ < ω₁ ∧ 0 < ω₁ :=
  ⟨ω₂_pos, ω₂_lt_ω₁, ω₁_pos⟩

private lemma ω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ω₁_pos)
private lemma ω₂_ne : (ω₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ω₂_pos)
private lemma ω₁_sq_c : (ω₁ : ℂ) ^ 2 = 31824 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31824)
private lemma ω₂_sq_c : (ω₂ : ℂ) ^ 2 = 18616 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 18616)

/-- Onsite $4 \times 4$ matrix in the copy-symmetric sector at unit scale $M = 1$. -/
noncomputable def m0Mat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 342, 24, 0; -68, 0, 0, 24; 24, 0, 0, -88; 0, 24, 322, 0]

/-- Right eigenvector matrix diagonalizing `m0Mat`. -/
noncomputable def pMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-612, 1074, 1074, -612;
     -2 * Complex.I * ω₁, 3 * Complex.I * ω₂, -3 * Complex.I * ω₂, 2 * Complex.I * ω₁;
     3 * Complex.I * ω₁, 2 * Complex.I * ω₂, -2 * Complex.I * ω₂, -3 * Complex.I * ω₁;
     918, 716, 716, 918]

/-- Inverse of `pMat`. -/
noncomputable def pInvMat : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 : ℂ) / 26) • !![-2 / 306, 2 * Complex.I / ω₁, -3 * Complex.I / ω₁, 3 / 306;
                      3 / 358, -3 * Complex.I / ω₂, -2 * Complex.I / ω₂, 2 / 358;
                      3 / 358, 3 * Complex.I / ω₂, 2 * Complex.I / ω₂, 2 / 358;
                      -2 / 306, -2 * Complex.I / ω₁, 3 * Complex.I / ω₁, 3 / 306]

/-- Exact eigenvalues $(+i\omega_1, +i\omega_2, -i\omega_2, -i\omega_1)$ of `m0Mat`. -/
noncomputable def dOnsite : Fin 4 → ℂ
  | 0 => Complex.I * ω₁ | 1 => Complex.I * ω₂ | 2 => -Complex.I * ω₂ | 3 => -Complex.I * ω₁

/-- Exact inversion identity `pInvMat * pMat = 1`. -/
theorem pInvMat_mul_pMat : pInvMat * pMat = 1 := by
  have h1 := ω₁_ne; have h2 := ω₂_ne
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp [pInvMat, pMat]; field_simp
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]; ring

/-- Exact diagonalization `pInvMat * m0Mat * pMat = Matrix.diagonal dOnsite`. -/
theorem pInvMat_mul_m0Mat_mul_pMat : pInvMat * m0Mat * pMat = Matrix.diagonal dOnsite := by
  have hMP : m0Mat * pMat = pMat * Matrix.diagonal dOnsite := by
    ext i j; fin_cases i <;> fin_cases j
    all_goals simp [m0Mat, pMat, dOnsite]; ring_nf
    all_goals simp only [Complex.I_sq, ω₁_sq_c, ω₂_sq_c]; ring
  rw [Matrix.mul_assoc, hMP, ← Matrix.mul_assoc, pInvMat_mul_pMat, Matrix.one_mul]

private noncomputable def hopBlock4 (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![T 0 0, T 0 1, 0, 0; T 1 0, T 1 1, 0, 0; 0, 0, T 0 0, T 0 1; 0, 0, T 1 0, T 1 1]

private lemma diag_pInv_hop_p (k : Fin 4) :
    (pInvMat * hopBlock4 chernHopPlusX * pMat) k k =
      (match k with
        | 0 => -144 * Complex.I / (13 * ω₁) | 1 => -1507 * Complex.I / (13 * ω₂)
        | 2 => 1507 * Complex.I / (13 * ω₂) | 3 => 144 * Complex.I / (13 * ω₁)) ∧
    (pInvMat * hopBlock4 chernHopMinusX * pMat) k k =
      (match k with
        | 0 => -1169 * Complex.I / (13 * ω₁) | 1 => -482 * Complex.I / (13 * ω₂)
        | 2 => 482 * Complex.I / (13 * ω₂) | 3 => 1169 * Complex.I / (13 * ω₁)) ∧
    (pInvMat * hopBlock4 chernHopPlusY * pMat) k k =
      (match k with
        | 0 => -101 * Complex.I / (2 * ω₁) | 1 => -153 * Complex.I / (2 * ω₂)
        | 2 => 153 * Complex.I / (2 * ω₂) | 3 => 101 * Complex.I / (2 * ω₁)) ∧
    (pInvMat * hopBlock4 chernHopMinusY * pMat) k k =
      (match k with
        | 0 => -101 * Complex.I / (2 * ω₁) | 1 => -153 * Complex.I / (2 * ω₂)
        | 2 => 153 * Complex.I / (2 * ω₂) | 3 => 101 * Complex.I / (2 * ω₁)) := by
  have h1 := ω₁_ne; have h2 := ω₂_ne
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases k <;>
    (simp [pInvMat, pMat, hopBlock4]; field_simp;
     ring_nf; simp only [Complex.I_sq, ω₁_sq_c, ω₂_sq_c]; ring)

/-- Definitional expansion of `pMat`. -/
theorem pMat_def :
    pMat = !![-612, 1074, 1074, -612;
      -2 * Complex.I * ω₁, 3 * Complex.I * ω₂, -3 * Complex.I * ω₂, 2 * Complex.I * ω₁;
      3 * Complex.I * ω₁, 2 * Complex.I * ω₂, -2 * Complex.I * ω₂, -3 * Complex.I * ω₁;
      918, 716, 716, 918] := by rfl

/-- Entry $(0, 0)$ of `pMat`. -/
@[simp]
theorem pMat_zero_zero : pMat 0 0 = -612 := by rfl

/-- Entrywise evaluation of `dOnsite`. -/
theorem dOnsite_apply (k : Fin 4) :
    dOnsite k = match k with
      | 0 => Complex.I * ω₁ | 1 => Complex.I * ω₂
      | 2 => -Complex.I * ω₂ | 3 => -Complex.I * ω₁ := by
  fin_cases k <;> rfl

/-- Evaluation of `dOnsite` at index `0`. -/
@[simp] theorem dOnsite_zero : dOnsite 0 = Complex.I * ω₁ := by rfl

/-- Evaluation of `dOnsite` at index `1`. -/
@[simp] theorem dOnsite_one : dOnsite 1 = Complex.I * ω₂ := by rfl

/-- Evaluation of `dOnsite` at index `2`. -/
@[simp] theorem dOnsite_two : dOnsite 2 = -Complex.I * ω₂ := by rfl

/-- Evaluation of `dOnsite` at index `3`. -/
@[simp] theorem dOnsite_three : dOnsite 3 = -Complex.I * ω₁ := by rfl

private noncomputable def siteHop4 (S : Finset (ℤ × ℤ)) : Matrix (S × Fin 4) (S × Fin 4) ℂ :=
  Matrix.of fun (r, a) (r', b) ↦
    (if r'.1 = (r.1.1 + 1, r.1.2) then hopBlock4 chernHopPlusX a b else 0) +
    (if r'.1 = (r.1.1 - 1, r.1.2) then hopBlock4 chernHopMinusX a b else 0) +
    (if r'.1 = (r.1.1, r.1.2 + 1) then hopBlock4 chernHopPlusY a b else 0) +
    (if r'.1 = (r.1.1, r.1.2 - 1) then hopBlock4 chernHopMinusY a b else 0)

/-- Reduced 4-component copy-symmetric Hamiltonian `M * m0Mat + siteHop4 S`. -/
noncomputable def hPlusMat (S : Finset (ℤ × ℤ)) (M : ℝ) :
    Matrix (S × Fin 4) (S × Fin 4) ℂ :=
  Matrix.of (fun (r, a) (r', b) ↦ if r = r' then (M : ℂ) * m0Mat a b else 0) + siteHop4 S

/-- Invariance of the copy-symmetric subspace under `stackedQshRealSpaceOBC` for the rescaled
anti-parallel parameter family `(137M, -117M, 117M, -137M, 205M, -205M, 24M, 1)`. -/
theorem stackedQshRealSpaceOBC_mulVec_embedSym (S : Finset (ℤ × ℤ)) (M : ℝ)
    (v : S × Fin 4 → ℂ) :
    stackedQshRealSpaceOBC S (137 * M) (-(117 * M)) (117 * M) (-(137 * M))
        (205 * M) (-(205 * M)) (24 * M) 1 *ᵥ embedSym v =
      embedSym ((hPlusMat S M + (1 : Matrix (S × Fin 4) (S × Fin 4) ℂ)) *ᵥ v) := by
  ext ⟨r, a⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, embedSym, hPlusMat, siteHop4,
    Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  rw [Fin.sum_univ_eight, Fin.sum_univ_four]
  by_cases hrr : r = r'
  · subst hrr
    have h1 : r.1 ≠ (r.1.1 + 1, r.1.2) := fun h ↦ by have := congrArg Prod.fst h; omega
    have h2 : r.1 ≠ (r.1.1 - 1, r.1.2) := fun h ↦ by have := congrArg Prod.fst h; omega
    have h3 : r.1 ≠ (r.1.1, r.1.2 + 1) := fun h ↦ by have := congrArg Prod.snd h; omega
    have h4 : r.1 ≠ (r.1.1, r.1.2 - 1) := fun h ↦ by have := congrArg Prod.snd h; omega
    fin_cases a <;> simp [stackedQshRealSpaceOBC_def, qshRealSpaceOBC_def, stackedQshHam_apply,
      qshBilayerHam_apply, stackCopyIdx_def, stackQshIdx_def, stackChernIdx_def,
      stackSpinIdx_def, qshLayerIdx_def, qshSpinIdx_def, chernRealSpaceOBC_apply, embedSymIdx,
      m0Mat, h1, h2, h3, h4] <;> ring
  · have hne : r'.1 ≠ r.1 := fun h ↦ hrr (Subtype.ext h.symm)
    by_cases h1 : r'.1 = (r.1.1 + 1, r.1.2)
    · have h2 : r'.1 ≠ (r.1.1 - 1, r.1.2) := by rw [h1]; intro h; have := congrArg Prod.fst h; omega
      have h3 : r'.1 ≠ (r.1.1, r.1.2 + 1) := by rw [h1]; intro h; have := congrArg Prod.fst h; omega
      have h4 : r'.1 ≠ (r.1.1, r.1.2 - 1) := by rw [h1]; intro h; have := congrArg Prod.fst h; omega
      fin_cases a <;> simp [stackedQshRealSpaceOBC_def, qshRealSpaceOBC_def, stackedQshHam_apply,
        qshBilayerHam_apply, stackCopyIdx_def, stackQshIdx_def, stackChernIdx_def, stackSpinIdx_def,
        qshLayerIdx_def, qshSpinIdx_def, chernRealSpaceOBC_apply, embedSymIdx, hopBlock4, hrr, hne,
        h2, h3, h4]
    · by_cases h2 : r'.1 = (r.1.1 - 1, r.1.2)
      · have h3 : r'.1 ≠ (r.1.1, r.1.2 + 1) := by
          rw [h2]; intro h; have := congrArg Prod.fst h; omega
        have h4 : r'.1 ≠ (r.1.1, r.1.2 - 1) := by
          rw [h2]; intro h; have := congrArg Prod.fst h; omega
        fin_cases a <;> simp [stackedQshRealSpaceOBC_def, qshRealSpaceOBC_def, stackedQshHam_apply,
          qshBilayerHam_apply, stackCopyIdx_def, stackQshIdx_def, stackChernIdx_def,
          stackSpinIdx_def, qshLayerIdx_def, qshSpinIdx_def, chernRealSpaceOBC_apply, embedSymIdx,
          hopBlock4, hrr, hne, h1, h3, h4]
      · by_cases h3 : r'.1 = (r.1.1, r.1.2 + 1)
        · have h4 : r'.1 ≠ (r.1.1, r.1.2 - 1) := by
            rw [h3]; intro h; have := congrArg Prod.snd h; omega
          fin_cases a <;> simp [stackedQshRealSpaceOBC_def, qshRealSpaceOBC_def,
            stackedQshHam_apply, qshBilayerHam_apply, stackCopyIdx_def, stackQshIdx_def,
            stackChernIdx_def, stackSpinIdx_def, qshLayerIdx_def, qshSpinIdx_def,
            chernRealSpaceOBC_apply, embedSymIdx, hopBlock4, hrr, hne, h1, h2, h4]
        · by_cases h4 : r'.1 = (r.1.1, r.1.2 - 1)
          · fin_cases a <;> simp [stackedQshRealSpaceOBC_def, qshRealSpaceOBC_def,
              stackedQshHam_apply, qshBilayerHam_apply, stackCopyIdx_def, stackQshIdx_def,
              stackChernIdx_def, stackSpinIdx_def, qshLayerIdx_def, qshSpinIdx_def,
              chernRealSpaceOBC_apply, embedSymIdx, hopBlock4, hrr, hne, h1, h2, h3]
          · fin_cases a <;> simp [stackedQshRealSpaceOBC_def, qshRealSpaceOBC_def,
              stackedQshHam_apply, qshBilayerHam_apply, stackCopyIdx_def, stackQshIdx_def,
              stackChernIdx_def, stackSpinIdx_def, qshLayerIdx_def, qshSpinIdx_def,
              chernRealSpaceOBC_apply, embedSymIdx, hrr, hne, h1, h2, h3, h4]

/-- Non-Bloch skin localization factor $r_0 = \sqrt{1169} / 12$ in the leading sectors. -/
noncomputable def r0Skin : ℝ := Real.sqrt 1169 / 12
/-- Non-Bloch skin localization factor $r_1 = \sqrt{482 / 1507}$ in the subleading sectors. -/
noncomputable def r1Skin : ℝ := Real.sqrt (482 / 1507)
/-- Real prefactor $s_0 = 12 \sqrt{1169} / (65 \omega_1)$ for the leading diagonal blocks. -/
noncomputable def s0Scale : ℝ := 12 * Real.sqrt 1169 / (65 * ω₁)
/-- Real prefactor $s_1 = \sqrt{726374} / (78 \omega_2)$ for the subleading diagonal blocks. -/
noncomputable def s1Scale : ℝ := Real.sqrt 726374 / (78 * ω₂)
/-- Effective $y$-hopping weight $b_0 = 6565 / (24 \sqrt{1169}) \approx 8$ in the leading blocks. -/
noncomputable def b0Eff : ℝ := 6565 / (24 * Real.sqrt 1169)
/-- Effective $y$-hopping weight $b_1 = 5967 / \sqrt{726374} \approx 7$ in subleading blocks. -/
noncomputable def b1Eff : ℝ := 5967 / Real.sqrt 726374
/-- Positivity of `r0Skin`. -/
theorem r0Skin_pos : 0 < r0Skin := by dsimp [r0Skin]; positivity
/-- Positivity of `r1Skin`. -/
theorem r1Skin_pos : 0 < r1Skin := by dsimp [r1Skin]; positivity
/-- Positivity of `s0Scale`. -/
theorem s0Scale_pos : 0 < s0Scale := by dsimp [s0Scale]; have := ω₁_pos; positivity
/-- Positivity of `s1Scale`. -/
theorem s1Scale_pos : 0 < s1Scale := by dsimp [s1Scale]; have := ω₂_pos; positivity
/-- Exact square `r0Skin ^ 2 = 1169 / 144`. -/
theorem r0Skin_sq : r0Skin ^ 2 = 1169 / 144 := by
  dsimp [r0Skin]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma abs_div_sqrt_sub_le {num c rad d : ℝ} (hd : 0 < d) (hrad : 0 ≤ rad)
    (hlo : 0 ≤ c - rad) (h1 : (c - rad) ^ 2 * d ≤ num ^ 2) (h2 : num ^ 2 ≤ (c + rad) ^ 2 * d)
    (hnum : 0 ≤ num) : |num / Real.sqrt d - c| ≤ rad := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (le_of_lt hd)
  rw [abs_le]; constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hs]
    have : ((c - rad) * Real.sqrt d) ^ 2 ≤ num ^ 2 := by rw [mul_pow, hsq]; exact h1
    nlinarith [sq_nonneg ((c - rad) * Real.sqrt d - num), mul_nonneg hlo (le_of_lt hs)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hs]
    have : num ^ 2 ≤ ((c + rad) * Real.sqrt d) ^ 2 := by rw [mul_pow, hsq]; exact h2
    nlinarith [sq_nonneg ((c + rad) * Real.sqrt d - num), mul_nonneg (by linarith : 0 ≤
      c + rad) (le_of_lt hs)]

/-- Perturbation bound $2 |b_0 - 8| \le 12 / 10000$. -/
theorem b0Eff_close : 2 * |b0Eff - 8| ≤ (12 : ℝ) / 10000 := by
  have h : b0Eff = (6565 / 24) / Real.sqrt 1169 := by dsimp [b0Eff]; ring
  rw [h]; have := abs_div_sqrt_sub_le (num := 6565 / 24) (c := 8) (rad := 6 / 10000) (d := 1169)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); linarith
/-- Perturbation bound $2 |b_1 - 7| \le 32 / 10000$. -/
theorem b1Eff_close : 2 * |b1Eff - 7| ≤ (32 : ℝ) / 10000 := by
  have := abs_div_sqrt_sub_le (num := 5967) (c := 7) (rad := 16 / 10000) (d := 726374)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp [b1Eff]; linarith
/-- Anisotropic nearest-neighbor adjacency matrix on a finite domain $S \subset \mathbb{Z}^2$. -/
noncomputable def siteAdjMat (S : Finset (ℤ × ℤ)) (a b : ℝ) : Matrix S S ℝ :=
  Matrix.of fun r r' ↦
    (if r'.1 = (r.1.1 + 1, r.1.2) ∨ r'.1 = (r.1.1 - 1, r.1.2) then a else 0) +
    (if r'.1 = (r.1.1, r.1.2 + 1) ∨ r'.1 = (r.1.1, r.1.2 - 1) then b else 0)

/-- Entrywise evaluation of `siteAdjMat`. -/
@[simp]
theorem siteAdjMat_apply (S : Finset (ℤ × ℤ)) (a b : ℝ) (r r' : S) :
    siteAdjMat S a b r r' =
      (if r'.1 = (r.1.1 + 1, r.1.2) ∨ r'.1 = (r.1.1 - 1, r.1.2) then a else 0) +
      (if r'.1 = (r.1.1, r.1.2 + 1) ∨ r'.1 = (r.1.1, r.1.2 - 1) then b else 0) := by
  rfl

/-- Site-diagonal lift of a $4 \times 4$ onsite matrix to `S × Fin 4`. -/
noncomputable def liftP (S : Finset (ℤ × ℤ)) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (S × Fin 4) (S × Fin 4) ℂ :=
  Matrix.of fun (r, a) (r', b) ↦ if r = r' then A a b else 0

/-- Multiplicativity of `liftP`. -/
theorem liftP_mul (S : Finset (ℤ × ℤ)) (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    liftP S A * liftP S B = liftP S (A * B) := by
  ext ⟨r, a⟩ ⟨r', b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftP, Matrix.of_apply]
  rw [Finset.sum_eq_single r]; · by_cases hrr : r = r' <;> simp [hrr]
  · intro x _ hx; exact Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Unit preservation of `liftP`. -/
theorem liftP_one (S : Finset (ℤ × ℤ)) : liftP S 1 = 1 := by
  ext ⟨r, a⟩ ⟨r', b⟩; by_cases hrr : r = r' <;> by_cases hab : a = b <;>
    simp [liftP, Matrix.one_apply, hrr, hab]

/-- Hopping matrix conjugated into the onsite eigenbasis of `m0Mat`. -/
noncomputable def vConjMat (S : Finset (ℤ × ℤ)) : Matrix (S × Fin 4) (S × Fin 4) ℂ :=
  liftP S pInvMat * siteHop4 S * liftP S pMat

private lemma vConjMat_apply (S : Finset (ℤ × ℤ)) (r r' : S) (k l : Fin 4) :
    vConjMat S (r, k) (r', l) =
      (if r'.1 = (r.1.1 + 1, r.1.2) then (pInvMat * hopBlock4 chernHopPlusX * pMat) k l else 0) +
      (if r'.1 = (r.1.1 - 1, r.1.2) then (pInvMat * hopBlock4 chernHopMinusX * pMat) k l else 0) +
      (if r'.1 = (r.1.1, r.1.2 + 1) then (pInvMat * hopBlock4 chernHopPlusY * pMat) k l else 0) +
      (if r'.1 = (r.1.1, r.1.2 -
        1) then (pInvMat * hopBlock4 chernHopMinusY * pMat) k l else 0) := by
  simp only [vConjMat, Matrix.mul_apply, Fintype.sum_prod_type, liftP, siteHop4, Matrix.of_apply]
  rw [Finset.sum_eq_single r']
  · simp only [↓reduceIte]
    have hinner : ∀ c : Fin 4, (∑ x : S, ∑ d : Fin 4, (if r = x then pInvMat k d else 0) *
        ((if r'.1 = (x.1.1 + 1, x.1.2) then hopBlock4 chernHopPlusX d c else 0) +
         (if r'.1 = (x.1.1 - 1, x.1.2) then hopBlock4 chernHopMinusX d c else 0) +
         (if r'.1 = (x.1.1, x.1.2 + 1) then hopBlock4 chernHopPlusY d c else 0) +
         (if r'.1 = (x.1.1, x.1.2 - 1) then hopBlock4 chernHopMinusY d c else 0))) =
      (if r'.1 = (r.1.1 + 1, r.1.2) then (pInvMat * hopBlock4 chernHopPlusX) k c else 0) +
      (if r'.1 = (r.1.1 - 1, r.1.2) then (pInvMat * hopBlock4 chernHopMinusX) k c else 0) +
      (if r'.1 = (r.1.1, r.1.2 + 1) then (pInvMat * hopBlock4 chernHopPlusY) k c else 0) +
      (if r'.1 = (r.1.1, r.1.2 - 1) then (pInvMat * hopBlock4 chernHopMinusY) k c else 0) :=
      fun c ↦ by
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte, mul_add, Finset.sum_add_distrib, Matrix.mul_apply]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
            split_ifs <;> simp
        · intro x _ hx; exact Finset.sum_eq_zero fun d _ ↦ by simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, add_mul, Finset.sum_add_distrib, Matrix.mul_apply]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
      split_ifs <;> simp
  · intro x _ hx; exact Finset.sum_eq_zero fun c _ ↦ by simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Onsite-eigenbasis conjugation of `hPlusMat S M`. -/
theorem liftP_conj_hPlusMat (S : Finset (ℤ × ℤ)) (M : ℝ) :
    liftP S pInvMat * hPlusMat S M * liftP S pMat =
      (M : ℂ) • Matrix.diagonal (fun p : S × Fin 4 ↦ dOnsite p.2) + vConjMat S := by
  have h1 : Matrix.of (fun (r, a) (r', b) ↦ if r = r' then (M : ℂ) * m0Mat a b else 0) =
      (M : ℂ) • liftP S m0Mat := by
    ext ⟨r, a⟩ ⟨r', b⟩; by_cases hrr : r = r' <;> simp [liftP, hrr]
  rw [hPlusMat, Matrix.mul_add, Matrix.add_mul, h1, Matrix.mul_smul, Matrix.smul_mul, liftP_mul,
    liftP_mul, pInvMat_mul_m0Mat_mul_pMat]
  congr 1; ext ⟨r, a⟩ ⟨r', b⟩
  by_cases hrr : r = r' <;> by_cases hab : a = b <;> simp [liftP, Matrix.diagonal_apply, hrr, hab]

/-- Entrywise evaluation of `liftP`. -/
@[simp]
theorem liftP_apply (S : Finset (ℤ × ℤ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (r r' : S)
    (a b : Fin 4) :
    liftP S A (r, a) (r', b) = if r = r' then A a b else 0 := by rfl

/-- Skin ratio assigned to each onsite sector `k : Fin 4`. -/
noncomputable def blockSkinRatio : Fin 4 → ℝ
  | 0 => r0Skin | 1 => r1Skin | 2 => r1Skin | 3 => r0Skin

/-- Purely imaginary spectral prefactor assigned to each onsite sector `k : Fin 4`. -/
noncomputable def blockScaleC : Fin 4 → ℂ
  | 0 => -Complex.I * s0Scale | 1 => -Complex.I * s1Scale
  | 2 => Complex.I * s1Scale | 3 => Complex.I * s0Scale

/-- Effective $x$-hopping weight assigned to each onsite sector `k : Fin 4`. -/
@[expose] noncomputable def blockA : Fin 4 → ℝ | 0 => 5 | 1 => 6 | 2 => 6 | 3 => 5

/-- Effective $y$-hopping weight assigned to each onsite sector `k : Fin 4`. -/
@[expose] noncomputable def blockB : Fin 4 → ℝ | 0 => b0Eff | 1 => b1Eff | 2 => b1Eff | 3 => b0Eff

/-- Positivity of `blockSkinRatio`. -/
theorem blockSkinRatio_pos (k : Fin 4) : 0 < blockSkinRatio k := by
  fin_cases k <;> simp [blockSkinRatio, r0Skin_pos, r1Skin_pos]

/-- Definitional expansion of `blockSkinRatio`. -/
theorem blockSkinRatio_def :
    blockSkinRatio = fun k : Fin 4 ↦ match k with
      | 0 => r0Skin | 1 => r1Skin | 2 => r1Skin | 3 => r0Skin := by
  ext k; fin_cases k <;> rfl

/-- Entrywise evaluation of `blockSkinRatio`. -/
theorem blockSkinRatio_apply (k : Fin 4) :
    blockSkinRatio k = match k with
      | 0 => r0Skin | 1 => r1Skin | 2 => r1Skin | 3 => r0Skin := by
  fin_cases k <;> rfl

/-- Evaluation of `blockSkinRatio` at index `0`. -/
@[simp] theorem blockSkinRatio_zero : blockSkinRatio 0 = r0Skin := by rfl

/-- Evaluation of `blockSkinRatio` at index `1`. -/
@[simp] theorem blockSkinRatio_one : blockSkinRatio 1 = r1Skin := by rfl

/-- Evaluation of `blockSkinRatio` at index `2`. -/
@[simp] theorem blockSkinRatio_two : blockSkinRatio 2 = r1Skin := by rfl

/-- Evaluation of `blockSkinRatio` at index `3`. -/
@[simp] theorem blockSkinRatio_three : blockSkinRatio 3 = r0Skin := by rfl

/-- Definitional expansion of `blockScaleC`. -/
theorem blockScaleC_def :
    blockScaleC = fun k : Fin 4 ↦ match k with
      | 0 => -Complex.I * s0Scale | 1 => -Complex.I * s1Scale
      | 2 => Complex.I * s1Scale | 3 => Complex.I * s0Scale := by
  ext k; fin_cases k <;> rfl

/-- Entrywise evaluation of `blockScaleC`. -/
theorem blockScaleC_apply (k : Fin 4) :
    blockScaleC k = match k with
      | 0 => -Complex.I * s0Scale | 1 => -Complex.I * s1Scale
      | 2 => Complex.I * s1Scale | 3 => Complex.I * s0Scale := by
  fin_cases k <;> rfl

/-- Evaluation of `blockScaleC` at index `0`. -/
@[simp] theorem blockScaleC_zero : blockScaleC 0 = -Complex.I * s0Scale := by rfl

/-- Evaluation of `blockScaleC` at index `1`. -/
@[simp] theorem blockScaleC_one : blockScaleC 1 = -Complex.I * s1Scale := by rfl

/-- Evaluation of `blockScaleC` at index `2`. -/
@[simp] theorem blockScaleC_two : blockScaleC 2 = Complex.I * s1Scale := by rfl

/-- Evaluation of `blockScaleC` at index `3`. -/
@[simp] theorem blockScaleC_three : blockScaleC 3 = Complex.I * s0Scale := by rfl

/-- Entrywise evaluation of `blockA`. -/
theorem blockA_apply (k : Fin 4) :
    blockA k = match k with | 0 => 5 | 1 => 6 | 2 => 6 | 3 => 5 := by
  fin_cases k <;> rfl

/-- Evaluation of `blockA` at index `0`. -/
@[simp] theorem blockA_zero : blockA 0 = 5 := by rfl

/-- Evaluation of `blockA` at index `1`. -/
@[simp] theorem blockA_one : blockA 1 = 6 := by rfl

/-- Evaluation of `blockA` at index `2`. -/
@[simp] theorem blockA_two : blockA 2 = 6 := by rfl

/-- Evaluation of `blockA` at index `3`. -/
@[simp] theorem blockA_three : blockA 3 = 5 := by rfl

/-- Entrywise evaluation of `blockB`. -/
theorem blockB_apply (k : Fin 4) :
    blockB k = match k with | 0 => b0Eff | 1 => b1Eff | 2 => b1Eff | 3 => b0Eff := by
  fin_cases k <;> rfl

/-- Evaluation of `blockB` at index `0`. -/
@[simp] theorem blockB_zero : blockB 0 = b0Eff := by rfl

/-- Evaluation of `blockB` at index `1`. -/
@[simp] theorem blockB_one : blockB 1 = b1Eff := by rfl

/-- Evaluation of `blockB` at index `2`. -/
@[simp] theorem blockB_two : blockB 2 = b1Eff := by rfl

/-- Evaluation of `blockB` at index `3`. -/
@[simp] theorem blockB_three : blockB 3 = b0Eff := by rfl

/-- Non-Bloch skin similarity reduces each diagonal block of `vConjMat S` to a scalar multiple of
the symmetric real adjacency matrix `siteAdjMat S (blockA k) (blockB k)`. -/
theorem diagBlock_skin_conj (S : Finset (ℤ × ℤ)) (k : Fin 4) (r r' : S) :
    ((blockSkinRatio k ^ (-r.1.1) : ℝ) : ℂ) * vConjMat S (r, k) (r', k) *
        ((blockSkinRatio k ^ r'.1.1 : ℝ) : ℂ) =
      blockScaleC k * (siteAdjMat S (blockA k) (blockB k) r r' : ℂ) := by
  have hr_ne : blockSkinRatio k ≠ 0 := ne_of_gt (blockSkinRatio_pos k)
  have hzpow : ∀ d : ℤ, ((blockSkinRatio k ^ (-r.1.1) : ℝ) : ℂ) *
      ((blockSkinRatio k ^ (r.1.1 + d) : ℝ) : ℂ) = ((blockSkinRatio k ^ d : ℝ) : ℂ) := fun d ↦ by
    rw [← Complex.ofReal_mul, ← zpow_add₀ hr_ne, neg_add_cancel_left]
  have hzpow0 : ((blockSkinRatio k ^ (-r.1.1) : ℝ) : ℂ) *
      ((blockSkinRatio k ^ r.1.1 : ℝ) : ℂ) = 1 := by simpa using hzpow 0
  obtain ⟨hpx_d, hmx_d, hpy_d, hmy_d⟩ := diag_pInv_hop_p k
  rw [vConjMat_apply, hpx_d, hmx_d, hpy_d, hmy_d]
  simp only [siteAdjMat, Matrix.of_apply, Complex.ofReal_add]
  have h1169 : (Real.sqrt 1169 : ℂ) ^ 2 = 1169 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have h1169_ne : (Real.sqrt 1169 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have h726_ne : (Real.sqrt 726374 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hsq1 : (r1Skin : ℂ) = Real.sqrt 726374 / 1507 := by
    have h1 : (r1Skin * 1507) ^ 2 = 726374 := by
      dsimp [r1Skin]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h2 : (r1Skin : ℂ) * 1507 = Real.sqrt 726374 := by
      exact_mod_cast (by
        rw [← Real.sqrt_sq (by have := r1Skin_pos; positivity : 0 ≤ r1Skin * 1507), h1])
    linear_combination h2 / 1507
  have hsq2 : ((r1Skin⁻¹ : ℝ) : ℂ) = Real.sqrt 726374 / 482 := by
    have h1 : (r1Skin⁻¹ * 482) ^ 2 = 726374 := by
      dsimp [r1Skin]; rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h2 : ((r1Skin⁻¹ : ℝ) : ℂ) * 482 = Real.sqrt 726374 := by
      exact_mod_cast (by
        rw [← Real.sqrt_sq (by have := r1Skin_pos; positivity : 0 ≤ r1Skin⁻¹ * 482), h1])
    linear_combination h2 / 482
  by_cases hpx : r'.1 = (r.1.1 + 1, r.1.2)
  · have hmx : r'.1 ≠ (r.1.1 - 1, r.1.2) := by
      rw [hpx]; intro h; have := congrArg Prod.fst h; omega
    have hpy : r'.1 ≠ (r.1.1, r.1.2 + 1) := by
      rw [hpx]; intro h; have := congrArg Prod.fst h; omega
    have hmy : r'.1 ≠ (r.1.1, r.1.2 - 1) := by
      rw [hpx]; intro h; have := congrArg Prod.fst h; omega
    simp only [hmx, hpy, hmy, or_false, ↓reduceIte, add_zero]
    simp only [hpx, ↓reduceIte, Complex.ofReal_zero, add_zero]
    rw [mul_comm _ ((blockSkinRatio k ^ (r.1.1 + 1) : ℝ) : ℂ), ← mul_assoc,
      mul_comm ((blockSkinRatio k ^ (r.1.1 + 1) : ℝ) : ℂ), hzpow 1, zpow_one]
    fin_cases k <;>
      simp only [blockSkinRatio, blockScaleC, blockA, s0Scale, s1Scale, r0Skin] <;>
      push_cast <;> (try rw [hsq1]) <;> field_simp [ω₁_ne, ω₂_ne] <;> ring
  · by_cases hmx : r'.1 = (r.1.1 - 1, r.1.2)
    · have hpy : r'.1 ≠ (r.1.1, r.1.2 + 1) := by
        rw [hmx]; intro h; have := congrArg Prod.fst h; omega
      have hmy : r'.1 ≠ (r.1.1, r.1.2 - 1) := by
        rw [hmx]; intro h; have := congrArg Prod.fst h; omega
      simp only [hpx, hpy, hmy, or_false, false_or, ↓reduceIte, add_zero, zero_add]
      simp only [hmx, ↓reduceIte, Complex.ofReal_zero, add_zero]
      rw [show r.1.1 - 1 = r.1.1 + (-1) by ring,
        mul_comm _ ((blockSkinRatio k ^ (r.1.1 + -1) : ℝ) : ℂ), ← mul_assoc,
        mul_comm ((blockSkinRatio k ^ (r.1.1 + -1) : ℝ) : ℂ), hzpow (-1), zpow_neg_one]
      fin_cases k <;>
        simp only [blockSkinRatio, blockScaleC, blockA, s0Scale, s1Scale, r0Skin]
      · push_cast; field_simp [ω₁_ne, h1169_ne]; ring_nf; rw [h1169]; ring
      · rw [hsq2]; push_cast; field_simp [ω₂_ne]; ring
      · rw [hsq2]; push_cast; field_simp [ω₂_ne]; ring
      · push_cast; field_simp [ω₁_ne, h1169_ne]; ring_nf; rw [h1169]; ring
    · by_cases hpy : r'.1 = (r.1.1, r.1.2 + 1)
      · have hmy : r'.1 ≠ (r.1.1, r.1.2 - 1) := by
          rw [hpy]; intro h; have := congrArg Prod.snd h; omega
        simp only [hpx, hmx, hmy, or_false, ↓reduceIte, add_zero, zero_add]
        simp only [hpy, ↓reduceIte, Complex.ofReal_zero, zero_add]
        rw [mul_comm _ ((blockSkinRatio k ^ r.1.1 : ℝ) : ℂ), ← mul_assoc,
          mul_comm ((blockSkinRatio k ^ r.1.1 : ℝ) : ℂ), hzpow0, one_mul]
        fin_cases k <;> simp only [blockScaleC, blockB, s0Scale, s1Scale, b0Eff, b1Eff] <;>
          push_cast <;> field_simp [ω₁_ne, ω₂_ne, h1169_ne, h726_ne] <;> ring
      · by_cases hmy : r'.1 = (r.1.1, r.1.2 - 1)
        · simp only [hpx, hmx, hpy, or_false, false_or, ↓reduceIte, add_zero, zero_add]
          simp only [hmy, ↓reduceIte, Complex.ofReal_zero, zero_add]
          rw [mul_comm _ ((blockSkinRatio k ^ r.1.1 : ℝ) : ℂ), ← mul_assoc,
            mul_comm ((blockSkinRatio k ^ r.1.1 : ℝ) : ℂ), hzpow0, one_mul]
          fin_cases k <;> simp only [blockScaleC, blockB, s0Scale, s1Scale, b0Eff, b1Eff] <;>
            push_cast <;> field_simp [ω₁_ne, ω₂_ne, h1169_ne, h726_ne] <;> ring
        · simp [hpx, hmx, hpy, hmy]

/-- Stability of strict edge dominance under small $\ell_\infty$ perturbations of a copy-symmetric
wavefunction. -/
theorem edgeOccupationRatioOn_embedSym_pos_of_close
    (S E : Finset (ℤ × ℤ)) (φ φ₀ : S × Fin 4 → ℂ) (hφ_ne : embedSym φ ≠ 0)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hclose : ∀ p, ‖φ p - φ₀ p‖ ≤ η)
    (hsmall : 4 * (S.card : ℝ) * (1 + (E.card : ℝ) / (S \ E).card) * (2 * ‖φ₀‖ + 1) * η <
      (∑ r : S with r.1 ∈ E, ∑ a : Fin 4, ‖φ₀ (r, a)‖ ^ 2) -
        (E.card : ℝ) / (S \ E).card * ∑ r : S with r.1 ∈ S \ E, ∑ a : Fin 4, ‖φ₀ (r, a)‖ ^ 2) :
    0 < edgeOccupationRatioOn S E (toSiteState S (embedSym φ)) := by
  let w : ℝ := (E.card : ℝ) / (S \ E).card; have hw0 : 0 ≤ w := by positivity
  have hsq : ∀ p, |‖φ p‖ ^ 2 - ‖φ₀ p‖ ^ 2| ≤ (2 * ‖φ₀‖ + 1) * η := fun p ↦ by
    have h1 : |‖φ p‖ - ‖φ₀ p‖| ≤ η := (abs_norm_sub_norm_le _ _).trans (hclose p)
    have h3 : ‖φ p‖ + ‖φ₀ p‖ ≤ 2 * ‖φ₀‖ + 1 := by
      linarith [(abs_le.mp h1).2, norm_le_pi_norm φ₀ p]
    rw [show ‖φ p‖ ^ 2 - ‖φ₀ p‖ ^ 2 = (‖φ p‖ - ‖φ₀ p‖) * (‖φ p‖ + ‖φ₀ p‖) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖φ p‖ + ‖φ₀ p‖)]
    exact (mul_le_mul h1 h3 (by positivity) hη0).trans (le_of_eq (mul_comm _ _))
  have hsum : ∀ F : Finset S,
      |∑ r ∈ F, ∑ a : Fin 4, ‖φ (r, a)‖ ^ 2 - ∑ r ∈ F, ∑ a : Fin 4, ‖φ₀ (r, a)‖ ^ 2| ≤
        4 * (S.card : ℝ) * (2 * ‖φ₀‖ + 1) * η := fun F ↦ by
    rw [← Finset.sum_sub_distrib]
    have hF : (F.card : ℝ) ≤ S.card := by
      exact_mod_cast (Finset.card_le_univ F).trans_eq (Fintype.card_coe S)
    calc |∑ r ∈ F, (∑ a : Fin 4, ‖φ (r, a)‖ ^ 2 - ∑ a : Fin 4, ‖φ₀ (r, a)‖ ^ 2)|
        ≤ ∑ r ∈ F, ∑ a : Fin 4, |‖φ (r, a)‖ ^ 2 - ‖φ₀ (r, a)‖ ^ 2| := by
            simp_rw [← Finset.sum_sub_distrib]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (F.card : ℝ) * (4 * ((2 * ‖φ₀‖ + 1) * η)) :=
            (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun a _ ↦ hsq (r, a)).trans
              (le_of_eq (by simp))
      _ ≤ 4 * (S.card : ℝ) * (2 * ‖φ₀‖ + 1) * η := by
            have := mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ 4 * ((2 * ‖φ₀‖ + 1) * η))
            linarith
  have h1 := (abs_le.mp (hsum (Finset.univ.filter fun r : S ↦ r.1 ∈ E))).1
  have h2 := mul_le_mul_of_nonneg_left
    (abs_le.mp (hsum (Finset.univ.filter fun r : S ↦ r.1 ∈ S \ E))).2 hw0
  have hnum_pos : 0 < (∑ r : S with r.1 ∈ E, ∑ a : Fin 4, ‖φ (r, a)‖ ^ 2) -
      w * ∑ r : S with r.1 ∈ S \ E, ∑ a : Fin 4, ‖φ (r, a)‖ ^ 2 := by nlinarith
  rw [edgeOccupationRatioOn_def]; simp_rw [norm_sq_toSiteState_embedSym, ← Finset.mul_sum]
  have hden : 0 < ∑ r : S, ∑ b : Fin 4, ‖φ (r, b)‖ ^ 2 := by
    obtain ⟨⟨r1, a1⟩, hp1⟩ : ∃ p, embedSym φ p ≠ 0 := Function.ne_iff.mp hφ_ne
    exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨r1, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨embedSymIdx a1, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hp1)⟩⟩
  rw [show 2 * ∑ r : S with r.1 ∈ E, ∑ b : Fin 4, ‖φ (r, b)‖ ^ 2 -
      w * (2 * ∑ r : S with r.1 ∈ S \ E, ∑ b : Fin 4, ‖φ (r, b)‖ ^ 2) =
      2 * ((∑ r : S with r.1 ∈ E, ∑ b : Fin 4, ‖φ (r, b)‖ ^ 2) -
        w * ∑ r : S with r.1 ∈ S \ E, ∑ b : Fin 4, ‖φ (r, b)‖ ^ 2) by ring]
  exact div_pos (by linarith) (by linarith)

end CopySymmetricSector

end Papers.arxiv_2507_17295
