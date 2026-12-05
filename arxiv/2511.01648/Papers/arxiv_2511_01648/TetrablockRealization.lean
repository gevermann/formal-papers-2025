module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Keshari, Shubhankar Mandal,
   Avijit Pal, "Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and
   $G_{E(3;2;1,2)}$", arXiv:2511.01648, https://arxiv.org/abs/2511.01648. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.01648/README.md.
-/

public import «Papers».arxiv_2511_01648.«HardyOuterFactor»

/-!
# Canonical $2 \times 2$ Schur Realization and Pick Reduction on $\Gamma_{E(2;2;1,1)}$

This module proves the canonical $2 \times 2$ matricial Schur realization of holomorphic maps into
the closed tetrablock $\Gamma_{E(2;2;1,1)}$ (Abouhajar–White–Young / Brown–Lykova–Young) and its
consequence for finite Nevanlinna–Pick interpolation on $\Gamma_{E(2;2;1,1)}$, which form the core
engine shared by Theorems 5.1–5.4 of `arXiv:2511.01648`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder NNReal

namespace Papers.arxiv_2511_01648

/-- Embed the $(i, j)$-entry of $F \in \mathcal{S}_1(\mathbb{C}^k, \mathbb{C}^k)$ into the Hardy
algebra $H^\infty(\mathbb{D})$. -/
def MatricialSchur.entryHInfty {k : ℕ} (F : MatricialSchur k) (i j : Fin k) :
    Complex.HInftyBanachAlg (ball (0 : ℂ) 1) :=
  toHInftyOfBounded (F.entry_differentiableOn i j) (fun _ hw ↦ F.norm_entry_le_one hw i j)

@[simp, grind =]
theorem MatricialSchur.entryHInfty_apply {k : ℕ} (F : MatricialSchur k) (i j : Fin k)
    (z : ball (0 : ℂ) 1) : (F.entryHInfty i j).1 z = F z.1 i j :=
  toHInftyOfBounded_apply _ _ z

/-- Predicate asserting that $F \in \mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$ is a canonical
balanced outer $2 \times 2$ Schur realization of $y : \mathbb{D} \to \Gamma_{E(2;2;1,1)}$. -/
def IsCanonicalTetrablockRealization (y : ℂ → Fin 3 → ℂ) (F : MatricialSchur 2) : Prop :=
  (∀ w ∈ unitDisc, tetrablockMap (F w) = y w) ∧
  (∀ᵐ t : UnitAddCircle ∂volume,
    ‖Complex.radialBoundaryValue (F.entryHInfty 0 1) t‖ =
      ‖Complex.radialBoundaryValue (F.entryHInfty 1 0) t‖) ∧
  ((∀ w ∈ unitDisc, F w 1 0 = 0) ∨ Complex.IsOuterElement (F.entryHInfty 1 0)) ∧
  (0 ≤ (F 0 1 0).re ∧ (F 0 1 0).im = 0)

theorem isCanonicalTetrablockRealization_def (y : ℂ → Fin 3 → ℂ) (F : MatricialSchur 2) :
    IsCanonicalTetrablockRealization y F =
      ((∀ w ∈ unitDisc, tetrablockMap (F w) = y w) ∧
      (∀ᵐ t : UnitAddCircle ∂volume,
        ‖Complex.radialBoundaryValue (F.entryHInfty 0 1) t‖ =
          ‖Complex.radialBoundaryValue (F.entryHInfty 1 0) t‖) ∧
      ((∀ w ∈ unitDisc, F w 1 0 = 0) ∨ Complex.IsOuterElement (F.entryHInfty 1 0)) ∧
      (0 ≤ (F 0 1 0).re ∧ (F 0 1 0).im = 0)) := rfl

private lemma radialBoundary_mem_closedTetrablock_ae {y : ℂ → Fin 3 → ℂ}
    (hy_hol : DifferentiableOn ℂ y unitDisc) (hy_mem : ∀ w ∈ unitDisc, y w ∈ closedTetrablock) :
    let Y : Fin 3 → Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := fun k ↦
      toHInftyOfBounded
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) k).differentiableOn.comp
          hy_hol (mapsTo_univ _ _))
        (fun w hw ↦ by
          obtain ⟨h0, h1, h2⟩ := norm_le_one_of_mem_closedTetrablock (hy_mem w hw)
          fin_cases k <;> assumption)
    ∀ᵐ t : UnitAddCircle ∂volume,
      (fun k : Fin 3 ↦ Complex.radialBoundaryValue (Y k) t) ∈ closedTetrablock := by
  intro Y
  filter_upwards [Complex.fatouRadialLimitProperty (Y 0), Complex.fatouRadialLimitProperty (Y 1),
    Complex.fatouRadialLimitProperty (Y 2)] with t ⟨L0, hL0⟩ ⟨L1, hL1⟩ ⟨L2, hL2⟩
  have heq_bd : (fun k : Fin 3 ↦ Complex.radialBoundaryValue (Y k) t) = ![L0, L1, L2] := by
    ext k
    fin_cases k
    · exact hL0.radialBoundaryValue_eq
    · exact hL1.radialBoundaryValue_eq
    · exact hL2.radialBoundaryValue_eq
  rw [heq_bd, mem_closedTetrablock_iff_psd]
  have hY_apply (k : Fin 3) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
      (Y k).1 ⟨(r : ℂ) * (AddCircle.toCircle t : ℂ), by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0]
        exact hr1⟩ = y ((r : ℂ) * (AddCircle.toCircle t : ℂ)) k :=
    toHInftyOfBounded_apply _ _ _
  have hlim (k : Fin 3) {L : ℂ} (hL : Complex.HasRadialBoundaryLimitAt (Y k) t L) :
      Tendsto (fun r : ℝ ↦ y ((r : ℂ) * (AddCircle.toCircle t : ℂ)) k) (𝓝[<] 1) (𝓝 L) := by
    rw [Complex.hasRadialBoundaryLimitAt_iff] at hL
    refine hL.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]
      exact hr1
    rw [Complex.bcfZeroExtend_of_mem _ hmem, hY_apply k hr0.le hr1]
  have ht0 := hlim 0 hL0
  have ht1 := hlim 1 hL1
  have ht2 := hlim 2 hL2
  have hmem_r : ∀ᶠ r : ℝ in 𝓝[<] 1,
      y ((r : ℂ) * (AddCircle.toCircle t : ℂ)) ∈ closedTetrablock := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    exact hy_mem _ (by
      rw [mem_unitDisc_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]
      exact hr1)
  have h_ev := hmem_r.mono fun r hr ↦ mem_closedTetrablock_iff_psd.mp hr
  have h0_t : Tendsto (fun r : ℝ ↦ ‖y ((r : ℂ) * (AddCircle.toCircle t : ℂ)) 0‖)
      (𝓝[<] 1) (𝓝 ‖L0‖) := ht0.norm
  have h1_t : Tendsto (fun r : ℝ ↦ ‖y ((r : ℂ) * (AddCircle.toCircle t : ℂ)) 1‖)
      (𝓝[<] 1) (𝓝 ‖L1‖) := ht1.norm
  have h2_t : Tendsto (fun r : ℝ ↦ ‖y ((r : ℂ) * (AddCircle.toCircle t : ℂ)) 2‖)
      (𝓝[<] 1) (𝓝 ‖L2‖) := ht2.norm
  have hd' : Tendsto (fun r : ℝ ↦
      ‖y ((r : ℂ) * (AddCircle.toCircle t : ℂ)) 0 *
        y ((r : ℂ) * (AddCircle.toCircle t : ℂ)) 1 -
        y ((r : ℂ) * (AddCircle.toCircle t : ℂ)) 2‖) (𝓝[<] 1)
      (𝓝 ‖L0 * L1 - L2‖) := ((ht0.mul ht1).sub ht2).norm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩
  · simpa using ge_of_tendsto ((tendsto_const_nhds.sub (h0_t.pow 2)).sub hd')
      (h_ev.mono fun _ h ↦ h.1)
  · simpa using ge_of_tendsto ((tendsto_const_nhds.sub (h1_t.pow 2)).sub hd')
      (h_ev.mono fun _ h ↦ h.2.1)
  · simpa using ge_of_tendsto
      ((((tendsto_const_nhds.sub (h0_t.pow 2)).sub (h1_t.pow 2)).add (h2_t.pow 2)).sub
        (tendsto_const_nhds.mul hd'))
      (h_ev.mono fun _ h ↦ h.2.2)

private lemma boundary_defect2_eq_tetrablock_det {b0 b1 b2 c12 c21 : ℂ}
    (hprod : c12 * c21 = b0 * b1 - b2) (hnorm : ‖c12‖ = ‖c21‖) :
    (1 - ‖b0‖ ^ 2 - ‖c21‖ ^ 2) * (1 - ‖c12‖ ^ 2 - ‖b1‖ ^ 2) -
        ‖starRingEnd ℂ b0 * c12 + starRingEnd ℂ c21 * b1‖ ^ 2 =
      1 - ‖b0‖ ^ 2 - ‖b1‖ ^ 2 + ‖b2‖ ^ 2 - 2 * ‖b0 * b1 - b2‖ := by
  have hb2 : b2 = b0 * b1 - c12 * c21 := by linear_combination hprod
  have hnorm_prod : ‖b0 * b1 - b2‖ = ‖c21‖ ^ 2 := by
    rw [← hprod, norm_mul, hnorm, sq]
  have hceq : c12.re * c12.re + c12.im * c12.im = c21.re * c21.re + c21.im * c21.im := by
    have hsq : ‖c12‖ ^ 2 = ‖c21‖ ^ 2 := by rw [hnorm]
    rwa [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq
  have hmul_c : (c12.re * c12.re + c12.im * c12.im) * (c21.re * c21.re + c21.im * c21.im) =
      (c21.re * c21.re + c21.im * c21.im) ^ 2 := by
    rw [hceq]; ring
  rw [hnorm_prod, hb2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  have hid : (1 - (b0.re * b0.re + b0.im * b0.im) - (c21.re * c21.re + c21.im * c21.im)) *
      (1 - (c12.re * c12.re + c12.im * c12.im) - (b1.re * b1.re + b1.im * b1.im)) -
      ((b0.re * c12.re - -b0.im * c12.im + (c21.re * b1.re - -c21.im * b1.im)) *
          (b0.re * c12.re - -b0.im * c12.im + (c21.re * b1.re - -c21.im * b1.im)) +
        (b0.re * c12.im + -b0.im * c12.re + (c21.re * b1.im + -c21.im * b1.re)) *
          (b0.re * c12.im + -b0.im * c12.re + (c21.re * b1.im + -c21.im * b1.re))) -
      (1 - (b0.re * b0.re + b0.im * b0.im) - (b1.re * b1.re + b1.im * b1.im) +
        ((b0.re * b1.re - b0.im * b1.im - (c12.re * c21.re - c12.im * c21.im)) *
            (b0.re * b1.re - b0.im * b1.im - (c12.re * c21.re - c12.im * c21.im)) +
          (b0.re * b1.im + b0.im * b1.re - (c12.re * c21.im + c12.im * c21.re)) *
            (b0.re * b1.im + b0.im * b1.re - (c12.re * c21.im + c12.im * c21.re))) -
        2 * (c21.re * c21.re + c21.im * c21.im)) =
      (c21.re * c21.re + c21.im * c21.im) - (c12.re * c12.re + c12.im * c12.im) := by
    ring
  linarith [hid, hceq]

/-- **Canonical $2 \times 2$ Schur realization of holomorphic maps into $\Gamma_{E(2;2;1,1)}$**:
every holomorphic map $y : \mathbb{D} \to \Gamma_{E(2;2;1,1)}$ admits a canonical balanced outer
realization $F \in \mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$, unique on $\mathbb{D}$. -/
theorem exists_unique_tetrablock_schur_realization {y : ℂ → Fin 3 → ℂ}
    (hy_hol : DifferentiableOn ℂ y unitDisc)
    (hy_mem : ∀ w ∈ unitDisc, y w ∈ closedTetrablock) :
    (∃ F : MatricialSchur 2, IsCanonicalTetrablockRealization y F) ∧
      ∀ F₁ F₂ : MatricialSchur 2,
        IsCanonicalTetrablockRealization y F₁ →
        IsCanonicalTetrablockRealization y F₂ →
        Set.EqOn F₁ F₂ unitDisc := by
  classical
  have hyk_hol (k : Fin 3) : DifferentiableOn ℂ (fun w ↦ y w k) unitDisc :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) k).differentiableOn.comp
      hy_hol (mapsTo_univ _ _)
  have hyk_bd (k : Fin 3) : ∀ w ∈ unitDisc, ‖y w k‖ ≤ 1 := fun w hw ↦ by
    obtain ⟨h0, h1, h2⟩ := norm_le_one_of_mem_closedTetrablock (hy_mem w hw)
    fin_cases k <;> assumption
  let Y : Fin 3 → Complex.HInftyBanachAlg (ball (0 : ℂ) 1) :=
    fun k ↦ toHInftyOfBounded (hyk_hol k) (hyk_bd k)
  let D : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := Y 0 * Y 1 - Y 2
  have hD_apply (z : ball (0 : ℂ) 1) : D.1 z = y z.1 0 * y z.1 1 - y z.1 2 := by
    change (Y 0).1 z * (Y 1).1 z - (Y 2).1 z = _
    simp [Y]
  have hex : ∃ F : MatricialSchur 2, IsCanonicalTetrablockRealization y F := by
    by_cases hD0 : D = 0
    · have htri : ∀ w ∈ unitDisc, y w 0 * y w 1 - y w 2 = 0 := fun w hw ↦ by
        have hz : D.1 ⟨w, hw⟩ = 0 := by rw [hD0]; rfl
        rwa [hD_apply ⟨w, hw⟩] at hz
      let F : MatricialSchur 2 :=
        { toFun := fun w ↦ !![y w 0, 0; 0, y w 1]
          differentiableOn' := by
            change DifferentiableOn ℂ (fun (w : ℂ) (i j : Fin 2) ↦
              !![y w 0, 0; 0, y w 1] i j) unitDisc
            rw [differentiableOn_pi]; intro i; rw [differentiableOn_pi]; intro j
            fin_cases i <;> fin_cases j
            · exact hyk_hol 0
            · exact differentiableOn_const 0
            · exact differentiableOn_const 0
            · exact hyk_hol 1
          norm_le_one' := fun w hw ↦ by
            have hdiag : (!![y w 0, (0 : ℂ); 0, y w 1] : Matrix (Fin 2) (Fin 2) ℂ) =
                Matrix.diagonal ![y w 0, y w 1] := by
              ext i j; fin_cases i <;> fin_cases j <;> rfl
            rw [hdiag, Matrix.l2_opNorm_diagonal]
            refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
            fin_cases i
            · exact hyk_bd 0 w hw
            · exact hyk_bd 1 w hw }
      refine ⟨F, ?_, ?_, Or.inl fun _ _ ↦ rfl, by simp [F]⟩
      · intro w hw
        ext k
        fin_cases k
        · rfl
        · rfl
        · simp only [tetrablockMap, F, Matrix.det_fin_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
          exact sub_eq_zero.mp (htri w hw)
      · have h01_eq : F.entryHInfty 0 1 = F.entryHInfty 1 0 := by
          apply Subtype.ext; ext z; simp [MatricialSchur.entryHInfty, F]
        rw [h01_eq]
        exact Eventually.of_forall fun _ ↦ rfl
    · obtain ⟨f₁₂, f₂₁, hf₂₁_out, hf₂₁_0, hfac, hf_norm, hf_sq⟩ :=
        exists_balanced_factorization hD0
      let rawF : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦
        !![y w 0, Complex.bcfZeroExtend f₁₂.1 w; Complex.bcfZeroExtend f₂₁.1 w, y w 1]
      have hraw_hol : ∀ i j : Fin 2, DifferentiableOn ℂ (fun w ↦ rawF w i j) unitDisc := by
        intro i j
        fin_cases i <;> fin_cases j
        · exact hyk_hol 0
        · exact f₁₂.2
        · exact f₂₁.2
        · exact hyk_hol 1
      let M : ℝ := max 1 (max ‖f₁₂‖ ‖f₂₁‖)
      have hraw_bd : ∀ i j : Fin 2, ∀ w ∈ unitDisc, ‖rawF w i j‖ ≤ M := by
        intro i j w hw
        fin_cases i <;> fin_cases j
        · exact (hyk_bd 0 w hw).trans (le_max_left _ _)
        · exact (Complex.norm_bcfZeroExtend_le_norm f₁₂ w).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact (Complex.norm_bcfZeroExtend_le_norm f₂₁ w).trans
            ((le_max_right _ _).trans (le_max_right _ _))
        · exact (hyk_bd 1 w hw).trans (le_max_left _ _)
      have hH00 : toHInftyOfBounded (hraw_hol 0 0) (hraw_bd 0 0) = Y 0 := by
        apply Subtype.ext; ext z; rfl
      have hH01 : toHInftyOfBounded (hraw_hol 0 1) (hraw_bd 0 1) = f₁₂ := by
        apply Subtype.ext; ext z
        change Complex.bcfZeroExtend f₁₂.1 z.1 = f₁₂.1 z
        exact Complex.bcfZeroExtend_of_mem f₁₂.1 z.2
      have hH10 : toHInftyOfBounded (hraw_hol 1 0) (hraw_bd 1 0) = f₂₁ := by
        apply Subtype.ext; ext z
        change Complex.bcfZeroExtend f₂₁.1 z.1 = f₂₁.1 z
        exact Complex.bcfZeroExtend_of_mem f₂₁.1 z.2
      have hH11 : toHInftyOfBounded (hraw_hol 1 1) (hraw_bd 1 1) = Y 1 := by
        apply Subtype.ext; ext z; rfl
      have hnorm_raw : ∀ w ∈ unitDisc, ‖rawF w‖ ≤ 1 := by
        refine norm_le_one_of_ae_boundary_defect2 hraw_hol hraw_bd ?_
        rw [hH00, hH01, hH10, hH11]
        filter_upwards [radialBoundary_mem_closedTetrablock_ae hy_hol hy_mem, hf_norm, hf_sq,
          Complex.fatouRadialLimitProperty (Y 0), Complex.fatouRadialLimitProperty (Y 1),
          Complex.fatouRadialLimitProperty (Y 2), Complex.fatouRadialLimitProperty f₁₂,
          Complex.fatouRadialLimitProperty f₂₁]
          with t ht_tet ht_eq ⟨ht_sq1, ht_sq2⟩
            ⟨L0, hLY0⟩ ⟨L1, hLY1⟩ ⟨L2, hLY2⟩ ⟨L12, hLf12⟩ ⟨L21, hLf21⟩
        have hpsd := mem_closedTetrablock_iff_psd.mp ht_tet
        obtain ⟨hd0, hd1, hdet_tet⟩ := hpsd
        change 0 ≤ 1 - ‖Complex.radialBoundaryValue (Y 0) t‖ ^ 2 -
            ‖Complex.radialBoundaryValue (Y 0) t * Complex.radialBoundaryValue (Y 1) t -
              Complex.radialBoundaryValue (Y 2) t‖ at hd0
        change 0 ≤ 1 - ‖Complex.radialBoundaryValue (Y 1) t‖ ^ 2 -
            ‖Complex.radialBoundaryValue (Y 0) t * Complex.radialBoundaryValue (Y 1) t -
              Complex.radialBoundaryValue (Y 2) t‖ at hd1
        change 0 ≤ 1 - ‖Complex.radialBoundaryValue (Y 0) t‖ ^ 2 -
            ‖Complex.radialBoundaryValue (Y 1) t‖ ^ 2 +
            ‖Complex.radialBoundaryValue (Y 2) t‖ ^ 2 -
            2 * ‖Complex.radialBoundaryValue (Y 0) t * Complex.radialBoundaryValue (Y 1) t -
              Complex.radialBoundaryValue (Y 2) t‖ at hdet_tet
        set b0 := Complex.radialBoundaryValue (Y 0) t
        set b1 := Complex.radialBoundaryValue (Y 1) t
        set b2 := Complex.radialBoundaryValue (Y 2) t
        set c12 := Complex.radialBoundaryValue f₁₂ t
        set c21 := Complex.radialBoundaryValue f₂₁ t
        have hD_bd : Complex.radialBoundaryValue D t = b0 * b1 - b2 := by
          have hlim : Complex.HasRadialBoundaryLimitAt (Y 0 * Y 1 + (-1 : ℂ) • Y 2) t
              (L0 * L1 + (-1 : ℂ) * L2) := (hLY0.mul hLY1).add (hLY2.smul (-1))
          have hDeq : Y 0 * Y 1 + (-1 : ℂ) • Y 2 = D := by
            rw [neg_one_smul, ← sub_eq_add_neg]
          rw [hDeq] at hlim
          have hb0 : b0 = L0 := hLY0.radialBoundaryValue_eq
          have hb1 : b1 = L1 := hLY1.radialBoundaryValue_eq
          have hb2 : b2 = L2 := hLY2.radialBoundaryValue_eq
          rw [hlim.radialBoundaryValue_eq, hb0, hb1, hb2]
          ring
        have hprod_bd : c12 * c21 = b0 * b1 - b2 := by
          have hlim : Complex.HasRadialBoundaryLimitAt (f₁₂ * f₂₁) t (L12 * L21) :=
            hLf12.mul hLf21
          rw [hfac] at hlim
          have hc12 : c12 = L12 := hLf12.radialBoundaryValue_eq
          have hc21 : c21 = L21 := hLf21.radialBoundaryValue_eq
          rw [hc12, hc21, ← hlim.radialBoundaryValue_eq, hD_bd]
        rw [hD_bd] at ht_sq1 ht_sq2
        have h10 : 0 ≤ 1 - ‖b0‖ ^ 2 - ‖c21‖ ^ 2 := by rw [ht_sq2]; exact hd0
        have h11 : 0 ≤ 1 - ‖c12‖ ^ 2 - ‖b1‖ ^ 2 := by linarith [hd1, ht_sq1]
        have h12 : 0 ≤ (1 - ‖b0‖ ^ 2 - ‖c21‖ ^ 2) * (1 - ‖c12‖ ^ 2 - ‖b1‖ ^ 2) -
            ‖starRingEnd ℂ b0 * c12 + starRingEnd ℂ c21 * b1‖ ^ 2 := by
          rw [boundary_defect2_eq_tetrablock_det hprod_bd ht_eq]
          exact hdet_tet
        exact ⟨h10, h11, h12⟩
      let F : MatricialSchur 2 :=
        { toFun := rawF
          differentiableOn' := by
            change DifferentiableOn ℂ (fun w i j ↦ rawF w i j) unitDisc
            rw [differentiableOn_pi]; intro i; rw [differentiableOn_pi]; intro j
            exact hraw_hol i j
          norm_le_one' := hnorm_raw }
      have hF01 : F.entryHInfty 0 1 = f₁₂ := by
        apply Subtype.ext; ext z
        change Complex.bcfZeroExtend f₁₂.1 z.1 = f₁₂.1 z
        exact Complex.bcfZeroExtend_of_mem f₁₂.1 z.2
      have hF10 : F.entryHInfty 1 0 = f₂₁ := by
        apply Subtype.ext; ext z
        change Complex.bcfZeroExtend f₂₁.1 z.1 = f₂₁.1 z
        exact Complex.bcfZeroExtend_of_mem f₂₁.1 z.2
      refine ⟨F, ?_, ?_, Or.inr (hF10 ▸ hf₂₁_out), ?_⟩
      · intro w hw
        have hF00w : F w 0 0 = y w 0 := rfl
        have hF11w : F w 1 1 = y w 1 := rfl
        have hF01w : F w 0 1 = f₁₂.1 ⟨w, hw⟩ := by
          change Complex.bcfZeroExtend f₁₂.1 w = f₁₂.1 ⟨w, hw⟩
          exact Complex.bcfZeroExtend_of_mem f₁₂.1 hw
        have hF10w : F w 1 0 = f₂₁.1 ⟨w, hw⟩ := by
          change Complex.bcfZeroExtend f₂₁.1 w = f₂₁.1 ⟨w, hw⟩
          exact Complex.bcfZeroExtend_of_mem f₂₁.1 hw
        have hfz : f₁₂.1 ⟨w, hw⟩ * f₂₁.1 ⟨w, hw⟩ = y w 0 * y w 1 - y w 2 := by
          have := congrArg (fun g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦ g.1 ⟨w, hw⟩) hfac
          simpa [hD_apply ⟨w, hw⟩] using this
        ext k
        fin_cases k
        · exact hF00w
        · exact hF11w
        · simp only [tetrablockMap, Matrix.det_fin_two]
          change F w 0 0 * F w 1 1 - F w 0 1 * F w 1 0 = y w 2
          rw [hF00w, hF11w, hF01w, hF10w, hfz]
          ring
      · rw [hF01, hF10]; exact hf_norm
      · simpa [F, rawF, Complex.bcfZeroExtend_of_mem _ zero_mem_unitDisc] using hf₂₁_0
  refine ⟨hex, fun F₁ F₂ h₁ h₂ w hw ↦ ?_⟩
  obtain ⟨htet₁, hbd₁, hout₁, h0₁⟩ := h₁
  obtain ⟨htet₂, hbd₂, hout₂, h0₂⟩ := h₂
  have hdiag00 : ∀ z ∈ unitDisc, F₁ z 0 0 = F₂ z 0 0 := fun z hz ↦
    (congrFun (htet₁ z hz) 0).trans (congrFun (htet₂ z hz) 0).symm
  have hdiag11 : ∀ z ∈ unitDisc, F₁ z 1 1 = F₂ z 1 1 := fun z hz ↦
    (congrFun (htet₁ z hz) 1).trans (congrFun (htet₂ z hz) 1).symm
  have hprod_eq (F : MatricialSchur 2) (htet : ∀ z ∈ unitDisc, tetrablockMap (F z) = y z) :
      F.entryHInfty 0 1 * F.entryHInfty 1 0 = D := by
    apply Subtype.ext; ext z
    have hz0 : F z.1 0 0 = y z.1 0 := congrFun (htet z.1 z.2) 0
    have hz1 : F z.1 1 1 = y z.1 1 := congrFun (htet z.1 z.2) 1
    have hz2 : F z.1 0 0 * F z.1 1 1 - F z.1 0 1 * F z.1 1 0 = y z.1 2 := by
      have h2 := congrFun (htet z.1 z.2) 2
      simpa [tetrablockMap, Matrix.det_fin_two] using h2
    change F z.1 0 1 * F z.1 1 0 = D.1 z
    rw [hD_apply z, ← hz0, ← hz1, ← hz2]
    ring
  have hp1 := hprod_eq F₁ htet₁
  have hp2 := hprod_eq F₂ htet₂
  have h0_lim : ∀ t : UnitAddCircle, Complex.HasRadialBoundaryLimitAt
      (0 : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) t 0 := fun t ↦ by
    rw [Complex.hasRadialBoundaryLimitAt_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]
      exact hr1
    rw [Complex.bcfZeroExtend_of_mem _ hmem]; rfl
  rcases hout₁ with hzero₁ | ho₁
  · have hD_zero : D = 0 := by
      have h10_zero : F₁.entryHInfty 1 0 = 0 := by
        apply Subtype.ext; ext z; exact hzero₁ z.1 z.2
      rw [← hp1, h10_zero, mul_zero]
    rcases hout₂ with hzero₂ | ho₂
    · have h01_zero (F : MatricialSchur 2)
          (hbd : ∀ᵐ t : UnitAddCircle ∂volume,
            ‖Complex.radialBoundaryValue (F.entryHInfty 0 1) t‖ =
              ‖Complex.radialBoundaryValue (F.entryHInfty 1 0) t‖)
          (hz10 : ∀ z ∈ unitDisc, F z 1 0 = 0) :
          ∀ z ∈ unitDisc, F z 0 1 = 0 := by
        have h10_0 : F.entryHInfty 1 0 = 0 := by
          apply Subtype.ext; ext z; exact hz10 z.1 z.2
        have hnorm0 : ‖F.entryHInfty 0 1‖ ≤ 0 := by
          refine Complex.norm_hInfty_le_of_ae_norm_radialBoundaryValue_le le_rfl ?_
          filter_upwards [hbd] with t ht
          rw [ht, h10_0, (h0_lim t).radialBoundaryValue_eq, norm_zero]
        intro z hz
        have hle := (BoundedContinuousFunction.norm_coe_le_norm
          (F.entryHInfty 0 1).1 ⟨z, hz⟩).trans hnorm0
        exact norm_le_zero_iff.mp hle
      ext i j
      fin_cases i <;> fin_cases j
      · exact hdiag00 w hw
      · change F₁ w 0 1 = F₂ w 0 1
        rw [h01_zero F₁ hbd₁ hzero₁ w hw, h01_zero F₂ hbd₂ hzero₂ w hw]
      · change F₁ w 1 0 = F₂ w 1 0
        rw [hzero₁ w hw, hzero₂ w hw]
      · exact hdiag11 w hw
    · exfalso
      rw [hD_zero] at hp2
      have h01_zero : F₂.entryHInfty 0 1 = 0 := by
        apply Subtype.ext; ext z
        have hmul0 : F₂ z.1 0 1 * F₂ z.1 1 0 = 0 := by
          have := congrArg (fun g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦ g.1 z) hp2
          simpa using this
        exact (mul_eq_zero.mp hmul0).resolve_right (ho₂.apply_ne_zero z)
      obtain ⟨_, _, hae_nz, _, _⟩ := Complex.isOuterElement_iff.mp ho₂
      have hae_false : ∀ᵐ t : UnitAddCircle ∂volume, False := by
        filter_upwards [hbd₂, hae_nz] with t ht hnz
        rw [h01_zero, (h0_lim t).radialBoundaryValue_eq, norm_zero] at ht
        exact hnz (norm_eq_zero.mp ht.symm)
      have h0 := ae_iff.mp hae_false
      have huniv : volume (univ : Set UnitAddCircle) = 0 := by
        rw [show (univ : Set UnitAddCircle) = {a | ¬False} by ext; simp]
        exact h0
      simp [AddCircle.volume_eq_smul_haarAddCircle] at huniv
  · rcases hout₂ with hzero₂ | ho₂
    · exfalso
      have hD_zero : D = 0 := by
        have h10_zero : F₂.entryHInfty 1 0 = 0 := by
          apply Subtype.ext; ext z; exact hzero₂ z.1 z.2
        rw [← hp2, h10_zero, mul_zero]
      rw [hD_zero] at hp1
      have h01_zero : F₁.entryHInfty 0 1 = 0 := by
        apply Subtype.ext; ext z
        have hmul0 : F₁ z.1 0 1 * F₁ z.1 1 0 = 0 := by
          have := congrArg (fun g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦ g.1 z) hp1
          simpa using this
        exact (mul_eq_zero.mp hmul0).resolve_right (ho₁.apply_ne_zero z)
      obtain ⟨_, _, hae_nz, _, _⟩ := Complex.isOuterElement_iff.mp ho₁
      have hae_false : ∀ᵐ t : UnitAddCircle ∂volume, False := by
        filter_upwards [hbd₁, hae_nz] with t ht hnz
        rw [h01_zero, (h0_lim t).radialBoundaryValue_eq, norm_zero] at ht
        exact hnz (norm_eq_zero.mp ht.symm)
      have h0 := ae_iff.mp hae_false
      have huniv : volume (univ : Set UnitAddCircle) = 0 := by
        rw [show (univ : Set UnitAddCircle) = {a | ¬False} by ext; simp]
        exact h0
      simp [AddCircle.volume_eq_smul_haarAddCircle] at huniv
    · have hae_eq : ∀ᵐ t : UnitAddCircle ∂volume,
          ‖Complex.radialBoundaryValue (F₁.entryHInfty 1 0) t‖ =
            ‖Complex.radialBoundaryValue (F₂.entryHInfty 1 0) t‖ := by
        filter_upwards [hbd₁, hbd₂,
          Complex.fatouRadialLimitProperty (F₁.entryHInfty 0 1),
          Complex.fatouRadialLimitProperty (F₁.entryHInfty 1 0),
          Complex.fatouRadialLimitProperty (F₂.entryHInfty 0 1),
          Complex.fatouRadialLimitProperty (F₂.entryHInfty 1 0)]
          with t ht₁ ht₂ ⟨_, hL1_01⟩ ⟨_, hL1_10⟩ ⟨_, hL2_01⟩ ⟨_, hL2_10⟩
        have hm1 := hL1_01.mul hL1_10
        have hm2 := hL2_01.mul hL2_10
        rw [hp1] at hm1
        rw [hp2] at hm2
        have hsq_eq : ‖Complex.radialBoundaryValue (F₁.entryHInfty 1 0) t‖ ^ 2 =
            ‖Complex.radialBoundaryValue (F₂.entryHInfty 1 0) t‖ ^ 2 := by
          calc ‖Complex.radialBoundaryValue (F₁.entryHInfty 1 0) t‖ ^ 2
              = ‖Complex.radialBoundaryValue (F₁.entryHInfty 0 1) t *
                  Complex.radialBoundaryValue (F₁.entryHInfty 1 0) t‖ := by
                rw [norm_mul, ht₁, sq]
            _ = ‖Complex.radialBoundaryValue D t‖ := by
                rw [hm1.radialBoundaryValue_eq, hL1_01.radialBoundaryValue_eq,
                  hL1_10.radialBoundaryValue_eq]
            _ = ‖Complex.radialBoundaryValue (F₂.entryHInfty 0 1) t *
                  Complex.radialBoundaryValue (F₂.entryHInfty 1 0) t‖ := by
                rw [hm2.radialBoundaryValue_eq, hL2_01.radialBoundaryValue_eq,
                  hL2_10.radialBoundaryValue_eq]
            _ = ‖Complex.radialBoundaryValue (F₂.entryHInfty 1 0) t‖ ^ 2 := by
                rw [norm_mul, ht₂, sq]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq
      have h10_eq : F₁.entryHInfty 1 0 = F₂.entryHInfty 1 0 :=
        outer_eq_of_ae_norm_eq ho₁ ho₂ hae_eq h0₁ h0₂
      have h10_pt : ∀ z ∈ unitDisc, F₁ z 1 0 = F₂ z 1 0 := fun z hz ↦ by
        have := congrArg (fun g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦ g.1 ⟨z, hz⟩) h10_eq
        simpa using this
      have h01_pt : ∀ z ∈ unitDisc, F₁ z 0 1 = F₂ z 0 1 := fun z hz ↦ by
        have hmul_eq : F₁ z 0 1 * F₂ z 1 0 = F₂ z 0 1 * F₂ z 1 0 := by
          have h1z : F₁ z 0 1 * F₁ z 1 0 = D.1 ⟨z, hz⟩ :=
            congrArg (fun g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦ g.1 ⟨z, hz⟩) hp1
          have h2z : F₂ z 0 1 * F₂ z 1 0 = D.1 ⟨z, hz⟩ :=
            congrArg (fun g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦ g.1 ⟨z, hz⟩) hp2
          have h10 := h10_pt z hz
          calc F₁ z 0 1 * F₂ z 1 0 = F₁ z 0 1 * F₁ z 1 0 := by rw [h10]
            _ = D.1 ⟨z, hz⟩ := h1z
            _ = F₂ z 0 1 * F₂ z 1 0 := h2z.symm
        exact mul_right_cancel₀ (ho₂.apply_ne_zero ⟨z, hz⟩) hmul_eq
      ext i j
      fin_cases i <;> fin_cases j
      · exact hdiag00 w hw
      · exact h01_pt w hw
      · exact h10_pt w hw
      · exact hdiag11 w hw

/-- **Tetrablock Nevanlinna–Pick equivalence** (Abouhajar–White–Young): interpolation into
$\Gamma_{E(2;2;1,1)}$ is equivalent to $2 \times 2$ matricial Nevanlinna–Pick solvability with
off-diagonal product $b_j c_j = y_{0j} y_{1j} - y_{2j}$. -/
theorem tetrablock_nevanlinnaPick_iff {n : ℕ} {pts : Fin n → ℂ}
    (hpts : ∀ j, pts j ∈ unitDisc) {ys : Fin n → Fin 3 → ℂ} :
    (∃ y : ℂ → Fin 3 → ℂ,
      DifferentiableOn ℂ y unitDisc ∧
      (∀ w ∈ unitDisc, y w ∈ closedTetrablock) ∧
      (∀ j, y (pts j) = ys j)) ↔
    (∃ b c : Fin n → ℂ,
      (∀ j, b j * c j = ys j 0 * ys j 1 - ys j 2) ∧
      ∃ F : MatricialSchur 2, ∀ j, F (pts j) = !![ys j 0, b j; c j, ys j 1]) := by
  constructor
  · rintro ⟨y, hy_hol, hy_mem, hy_interp⟩
    obtain ⟨⟨F, htet, -, -, -⟩, -⟩ := exists_unique_tetrablock_schur_realization hy_hol hy_mem
    refine ⟨fun j ↦ F (pts j) 0 1, fun j ↦ F (pts j) 1 0, fun j ↦ ?_, F, fun j ↦ ?_⟩
    · have hj := (htet (pts j) (hpts j)).trans (hy_interp j)
      have h0 : F (pts j) 0 0 = ys j 0 := congrFun hj 0
      have h1 : F (pts j) 1 1 = ys j 1 := congrFun hj 1
      have h2 : F (pts j) 0 0 * F (pts j) 1 1 - F (pts j) 0 1 * F (pts j) 1 0 = ys j 2 := by
        simpa [tetrablockMap, Matrix.det_fin_two] using congrFun hj 2
      rw [← h0, ← h1, ← h2]
      ring
    · have hj := (htet (pts j) (hpts j)).trans (hy_interp j)
      have h0 : F (pts j) 0 0 = ys j 0 := congrFun hj 0
      have h1 : F (pts j) 1 1 = ys j 1 := congrFun hj 1
      ext r s
      fin_cases r <;> fin_cases s <;> simp [h0, h1]
  · rintro ⟨b, c, hbc, F, hF⟩
    let y : ℂ → Fin 3 → ℂ := fun w ↦ tetrablockMap (F w)
    have hy_hol : DifferentiableOn ℂ y unitDisc := by
      rw [differentiableOn_pi]; intro k; fin_cases k
      · exact F.entry_differentiableOn 0 0
      · exact F.entry_differentiableOn 1 1
      · change DifferentiableOn ℂ (fun w ↦ (F w).det) unitDisc
        have hdet : (fun w ↦ (F w).det) =
            fun w ↦ F w 0 0 * F w 1 1 - F w 0 1 * F w 1 0 := by
          ext w; exact Matrix.det_fin_two (F w)
        rw [hdet]
        exact ((F.entry_differentiableOn 0 0).mul (F.entry_differentiableOn 1 1)).sub
          ((F.entry_differentiableOn 0 1).mul (F.entry_differentiableOn 1 0))
    have hy_mem : ∀ w ∈ unitDisc, y w ∈ closedTetrablock := fun w hw ↦
      ⟨F w, (structuredSingularValue_le_opNorm diagSubspace2 (F w)).trans (F.norm_le_one hw), rfl⟩
    refine ⟨y, hy_hol, hy_mem, fun j ↦ ?_⟩
    dsimp only [y]
    rw [hF j]
    ext k
    fin_cases k
    · rfl
    · rfl
    · change !![ys j 0, b j; c j, ys j 1].det = ys j 2
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -hbc j

end Papers.arxiv_2511_01648
