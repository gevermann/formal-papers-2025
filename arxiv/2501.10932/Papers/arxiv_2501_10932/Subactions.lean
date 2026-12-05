module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Leplaideur, "On the speed of
   convergence of the pressure function at zero temperature", arXiv:2501.10932,
   https://arxiv.org/abs/2501.10932. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10932.AubryComponents
public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
public import PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.CalibratedSubaction

/-!
# Calibrated Subactions and Coboundary Reduction (`arXiv:2501.10932`)

Formalizes the subaction extraction and coboundary reduction of Section 2.2 of Leplaideur
(`arXiv:2501.10932`, lines 630–640 and 663–672):
- Uniform convergence along a subsequence of $\frac{1}{\beta_n} \log H_{\beta_n A}$ to a
  Lipschitz calibrated subaction $V$ (`exists_uniform_calibratedSubaction_of_tendsto`).
- Reduction of a general Lipschitz potential $A_{\mathrm{gen}}$ to a nonpositive potential
  $A' = A_{\mathrm{gen}} + V - V \circ \sigma - m(A_{\mathrm{gen}})$ with $m(A') = 0$
  (`calibratedPotential_nonpos_and_maxErgodicAverage_zero`).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_10932

section SubactionExtraction

private lemma eigenfunc_ratio_le_exp_half {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [TopologicalSpace ι] {T : ι → ι → Prop} {lam : ℝ}
    {ψ h : Dynamics.OneSidedMarkovSpace T → ℝ}
    {m ν : Measure (Dynamics.OneSidedMarkovSpace T)}
    {νHat : Measure (Dynamics.TwoSidedMarkovSpace T)}
    (hRG : Dynamics.IsRuelleGibbsEquilibrium T (1 / 2) ψ lam h m ν νHat) :
    ∀ {n : ℕ}, 1 ≤ n →
      ∀ x y : Dynamics.OneSidedMarkovSpace T, Dynamics.OneSidedAgreesUpTo n x y →
        h x ≤ Real.exp (Dynamics.oneSidedHolderSeminorm (1 / 2) ψ * (1 / 2 : ℝ) ^ n) * h y := by
  classical
  have hρ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hψ := hRG.isOneSidedHolder_potential
  let C := Dynamics.oneSidedHolderSeminorm (1 / 2) ψ
  have hC_nn : 0 ≤ C := Dynamics.oneSidedHolderSeminorm_nonneg hρ0 ψ
  have hiter (k : ℕ) : ∀ {n : ℕ}, 1 ≤ n →
      ∀ x y : Dynamics.OneSidedMarkovSpace T, Dynamics.OneSidedAgreesUpTo n x y →
        (Dynamics.sftTransferOp T ψ)^[k] (fun _ ↦ 1) x ≤
          Real.exp (C * (1 / 2 : ℝ) ^ n) * (Dynamics.sftTransferOp T ψ)^[k] (fun _ ↦ 1) y := by
    induction k with
    | zero =>
      intro n _ _ _ _; simp only [Function.iterate_zero_apply, mul_one]
      exact Real.one_le_exp (mul_nonneg hC_nn (pow_nonneg hρ0.le n))
    | succ k ih =>
      intro n _ x y hxy
      rw [Function.iterate_succ_apply', Dynamics.sftTransferOp_def,
        Dynamics.sftTransferOp_def, Finset.mul_sum]
      have hx0 : x.1 0 = y.1 0 := hxy 0 (by omega)
      refine Finset.sum_le_sum fun a _ ↦ ?_
      by_cases ha : T a (x.1 0)
      · have hay : T a (y.1 0) := hx0 ▸ ha
        rw [dite_eq_left ha, dite_eq_left hay]
        have hagr : Dynamics.OneSidedAgreesUpTo (n + 1)
            (Dynamics.oneSidedMarkovCons a x ha) (Dynamics.oneSidedMarkovCons a y hay) :=
          fun j hj ↦ by cases j with | zero => rfl | succ r => exact hxy r (by omega)
        have he : Real.exp (ψ (Dynamics.oneSidedMarkovCons a x ha)) ≤
            Real.exp (C * (1 / 2 : ℝ) ^ (n + 1)) *
              Real.exp (ψ (Dynamics.oneSidedMarkovCons a y hay)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
            linarith [(le_abs_self _).trans
              (Dynamics.abs_sub_le_oneSidedHolderSeminorm_mul_pow hψ hagr)])
        have hmul := mul_le_mul he (ih (Nat.succ_pos n) _ _ hagr)
          (Dynamics.sftTransferOp_iterate_nonneg (fun _ ↦ zero_le_one) k _) (by positivity)
        have hpow : Real.exp (C * (1 / 2 : ℝ) ^ (n + 1)) *
            Real.exp (C * (1 / 2 : ℝ) ^ (n + 1)) = Real.exp (C * (1 / 2 : ℝ) ^ n) := by
          rw [← Real.exp_add, pow_succ]; congr 1; ring
        linarith [show (Real.exp (C * (1 / 2 : ℝ) ^ (n + 1)) *
              Real.exp (ψ (Dynamics.oneSidedMarkovCons a y hay))) *
            (Real.exp (C * (1 / 2 : ℝ) ^ (n + 1)) *
              (Dynamics.sftTransferOp T ψ)^[k] (fun _ ↦ 1)
                (Dynamics.oneSidedMarkovCons a y hay)) =
            Real.exp (C * (1 / 2 : ℝ) ^ n) *
              (Real.exp (ψ (Dynamics.oneSidedMarkovCons a y hay)) *
                (Dynamics.sftTransferOp T ψ)^[k] (fun _ ↦ 1)
                  (Dynamics.oneSidedMarkovCons a y hay)) by rw [← hpow]; ring]
      · rw [dite_eq_right ha, dite_eq_right (fun hy ↦ ha (hx0.symm ▸ hy)), mul_zero]
  have := hRG.isProbabilityMeasure_m
  obtain ⟨K, _, θ, ⟨hθ0, hθ1⟩, hgap⟩ := hRG.spectral_gap
  have htend (z : Dynamics.OneSidedMarkovSpace T) :
      Tendsto (fun k : ℕ ↦ lam⁻¹ ^ k * (Dynamics.sftTransferOp T ψ)^[k] (fun _ ↦ 1) z)
        atTop (𝓝 (h z)) := by
    let oneF : Dynamics.OneSidedMarkovSpace T → ℝ := fun _ ↦ 1
    let err (k : ℕ) (w : Dynamics.OneSidedMarkovSpace T) :=
      lam⁻¹ ^ k * (Dynamics.sftTransferOp T ψ)^[k] oneF w - h w
    have h1 : Tendsto (fun k : ℕ ↦ K * θ ^ k * Dynamics.oneSidedHolderNorm (1 / 2) oneF)
        atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := K).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1)).mul_const _
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) h1)
    rw [Real.norm_eq_abs]
    have hg := hgap oneF (Dynamics.isOneSidedHolder_const hρ0 1) k
    have hint : (∫ _ : Dynamics.OneSidedMarkovSpace T, (1 : ℝ) ∂m) = 1 := by simp
    simp only [oneF, hint, one_mul] at hg
    have hlam_nn : 0 ≤ lam⁻¹ ^ k := pow_nonneg (inv_pos.mpr hRG.eigval_pos).le k
    have hbdd : BddAbove (Set.range fun w ↦ |err k w|) :=
      ⟨Dynamics.oneSidedSupNorm h +
          lam⁻¹ ^ k * ((Fintype.card ι : ℝ) * Real.exp (Dynamics.oneSidedSupNorm ψ)) ^ k,
        fun _ ⟨w, hr⟩ ↦ hr ▸ (abs_sub _ _).trans (by
          have hL := Dynamics.sftTransferOp_iterate_one_le (T := T) (ψ := ψ)
            (M := Dynamics.oneSidedSupNorm ψ)
            (fun y ↦ (le_abs_self _).trans (Dynamics.abs_apply_le_oneSidedSupNorm hψ y)) k w
          have hnn := Dynamics.sftTransferOp_iterate_nonneg (T := T) (ψ := ψ)
            (fun _ ↦ zero_le_one) k w
          rw [abs_of_nonneg (mul_nonneg hlam_nn hnn)]
          linarith [mul_le_mul_of_nonneg_left hL hlam_nn,
            Dynamics.abs_apply_le_oneSidedSupNorm hRG.isOneSidedHolder_eigenfunc w])⟩
    exact (le_csSup hbdd ⟨z, rfl⟩).trans
      ((le_add_of_nonneg_right (Dynamics.oneSidedHolderSeminorm_nonneg hρ0 _)).trans hg)
  intro n hn x y hxy
  exact le_of_tendsto_of_tendsto (htend x) ((htend y).const_mul _)
    (Eventually.of_forall fun k ↦ by
      have hlam_nn : 0 ≤ lam⁻¹ ^ k := pow_nonneg (inv_pos.mpr hRG.eigval_pos).le k
      linarith [mul_le_mul_of_nonneg_left (hiter k hn x y hxy) hlam_nn,
        show lam⁻¹ ^ k * (Real.exp (C * (1 / 2 : ℝ) ^ n) *
              (Dynamics.sftTransferOp T ψ)^[k] (fun _ ↦ 1) y) =
          Real.exp (C * (1 / 2 : ℝ) ^ n) *
            (lam⁻¹ ^ k * (Dynamics.sftTransferOp T ψ)^[k] (fun _ ↦ 1) y) by ring])

private lemma log_eigenfunc_holder_bound {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [TopologicalSpace ι] {T : ι → ι → Prop} {t lam : ℝ} (ht : 0 < t)
    {A h : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    {m ν : Measure (Dynamics.OneSidedMarkovSpace T)}
    {νHat : Measure (Dynamics.TwoSidedMarkovSpace T)}
    (hRG : Dynamics.IsRuelleGibbsEquilibrium T (1 / 2) (t • A) lam h m ν νHat)
    {n : ℕ} (hn : 1 ≤ n) {x y : Dynamics.OneSidedMarkovSpace T}
    (hxy : Dynamics.OneSidedAgreesUpTo n x y) :
    |t⁻¹ * Real.log (h x) - t⁻¹ * Real.log (h y)| ≤
      Dynamics.oneSidedHolderSeminorm (1 / 2) A * (1 / 2 : ℝ) ^ n := by
  have hρ0 : (0 : ℝ) < 1 / 2 := by norm_num
  let CA := Dynamics.oneSidedHolderSeminorm (1 / 2) A
  have hsemi : Dynamics.oneSidedHolderSeminorm (1 / 2) (t • A) ≤ t * CA := by
    rw [Dynamics.oneSidedHolderSeminorm_def]
    refine Real.sSup_le ?_ (mul_nonneg ht.le (Dynamics.oneSidedHolderSeminorm_nonneg hρ0 A))
    rintro _ ⟨j, rfl⟩; rw [div_le_iff₀ (pow_pos hρ0 j)]
    refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg ht.le
      (Dynamics.oneSidedHolderSeminorm_nonneg hρ0 A)) (pow_nonneg hρ0.le j))
    rintro _ ⟨a, b, hab, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left
      (Dynamics.abs_sub_le_oneSidedHolderSeminorm_mul_pow hA hab) ht.le).trans_eq (by ring)
  have hstep (p q : Dynamics.OneSidedMarkovSpace T) (hpq : Dynamics.OneSidedAgreesUpTo n p q) :
      t⁻¹ * Real.log (h p) - t⁻¹ * Real.log (h q) ≤ CA * (1 / 2 : ℝ) ^ n := by
    have hlog := Real.log_le_log (hRG.eigenfunc_pos p) (eigenfunc_ratio_le_exp_half hRG hn p q hpq)
    rw [Real.log_mul (Real.exp_pos _).ne' (hRG.eigenfunc_pos q).ne', Real.log_exp] at hlog
    have hle : Dynamics.oneSidedHolderSeminorm (1 / 2) (t • A) * (1 / 2 : ℝ) ^ n ≤
        t * (CA * (1 / 2 : ℝ) ^ n) :=
      (mul_le_mul_of_nonneg_right hsemi (pow_nonneg hρ0.le n)).trans_eq (by ring)
    exact le_of_mul_le_mul_left (by
      rw [mul_sub, mul_inv_cancel_left₀ ht.ne', mul_inv_cancel_left₀ ht.ne']; linarith) ht
  exact abs_le.mpr ⟨by linarith [hstep y x (fun j hj ↦ (hxy j hj).symm)], hstep x y hxy⟩

private lemma log_eigenfunc_step_bounds {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [TopologicalSpace ι] {T : ι → ι → Prop} {t lam : ℝ} (ht : 0 < t)
    {A h : Dynamics.OneSidedMarkovSpace T → ℝ}
    {m ν : Measure (Dynamics.OneSidedMarkovSpace T)}
    {νHat : Measure (Dynamics.TwoSidedMarkovSpace T)}
    (hRG : Dynamics.IsRuelleGibbsEquilibrium T (1 / 2) (t • A) lam h m ν νHat)
    (x : Dynamics.OneSidedMarkovSpace T) :
    let u : Dynamics.OneSidedMarkovSpace T → ℝ := fun z ↦ t⁻¹ * Real.log (h z)
    (∀ (a : ι) (ha : T a (x.1 0)),
      A (Dynamics.oneSidedMarkovCons a x ha) + u (Dynamics.oneSidedMarkovCons a x ha) ≤
        Real.log lam / t + u x) ∧
    (∃ (a : ι) (ha : T a (x.1 0)),
      Real.log lam / t + u x - Real.log (Fintype.card ι) / t ≤
        A (Dynamics.oneSidedMarkovCons a x ha) + u (Dynamics.oneSidedMarkovCons a x ha)) := by
  classical
  intro u
  have hu_mul (z : Dynamics.OneSidedMarkovSpace T) : t * u z = Real.log (h z) := by
    dsimp [u]; exact mul_inv_cancel_left₀ ht.ne' _
  have heig := hRG.sftTransferOp_eigenfunc x; rw [Dynamics.sftTransferOp_def] at heig
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · have hterm : Real.exp ((t • A) (Dynamics.oneSidedMarkovCons a x ha)) *
        h (Dynamics.oneSidedMarkovCons a x ha) ≤ lam * h x := by
      rw [← heig]
      have hs := Finset.single_le_sum (f := fun b : ι ↦ if hb : T b (x.1 0) then
        Real.exp ((t • A) (Dynamics.oneSidedMarkovCons b x hb)) *
          h (Dynamics.oneSidedMarkovCons b x hb) else 0)
        (fun b _ ↦ by
          split_ifs
          · exact mul_nonneg (Real.exp_pos _).le (hRG.eigenfunc_pos _).le
          · exact le_rfl) (Finset.mem_univ a)
      rwa [dite_eq_left ha] at hs
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (hRG.eigenfunc_pos _)) hterm
    rw [Real.log_mul (Real.exp_pos _).ne' (hRG.eigenfunc_pos _).ne', Real.log_exp,
      Real.log_mul hRG.eigval_pos.ne' (hRG.eigenfunc_pos x).ne'] at hlog
    exact le_of_mul_le_mul_left (by
      rw [mul_add, mul_add, mul_div_cancel₀ _ ht.ne', hu_mul, hu_mul]
      simp only [Pi.smul_apply, smul_eq_mul] at hlog; linarith) ht
  · let cardR : ℝ := Fintype.card ι
    have hcard_pos : 0 < cardR := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_pos : 0 < lam * h x := mul_pos hRG.eigval_pos (hRG.eigenfunc_pos x)
    let term (b : ι) : ℝ := if hb : T b (x.1 0) then
      Real.exp ((t • A) (Dynamics.oneSidedMarkovCons b x hb)) *
        h (Dynamics.oneSidedMarkovCons b x hb) else 0
    have hex_b : ∃ a ∈ Finset.univ, lam * h x / cardR ≤ term a := by
      by_contra! hall
      have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hall
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard_pos.ne'] at hlt
      exact lt_irrefl _ (heig.symm ▸ hlt)
    obtain ⟨a, _, ha_ge⟩ := hex_b
    have hTa : T a (x.1 0) := by
      by_contra hna; rw [show term a = 0 from dite_eq_right hna] at ha_ge
      linarith [div_pos hsum_pos hcard_pos]
    refine ⟨a, hTa, ?_⟩
    rw [show term a = Real.exp ((t • A) (Dynamics.oneSidedMarkovCons a x hTa)) *
        h (Dynamics.oneSidedMarkovCons a x hTa) from dite_eq_left hTa] at ha_ge
    have hlog := Real.log_le_log (div_pos hsum_pos hcard_pos) ha_ge
    rw [Real.log_div hsum_pos.ne' hcard_pos.ne',
      Real.log_mul hRG.eigval_pos.ne' (hRG.eigenfunc_pos x).ne',
      Real.log_mul (Real.exp_pos _).ne' (hRG.eigenfunc_pos _).ne', Real.log_exp] at hlog
    exact le_of_mul_le_mul_left (by
      rw [mul_sub, mul_add, mul_add, mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne',
        hu_mul, hu_mul]
      simp only [Pi.smul_apply, smul_eq_mul] at hlog; linarith) ht

private lemma log_eigenfunc_abs_le_of_integral_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} [Nonempty (Dynamics.OneSidedMarkovSpace T)]
    {M₀ : ℕ} (hM₀_pos : 0 < M₀) (hpow_pos : ∀ a b : ι, 0 < (Matrix.transitionMatrix ℝ T ^ M₀) a b)
    {t lam : ℝ} (ht1 : 1 ≤ t)
    {A h : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    {m ν : Measure (Dynamics.OneSidedMarkovSpace T)}
    {νHat : Measure (Dynamics.TwoSidedMarkovSpace T)}
    (hRG : Dynamics.IsRuelleGibbsEquilibrium T (1 / 2) (t • A) lam h m ν νHat)
    (x : Dynamics.OneSidedMarkovSpace T) :
    |t⁻¹ * Real.log (h x)| ≤
      Dynamics.oneSidedHolderSeminorm (1 / 2) A * (1 / 2 : ℝ) +
        (M₀ : ℝ) * (2 * Dynamics.oneSidedSupNorm A + Real.log (Fintype.card ι)) := by
  have ht : 0 < t := lt_of_lt_of_le one_pos ht1
  have := hRG.isProbabilityMeasure_m
  let u : Dynamics.OneSidedMarkovSpace T → ℝ := fun z ↦ t⁻¹ * Real.log (h z)
  let MA := Dynamics.oneSidedSupNorm A
  let CA := Dynamics.oneSidedHolderSeminorm (1 / 2) A
  have hMA : ∀ y, |A y| ≤ MA := Dynamics.abs_apply_le_oneSidedSupNorm hA
  have hcard_ge : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hosc (y z : Dynamics.OneSidedMarkovSpace T) :
      u y - u z ≤ CA * (1 / 2 : ℝ) + (M₀ : ℝ) * (2 * MA + Real.log (Fintype.card ι)) := by
    obtain ⟨v, hv_w, hv0, hvn⟩ := Dynamics.exists_isMarkovWord_of_pow_pos (hpow_pos (y.1 0) (z.1 0))
    have hw : Dynamics.IsOneSidedPrefix T M₀ z (fun j ↦ v j.castSucc) :=
      ⟨fun j hj ↦ hv_w ⟨j, by omega⟩, fun _ ↦ by
        have := hv_w ⟨M₀ - 1, by omega⟩
        have hl : (⟨M₀ - 1, by omega⟩ : Fin M₀).succ = Fin.last M₀ := by ext; simp; omega
        rwa [hl, hvn] at this⟩
    let p := Dynamics.oneSidedPrefixCons (fun j ↦ v j.castSucc) z hw
    have h1 : u y - u p ≤ CA * (1 / 2 : ℝ) := by
      dsimp only [u, CA]
      simpa only [pow_one] using (le_abs_self _).trans
        (log_eigenfunc_holder_bound ht hA hRG le_rfl (x := y) (y := p) fun j hj ↦ by
          obtain rfl : j = 0 := by omega
          rw [Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ hM₀_pos]; exact hv0.symm)
    have htele : ∀ r : ℕ, birkhoffSum (Dynamics.oneSidedMarkovShift T) A r p + u p ≤
        (r : ℝ) * (Real.log lam / t) + u ((Dynamics.oneSidedMarkovShift T)^[r] p) := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        rw [birkhoffSum_succ_apply, Nat.cast_succ, add_mul, one_mul,
          Function.iterate_succ_apply' (Dynamics.oneSidedMarkovShift T) r p]
        have hq := (log_eigenfunc_step_bounds ht hRG
          (Dynamics.oneSidedMarkovShift T ((Dynamics.oneSidedMarkovShift T)^[r] p))).1
          (((Dynamics.oneSidedMarkovShift T)^[r] p).1 0)
          (((Dynamics.oneSidedMarkovShift T)^[r] p).2 0)
        rw [Dynamics.oneSidedMarkovCons_oneSidedMarkovShift] at hq; linarith
    have hstep_sum := htele M₀
    rw [Dynamics.oneSidedMarkovShift_iterate_oneSidedPrefixCons] at hstep_sum
    have hS_lo : -(M₀ : ℝ) * MA ≤ birkhoffSum (Dynamics.oneSidedMarkovShift T) A M₀ p :=
      (show -(M₀ : ℝ) * MA = ∑ _j ∈ Finset.range M₀, (-MA) by simp).trans_le
        (Finset.sum_le_sum fun _ _ ↦ neg_le_of_abs_le (hMA _))
    have hlam_hi : Real.log lam / t ≤ MA + Real.log (Fintype.card ι) := by
      rw [← hRG.sftTopologicalPressure_eq_log_eigval]
      have hhi := (Dynamics.sftTopologicalPressure_bounds (ψ := t • A) (M := t * MA)
        (fun w ↦ by simpa [abs_mul, abs_of_pos ht] using mul_le_mul_of_nonneg_left (hMA w) ht.le)).2
      have hdiv := div_le_div_of_nonneg_right hhi ht.le
      rw [add_div, mul_div_cancel_left₀ _ ht.ne'] at hdiv
      linarith [div_le_self (Real.log_nonneg hcard_ge) ht1]
    have hM0_nn : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg M₀
    nlinarith [mul_le_mul_of_nonneg_left hlam_hi hM0_nn]
  have hh_cont : Continuous h := hRG.isOneSidedHolder_eigenfunc.continuous (by norm_num)
  have hy1 : ∃ y₁ : Dynamics.OneSidedMarkovSpace T, h y₁ ≤ 1 := by
    by_contra! hall
    obtain ⟨y₁, _, hy₁_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh_cont.continuousOn
    have hint1 : h y₁ ≤ ∫ w, h w ∂m := by
      have hint_c : (∫ _w : Dynamics.OneSidedMarkovSpace T, h y₁ ∂m) = h y₁ := by simp
      rw [← hint_c]
      exact integral_mono (integrable_const _)
        (hRG.isOneSidedHolder_eigenfunc.integrable (by norm_num) m)
        fun w ↦ hy₁_min (Set.mem_univ w)
    linarith [hRG.integral_eigenfunc_m, hall y₁]
  have hy2 : ∃ y₂ : Dynamics.OneSidedMarkovSpace T, 1 ≤ h y₂ := by
    by_contra! hall
    obtain ⟨y₂, _, hy₂_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh_cont.continuousOn
    have hint2 : ∫ w, h w ∂m ≤ h y₂ := by
      have hint_c : (∫ _w : Dynamics.OneSidedMarkovSpace T, h y₂ ∂m) = h y₂ := by simp
      rw [← hint_c]
      exact integral_mono
        (hRG.isOneSidedHolder_eigenfunc.integrable (by norm_num) m) (integrable_const _)
        fun w ↦ hy₂_max (Set.mem_univ w)
    linarith [hRG.integral_eigenfunc_m, hall y₂]
  obtain ⟨y₁, hy₁_le⟩ := hy1; obtain ⟨y₂, hy₂_ge⟩ := hy2
  have huy1 : u y₁ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
      (Real.log_nonpos (hRG.eigenfunc_pos y₁).le hy₁_le)
  have huy2 : 0 ≤ u y₂ :=
    mul_nonneg (inv_nonneg.mpr ht.le) (Real.log_nonneg hy₂_ge)
  exact abs_le.mpr ⟨by linarith [hosc y₂ x], by linarith [hosc x y₁]⟩

/-- **Subaction extraction** (Section 2.2, lines 638–640): along any sequence $\beta_n \to +\infty$,
there exists a subsequence $(\beta_{n_k})$ along which
$\frac{1}{\beta_{n_k}} \log H_{\beta_{n_k} A}$ converges uniformly on $X$ to a Lipschitz calibrated
subaction $V$. -/
theorem exists_uniform_calibratedSubaction_of_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hmA : Dynamics.maxErgodicAverage T A = 0)
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    {lam_seq : ℕ → ℝ} {H_seq : ℕ → Dynamics.OneSidedMarkovSpace T → ℝ}
    {m_seq ν_seq : ℕ → Measure (Dynamics.OneSidedMarkovSpace T)}
    {νHat_seq : ℕ → Measure (Dynamics.TwoSidedMarkovSpace T)}
    (hRG : ∀ n : ℕ, Dynamics.IsRuelleGibbsEquilibrium T (1 / 2) (β n • A)
      (lam_seq n) (H_seq n) (m_seq n) (ν_seq n) (νHat_seq n)) :
    ∃ (V : Dynamics.OneSidedMarkovSpace T → ℝ) (sub : ℕ → ℕ),
      StrictMono sub ∧ IsCalibratedSubaction T A V ∧
      TendstoUniformly (fun k x ↦ (β (sub k))⁻¹ * Real.log (H_seq (sub k) x)) V atTop := by
  classical
  have : Nonempty (Dynamics.OneSidedMarkovSpace T) :=
    Dynamics.nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  obtain ⟨x₀⟩ := ‹Nonempty (Dynamics.OneSidedMarkovSpace T)›
  have hρ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  let MA := Dynamics.oneSidedSupNorm A
  let CA := Dynamics.oneSidedHolderSeminorm (1 / 2) A
  have hMA : ∀ y, |A y| ≤ MA := Dynamics.abs_apply_le_oneSidedSupNorm hA
  have hCA_nn : 0 ≤ CA := Dynamics.oneSidedHolderSeminorm_nonneg hρ0 A
  obtain ⟨M₀, hM₀_pos, hpow_pos⟩ := hprim.exists_pos_pow
  let cardR : ℝ := Fintype.card ι
  have hcard_ge : (1 : ℝ) ≤ cardR := Nat.one_le_cast.mpr Fintype.card_pos
  let B : ℝ := CA * (1 / 2 : ℝ) + (M₀ : ℝ) * (2 * MA + Real.log cardR)
  have hB_nn : 0 ≤ B := add_nonneg (mul_nonneg hCA_nn (by norm_num))
    (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg (by norm_num) (Dynamics.oneSidedSupNorm_nonneg A))
        (Real.log_nonneg hcard_ge)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hβ.eventually (eventually_ge_atTop 1))
  let idx : ℕ → ℕ := fun k ↦ N₀ + k
  have hβ_ge1 (k : ℕ) : 1 ≤ β (idx k) := hN₀ (idx k) (Nat.le_add_right N₀ k)
  have hβ_pos (k : ℕ) : 0 < β (idx k) := lt_of_lt_of_le one_pos (hβ_ge1 k)
  let uSeq (k : ℕ) (x : Dynamics.OneSidedMarkovSpace T) : ℝ :=
    (β (idx k))⁻¹ * Real.log (H_seq (idx k) x)
  have hu_bdd (k : ℕ) (x : Dynamics.OneSidedMarkovSpace T) : |uSeq k x| ≤ B :=
    log_eigenfunc_abs_le_of_integral_one hM₀_pos hpow_pos (hβ_ge1 k) hA (hRG (idx k)) x
  have hu_dist (k : ℕ) {n : ℕ} (hn : 1 ≤ n) {x y : Dynamics.OneSidedMarkovSpace T}
      (hxy : Dynamics.OneSidedAgreesUpTo n x y) : |uSeq k x - uSeq k y| ≤ CA * (1 / 2 : ℝ) ^ n :=
    log_eigenfunc_holder_bound (hβ_pos k) hA (hRG (idx k)) hn hxy
  let D := Σ N : ℕ, Fin N → ι
  let q : D → Dynamics.OneSidedMarkovSpace T := fun d ↦
    if hd : (Dynamics.oneSidedCylinder T d.2).Nonempty then hd.some else x₀
  obtain ⟨v, _, r, hr_mono, hv_tend⟩ := isCompact_univ.tendsto_subseq
    (x := fun (k : ℕ) (d : D) ↦ (⟨uSeq k (q d), abs_le.mp (hu_bdd k (q d))⟩ : Set.Icc (-B) B))
    (fun _ ↦ Set.mem_univ _)
  have hq_tend (d : D) : Tendsto (fun m ↦ uSeq (r m) (q d)) atTop (𝓝 (v d).1) :=
    continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hv_tend) d)
  have hcauchy (x : Dynamics.OneSidedMarkovSpace T) : CauchySeq (fun m ↦ uSeq (r m) x) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hpow0 : Tendsto (fun N : ℕ ↦ CA * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hpow0.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)))
    let N := max N₁ 1; have hN1 : 1 ≤ N := le_max_right _ _
    have hNε : CA * (1 / 2 : ℝ) ^ N < ε / 3 := hN₁ N (le_max_left _ _)
    let d : D := ⟨N, fun j : Fin N ↦ x.1 j.1⟩
    have hagr : Dynamics.OneSidedAgreesUpTo N x (q d) := fun j hj ↦ by
      have hd : (Dynamics.oneSidedCylinder T d.2).Nonempty := ⟨x, fun _ ↦ rfl⟩
      have hm : q d ∈ Dynamics.oneSidedCylinder T d.2 := by
        dsimp [q]; rw [dite_eq_left hd]; exact hd.some_mem
      exact (hm ⟨j, hj⟩).symm
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp (hq_tend d).cauchySeq (ε / 3) (by linarith)
    refine ⟨K, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
    have h3 : |uSeq (r m) (q d) - uSeq (r n) (q d)| < ε / 3 := by
      simpa [Real.dist_eq] using hK m hm n hn
    have h1 := hu_dist (r m) hN1 hagr; have h2 := hu_dist (r n) hN1 hagr
    calc |uSeq (r m) x - uSeq (r n) x|
        ≤ |uSeq (r m) x - uSeq (r m) (q d)| + |uSeq (r m) (q d) - uSeq (r n) (q d)| +
            |uSeq (r n) (q d) - uSeq (r n) x| := by
          linarith [abs_sub_le (uSeq (r m) x) (uSeq (r m) (q d)) (uSeq (r n) x),
            abs_sub_le (uSeq (r m) (q d)) (uSeq (r n) (q d)) (uSeq (r n) x)]
      _ < ε := by rw [abs_sub_comm (uSeq (r n) (q d))]; linarith
  let V : Dynamics.OneSidedMarkovSpace T → ℝ :=
    fun x ↦ (cauchySeq_tendsto_of_complete (hcauchy x)).choose
  have hV_tend (x) : Tendsto (fun m ↦ uSeq (r m) x) atTop (𝓝 (V x)) :=
    (cauchySeq_tendsto_of_complete (hcauchy x)).choose_spec
  have hV_abs (x) : |V x| ≤ B :=
    le_of_tendsto (hV_tend x).abs (Eventually.of_forall fun m ↦ hu_bdd (r m) x)
  have hV_dist {n : ℕ} (hn : 1 ≤ n) {x y : Dynamics.OneSidedMarkovSpace T}
      (hxy : Dynamics.OneSidedAgreesUpTo n x y) : |V x - V y| ≤ CA * (1 / 2 : ℝ) ^ n :=
    le_of_tendsto ((hV_tend x).sub (hV_tend y)).abs
      (Eventually.of_forall fun m ↦ hu_dist (r m) hn hxy)
  have hV_hol : Dynamics.IsOneSidedHolder (1 / 2) V := by
    refine isOneSidedHolder_half_of_lipschitzWith
      (K := ⟨max (2 * B) CA, le_max_of_le_right hCA_nn⟩) (fun x y ↦ ?_) hV_abs
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases h0 : x.1 0 = y.1 0
      · have hex : ∃ k, x.1 k ≠ y.1 k := by
          by_contra h; push Not at h; exact hxy (Subtype.ext (funext h))
        let n := Nat.find hex
        have hn1 : 1 ≤ n := by
          by_contra hlt
          have hn0 : n = 0 := by omega
          have h0' : x.1 n = y.1 n := by rw [hn0]; exact h0
          exact Nat.find_spec hex h0'
        have hd_eq : sftDist x y = (2 : ℝ) ^ (-(n : ℤ)) := by
          rw [sftDist_def, dite_eq_left hex]; dsimp [n]; congr 4
        have hagree : Dynamics.OneSidedAgreesUpTo n x y :=
          sftDist_le_pow_iff.mp (le_of_eq hd_eq)
        have hstep := hV_dist hn1 hagree
        have hpow_eq : (1 / 2 : ℝ) ^ n = sftDist x y := by
          rw [hd_eq, zpow_neg, zpow_natCast, one_div, inv_pow]
        rw [hpow_eq] at hstep
        exact hstep.trans
          (mul_le_mul_of_nonneg_right (le_max_right (2 * B) CA) (sftDist_nonneg x y))
      · have hd1 : sftDist x y = 1 := by
          refine le_antisymm (sftDist_le_one x y) ?_
          by_contra hlt
          have hlt0 : sftDist x y < (2 : ℝ) ^ (-((0 : ℕ) : ℤ)) := by simpa using hlt
          exact h0 (sftDist_lt_pow_iff.mp hlt0 0 (Nat.zero_lt_one))
        rw [hd1, mul_one]; change |V x - V y| ≤ max (2 * B) CA
        exact (abs_sub _ _).trans (by
          linarith [hV_abs x, hV_abs y, le_max_left (2 * B) CA])
  let sub : ℕ → ℕ := fun m ↦ idx (r m)
  have hsub_mono : StrictMono sub := fun a b hab ↦ Nat.add_lt_add_left (hr_mono hab) N₀
  have hunif : TendstoUniformly (fun k x ↦ (β (sub k))⁻¹ * Real.log (H_seq (sub k) x)) V atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have hpow0 : Tendsto (fun N : ℕ ↦ CA * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hpow0.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)))
    let N := max N₁ 1; have hN1 : 1 ≤ N := le_max_right _ _
    have hNε : CA * (1 / 2 : ℝ) ^ N < ε / 3 := hN₁ N (le_max_left _ _)
    have hfin : ∀ w : Fin N → ι, ∀ᶠ m in atTop,
        |uSeq (r m) (q ⟨N, w⟩) - V (q ⟨N, w⟩)| < ε / 3 := fun w ↦
      eventually_atTop.mpr <| by
        simpa only [Real.dist_eq] using
          Metric.tendsto_atTop.mp (hV_tend (q ⟨N, w⟩)) (ε / 3) (by linarith)
    refine (eventually_all.mpr hfin).mono fun m hm x ↦ ?_
    let w : Fin N → ι := fun j ↦ x.1 j.1
    have hagr : Dynamics.OneSidedAgreesUpTo N x (q ⟨N, w⟩) := fun j hj ↦ by
      have hd : (Dynamics.oneSidedCylinder T w).Nonempty := ⟨x, fun _ ↦ rfl⟩
      have hmem : q ⟨N, w⟩ ∈ Dynamics.oneSidedCylinder T w := by
        dsimp [q]; rw [dite_eq_left hd]; exact hd.some_mem
      exact (hmem ⟨j, hj⟩).symm
    have h1 := hu_dist (r m) hN1 hagr; have h2 := hV_dist hN1 hagr; have h3 := hm w
    rw [abs_sub_comm] at h1 h3
    rw [Real.dist_eq]
    calc |V x - uSeq (r m) x|
        ≤ |V x - V (q ⟨N, w⟩)| + |V (q ⟨N, w⟩) - uSeq (r m) (q ⟨N, w⟩)| +
            |uSeq (r m) (q ⟨N, w⟩) - uSeq (r m) x| := by
          linarith [abs_sub_le (V x) (V (q ⟨N, w⟩)) (uSeq (r m) x),
            abs_sub_le (V (q ⟨N, w⟩)) (uSeq (r m) (q ⟨N, w⟩)) (uSeq (r m) x)]
      _ < ε := by linarith [h1, h2, h3]
  have hβ_sub : Tendsto (fun m : ℕ ↦ β (sub m)) atTop atTop := hβ.comp hsub_mono.tendsto_atTop
  have hlam_tend : Tendsto (fun m ↦ Real.log (lam_seq (sub m)) / β (sub m)) atTop (𝓝 0) := by
    have heq : (fun m ↦ Real.log (lam_seq (sub m)) / β (sub m)) =
        fun m ↦ Dynamics.sftTopologicalPressure T (β (sub m) • A) / β (sub m) :=
      funext fun m ↦ by rw [(hRG (sub m)).sftTopologicalPressure_eq_log_eigval]
    rw [heq, ← hmA]; exact (Dynamics.tendsto_sftTopologicalPressure_div_atTop hMA).comp hβ_sub
  refine ⟨V, sub, hsub_mono, ⟨hV_hol, fun x ↦ ?_⟩, hunif⟩
  have hfin_eq (m : ℕ) := log_eigenfunc_step_bounds (hβ_pos (r m)) (hRG (sub m)) x
  have hbddA : BddAbove (Set.range fun z : Dynamics.OneSidedMarkovSpace T ↦
      ⨆ (_ : Dynamics.oneSidedMarkovShift T z = x), ((A z + V z : ℝ) : WithBot ℝ)) := by
    refine ⟨((MA + B : ℝ) : WithBot ℝ), ?_⟩
    rintro _ ⟨z, rfl⟩; refine ciSup_le' fun _ ↦ WithBot.coe_le_coe.mpr ?_
    linarith [(abs_le.mp (hMA z)).2, (abs_le.mp (hV_abs z)).2]
  have hle_Vx : ∀ (a : ι) (ha : T a (x.1 0)),
      A (Dynamics.oneSidedMarkovCons a x ha) + V (Dynamics.oneSidedMarkovCons a x ha) ≤ V x := by
    intro a ha
    have hL := tendsto_const_nhds (x := A (Dynamics.oneSidedMarkovCons a x ha)).add
      (hV_tend (Dynamics.oneSidedMarkovCons a x ha))
    have hR := hlam_tend.add (hV_tend x)
    have hlim := le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun m ↦ (hfin_eq m).1 a ha)
    simpa [zero_add] using hlim
  let pick (m : ℕ) : ι := ((hfin_eq m).2).choose
  obtain ⟨a, ha_inf⟩ := Finite.exists_infinite_fiber pick
  have hinf : (pick ⁻¹' {a}).Infinite := Set.infinite_coe_iff.mp ha_inf
  have hfreq : ∃ᶠ m in atTop, pick m = a := Filter.frequently_atTop.mpr fun N ↦ by
    obtain ⟨m, hm, hgt⟩ := (hinf.sdiff (Set.finite_lt_nat N)).nonempty
    exact ⟨m, Nat.le_of_not_lt hgt, hm⟩
  have hTa : T a (x.1 0) := by
    obtain ⟨m, rfl⟩ := hinf.nonempty; exact ((hfin_eq m).2).choose_spec.choose
  have heq_Vx : A (Dynamics.oneSidedMarkovCons a x hTa) + V (Dynamics.oneSidedMarkovCons a x hTa) =
      V x := by
    refine le_antisymm (hle_Vx a hTa) ?_
    by_contra! hlt
    let δ := (V x - (A (Dynamics.oneSidedMarkovCons a x hTa) +
      V (Dynamics.oneSidedMarkovCons a x hTa))) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hL : Tendsto (fun m ↦ Real.log (lam_seq (sub m)) / β (sub m) + uSeq (r m) x -
        Real.log cardR / β (sub m)) atTop (𝓝 (V x)) := by
      simpa [zero_add, sub_zero] using
        (hlam_tend.add (hV_tend x)).sub (tendsto_const_nhds.div_atTop hβ_sub)
    have hR := tendsto_const_nhds (x := A (Dynamics.oneSidedMarkovCons a x hTa)).add
      (hV_tend (Dynamics.oneSidedMarkovCons a x hTa))
    have hev := (hL.eventually (lt_mem_nhds (by linarith : V x - δ < V x))).and
      (hR.eventually (gt_mem_nhds (by linarith : A (Dynamics.oneSidedMarkovCons a x hTa) +
        V (Dynamics.oneSidedMarkovCons a x hTa) <
        A (Dynamics.oneSidedMarkovCons a x hTa) +
          V (Dynamics.oneSidedMarkovCons a x hTa) + δ)))
    obtain ⟨m, hm_eq, hmL, hmR⟩ := (hfreq.and_eventually hev).exists
    have hbd := ((hfin_eq m).2).choose_spec.choose_spec
    have hcons : Dynamics.oneSidedMarkovCons ((hfin_eq m).2).choose x
        ((hfin_eq m).2).choose_spec.choose = Dynamics.oneSidedMarkovCons a x hTa := by
      ext k; cases k with | zero => exact hm_eq | succ r => rfl
    rw [hcons] at hbd; dsimp [δ] at hmL hmR; linarith
  refine le_antisymm (ciSup_le' fun z ↦ ciSup_le' fun hz ↦ ?_) ?_
  · obtain ⟨hstep, hz_eq⟩ := oneSidedMarkovCons_self_of_shift_eq hz
    rw [← hz_eq]; exact WithBot.coe_le_coe.mpr (hle_Vx (z.1 0) hstep)
  · refine (le_ciSup hbddA (Dynamics.oneSidedMarkovCons a x hTa)).trans' ?_
    rw [ciSup_pos (shift_oneSidedMarkovCons a x hTa), ← heq_Vx, WithBot.coe_add]

end SubactionExtraction

section CoboundaryReduction

/-- **Coboundary reduction** (Section 2.2.1, lines 664–671): given a $(1/2)$-Hölder potential
$A_{\mathrm{gen}}$ and a $(1/2)$-Hölder calibrated subaction $V$ satisfying
$\max_{\sigma(z) = x} (A_{\mathrm{gen}}(z) + V(z)) = m(A_{\mathrm{gen}}) + V(x)$, the normalized
potential $A' = A_{\mathrm{gen}} + V - V \circ \sigma - m(A_{\mathrm{gen}})$ is $(1/2)$-Hölder,
nonpositive everywhere, satisfies $m(A') = 0$, has $0$ as a calibrated subaction, and shifts the
pressure function linearly by $-t \, m(A_{\mathrm{gen}})$. -/
theorem calibratedPotential_nonpos_and_maxErgodicAverage_zero {ι : Type*} [Fintype ι]
    {T : ι → ι → Prop} [Nonempty (Dynamics.OneSidedMarkovSpace T)]
    {A_gen V : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A_gen) (hV : Dynamics.IsOneSidedHolder (1 / 2) V)
    (hcal : ∀ x : Dynamics.OneSidedMarkovSpace T,
      (⨆ (z : Dynamics.OneSidedMarkovSpace T) (_ : Dynamics.oneSidedMarkovShift T z = x),
        ((A_gen z + V z : ℝ) : WithBot ℝ)) =
        ((Dynamics.maxErgodicAverage T A_gen + V x : ℝ) : WithBot ℝ)) :
    let m := Dynamics.maxErgodicAverage T A_gen
    let A' := Dynamics.calibratedPotential T A_gen V m
    Dynamics.IsOneSidedHolder (1 / 2) A' ∧
      (∀ y : Dynamics.OneSidedMarkovSpace T, A' y ≤ 0) ∧
      Dynamics.maxErgodicAverage T A' = 0 ∧
      IsCalibratedSubaction T A' 0 ∧
      ∀ t : ℝ, Dynamics.sftTopologicalPressure T (t • A') =
        Dynamics.sftTopologicalPressure T (t • A_gen) - t * m := by
  intro m A'
  have hbdd (x : Dynamics.OneSidedMarkovSpace T) :
      BddAbove (Set.range fun z : Dynamics.OneSidedMarkovSpace T ↦
        ⨆ (_ : Dynamics.oneSidedMarkovShift T z = x), ((A_gen z + V z : ℝ) : WithBot ℝ)) := by
    refine ⟨((Dynamics.oneSidedSupNorm A_gen + Dynamics.oneSidedSupNorm V : ℝ) : WithBot ℝ), ?_⟩
    rintro _ ⟨z, rfl⟩; refine ciSup_le' fun _ ↦ WithBot.coe_le_coe.mpr ?_
    linarith [(abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hA z)).2,
      (abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hV z)).2]
  have hnonpos : ∀ y : Dynamics.OneSidedMarkovSpace T, A' y ≤ 0 := fun y ↦ by
    have hle : ((A_gen y + V y : ℝ) : WithBot ℝ) ≤
        ((m + V (Dynamics.oneSidedMarkovShift T y) : ℝ) : WithBot ℝ) := by
      rw [← hcal (Dynamics.oneSidedMarkovShift T y)]
      refine (le_ciSup (hbdd (Dynamics.oneSidedMarkovShift T y)) y).trans' ?_
      rw [ciSup_pos rfl]
    have hreal := WithBot.coe_le_coe.mp hle
    dsimp [A', m]; linarith
  have hMA : ∀ y, |A_gen y| ≤ Dynamics.oneSidedSupNorm A_gen :=
    Dynamics.abs_apply_le_oneSidedSupNorm hA
  have hMV : ∀ y, |V y| ≤ Dynamics.oneSidedSupNorm V := Dynamics.abs_apply_le_oneSidedSupNorm hV
  have hP_shift : ∀ t : ℝ, Dynamics.sftTopologicalPressure T (t • A') =
      Dynamics.sftTopologicalPressure T (t • A_gen) - t * m := fun t ↦
    Dynamics.sftTopologicalPressure_smul_calibratedPotential hMA hMV m t
  have hm_zero : Dynamics.maxErgodicAverage T A' = 0 := by
    have hA'_holder : Dynamics.IsOneSidedHolder (1 / 2) A' :=
      Dynamics.isOneSidedHolder_calibratedPotential hA hV m
    have hMA' : ∀ y, |A' y| ≤ Dynamics.oneSidedSupNorm A' :=
      Dynamics.abs_apply_le_oneSidedSupNorm hA'_holder
    have ht1 := (Dynamics.tendsto_sftTopologicalPressure_div_atTop hMA').congr'
      (eventually_atTop.mpr ⟨1, fun t ht ↦ by
        rw [hP_shift t, sub_div, mul_div_cancel_left₀ _ (by linarith : t ≠ 0)]⟩)
    have ht2 := (Dynamics.tendsto_sftTopologicalPressure_div_atTop hMA).sub
      (tendsto_const_nhds (x := m))
    rw [sub_self] at ht2
    exact tendsto_nhds_unique ht1 ht2
  refine ⟨Dynamics.isOneSidedHolder_calibratedPotential hA hV m, hnonpos, hm_zero,
    ⟨Dynamics.isOneSidedHolder_zero (by norm_num), fun x ↦ ?_⟩, hP_shift⟩
  have hbdd' (x : Dynamics.OneSidedMarkovSpace T) :
      BddAbove (Set.range fun z : Dynamics.OneSidedMarkovSpace T ↦
        ⨆ (_ : Dynamics.oneSidedMarkovShift T z = x), ((A' z + 0 : ℝ) : WithBot ℝ)) := by
    refine ⟨((Dynamics.oneSidedSupNorm A' : ℝ) : WithBot ℝ), ?_⟩
    rintro _ ⟨z, rfl⟩; refine ciSup_le' fun _ ↦ WithBot.coe_le_coe.mpr ?_
    linarith [(abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm
      (Dynamics.isOneSidedHolder_calibratedPotential hA hV m) z)).2]
  refine le_antisymm ?_ ?_
  · refine ciSup_le' fun z ↦ ciSup_le' fun _ ↦ ?_
    exact WithBot.coe_le_coe.mpr (by simpa using hnonpos z)
  · have hlt_iff : ∀ η : ℝ, 0 < η →
        ((0 - η : ℝ) : WithBot ℝ) <
          ⨆ (z : Dynamics.OneSidedMarkovSpace T)
            (_ : Dynamics.oneSidedMarkovShift T z = x), ((A' z + 0 : ℝ) : WithBot ℝ) := by
      intro η hη
      have hlt0 : ((m + V x - η : ℝ) : WithBot ℝ) <
          ⨆ (z : Dynamics.OneSidedMarkovSpace T)
            (_ : Dynamics.oneSidedMarkovShift T z = x), ((A_gen z + V z : ℝ) : WithBot ℝ) := by
        rw [hcal x, WithBot.coe_lt_coe]; linarith
      rw [lt_ciSup_iff (hbdd x)] at hlt0
      obtain ⟨z, hz_sup⟩ := hlt0
      by_cases hz : Dynamics.oneSidedMarkovShift T z = x
      · rw [ciSup_pos hz, WithBot.coe_lt_coe] at hz_sup
        refine (lt_ciSup_iff (hbdd' x)).mpr ⟨z, ?_⟩
        rw [ciSup_pos hz, WithBot.coe_lt_coe]
        dsimp [A', m] at hz_sup ⊢; rw [hz]; linarith
      · rw [iSup, Set.range_eq_empty_iff.mpr ⟨fun h ↦ hz h⟩] at hz_sup; simp at hz_sup
    cases hval : ⨆ (z : Dynamics.OneSidedMarkovSpace T)
        (_ : Dynamics.oneSidedMarkovShift T z = x), ((A' z + 0 : ℝ) : WithBot ℝ) with
    | bot => have h1 := hlt_iff 1 zero_lt_one; rw [hval] at h1; exact absurd h1 (by simp)
    | coe r =>
      refine WithBot.coe_le_coe.mpr (le_of_forall_pos_le_add fun η hη ↦ ?_)
      have h2 := (hlt_iff η hη).le; rw [hval, WithBot.coe_le_coe] at h2
      have h0x : (0 : Dynamics.OneSidedMarkovSpace T → ℝ) x = 0 := rfl
      linarith

end CoboundaryReduction

end Papers.arxiv_2501_10932
