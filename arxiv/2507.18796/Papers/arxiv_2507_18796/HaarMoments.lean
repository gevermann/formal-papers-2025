module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Ghosh, Sathyawageeswar Subramanian,
   Wei Zhan, "Unconditional Pseudorandomness against Shallow Quantum Circuits",
   arXiv:2507.18796, https://arxiv.org/abs/2507.18796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18796.ComplexGaussian
public import Papers.arxiv_2507_18796.DesignsAndCircuits
public import Papers.arxiv_2507_18796.QuantumDefs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Haar state moments, Page purity, collision probability, and orthogonal cross-term purity

This module proves the exact `t`-th moment formula for `n`-qubit Haar random pure states
(`haarStateMoment_eq_symProj`, Appendix A of `arXiv:2507.18796`) under standard Lean axioms via
the complex Gaussian Wick formula (`ComplexGaussian.lean`) and unitary invariance, and derives its
`t = 2` consequences:

- **Lemma `lma:page`** (`expected_purity_haar`):
  `𝔼[Tr(ρ_A²)] = (2^k + 2^(n - k)) / (2^n + 1)` and
  `𝔼[‖ρ_A - 2⁻ᵏ I‖₂²] = (2^k - 2⁻ᵏ) / (2^n + 1) ≤ 2^(k - n)`.
- **Dalzell collision probability** (`collisionProb_haar`):
  `∑ x, 𝔼[|⟨x|ψ⟩|⁴] = 2 / (2^n + 1)`.
- **Lemma `lma:page_orth`** (`expected_frobNormSq_reducedState_orth_haar`):
  for orthogonal unit states `|v⟩, |w⟩`,
  `𝔼[‖Tr_B(U |v⟩⟨w| U†)‖₂²] = (2^(n + k) - 2^(n - k)) / (2^(2n) - 1) ≤ 2^(k - n)`.

## Main results

* `Papers.arxiv_2507_18796.haarStateMoment_eq_symProj`:
  `𝔼[|ψ⟩⟨ψ|^{⊗ t}] = C(2^n + t - 1, t)⁻¹ · Π_sym^{(t, 2^n)}`.
* `Papers.arxiv_2507_18796.haarStateMoment_two`:
  `𝔼[|ψ⟩⟨ψ|^{⊗ 2}] = (2^n (2^n + 1))⁻¹ · (I + SWAP)`.
* `Papers.arxiv_2507_18796.expected_purity_haar`: Lemma `lma:page`.
* `Papers.arxiv_2507_18796.expected_frobNormSq_sub_maxMixed_haar_le`:
  `𝔼[‖ρ_A - 2⁻ᵏ I‖₂²] ≤ 2^k / 2^n`.
* `Papers.arxiv_2507_18796.collisionProb_haar`: collision probability `2 / (2^n + 1)`.
* `Papers.arxiv_2507_18796.expected_frobNormSq_reducedState_orth_haar`: Lemma `lma:page_orth`.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset MeasureTheory
open scoped Kronecker ComplexOrder MatrixOrder ENNReal

/-! ### Main Theorem: Exact Haar `t`-th moment (`Appendix A`, line 910) -/

/-- **Exact `t`-th moment of an `n`-qubit Haar random pure state** (Appendix A of
`arXiv:2507.18796`):
`𝔼_{ψ ~ Haar}[|ψ⟩⟨ψ|^{⊗ t}] = C(2^n + t - 1, t)⁻¹ · Π_sym^{(t, 2^n)}`. -/
theorem haarStateMoment_eq_symProj (n t : ℕ) :
    haarStateMoment n t =
      (Nat.choose (2 ^ n + t - 1) t : ℂ)⁻¹ • symProj t (Fin n → Bool) := by
  have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
    isProbabilityMeasure_haarUnitary (Fin n → Bool)
  have hmu_right : Measure.IsMulRightInvariant (haarUnitaryMeasure (Fin n → Bool)) :=
    isMulRightInvariant_haarUnitary (Fin n → Bool)
  cases t with
  | zero =>
    ext x y
    have hxy : x = y := funext fun i => i.elim0
    subst hxy
    simp only [haarStateMoment_apply, tensorPowMatrix_apply, symProj_apply, Finset.univ_eq_empty,
      Finset.prod_empty, integral_const, probReal_univ, one_smul, Nat.choose_zero_right,
      Nat.cast_one, inv_one, Nat.factorial_zero, one_mul, Matrix.smul_apply, smul_eq_mul]
    have h1 : #{σ : Equiv.Perm (Fin 0) | x ∘ σ = x} = 1 := by
      have : (Finset.univ.filter fun σ : Equiv.Perm (Fin 0) => x ∘ σ = x) = {1} := by
        ext σ; simp [Subsingleton.elim σ 1]
      rw [this, Finset.card_singleton]
    rw [h1, Nat.cast_one]
  | succ t' =>
    let t := t' + 1
    let ι := Fin n → Bool
    let C_t : ℂ := ∫ x : EuclideanSpace ℝ (ι × Bool), (stdGaussDensity ι x) • ((‖x‖ : ℂ) ^ (2 * t))
    have hkey : ∀ a b : Fin t → ι,
        (t.factorial : ℂ) * symProj t ι a b = C_t * haarStateMoment n t a b := by
      intro a b
      rw [← complexGauss_wick t a b]
      let f : Matrix.unitaryGroup ι ℂ → EuclideanSpace ℝ (ι × Bool) → ℂ := fun U x =>
        (stdGaussDensity ι x) •
          ∏ j : Fin t,
            (Cslib.Quantum.unitaryEquiv U ((complexRealEquiv ι).symm x)).ofLp (a j) *
              star ((Cslib.Quantum.unitaryEquiv U ((complexRealEquiv ι).symm x)).ofLp (b j))
      have hU_inv : ∀ U : Matrix.unitaryGroup ι ℂ,
          (∫ x : EuclideanSpace ℝ (ι × Bool), f U x) =
            ∫ x : EuclideanSpace ℝ (ι × Bool),
              (stdGaussDensity ι x) •
                ∏ j : Fin t, ((complexRealEquiv ι).symm x).ofLp (a j) *
                  star (((complexRealEquiv ι).symm x).ofLp (b j)) := fun U => by
        have hmpU := (realUnitaryEquiv U).measurePreserving
        have hcomp := hmpU.integral_comp (realUnitaryEquiv U).toHomeomorph.measurableEmbedding
          (fun y => (stdGaussDensity ι y) •
            ∏ j : Fin t, ((complexRealEquiv ι).symm y).ofLp (a j) *
              star (((complexRealEquiv ι).symm y).ofLp (b j)))
        have heq : ∀ x : EuclideanSpace ℝ (ι × Bool),
            f U x = (fun y => (stdGaussDensity ι y) •
              ∏ j : Fin t, ((complexRealEquiv ι).symm y).ofLp (a j) *
                star (((complexRealEquiv ι).symm y).ofLp (b j))) (realUnitaryEquiv U x) := by
          intro x
          dsimp only [f]
          rw [stdGaussDensity_realUnitaryEquiv U x, realUnitaryEquiv_apply,
            LinearIsometryEquiv.symm_apply_apply]
        simp_rw [heq]
        exact hcomp
      have havg : (∫ x : EuclideanSpace ℝ (ι × Bool),
            (stdGaussDensity ι x) •
              ∏ j : Fin t, ((complexRealEquiv ι).symm x).ofLp (a j) *
                star (((complexRealEquiv ι).symm x).ofLp (b j))) =
          ∫ U, (∫ x : EuclideanSpace ℝ (ι × Bool), f U x) ∂(haarUnitaryMeasure ι) := by
        simp_rw [hU_inv]
        simp [integral_const]
      have hf_int : Integrable (Function.uncurry f)
          ((haarUnitaryMeasure ι).prod volume) := by
        have hcont_f : Continuous (Function.uncurry f) := by
          have hcont_entry : ∀ z : ι, Continuous fun p : Matrix.unitaryGroup ι ℂ ×
              EuclideanSpace ℝ (ι × Bool) =>
              (Cslib.Quantum.unitaryEquiv p.1 ((complexRealEquiv ι).symm p.2)).ofLp z := fun z => by
            have heq : (fun p : Matrix.unitaryGroup ι ℂ × EuclideanSpace ℝ (ι × Bool) =>
                (Cslib.Quantum.unitaryEquiv p.1 ((complexRealEquiv ι).symm p.2)).ofLp z) =
                fun p => ∑ w : ι, (p.1 : Matrix ι ι ℂ) z w *
                  (((p.2.ofLp (w, false) : ℂ) + (p.2.ofLp (w, true) : ℂ) * Complex.I)) := by
              funext ⟨U, x⟩
              simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct]
            rw [heq]
            refine continuous_finsetSum _ fun w _ => ?_
            have hM : Continuous fun p : Matrix.unitaryGroup ι ℂ × EuclideanSpace ℝ (ι × Bool) =>
                (p.1 : Matrix ι ι ℂ) z w :=
              ((((continuous_apply w).comp
                (continuous_apply (A := fun _ : ι => ι → ℂ) z)).comp
                continuous_subtype_val) : Continuous fun U : Matrix.unitaryGroup ι ℂ =>
                  (U : Matrix ι ι ℂ) z w).comp continuous_fst
            have hx1 : Continuous fun p : Matrix.unitaryGroup ι ℂ × EuclideanSpace ℝ (ι × Bool) =>
                (p.2.ofLp (w, false) : ℂ) :=
              Complex.continuous_ofReal.comp
                (((PiLp.continuous_apply 2 _ (w, false)).comp continuous_snd))
            have hx2 : Continuous fun p : Matrix.unitaryGroup ι ℂ × EuclideanSpace ℝ (ι × Bool) =>
                (p.2.ofLp (w, true) : ℂ) :=
              Complex.continuous_ofReal.comp
                (((PiLp.continuous_apply 2 _ (w, true)).comp continuous_snd))
            exact hM.mul (hx1.add (hx2.mul continuous_const))
          have hcont_d : Continuous fun p : Matrix.unitaryGroup ι ℂ × EuclideanSpace ℝ (ι × Bool) =>
              stdGaussDensity ι p.2 := by
            simp_rw [stdGaussDensity_apply]
            exact continuous_const.mul (Real.continuous_exp.comp
              ((continuous_norm.comp continuous_snd).pow 2).neg)
          exact hcont_d.smul (continuous_finsetProd _ fun j _ =>
            (hcont_entry (a j)).mul (continuous_star.comp (hcont_entry (b j))))
        have hdom : Integrable (fun p : Matrix.unitaryGroup ι ℂ × EuclideanSpace ℝ (ι × Bool) =>
            stdGaussDensity ι p.2 * ‖p.2‖ ^ (2 * t)) ((haarUnitaryMeasure ι).prod volume) := by
          have h1 : Integrable (fun _ : Matrix.unitaryGroup ι ℂ => (1 : ℝ))
              (haarUnitaryMeasure ι) := integrable_const 1
          have h2 : Integrable (fun x : EuclideanSpace ℝ (ι × Bool) =>
              stdGaussDensity ι x * ‖x‖ ^ (2 * t)) volume := by
            have hnorm := (integrable_stdGauss_norm_pow (ι := ι) t).norm
            refine hnorm.congr (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            rw [norm_smul, Real.norm_of_nonneg (stdGaussDensity_pos ι x).le, norm_pow,
              Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)]
          simpa [one_mul] using h1.mul_prod h2
        refine hdom.mono' hcont_f.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ⟨U, x⟩ => ?_)
        dsimp only [Function.uncurry, f]
        rw [norm_smul, Real.norm_of_nonneg (stdGaussDensity_pos ι x).le, norm_prod]
        refine mul_le_mul_of_nonneg_left ?_ (stdGaussDensity_pos ι x).le
        have hcoord : ∀ z : ι,
            ‖(Cslib.Quantum.unitaryEquiv U ((complexRealEquiv ι).symm x)).ofLp z‖ ≤ ‖x‖ := by
          intro z
          calc
            ‖(Cslib.Quantum.unitaryEquiv U ((complexRealEquiv ι).symm x)).ofLp z‖
                ≤ ‖Cslib.Quantum.unitaryEquiv U ((complexRealEquiv ι).symm x)‖ :=
              PiLp.norm_apply_le _ z
            _ = ‖x‖ := by simp
        calc
          ∏ j : Fin t,
              ‖(Cslib.Quantum.unitaryEquiv U ((complexRealEquiv ι).symm x)).ofLp (a j) *
                star ((Cslib.Quantum.unitaryEquiv U ((complexRealEquiv ι).symm x)).ofLp (b j))‖
              ≤ ∏ _j : Fin t, (‖x‖ * ‖x‖) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
            rw [norm_mul, norm_star]
            exact mul_le_mul (hcoord (a j)) (hcoord (b j)) (norm_nonneg _) (norm_nonneg _)
          _ = ‖x‖ ^ (2 * t) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul]
      rw [havg, integral_integral_swap hf_int]
      have hinner : ∀ x : EuclideanSpace ℝ (ι × Bool),
          (∫ U, f U x ∂(haarUnitaryMeasure ι)) =
            ((stdGaussDensity ι x) • ((‖x‖ : ℂ) ^ (2 * t))) * haarStateMoment n t a b := by
        intro x
        by_cases hx0 : x = 0
        · subst hx0
          have hf0 : ∀ U, f U 0 = 0 := fun U => by
            dsimp only [f]
            have hprod0 : ∏ j : Fin t,
                (Cslib.Quantum.unitaryEquiv U ((complexRealEquiv ι).symm 0)).ofLp (a j) *
                  star ((Cslib.Quantum.unitaryEquiv U ((complexRealEquiv ι).symm 0)).ofLp (b j)) =
                0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, Nat.succ_pos t'⟩ : Fin t)) ?_
              simp
            rw [hprod0, smul_zero]
          simp_rw [hf0]
          simp [t]
        · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          let u : Cslib.Quantum.Qubits n := ((‖x‖⁻¹ : ℝ) : ℂ) • (complexRealEquiv ι).symm x
          have hu_norm : ‖u‖ = 1 := by
            dsimp only [u]
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
              LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hnorm_pos.ne']
          obtain ⟨V, hV⟩ := exists_unitary_apply_ketZero u hu_norm
          have hx_eq : (complexRealEquiv ι).symm x =
              ((‖x‖ : ℂ) • Cslib.Quantum.unitaryEquiv V (ketZero n)) := by
            rw [hV]
            dsimp only [u]
            rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm_pos.ne',
              Complex.ofReal_one, one_smul]
          have hf_rew : ∀ U : Matrix.unitaryGroup ι ℂ,
              f U x = ((stdGaussDensity ι x) • ((‖x‖ : ℂ) ^ (2 * t))) *
                tensorPowMatrix t (Cslib.Quantum.pureState (haarState n (U * V))) a b := fun U => by
            dsimp only [f]
            have hUv : Cslib.Quantum.unitaryEquiv U ((complexRealEquiv ι).symm x) =
                (‖x‖ : ℂ) • haarState n (U * V) := by
              rw [hx_eq, map_smul, ← Cslib.Quantum.unitaryEquiv_mul, ← haarState_eq]
            rw [hUv, tensorPowMatrix_apply]
            have hprod : (∏ j : Fin t,
                (((‖x‖ : ℂ) • haarState n (U * V)).ofLp (a j) *
                  star (((‖x‖ : ℂ) • haarState n (U * V)).ofLp (b j)))) =
                ((‖x‖ : ℂ) ^ (2 * t)) *
                  ∏ j : Fin t, Cslib.Quantum.pureState (haarState n (U * V)) (a j) (b j) := by
              have hterm : ∀ j : Fin t,
                  ((‖x‖ : ℂ) • haarState n (U * V)).ofLp (a j) *
                    star (((‖x‖ : ℂ) • haarState n (U * V)).ofLp (b j)) =
                  ((‖x‖ : ℂ) ^ 2) *
                    Cslib.Quantum.pureState (haarState n (U * V)) (a j) (b j) := fun j => by
                simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul',
                  Complex.star_def, Complex.conj_ofReal, Cslib.Quantum.pureState_apply]
                ring
              simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin, ← pow_mul]
            rw [hprod, smul_mul_assoc]
          simp_rw [hf_rew]
          rw [integral_const_mul, haarStateMoment_apply]
          congr 1
          exact MeasureTheory.integral_mul_right_eq_self
            (fun U : Matrix.unitaryGroup ι ℂ =>
              tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) a b) V
      simp_rw [hinner]
      rw [integral_mul_const]
    have htrace : (t.factorial : ℂ) * (Nat.choose (2 ^ n + t - 1) t : ℂ) = C_t := by
      have h1 : ∑ a : Fin t → ι, (t.factorial : ℂ) * symProj t ι a a =
          ∑ a : Fin t → ι, C_t * haarStateMoment n t a a :=
        Finset.sum_congr rfl fun a _ => hkey a a
      rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
      have htr_sym : ∑ a : Fin t → ι, symProj t ι a a = (Nat.choose (2 ^ n + t - 1) t : ℂ) := by
        simpa [Matrix.trace, diag_apply, ι] using trace_symProj t (Fin n → Bool)
      have htr_haar : ∑ a : Fin t → ι, haarStateMoment n t a a = 1 :=
        (isDensityMatrix_haarStateMoment n t).trace_eq_one
      rw [htr_sym, htr_haar, mul_one] at h1
      exact h1
    have hchoose_pos : 0 < Nat.choose (2 ^ n + t - 1) t :=
      Nat.choose_pos (by have := Nat.one_le_two_pow (n := n); omega)
    have hchoose_ne : (Nat.choose (2 ^ n + t - 1) t : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hchoose_pos.ne'
    have hfac_ne : (t.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    ext a b
    have hab := hkey a b
    rw [← htrace] at hab
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hcancel : (Nat.choose (2 ^ n + t - 1) t : ℂ) * haarStateMoment n t a b =
        symProj t ι a b := by
      apply mul_left_cancel₀ hfac_ne
      linear_combination -hab
    rw [← hcancel, inv_mul_cancel_left₀ hchoose_ne]

/-! ### Specializations for `t = 2`: `lma:page`, collision probability, and `lma:page_orth` -/

/-- Exact 2nd moment of an `n`-qubit Haar random pure state:
`haarStateMoment n 2 = (2^n (2^n + 1))⁻¹ • (1 + swapOp univ)`. -/
theorem haarStateMoment_two (n : ℕ) :
    haarStateMoment n 2 =
      ((2 ^ n * (2 ^ n + 1) : ℕ) : ℂ)⁻¹ •
        ((1 : Matrix (Fin 2 → Fin n → Bool) (Fin 2 → Fin n → Bool) ℂ) + swapOp Finset.univ) := by
  rw [haarStateMoment_eq_symProj n 2]
  have hchoose : Nat.choose (2 ^ n + 2 - 1) 2 * 2 = 2 ^ n * (2 ^ n + 1) := by
    have h2pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h1 : 2 ^ n + 2 - 1 = 2 ^ n + 1 := by omega
    rw [h1, Nat.choose_two_right]
    have heven : 2 ∣ (2 ^ n + 1) * 2 ^ n := by
      cases n with
      | zero => decide
      | succ n' =>
        rw [pow_succ']
        exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) _
    have h2 : (2 ^ n + 1) * (2 ^ n + 1 - 1) = (2 ^ n + 1) * 2 ^ n := by
      rw [Nat.add_sub_cancel]
    rw [h2, Nat.div_mul_cancel heven, mul_comm]
  have hchooseC : (Nat.choose (2 ^ n + 2 - 1) 2 : ℂ) * 2 = ((2 ^ n * (2 ^ n + 1) : ℕ) : ℂ) := by
    exact_mod_cast hchoose
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, symProj_apply, Matrix.add_apply, Matrix.one_apply,
    swapOp_apply]
  have hS2 : #(Finset.univ.filter fun σ : Equiv.Perm (Fin 2) => y ∘ σ = x) =
      (if x = y then 1 else 0) +
        (if ∀ i : Fin n, x 0 i = y 1 i ∧ x 1 i = y 0 i then 1 else 0) := by
    let swap2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, swap2} := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
      rcases hfin2 (σ 0) with h0 | h0
      · left
        ext i; fin_cases i
        · simpa using h0
        · have h1 : σ 1 ≠ 0 := by intro h; exact absurd (σ.injective (h.trans h0.symm)) (by decide)
          rcases hfin2 (σ 1) with h2 | h2
          · exact absurd h2 h1
          · exact congrArg Fin.val h2
      · right
        ext i; fin_cases i
        · simp [swap2, h0]
        · have h1 : σ 1 ≠ 1 := by intro h; exact absurd (σ.injective (h.trans h0.symm)) (by decide)
          rcases hfin2 (σ 1) with h2 | h2
          · simp [swap2, h2]
          · exact absurd h2 h1
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ swap2 := by
      intro h; exact absurd (congrArg (fun σ => σ 0) h) (by decide)
    rw [Finset.card_filter, huniv, Finset.sum_pair hne]
    have h1 : (y ∘ (1 : Equiv.Perm (Fin 2)) = x) ↔ x = y := by
      constructor <;> intro h <;> exact h.symm
    have h2 : (y ∘ swap2 = x) ↔ ∀ i : Fin n, x 0 i = y 1 i ∧ x 1 i = y 0 i := by
      constructor
      · intro h i
        refine ⟨(congrFun (congrFun h 0) i).symm, (congrFun (congrFun h 1) i).symm⟩
      · intro h
        funext j i
        fin_cases j
        · change y (swap2 0) i = x 0 i
          simp only [swap2, Equiv.swap_apply_left]
          exact (h i).1.symm
        · change y (swap2 1) i = x 1 i
          simp only [swap2, Equiv.swap_apply_right]
          exact (h i).2.symm
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  have hS2C : (#(Finset.univ.filter fun σ : Equiv.Perm (Fin 2) => y ∘ σ = x) : ℂ) =
      (if x = y then 1 else 0) +
        (if ∀ i : Fin n, (i ∈ (Finset.univ : Finset (Fin n)) → x 0 i = y 1 i ∧ x 1 i = y 0 i) ∧
            (i ∉ (Finset.univ : Finset (Fin n)) → x 0 i = y 0 i ∧ x 1 i = y 1 i)
          then 1 else 0) := by
    have hcast : (#(Finset.univ.filter fun σ : Equiv.Perm (Fin 2) => y ∘ σ = x) : ℂ) =
        (if x = y then (1 : ℂ) else 0) +
          (if ∀ i : Fin n, x 0 i = y 1 i ∧ x 1 i = y 0 i then (1 : ℂ) else 0) := by
      rw [hS2]; split_ifs <;> norm_num
    rw [hcast]
    simp
  rw [hS2C, Nat.factorial_two, Nat.cast_ofNat, ← mul_assoc, ← mul_inv, hchooseC]

/-- **Lemma `lma:page` (Lubkin–Page purity)** (`main.tex` L491):
for an `n`-qubit Haar random pure state `|ψ⟩` and any subset `A ⊆ Fin n` of `k = |A|` qubits,
`𝔼[Tr(ρ_A²)] = (2^k + 2^(n - k)) / (2^n + 1)`. -/
theorem expected_purity_haar {n : ℕ} (A : Finset (Fin n)) :
    (∫ U, ((reducedState A (Cslib.Quantum.pureState (haarState n U)) *
        reducedState A (Cslib.Quantum.pureState (haarState n U))).trace).re
      ∂(haarUnitaryMeasure (Fin n → Bool))) =
      ((2 : ℝ) ^ A.card + (2 : ℝ) ^ (n - A.card)) / ((2 : ℝ) ^ n + 1) := by
  have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
    isProbabilityMeasure_haarUnitary (Fin n → Bool)
  have htrace_eq : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      (reducedState A (Cslib.Quantum.pureState (haarState n U)) *
        reducedState A (Cslib.Quantum.pureState (haarState n U))).trace =
      (tensorPowMatrix 2 (Cslib.Quantum.pureState (haarState n U)) * swapOp A).trace := fun U => by
    rw [tensorPowMatrix_two]
    exact trace_reducedState_mul_eq_trace_tensorTwo_swapOp A _ _
  have hint_mat : ∀ a b : Fin 2 → Fin n → Bool,
      Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
        tensorPowMatrix 2 (Cslib.Quantum.pureState (haarState n U)) a b)
        (haarUnitaryMeasure (Fin n → Bool)) := fun a b => by
    have hcont : Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
        tensorPowMatrix 2 (Cslib.Quantum.pureState (haarState n U)) a b := by
      simp_rw [tensorPowMatrix_apply, Cslib.Quantum.pureState_apply]
      refine continuous_finsetProd _ fun i _ => ?_
      have hc : ∀ z : Fin n → Bool,
          Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z := by
        intro z
        have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z) =
            fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
              (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z (bitZero n) := by
          funext U; simp [haarState_eq, Matrix.mulVec, dotProduct]
        rw [heq]
        exact ((continuous_apply (bitZero n)).comp
          (continuous_apply (A := fun _ : Fin n → Bool => (Fin n → Bool) → ℂ) z)).comp
          continuous_subtype_val
      exact (hc (a i)).mul (continuous_star.comp (hc (b i)))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_tr : Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      (tensorPowMatrix 2 (Cslib.Quantum.pureState (haarState n U)) * swapOp A).trace)
      (haarUnitaryMeasure (Fin n → Bool)) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum Finset.univ fun x _ =>
      integrable_finsetSum Finset.univ fun y _ => (hint_mat x y).mul_const (swapOp A y x)
  have hC : (∫ U, (tensorPowMatrix 2 (Cslib.Quantum.pureState (haarState n U)) * swapOp A).trace
      ∂(haarUnitaryMeasure (Fin n → Bool))) = (haarStateMoment n 2 * swapOp A).trace := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    rw [integral_finsetSum Finset.univ fun x _ =>
      integrable_finsetSum Finset.univ fun y _ => (hint_mat x y).mul_const (swapOp A y x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum Finset.univ fun y _ => (hint_mat x y).mul_const (swapOp A y x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_mul_const, haarStateMoment_apply]
  simp_rw [htrace_eq]
  have hre_int := Complex.reCLM.integral_comp_comm hint_tr
  simp only [Complex.reCLM_apply] at hre_int
  rw [hre_int, hC, haarStateMoment_two n]
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_add]
  have htr1 : (swapOp A).trace = ((2 ^ (2 * n - A.card) : ℕ) : ℂ) := by
    rw [Matrix.trace]
    have hiff : ∀ x : Fin 2 → Fin n → Bool,
        (∀ i : Fin n, (i ∈ A → x 0 i = x 1 i ∧ x 1 i = x 0 i) ∧
          (i ∉ A → x 0 i = x 0 i ∧ x 1 i = x 1 i)) ↔
        (∀ i : Fin n, i ∈ A → x 0 i = x 1 i) := fun x => by
      constructor
      · intro h i hi; exact (h i).1 hi |>.1
      · intro h i
        exact ⟨fun hi => ⟨h i hi, (h i hi).symm⟩, fun _ => ⟨rfl, rfl⟩⟩
    have hsum_eq : (∑ x : Fin 2 → Fin n → Bool, diag (swapOp A) x) =
        ∑ x : Fin 2 → Fin n → Bool, if ∀ i : Fin n, i ∈ A → x 0 i = x 1 i then (1 : ℂ) else 0 :=
      Finset.sum_congr rfl fun x _ => by
        rw [diag_apply, swapOp_apply]; exact if_congr (hiff x) rfl rfl
    rw [hsum_eq, Finset.sum_boole]
    norm_cast
    let e : {x : Fin 2 → Fin n → Bool // ∀ i : Fin n, i ∈ A → x 0 i = x 1 i} ≃
        (Fin n → Bool) × ({i : Fin n // i ∉ A} → Bool) :=
      { toFun := fun ⟨x, _⟩ => (x 0, fun i => x 1 i.1)
        invFun := fun ⟨a, b⟩ =>
          ⟨fun j i => if j = 0 then a i else if h : i ∈ A then a i else b ⟨i, h⟩,
            fun i hi => by simp [hi]⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          funext j i
          fin_cases j
          · simp
          · by_cases hi : i ∈ A
            · simp [hi, hx i hi]
            · simp [hi]
        right_inv := fun ⟨a, b⟩ => by
          ext i
          · simp
          · simp [i.2] }
    have hc := Fintype.card_congr e
    simp only [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hc
    rw [hc]
    have hcomp : #{x : Fin n | x ∉ A} = n - A.card := by
      have h1 : Fintype.card {i : Fin n // i ∉ A} = n - A.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      simpa [Fintype.card_subtype] using h1
    rw [hcomp, ← pow_add]
    congr 1
    have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
    omega
  have htr2 : (swapOp (Finset.univ : Finset (Fin n)) * swapOp A).trace =
      ((2 ^ (n + A.card) : ℕ) : ℂ) := by
    have hprod : ∀ x : Fin 2 → Fin n → Bool,
        (swapOp (Finset.univ : Finset (Fin n)) * swapOp A) x x =
          if ∀ i : Fin n, i ∉ A → x 0 i = x 1 i then 1 else 0 := fun x => by
      rw [Matrix.mul_apply]
      let y0 : Fin 2 → Fin n → Bool := fun j i => if j = 0 then x 1 i else x 0 i
      rw [Finset.sum_eq_single y0]
      · have h1 : swapOp (Finset.univ : Finset (Fin n)) x y0 = 1 := by
          simp [swapOp_apply, y0]
        rw [h1, one_mul, swapOp_apply]
        have hiff : (∀ i : Fin n, (i ∈ A → y0 0 i = x 1 i ∧ y0 1 i = x 0 i) ∧
            (i ∉ A → y0 0 i = x 0 i ∧ y0 1 i = x 1 i)) ↔
            (∀ i : Fin n, i ∉ A → x 0 i = x 1 i) := by
          constructor
          · intro h i hi; exact ((h i).2 hi).2
          · intro h i
            exact ⟨fun _ => ⟨rfl, rfl⟩, fun hi => ⟨(h i hi).symm, h i hi⟩⟩
        rw [if_congr hiff rfl rfl]
      · intro y _ hy
        have h0 : swapOp (Finset.univ : Finset (Fin n)) x y = 0 := by
          rw [swapOp_apply, ite_eq_right]
          intro h
          apply hy
          funext j i
          fin_cases j
          · exact ((h i).1 (Finset.mem_univ i)).2.symm
          · exact ((h i).1 (Finset.mem_univ i)).1.symm
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Matrix.trace, diag_apply, hprod, Finset.sum_boole]
    norm_cast
    let e : {x : Fin 2 → Fin n → Bool // ∀ i : Fin n, i ∉ A → x 0 i = x 1 i} ≃
        (Fin n → Bool) × ({i : Fin n // i ∈ A} → Bool) :=
      { toFun := fun ⟨x, _⟩ => (x 0, fun i => x 1 i.1)
        invFun := fun ⟨a, b⟩ =>
          ⟨fun j i => if j = 0 then a i else if h : i ∈ A then b ⟨i, h⟩ else a i,
            fun i hi => by simp [hi]⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          funext j i
          fin_cases j
          · simp
          · by_cases hi : i ∈ A
            · simp [hi]
            · simp [hi, hx i hi]
        right_inv := fun ⟨a, b⟩ => by
          ext i
          · simp
          · simp [i.2] }
    have hc := Fintype.card_congr e
    simp only [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hc
    rw [hc, ← pow_add]
    simp
  rw [htr1, htr2]
  have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hnum : (2 : ℝ) ^ (2 * n - A.card) + (2 : ℝ) ^ (n + A.card) =
      (2 : ℝ) ^ n * ((2 : ℝ) ^ A.card + (2 : ℝ) ^ (n - A.card)) := by
    rw [mul_add, ← pow_add, ← pow_add]
    have h1 : n + (n - A.card) = 2 * n - A.card := by omega
    rw [h1, add_comm]
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by positivity
  simp only [smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  push_cast
  rw [hnum]
  field_simp [hpos2.ne', hpos1.ne']

/-- Exact expected squared Frobenius distance from the maximally mixed state for a Haar random
state's reduced density matrix on `A` (`main.tex` L507):
`𝔼[‖ρ_A - 2⁻ᵏ I‖₂²] = (2^k - 2⁻ᵏ) / (2^n + 1)`. -/
theorem expected_frobNormSq_sub_maxMixed_haar {n : ℕ} (A : Finset (Fin n)) :
    (∫ U, frobNormSq (reducedState A (Cslib.Quantum.pureState (haarState n U)) -
        maxMixed ({i : Fin n // i ∈ A} → Bool))
      ∂(haarUnitaryMeasure (Fin n → Bool))) =
      ((2 : ℝ) ^ A.card - ((2 : ℝ) ^ A.card)⁻¹) / ((2 : ℝ) ^ n + 1) := by
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
    isProbabilityMeasure_haarUnitary (Fin n → Bool)
  have hsub : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      frobNormSq (reducedState A (Cslib.Quantum.pureState (haarState n U)) -
        maxMixed ({i : Fin n // i ∈ A} → Bool)) =
      ((reducedState A (Cslib.Quantum.pureState (haarState n U)) *
        reducedState A (Cslib.Quantum.pureState (haarState n U))).trace).re -
        ((2 : ℝ) ^ A.card)⁻¹ := fun U => by
    have hdm : Cslib.Quantum.IsDensityMatrix
        (reducedState A (Cslib.Quantum.pureState (haarState n U))) :=
      isDensityMatrix_reducedState A (Cslib.Quantum.isDensityMatrix_pureState (norm_haarState n U))
    rw [frobNormSq_sub_maxMixed hdm.posSemidef.isHermitian hdm.trace_eq_one]
    simp
  simp_rw [hsub]
  have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
  have hint : Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      ((reducedState A (Cslib.Quantum.pureState (haarState n U)) *
        reducedState A (Cslib.Quantum.pureState (haarState n U))).trace).re)
      (haarUnitaryMeasure (Fin n → Bool)) := by
    have hcont : Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
        ((reducedState A (Cslib.Quantum.pureState (haarState n U)) *
          reducedState A (Cslib.Quantum.pureState (haarState n U))).trace).re := by
      have hc : ∀ z : Fin n → Bool,
          Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z := by
        intro z
        have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z) =
            fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
              (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z (bitZero n) := by
          funext U; simp [haarState_eq, Matrix.mulVec, dotProduct]
        rw [heq]
        exact ((continuous_apply (bitZero n)).comp
          (continuous_apply (A := fun _ : Fin n → Bool => (Fin n → Bool) → ℂ) z)).comp
          continuous_subtype_val
      have hred : ∀ a₁ a₂, Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          reducedState A (Cslib.Quantum.pureState (haarState n U)) a₁ a₂ := fun a₁ a₂ => by
        simp_rw [reducedState_apply, Cslib.Quantum.pureState_apply]
        exact continuous_finsetSum _ fun b _ => (hc _).mul (continuous_star.comp (hc _))
      refine Complex.continuous_re.comp ?_
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun a₂ _ =>
        (hred a₁ a₂).mul (hred a₂ a₁)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hint (integrable_const _), expected_purity_haar A]
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hpow : (2 : ℝ) ^ (n - A.card) * (2 : ℝ) ^ A.card = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hposA : (0 : ℝ) < (2 : ℝ) ^ A.card := by positivity
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by positivity
  field_simp [hposA.ne', hpos1.ne']
  linarith [hpow]

/-- Upper bound `𝔼[‖ρ_A - 2⁻ᵏ I‖₂²] ≤ 2^k / 2^n` for a Haar random state (`main.tex` L508). -/
theorem expected_frobNormSq_sub_maxMixed_haar_le {n : ℕ} (A : Finset (Fin n)) :
    (∫ U, frobNormSq (reducedState A (Cslib.Quantum.pureState (haarState n U)) -
        maxMixed ({i : Fin n // i ∈ A} → Bool))
      ∂(haarUnitaryMeasure (Fin n → Bool))) ≤ (2 : ℝ) ^ A.card / (2 : ℝ) ^ n := by
  rw [expected_frobNormSq_sub_maxMixed_haar A]
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by positivity
  have hposn : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ hpos1 hposn]
  have hinv : (0 : ℝ) ≤ ((2 : ℝ) ^ A.card)⁻¹ := by positivity
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) A.card]

/-- **Dalzell collision probability** (`main.tex` L584):
the probability that two independent computational-basis measurements on copies of an `n`-qubit
Haar random pure state collide equals `2 / (2^n + 1)`. -/
theorem collisionProb_haar (n : ℕ) :
    ∑ x : Fin n → Bool, (haarStateMoment n 2 (fun _ => x) (fun _ => x)).re =
      2 / ((2 : ℝ) ^ n + 1) := by
  rw [haarStateMoment_two n]
  have hterm : ∀ x : Fin n → Bool,
      (((((2 ^ n * (2 ^ n + 1) : ℕ) : ℂ)⁻¹ •
        ((1 : Matrix (Fin 2 → Fin n → Bool) (Fin 2 → Fin n → Bool) ℂ) + swapOp Finset.univ)) :
        Matrix (Fin 2 → Fin n → Bool) (Fin 2 → Fin n → Bool) ℂ)
        (fun _ => x) (fun _ => x)).re =
      2 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := fun x => by
    have hsw : swapOp (Finset.univ : Finset (Fin n)) (fun _ => x) (fun _ => x) = 1 := by
      simp [swapOp_apply]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, hsw, smul_eq_mul,
      Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h1 : (1 : ℂ) + 1 = (2 : ℂ) := by norm_num
    rw [h1, ← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re, inv_mul_eq_div]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by positivity
  push_cast
  field_simp [hpos.ne', hpos1.ne']

/-- **Lemma `lma:page_orth` (exact and bounded form)** (`main.tex` L737):
for any `n`-qubit Haar random unitary `U`, any qubit subset `A` of size `k = |A|`, and any two
orthogonal unit `n`-qubit states `|v⟩, |w⟩`,
`𝔼_U[‖Tr_{Aᶜ}(U |v⟩⟨w| U†)‖₂²] = (2^(n + k) - 2^(n - k)) / (2^(2n) - 1) ≤ 2^k / 2^n`. -/
theorem expected_frobNormSq_reducedState_orth_haar {n : ℕ} (A : Finset (Fin n))
    {v w : Cslib.Quantum.Qubits n} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (horth : inner ℂ v w = 0) :
    (∫ U, frobNormSq (reducedState A
        (ketBra (Cslib.Quantum.unitaryEquiv U v) (Cslib.Quantum.unitaryEquiv U w)))
      ∂(haarUnitaryMeasure (Fin n → Bool))) ≤ (2 : ℝ) ^ A.card / (2 : ℝ) ^ n := by
  have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
    isProbabilityMeasure_haarUnitary (Fin n → Bool)
  have hmu_right : Measure.IsMulRightInvariant (haarUnitaryMeasure (Fin n → Bool)) :=
    isMulRightInvariant_haarUnitary (Fin n → Bool)
  let ι := Fin n → Bool
  let F (a b : Cslib.Quantum.Qubits n) : ℝ :=
    ∫ U, frobNormSq (reducedState A
        (ketBra (Cslib.Quantum.unitaryEquiv U a) (Cslib.Quantum.unitaryEquiv U b)))
      ∂(haarUnitaryMeasure ι)
  have hF_orth_eq : ∀ (v₁ w₁ v₂ w₂ : Cslib.Quantum.Qubits n),
      ‖v₁‖ = 1 → ‖w₁‖ = 1 → inner ℂ v₁ w₁ = 0 →
      ‖v₂‖ = 1 → ‖w₂‖ = 1 → inner ℂ v₂ w₂ = 0 → F v₁ w₁ = F v₂ w₂ := by
    intro v₁ w₁ v₂ w₂ hv₁ hw₁ ho₁ hv₂ hw₂ ho₂
    have hcard : 2 ≤ Fintype.card ι := by
      have hdim : 2 ≤ Module.finrank ℂ (Cslib.Quantum.Qubits n) := by
        have hli : LinearIndependent ℂ ![v₁, w₁] := by
          have hon : Orthonormal ℂ ![v₁, w₁] := by
            rw [orthonormal_iff_ite]
            intro i j
            fin_cases i <;> fin_cases j
            · simp [inner_self_eq_norm_sq_to_K, hv₁]
            · simp [ho₁]
            · change inner ℂ w₁ v₁ = if (1 : Fin 2) = 0 then 1 else 0
              rw [← inner_conj_symm, ho₁, map_zero]; simp
            · simp [inner_self_eq_norm_sq_to_K, hw₁]
          exact hon.linearIndependent
        have := hli.fintype_card_le_finrank
        simpa using this
      rwa [finrank_euclideanSpace] at hdim
    let e2 : Fin 2 ↪ ι := (Fin.castLEEmb hcard).trans (Fintype.equivFin ι).symm.toEmbedding
    have hext : ∀ (a b : Cslib.Quantum.Qubits n),
        ‖a‖ = 1 → ‖b‖ = 1 → inner ℂ a b = 0 →
        ∃ basis : OrthonormalBasis ι ℂ (Cslib.Quantum.Qubits n),
          basis (e2 0) = a ∧ basis (e2 1) = b := by
      intro a b ha hb hab
      let s : Set ι := {e2 0, e2 1}
      let f : ι → Cslib.Quantum.Qubits n := fun z => if z = e2 0 then a else b
      have h01 : e2 0 ≠ e2 1 := fun h => absurd (e2.injective h) (by decide)
      have hfon : Orthonormal ℂ (s.domRestrict f) := by
        rw [orthonormal_iff_ite]
        rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
        rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
        · simp [Set.domRestrict_apply, f, inner_self_eq_norm_sq_to_K, ha]
        · simp [Set.domRestrict_apply, f, h01, h01.symm, hab, Subtype.ext_iff]
        · simp only [Set.domRestrict_apply, f, h01.symm, ↓reduceIte, Subtype.ext_iff]
          rw [← inner_conj_symm, hab, map_zero]
        · simp [Set.domRestrict_apply, f, h01.symm, inner_self_eq_norm_sq_to_K, hb]
      obtain ⟨basis, hbasis⟩ := hfon.exists_orthonormalBasis_extension_of_card_eq
        finrank_euclideanSpace
      refine ⟨basis, ?_, ?_⟩
      · simpa [f] using hbasis (e2 0) (Set.mem_insert _ _)
      · simpa [f, h01.symm] using hbasis (e2 1) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    obtain ⟨b₁, hb₁0, hb₁1⟩ := hext v₁ w₁ hv₁ hw₁ ho₁
    obtain ⟨b₂, hb₂0, hb₂1⟩ := hext v₂ w₂ hv₂ hw₂ ho₂
    let U₁ : Matrix ι ι ℂ := Matrix.of fun row col => (b₁ col).ofLp row
    let U₂ : Matrix ι ι ℂ := Matrix.of fun row col => (b₂ col).ofLp row
    have hU₁ : U₁ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext c₁ c₂
      simpa [U₁, Matrix.mul_apply, conjTranspose_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Matrix.one_apply, mul_comm] using (orthonormal_iff_ite.mp b₁.orthonormal) c₁ c₂
    have hU₂ : U₂ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext c₁ c₂
      simpa [U₂, Matrix.mul_apply, conjTranspose_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Matrix.one_apply, mul_comm] using (orthonormal_iff_ite.mp b₂.orthonormal) c₁ c₂
    let V : Matrix.unitaryGroup ι ℂ := ⟨U₁, hU₁⟩ * star ⟨U₂, hU₂⟩
    have hV_map : ∀ z : ι, Cslib.Quantum.unitaryEquiv V (b₂ z) = b₁ z := fun z => by
      ext row
      have hU2_star : (U₂ᴴ *ᵥ (b₂ z).ofLp) = Pi.single z 1 := by
        ext c
        have horth := (orthonormal_iff_ite.mp b₂.orthonormal) c z
        simpa [U₂, Matrix.mulVec, dotProduct, conjTranspose_apply, Pi.single_apply,
          EuclideanSpace.inner_eq_star_dotProduct, mul_comm] using horth
      simp only [V, Cslib.Quantum.unitaryEquiv_apply, Submonoid.coe_mul, Unitary.coe_star,
        star_eq_conjTranspose, ← Matrix.mulVec_mulVec, hU2_star]
      simp [U₁, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hVv : Cslib.Quantum.unitaryEquiv V v₂ = v₁ := by rw [← hb₂0, ← hb₁0]; exact hV_map (e2 0)
    have hVw : Cslib.Quantum.unitaryEquiv V w₂ = w₁ := by rw [← hb₂1, ← hb₁1]; exact hV_map (e2 1)
    dsimp only [F]
    have hrhs := MeasureTheory.integral_mul_right_eq_self (μ := haarUnitaryMeasure ι)
      (fun U : Matrix.unitaryGroup ι ℂ =>
        frobNormSq (reducedState A
          (ketBra (Cslib.Quantum.unitaryEquiv U v₂) (Cslib.Quantum.unitaryEquiv U w₂)))) V
    rw [← hrhs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [Cslib.Quantum.unitaryEquiv_mul U V v₂, Cslib.Quantum.unitaryEquiv_mul U V w₂, hVv, hVw]
  have hF_diag : ∀ x : ι,
      F (Cslib.Quantum.ket x) (Cslib.Quantum.ket x) =
        ((2 : ℝ) ^ A.card + (2 : ℝ) ^ (n - A.card)) / ((2 : ℝ) ^ n + 1) := by
    intro x
    obtain ⟨V, hV⟩ := exists_unitary_apply_ketZero (Cslib.Quantum.ket x) (Cslib.Quantum.norm_ket x)
    have hrhs := MeasureTheory.integral_mul_right_eq_self (μ := haarUnitaryMeasure ι)
      (fun U : Matrix.unitaryGroup ι ℂ =>
        frobNormSq (reducedState A
          (ketBra (Cslib.Quantum.unitaryEquiv U (ketZero n))
            (Cslib.Quantum.unitaryEquiv U (ketZero n))))) V
    have h1 : F (Cslib.Quantum.ket x) (Cslib.Quantum.ket x) =
        ∫ U, ((reducedState A (Cslib.Quantum.pureState (haarState n U)) *
          reducedState A (Cslib.Quantum.pureState (haarState n U))).trace).re
        ∂(haarUnitaryMeasure ι) := by
      have hstep : F (Cslib.Quantum.ket x) (Cslib.Quantum.ket x) =
          ∫ U, frobNormSq (reducedState A
            (ketBra (Cslib.Quantum.unitaryEquiv (U * V) (ketZero n))
              (Cslib.Quantum.unitaryEquiv (U * V) (ketZero n))))
          ∂(haarUnitaryMeasure ι) := by
        dsimp only [F]
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        dsimp only
        rw [Cslib.Quantum.unitaryEquiv_mul, hV]
      rw [hstep, hrhs]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only
      have hdm : Cslib.Quantum.IsDensityMatrix
          (reducedState A (Cslib.Quantum.pureState (haarState n U))) :=
        isDensityMatrix_reducedState A
          (Cslib.Quantum.isDensityMatrix_pureState (norm_haarState n U))
      rw [← haarState_eq, ketBra_self, frobNormSq_eq_re_trace_conjTranspose_mul,
        hdm.posSemidef.isHermitian.eq]
    rw [h1, expected_purity_haar A]
  have hdet_sum : ∀ U : Matrix.unitaryGroup ι ℂ,
      ∑ x : ι, ∑ y : ι,
        frobNormSq (reducedState A
          (ketBra (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x))
            (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket y)))) =
      (2 : ℝ) ^ (n + A.card) := by
    intro U
    let e := qubitSplitEquiv A
    have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    have hUket : ∀ x z : ι,
        (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x)).ofLp z =
          (U : Matrix ι ι ℂ) z x := fun x z => by
      simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply]
    have hred_entry : ∀ x y a₁ a₂,
        reducedState A (ketBra (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x))
          (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket y))) a₁ a₂ =
        ∑ b : {i : Fin n // i ∉ A} → Bool,
          (U : Matrix ι ι ℂ) (e.symm (a₁, b)) x *
            star ((U : Matrix ι ι ℂ) (e.symm (a₂, b)) y) := fun x y a₁ a₂ => by
      simp [reducedState_apply, ketBra_apply, hUket, e]
    have htermC : ∀ x y : ι,
        (frobNormSq (reducedState A
          (ketBra (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x))
            (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket y)))) : ℂ) =
        ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂,
          ((U : Matrix ι ι ℂ) (e.symm (a₁, b₁)) x * star ((U : Matrix ι ι ℂ) (e.symm (a₁, b₂)) x)) *
          ((U : Matrix ι ι ℂ) (e.symm (a₂, b₂)) y * star ((U : Matrix ι ι ℂ) (e.symm (a₂,
            b₁)) y)) := by
      intro x y
      rw [frobNormSq_eq_sum_norm_sq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, hred_entry, star_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [star_mul', star_star]
      ring
    have hsumC : (∑ x : ι, ∑ y : ι,
        (frobNormSq (reducedState A
          (ketBra (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x))
            (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket y)))) : ℂ)) =
        ((2 : ℝ) ^ (n + A.card) : ℂ) := by
      simp_rw [htermC]
      calc
        ∑ x : ι, ∑ y : ι, ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂,
            ((U : Matrix ι ι ℂ) (e.symm (a₁, b₁)) x *
              star ((U : Matrix ι ι ℂ) (e.symm (a₁, b₂)) x)) *
            ((U : Matrix ι ι ℂ) (e.symm (a₂, b₂)) y *
              star ((U : Matrix ι ι ℂ) (e.symm (a₂, b₁)) y))
            = ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂,
                (∑ x : ι, (U : Matrix ι ι ℂ) (e.symm (a₁, b₁)) x *
                  star ((U : Matrix ι ι ℂ) (e.symm (a₁, b₂)) x)) *
                (∑ y : ι, (U : Matrix ι ι ℂ) (e.symm (a₂, b₂)) y *
                  star ((U : Matrix ι ι ℂ) (e.symm (a₂, b₁)) y)) := by
          trans ∑ x : ι, ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ y : ι,
              ((U : Matrix ι ι ℂ) (e.symm (a₁, b₁)) x *
                star ((U : Matrix ι ι ℂ) (e.symm (a₁, b₂)) x)) *
              ((U : Matrix ι ι ℂ) (e.symm (a₂, b₂)) y *
                star ((U : Matrix ι ι ℂ) (e.symm (a₂, b₁)) y))
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₂ _ => ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂,
              (if b₁ = b₂ then (1 : ℂ) else 0) * (if b₂ = b₁ then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
            Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          have h1 : ∑ x : ι, (U : Matrix ι ι ℂ) (e.symm (a₁, b₁)) x *
              star ((U : Matrix ι ι ℂ) (e.symm (a₁, b₂)) x) =
              if b₁ = b₂ then 1 else 0 := by
            have hmul := congrArg (fun M : Matrix ι ι ℂ => M (e.symm (a₁, b₁)) (e.symm (a₁,
              b₂))) hUU
            simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hmul
            rw [hmul]
            have hiff : e.symm (a₁, b₁) = e.symm (a₁, b₂) ↔ b₁ = b₂ := by
              rw [e.symm.injective.eq_iff, Prod.mk.injEq, eq_self_iff_true, true_and]
            rw [if_congr hiff rfl rfl]
          have h2 : ∑ y : ι, (U : Matrix ι ι ℂ) (e.symm (a₂, b₂)) y *
              star ((U : Matrix ι ι ℂ) (e.symm (a₂, b₁)) y) =
              if b₂ = b₁ then 1 else 0 := by
            have hmul := congrArg (fun M : Matrix ι ι ℂ => M (e.symm (a₂, b₂)) (e.symm (a₂,
              b₁))) hUU
            simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hmul
            rw [hmul]
            have hiff : e.symm (a₂, b₂) = e.symm (a₂, b₁) ↔ b₂ = b₁ := by
              rw [e.symm.injective.eq_iff, Prod.mk.injEq, eq_self_iff_true, true_and]
            rw [if_congr hiff rfl rfl]
          rw [h1, h2]
        _ = ((2 : ℝ) ^ (n + A.card) : ℂ) := by
          have hb : ∀ b₁ : {i : Fin n // i ∉ A} → Bool,
              ∑ b₂ : {i : Fin n // i ∉ A} → Bool,
                (if b₁ = b₂ then (1 : ℂ) else 0) * (if b₂ = b₁ then (1 : ℂ) else 0) = 1 := by
            intro b₁
            rw [Finset.sum_eq_single b₁]
            · simp
            · intro b₂ _ hb₂; simp [hb₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
          have hcomp : Fintype.card {i : Fin n // i ∉ A} = n - A.card := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
          rw [hcomp]
          have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
          push_cast
          rw [← pow_add, ← pow_add]
          congr 1
          omega
    have hre := congrArg Complex.re hsumC
    simpa [Complex.re_sum, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow] using hre
  have hint_xy : ∀ x y : ι, Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      frobNormSq (reducedState A
        (ketBra (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x))
          (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket y)))))
      (haarUnitaryMeasure ι) := fun x y => by
    have hcont : Continuous fun U : Matrix.unitaryGroup ι ℂ =>
        frobNormSq (reducedState A
          (ketBra (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x))
            (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket y)))) := by
      have hc : ∀ z w : ι, Continuous fun U : Matrix.unitaryGroup ι ℂ =>
          (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket z)).ofLp w := fun z w => by
        have heq : (fun U : Matrix.unitaryGroup ι ℂ =>
            (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket z)).ofLp w) =
            fun U : Matrix.unitaryGroup ι ℂ => (U : Matrix ι ι ℂ) w z := by
          funext U; simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
            Cslib.Quantum.ket_apply]
        rw [heq]
        exact ((continuous_apply z).comp
          (continuous_apply (A := fun _ : ι => ι → ℂ) w)).comp continuous_subtype_val
      simp_rw [frobNormSq_eq_sum_norm_sq]
      refine continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun a₂ _ => ?_
      refine ((Continuous.norm ?_).pow 2)
      simp_rw [reducedState_apply, ketBra_apply]
      exact continuous_finsetSum _ fun b _ => (hc x _).mul (continuous_star.comp (hc y _))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_F : ∑ x : ι, ∑ y : ι, F (Cslib.Quantum.ket x) (Cslib.Quantum.ket y) =
      (2 : ℝ) ^ (n + A.card) := by
    have h1 := integral_finsetSum Finset.univ fun x : ι => fun _ =>
      integrable_finsetSum Finset.univ fun y : ι => fun _ => hint_xy x y
    have h2 : ∑ x : ι, ∑ y : ι, F (Cslib.Quantum.ket x) (Cslib.Quantum.ket y) =
        ∫ U, (∑ x : ι, ∑ y : ι,
          frobNormSq (reducedState A
            (ketBra (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x))
              (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket y)))))
          ∂(haarUnitaryMeasure ι) := by
      rw [h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (integral_finsetSum Finset.univ fun y _ => hint_xy x y).symm
    rw [h2]
    simp_rw [hdet_sum]
    simp [integral_const]
  have hcard_ge : 2 ≤ 2 ^ n := by
    have hdim : 2 ≤ Module.finrank ℂ (Cslib.Quantum.Qubits n) := by
      have hon : Orthonormal ℂ ![v, w] := by
        rw [orthonormal_iff_ite]
        intro i j
        fin_cases i <;> fin_cases j
        · simp [inner_self_eq_norm_sq_to_K, hv]
        · simp [horth]
        · change inner ℂ w v = if (1 : Fin 2) = 0 then 1 else 0
          rw [← inner_conj_symm, horth, map_zero]; simp
        · simp [inner_self_eq_norm_sq_to_K, hw]
      simpa using hon.linearIndependent.fintype_card_le_finrank
    simpa [finrank_euclideanSpace, Fintype.card_fun] using hdim
  have hsplit_F : ∑ x : ι, ∑ y : ι, F (Cslib.Quantum.ket x) (Cslib.Quantum.ket y) =
      (2 : ℝ) ^ n * (((2 : ℝ) ^ A.card + (2 : ℝ) ^ (n - A.card)) / ((2 : ℝ) ^ n + 1)) +
      ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1)) * F v w := by
    have hterm : ∀ x y : ι,
        F (Cslib.Quantum.ket x) (Cslib.Quantum.ket y) =
          if x = y then ((2 : ℝ) ^ A.card + (2 : ℝ) ^ (n - A.card)) / ((2 : ℝ) ^ n + 1)
          else F v w := fun x y => by
      by_cases hxy : x = y
      · subst hxy; simp [hF_diag x]
      · simp only [hxy, ↓reduceIte]
        have hket_orth : inner ℂ (Cslib.Quantum.ket x) (Cslib.Quantum.ket y) = 0 := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Cslib.Quantum.ket_apply, hxy]
        exact hF_orth_eq _ _ v w (Cslib.Quantum.norm_ket x) (Cslib.Quantum.norm_ket y) hket_orth
          hv hw horth
    simp_rw [hterm]
    have hinner : ∀ x : ι,
        ∑ y : ι, (if x = y then ((2 : ℝ) ^ A.card + (2 : ℝ) ^ (n - A.card)) / ((2 : ℝ) ^ n + 1)
          else F v w) =
        ((2 : ℝ) ^ A.card + (2 : ℝ) ^ (n - A.card)) / ((2 : ℝ) ^ n + 1) +
          ((2 : ℝ) ^ n - 1) * F v w := fun x => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      simp only [↓reduceIte]
      congr 1
      have her : ∀ y ∈ Finset.univ.erase x,
          (if x = y then ((2 : ℝ) ^ A.card + (2 : ℝ) ^ (n - A.card)) / ((2 : ℝ) ^ n + 1)
            else F v w) = F v w := fun y hy => by
        simp [(Finset.mem_erase.mp hy).1.symm]
      rw [Finset.sum_congr rfl her, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [Nat.cast_sub h1]
      push_cast
      rfl
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hD_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hcard_ge
  have hD_pos : (0 : ℝ) < (2 : ℝ) ^ n := by linarith
  have hD1_pos : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by linarith
  have hDm1_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hpow_le : (2 : ℝ) ^ A.card ≤ (2 : ℝ) ^ (2 * n - A.card) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow_mul : (2 : ℝ) ^ n * (2 : ℝ) ^ (n - A.card) = (2 : ℝ) ^ (2 * n - A.card) := by
    rw [← pow_add]; congr 1; omega
  have hsolve : ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n + 1)) * F v w =
      (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + A.card) - (2 : ℝ) ^ (n - A.card)) := by
    have heq : (2 : ℝ) ^ (n + A.card) =
        (2 : ℝ) ^ n * (((2 : ℝ) ^ A.card + (2 : ℝ) ^ (n - A.card)) / ((2 : ℝ) ^ n + 1)) +
        ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1)) * F v w := hsum_F.symm.trans hsplit_F
    have hmul := congrArg (· * ((2 : ℝ) ^ n + 1)) heq
    have hdiv : ((2 : ℝ) ^ A.card + (2 : ℝ) ^ (n - A.card)) / ((2 : ℝ) ^ n + 1) *
        ((2 : ℝ) ^ n + 1) = (2 : ℝ) ^ A.card + (2 : ℝ) ^ (n - A.card) :=
      div_mul_cancel₀ _ hD1_pos.ne'
    have hna : (2 : ℝ) ^ (n + A.card) = (2 : ℝ) ^ n * (2 : ℝ) ^ A.card := pow_add 2 n A.card
    rw [add_mul, mul_assoc, hdiv] at hmul
    linear_combination -hmul + hna
  have hprod_pos : 0 < (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n + 1) := by positivity
  have hF_le : F v w ≤ (2 : ℝ) ^ A.card / (2 : ℝ) ^ n := by
    rw [le_div_iff₀ hD_pos]
    have hbound : ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n + 1)) * (F v w * (2 : ℝ) ^ n) ≤
        ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n + 1)) * (2 : ℝ) ^ A.card := by
      have hLHS : ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n + 1)) * (F v w * (2 : ℝ) ^ n) =
          (2 : ℝ) ^ n * ((2 : ℝ) ^ n * ((2 : ℝ) ^ (n + A.card) - (2 : ℝ) ^ (n - A.card))) := by
        linear_combination (2 : ℝ) ^ n * hsolve
      have hna : (2 : ℝ) ^ (n + A.card) = (2 : ℝ) ^ n * (2 : ℝ) ^ A.card := pow_add 2 n A.card
      rw [hLHS, hna]
      have hdiff : ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n + 1)) * (2 : ℝ) ^ A.card -
          (2 : ℝ) ^ n * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ A.card -
            (2 : ℝ) ^ (n - A.card))) =
          (2 : ℝ) ^ n * ((2 : ℝ) ^ (2 * n - A.card) - (2 : ℝ) ^ A.card) := by
        rw [← hpow_mul]; ring
      nlinarith [hdiff, hpow_le]
    exact le_of_mul_le_mul_left hbound hprod_pos
  exact hF_le

end Papers.arxiv_2507_18796
