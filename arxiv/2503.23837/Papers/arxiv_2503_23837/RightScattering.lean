module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23837.LeftScattering

import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Right Scattering Solution, Reciprocity, and Eq. `(2.7)` Counterexample

Formalization of the right scattering solution $\psi_+(x; k)$, its uniqueness, the reciprocity
identities $t_+ = t_-$ and $|r_+| = |r_-|$, and the counterexample to the literal plane-wave
propagation signs in eq. `(2.7)` (`arXiv:2503.23837v1`, Section 2, `main.tex:246-254, 274-275`),
under standard Lean axioms.

## Main declarations

- `rightReflectionAmp`, `normSq_rightReflectionAmp_eq`: right reflection amplitude
  $r_+(\theta, k)$ satisfying $|r_+(\theta, k)|^2 = |r_n(\theta, k)|^2$.
- `HasCorrectedRightScatteringAsymptotics`, `hasCorrectedRightScatteringAsymptotics_iff`:
  corrected right-scattering asymptotics $\psi_+(x) = t_+ e^{-ikx}$ ($x < 0$) and
  $\psi_+(x) = e^{-ikx} + r_+ e^{ikx}$ ($x > (n - 1)h$).
- `rightScatteringWavefunction`, `rightScatteringWavefunction_isCombSchrodingerSolution`,
  `rightScatteringWavefunction_hasCorrectedRightAsymptotics`, `rightScatteringWavefunction_unique`:
  construction and uniqueness of $\psi_+(x; k)$ with $t_+ = t_n(\theta, k)$ and
  $|r_+| = |r_n(\theta, k)|$.
- `hasRightScatteringAsymptotics_eq27_counterexample`: proof that at $n = 2$, $\theta = 2$,
  $k = \pi / 4$, the literal eq. `(2.7)` asymptotics `HasRightScatteringAsymptotics` admit a
  solution and force $t_+ = \overline{t_-} \ne t_-$.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:setting}`, eq. `(2.7)`,
  lines 246–254, 274–275).

## Formalization notes

- In eq. `(2.7)` (`main.tex:249-254`), $\psi_+(x)$ for particles incident from $+\infty$ is
  written as $t_+(k) e^{ikx}$ for $x < 0$ and $e^{ikx} + r_+(k) e^{-ikx}$ for $x > (n-1)h$, with
  line 254 asserting $t_-(k) = t_+(k)$. Those signs force
  $M_n(\theta, k)[t_+, 0]^\top = [1, r_+]^\top$, hence $t_+ = \overline{t_-} \ne t_-$ whenever
  $\mathrm{Im}(t_-) \ne 0$ (witnessed at $n = 2, \theta = 2, k = \pi / 4$ in
  `hasRightScatteringAsymptotics_eq27_counterexample`). Reversing the propagation signs
  (`HasCorrectedRightScatteringAsymptotics`) restores $t_+ = t_-$ and $|r_+| = |r_-|$.
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter Topology

/-! ### Right reflection amplitude and corrected right-scattering asymptotics -/

/-- Right reflection amplitude $r_+(\theta, k) = -\overline{(M_n)_{1,0}} / (M_n)_{1,1}$
(`main.tex:254`, `(3.4)`). -/
noncomputable def rightReflectionAmp (θ k : ℝ) (n : ℕ) : ℂ :=
  -(star (combTransferMatrix θ k n 1 0) / combTransferMatrix θ k n 1 1)

theorem rightReflectionAmp_def (θ k : ℝ) (n : ℕ) :
    rightReflectionAmp θ k n =
      -(star (combTransferMatrix θ k n 1 0) / combTransferMatrix θ k n 1 1) := by
  unfold rightReflectionAmp; rfl

theorem normSq_rightReflectionAmp_eq (θ k : ℝ) (n : ℕ) :
    Complex.normSq (rightReflectionAmp θ k n) = Complex.normSq (reflectionAmp θ k n) := by
  rw [rightReflectionAmp_def, reflectionAmp_def, reflOverTransAmp_def, transmissionAmp_def,
    invTransmissionAmp_def, Complex.normSq_neg, Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_neg, Complex.normSq_inv, Complex.star_def, Complex.normSq_conj, div_eq_mul_inv]

/-- Corrected right-scattering asymptotics on $\mathbb{R} \setminus X_h$ for an incoming plane
wave $e^{-ikx}$ from $+\infty$:
$\psi_+(x) = t_+ e^{-ikx}$ for $x < 0$ and
$\psi_+(x) = e^{-ikx} + r_+ e^{ikx}$ for $x > (n-1)h$
(repairing the plane-wave propagation signs in `main.tex`, eq. `(2.7)`). -/
def HasCorrectedRightScatteringAsymptotics (t r : ℂ) (h k : ℝ) (n : ℕ) (ψ : ℝ → ℂ) : Prop :=
  (∀ x : ℝ, x < 0 →
      ψ x = t * Complex.exp (-Complex.I * k * x)) ∧
  (∀ x : ℝ, ((n : ℝ) - 1) * h < x →
      ψ x = Complex.exp (-Complex.I * k * x) + r * Complex.exp (Complex.I * k * x))

theorem hasCorrectedRightScatteringAsymptotics_iff
    (t r : ℂ) (h k : ℝ) (n : ℕ) (ψ : ℝ → ℂ) :
    HasCorrectedRightScatteringAsymptotics t r h k n ψ ↔
      (∀ x : ℝ, x < 0 →
          ψ x = t * Complex.exp (-Complex.I * k * x)) ∧
      (∀ x : ℝ, ((n : ℝ) - 1) * h < x →
          ψ x = Complex.exp (-Complex.I * k * x) + r * Complex.exp (Complex.I * k * x)) :=
  Iff.rfl

/-- Right scattering wavefunction $\psi_+(x; k)$ at unit site spacing $h = 1$ for an incoming
wave $e^{-ikx}$ from $+\infty$, constructed via partial transfer matrices $M_m(\theta, k)$
applied to $[0, t_n(\theta, k)]^\top$. -/
noncomputable def rightScatteringWavefunction (θ k : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  transferMatrixWavefunction θ k n 0 (transmissionAmp θ k n) x

theorem rightScatteringWavefunction_def (θ k : ℝ) (n : ℕ) :
    rightScatteringWavefunction θ k n = fun x =>
      let m := siteCount n x
      let c0 := combTransferMatrix θ k m 0 1 * transmissionAmp θ k n
      let c1 := combTransferMatrix θ k m 1 1 * transmissionAmp θ k n
      c0 * Complex.exp (Complex.I * k * x) + c1 * Complex.exp (-Complex.I * k * x) := by
  ext x
  unfold rightScatteringWavefunction
  rw [transferMatrixWavefunction_apply]
  simp

@[simp]
theorem rightScatteringWavefunction_apply (θ k : ℝ) (n : ℕ) (x : ℝ) :
    rightScatteringWavefunction θ k n x =
      let m := siteCount n x
      let c0 := combTransferMatrix θ k m 0 1 * transmissionAmp θ k n
      let c1 := combTransferMatrix θ k m 1 1 * transmissionAmp θ k n
      c0 * Complex.exp (Complex.I * k * x) + c1 * Complex.exp (-Complex.I * k * x) := by
  unfold rightScatteringWavefunction
  rw [transferMatrixWavefunction_apply]
  simp

theorem rightScatteringWavefunction_isCombSchrodingerSolution
    {θ k : ℝ} (hθ : θ ≠ 0) (hk : k ≠ 0) (n : ℕ) :
    IsCombSchrodingerSolution θ 1 k n (rightScatteringWavefunction θ k n) := by
  have heq : rightScatteringWavefunction θ k n =
      transferMatrixWavefunction θ k n 0 (transmissionAmp θ k n) := by
    ext x
    unfold rightScatteringWavefunction
    rfl
  rw [heq]
  exact transferMatrixWavefunction_isCombSchrodingerSolution hθ hk n 0 (transmissionAmp θ k n)

theorem rightScatteringWavefunction_hasCorrectedRightAsymptotics
    {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    HasCorrectedRightScatteringAsymptotics (transmissionAmp θ k n) (-rightReflectionAmp θ k n)
      1 k n (rightScatteringWavefunction θ k n) := by
  have h11_ne : combTransferMatrix θ k n 1 1 ≠ 0 := invTransmissionAmp_ne_zero hθ k n
  have hrepr := combTransferMatrix_eq_scattering_repr hθ k n
  have h01 : combTransferMatrix θ k n 0 1 = star (combTransferMatrix θ k n 1 0) := by
    rw [hrepr]
    simp only [Matrix.of_apply, reflectionAmp_def, reflOverTransAmp_def, transmissionAmp_def,
      invTransmissionAmp_def, star_mul, star_neg, star_inv₀, div_eq_mul_inv]
    ring
  rw [hasCorrectedRightScatteringAsymptotics_iff]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [rightScatteringWavefunction_apply, siteCount_of_lt_zero n hx]
    simp
  · rw [mul_one] at hx
    have hm : siteCount n x = n := by
      cases n with
      | zero => exact siteCount_zero x
      | succ m =>
        refine siteCount_of_le_right ?_
        simp only [Nat.add_sub_cancel]
        push_cast at hx
        linarith
    have hc1 : combTransferMatrix θ k n 1 1 * transmissionAmp θ k n = 1 := by
      rw [transmissionAmp_def, invTransmissionAmp_def]
      exact mul_inv_cancel₀ h11_ne
    have hc0 : combTransferMatrix θ k n 0 1 * transmissionAmp θ k n =
        -rightReflectionAmp θ k n := by
      rw [rightReflectionAmp_def, neg_neg, h01, transmissionAmp_def, invTransmissionAmp_def,
        div_eq_mul_inv]
    rw [rightScatteringWavefunction_apply]
    dsimp only
    rw [hm, hc0, hc1, one_mul, add_comm]

/-- Uniqueness of the right scattering solution $\psi_+(x; k)$ (`main.tex:246-254`):
any solution $\psi$ of `IsCombSchrodingerSolution θ 1 k n` satisfying the corrected right
asymptotics `HasCorrectedRightScatteringAsymptotics t r 1 k n` has $t = t_n(\theta, k)$,
$r = -r_+(\theta, k)$ with $|r|^2 = |r_n(\theta, k)|^2$, and agrees with
`rightScatteringWavefunction` off the interaction sites. -/
theorem rightScatteringWavefunction_unique
    {θ k : ℝ} (hθ : θ ≠ 0) (hk : k ≠ 0) (n : ℕ) {t r : ℂ} {ψ : ℝ → ℂ}
    (hsol : IsCombSchrodingerSolution θ 1 k n ψ)
    (hasymp : HasCorrectedRightScatteringAsymptotics t r 1 k n ψ) :
    t = transmissionAmp θ k n ∧
    r = -rightReflectionAmp θ k n ∧
    Complex.normSq r = Complex.normSq (reflectionAmp θ k n) ∧
    ∀ x : ℝ, (∀ j : ℕ, j < n → x ≠ (j : ℝ)) →
      ψ x = rightScatteringWavefunction θ k n x := by
  obtain ⟨hdom, _⟩ := (isCombSchrodingerSolution_iff _ _ _ _ _).mp hsol
  rw [inDeltaPrimeCombDomain_iff] at hdom
  rw [hasCorrectedRightScatteringAsymptotics_iff] at hasymp
  have h11_ne : combTransferMatrix θ k n 1 1 ≠ 0 := invTransmissionAmp_ne_zero hθ k n
  have hrepr := combTransferMatrix_eq_scattering_repr hθ k n
  have h01 : combTransferMatrix θ k n 0 1 = star (combTransferMatrix θ k n 1 0) := by
    rw [hrepr]
    simp only [Matrix.of_apply, reflectionAmp_def, reflOverTransAmp_def, transmissionAmp_def,
      invTransmissionAmp_def, star_mul, star_neg, star_inv₀, div_eq_mul_inv]
    ring
  cases n with
  | zero =>
    have hL : ∀ x : ℝ, x < 0 → ψ x = planeWave k 0 t x := by
      intro x hx
      simpa [planeWave_apply] using hasymp.1 x hx
    have hR : ∀ x : ℝ, (-1 : ℝ) < x → ψ x = planeWave k r 1 x := by
      intro x hx
      have hx' : ((0 : ℕ) - 1 : ℝ) * 1 < x := by simp only [Nat.cast_zero]; linarith
      simpa [planeWave_apply, add_comm] using hasymp.2 x hx'
    have hov : ∀ x ∈ Set.Ioo (-1 : ℝ) 0, planeWave k 0 t x = planeWave k r 1 x := by
      intro x ⟨hx1, hx2⟩
      rw [← hL x hx2, ← hR x hx1]
    have hne : (Set.Ioo (-1 : ℝ) 0).Nonempty := ⟨-1 / 2, by norm_num, by norm_num⟩
    obtain ⟨h0r, ht1⟩ := planeWave_unique_on_open hne isOpen_Ioo hk hov
    have ht0 : t = transmissionAmp θ k 0 := by
      rw [ht1]; simp [transmissionAmp_def, invTransmissionAmp_def]
    have hr0 : r = -rightReflectionAmp θ k 0 := by
      rw [← h0r]; simp [rightReflectionAmp_def]
    refine ⟨ht0, hr0, by rw [hr0, Complex.normSq_neg, normSq_rightReflectionAmp_eq],
      fun x _ => ?_⟩
    rw [rightScatteringWavefunction_apply, siteCount_zero]
    rcases lt_or_ge x 0 with hx | hx
    · rw [hL x hx, ht1]; simp [planeWave_apply, transmissionAmp_def, invTransmissionAmp_def]
    · have hx1 : (-1 : ℝ) < x := by linarith
      rw [hR x hx1, ← h0r]; simp [planeWave_apply, transmissionAmp_def, invTransmissionAmp_def]
  | succ m =>
    have hcoeff : ∀ j : ℕ, j ≤ m + 1 →
        let α0 := combTransferMatrix θ k j 0 1 * t
        let α1 := combTransferMatrix θ k j 1 1 * t
        (j = 0 → ∀ x : ℝ, x < 0 → ψ x = planeWave k α0 α1 x) ∧
        (∀ l : ℕ, j = l + 1 → l < m →
          ∀ x ∈ Set.Ioo (l : ℝ) ((l + 1 : ℕ) : ℝ), ψ x = planeWave k α0 α1 x) ∧
        (j = m + 1 → ∀ x : ℝ, (m : ℝ) < x → ψ x = planeWave k α0 α1 x) := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨fun _ x hx => ?_, fun l h => by omega, fun h => by omega⟩
        simpa [planeWave_apply] using hasymp.1 x hx
      | succ l ih =>
        have hl_le : l ≤ m := Nat.le_of_succ_le_succ hj
        obtain ⟨ih0, ih_mid, _⟩ := ih (Nat.le_succ_of_le hl_le)
        let α0 := combTransferMatrix θ k l 0 1 * t
        let α1 := combTransferMatrix θ k l 1 1 * t
        have hL_ev : ψ =ᶠ[nhdsWithin (l : ℝ) (Set.Iio (l : ℝ))] planeWave k α0 α1 := by
          cases l with
          | zero =>
            filter_upwards [self_mem_nhdsWithin] with x hx
            exact ih0 rfl x (by simpa using Set.mem_Iio.mp hx)
          | succ p =>
            have hp : p < m := Nat.lt_of_succ_le hl_le
            have hmem : Set.Ioo (p : ℝ) ((p + 1 : ℕ) : ℝ) ∈
                nhdsWithin ((p + 1 : ℕ) : ℝ) (Set.Iio ((p + 1 : ℕ) : ℝ)) := by
              refine Ioo_mem_nhdsLT ?_; push_cast; linarith
            filter_upwards [hmem] with x hx
            exact ih_mid p rfl hp x hx
        refine ⟨fun h => by omega, fun l' hlj hl' => ?_, fun htop_eq => ?_⟩
        · obtain rfl : l = l' := Nat.succ.inj hlj
          have hdisj : ∀ i : ℕ, i < m + 1 → (i : ℝ) * 1 ∉ Set.Ioo (l : ℝ) ((l + 1 : ℕ) : ℝ) := by
            intro i _ ⟨hi1, hi2⟩
            rw [mul_one] at hi1 hi2
            have hilt : l < i := Nat.cast_lt.mp hi1
            have higt : i < l + 1 := Nat.cast_lt.mp hi2
            omega
          obtain ⟨β0, β1, hβ⟩ := exists_planeWave_eqOn isOpen_Ioo isPreconnected_Ioo hk
            (fun x hx => hsol.eq_on_Ioo hdisj hx)
          have hR_ev : ψ =ᶠ[nhdsWithin (l : ℝ) (Set.Ioi (l : ℝ))] planeWave k β0 β1 := by
            have hmem : Set.Ioo (l : ℝ) ((l + 1 : ℕ) : ℝ) ∈
                nhdsWithin (l : ℝ) (Set.Ioi (l : ℝ)) := by
              refine Ioo_mem_nhdsGT ?_; push_cast; linarith
            filter_upwards [hmem] with x hx
            exact hβ x hx
          have hint := hdom l (Nat.lt_succ_of_le hl_le)
          rw [mul_one] at hint
          obtain ⟨hβ0, hβ1⟩ :=
            (planeWave_interface_of_eventuallyEq hθ hk α0 α1 β0 β1 hL_ev hR_ev).mp hint
          have hβ0_eq : β0 = combTransferMatrix θ k (l + 1) 0 1 * t := by
            rw [hβ0]; dsimp only [α0, α1]
            simp [combTransferMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]; ring
          have hβ1_eq : β1 = combTransferMatrix θ k (l + 1) 1 1 * t := by
            rw [hβ1]; dsimp only [α0, α1]
            simp [combTransferMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]; ring
          intro x hx
          rw [hβ x hx, hβ0_eq, hβ1_eq]
        · obtain rfl : l = m := Nat.succ.inj htop_eq
          have hR_ev : ψ =ᶠ[nhdsWithin (l : ℝ) (Set.Ioi (l : ℝ))] planeWave k r 1 := by
            filter_upwards [self_mem_nhdsWithin] with x hx
            have hx_gt : (l : ℝ) < x := hx
            have hx' : (((l + 1 : ℕ) : ℝ) - 1) * 1 < x := by push_cast; linarith
            simpa [planeWave_apply, add_comm] using hasymp.2 x hx'
          have hint := hdom l (Nat.lt_succ_self l)
          rw [mul_one] at hint
          obtain ⟨hr0, h11⟩ :=
            (planeWave_interface_of_eventuallyEq hθ hk α0 α1 r 1 hL_ev hR_ev).mp hint
          have hr0_eq : r = combTransferMatrix θ k (l + 1) 0 1 * t := by
            rw [hr0]; dsimp only [α0, α1]
            simp [combTransferMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]; ring
          have h11_eq : (1 : ℂ) = combTransferMatrix θ k (l + 1) 1 1 * t := by
            rw [h11]; dsimp only [α0, α1]
            simp [combTransferMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]; ring
          intro x hx
          have hx' : (((l + 1 : ℕ) : ℝ) - 1) * 1 < x := by push_cast; linarith
          have hψx : ψ x = planeWave k r 1 x := by
            simpa [planeWave_apply, add_comm] using hasymp.2 x hx'
          rw [hψx, hr0_eq, h11_eq]
    have htop := (hcoeff (m + 1) (le_refl _)).2.2 rfl
    have hne : (Set.Ioi (m : ℝ)).Nonempty := ⟨(m : ℝ) + 1, Set.mem_Ioi.mpr (by linarith)⟩
    have hov : ∀ x ∈ Set.Ioi (m : ℝ),
        planeWave k r 1 x =
          planeWave k (combTransferMatrix θ k (m + 1) 0 1 * t)
            (combTransferMatrix θ k (m + 1) 1 1 * t) x := by
      intro x hx
      have hx_gt : (m : ℝ) < x := hx
      have hx' : (((m + 1 : ℕ) : ℝ) - 1) * 1 < x := by push_cast; linarith
      have h1 : ψ x = planeWave k r 1 x := by
        simpa [planeWave_apply, add_comm] using hasymp.2 x hx'
      rw [← h1, htop x hx]
    obtain ⟨hr_top, ht_top⟩ := planeWave_unique_on_open hne isOpen_Ioi hk hov
    have ht_ans : t = transmissionAmp θ k (m + 1) := by
      rw [transmissionAmp_def, invTransmissionAmp_def]
      apply mul_left_cancel₀ h11_ne
      rw [← ht_top, mul_inv_cancel₀ h11_ne]
    have hr_ans : r = -rightReflectionAmp θ k (m + 1) := by
      rw [hr_top, ht_ans, rightReflectionAmp_def, neg_neg, h01, transmissionAmp_def,
        invTransmissionAmp_def, div_eq_mul_inv]
    refine ⟨ht_ans, hr_ans, by rw [hr_ans, Complex.normSq_neg, normSq_rightReflectionAmp_eq],
      fun x hx => ?_⟩
    have hx' : ∀ j : ℕ, j < m + 1 → x ≠ (j : ℝ) := by
      intro j hj; simpa using hx j hj
    rcases lt_or_ge x 0 with hx0 | hx0
    · have h0 := (hcoeff 0 (Nat.zero_le _)).1 rfl x hx0
      rw [h0, rightScatteringWavefunction_apply, siteCount_of_lt_zero (m + 1) hx0, ht_ans]
      simp [planeWave_apply]
    · rcases lt_or_ge x (m : ℝ) with hxm | hxm
      · obtain ⟨j, hj_lt, hj1, hj2⟩ :
            ∃ j : ℕ, j < m ∧ (j : ℝ) ≤ x ∧ x < (j + 1 : ℕ) := by
          refine ⟨Nat.floor x, ?_, Nat.floor_le hx0, ?_⟩
          · exact Nat.cast_lt.mp (lt_of_le_of_lt (Nat.floor_le hx0) hxm)
          · push_cast; exact Nat.lt_floor_add_one x
        have hx_ne_j : (j : ℝ) < x :=
          lt_of_le_of_ne hj1 (hx' j (Nat.lt_succ_of_lt hj_lt)).symm
        have hj_step :=
          (hcoeff (j + 1) (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hj_lt))).2.1 j rfl hj_lt
        rw [hj_step x ⟨hx_ne_j, hj2⟩, rightScatteringWavefunction_apply,
          siteCount_of_mem_Ico (Nat.lt_succ_of_lt hj_lt) hj1 hj2, ht_ans]
        simp [planeWave_apply]
      · have hx_gt : (m : ℝ) < x := lt_of_le_of_ne hxm (hx' m (Nat.lt_succ_self m)).symm
        have htop_x := htop x hx_gt
        have hsite : siteCount (m + 1) x = m + 1 := by
          refine siteCount_of_le_right ?_; simpa using hxm
        rw [htop_x, rightScatteringWavefunction_apply, hsite, ht_ans]
        simp [planeWave_apply]

/-! ### Counterexample to literal eq. `(2.7)` signs (`main.tex:249-254`) -/

private noncomputable def eq27WitnessWavefunction (θ k : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  transferMatrixWavefunction θ k n ((combTransferMatrix θ k n 0 0)⁻¹) 0 x

private lemma combTransferMatrix_two_pi_div_four_11 :
    combTransferMatrix 2 (Real.pi / 4) 2 1 1 =
      (25 / 16 : ℂ) + (9 / 16 : ℂ) * Complex.I := by
  have hexp :
      Complex.exp (2 * Complex.I * Complex.ofReal (((1 : ℕ) : ℝ) * (Real.pi / 4))) = Complex.I := by
    have harg : 2 * Complex.I * Complex.ofReal (((1 : ℕ) : ℝ) * (Real.pi / 4)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  rw [combTransferMatrix_succ, combTransferMatrix_one]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, singleTransferMatrix_apply_01,
    singleTransferMatrix_apply_10, singleTransferMatrix_apply_11,
    mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  rw [hexp]
  norm_num
  ring

/-- Counterexample to `main.tex:249-254` (`eq. (2.7)`): at $n = 2$, $\theta = 2$, and
$k = \pi / 4$, a genuine solution $\psi$ of `IsCombSchrodingerSolution 2 1 (π / 4) 2`
with literal eq. `(2.7)` right asymptotics `HasRightScatteringAsymptotics` exists, and every
such solution satisfies $t_+ = \overline{t_-} \ne t_-$. -/
theorem hasRightScatteringAsymptotics_eq27_counterexample :
    (∃ (t_plus r_plus : ℂ) (ψ : ℝ → ℂ),
      IsCombSchrodingerSolution 2 1 (Real.pi / 4) 2 ψ ∧
      HasRightScatteringAsymptotics 1 (Real.pi / 4) 2 r_plus t_plus ψ) ∧
    (∀ (t_plus r_plus : ℂ) (ψ : ℝ → ℂ),
      IsCombSchrodingerSolution 2 1 (Real.pi / 4) 2 ψ →
      HasRightScatteringAsymptotics 1 (Real.pi / 4) 2 r_plus t_plus ψ →
      t_plus = star (transmissionAmp 2 (Real.pi / 4) 2) ∧
      t_plus ≠ transmissionAmp 2 (Real.pi / 4) 2) := by
  have hθ : (2 : ℝ) ≠ 0 := by norm_num
  have hk : Real.pi / 4 ≠ 0 := div_ne_zero Real.pi_ne_zero (by norm_num)
  have hrepr := combTransferMatrix_eq_scattering_repr hθ (Real.pi / 4) 2
  have h11_eq : combTransferMatrix 2 (Real.pi / 4) 2 1 1 =
      star (combTransferMatrix 2 (Real.pi / 4) 2 0 0) := by
    rw [hrepr]
    simp only [Matrix.of_apply, transmissionAmp_def, invTransmissionAmp_def, star_inv₀, star_star]
  have h11_val := combTransferMatrix_two_pi_div_four_11
  have h11_ne : combTransferMatrix 2 (Real.pi / 4) 2 1 1 ≠ 0 :=
    invTransmissionAmp_ne_zero hθ (Real.pi / 4) 2
  have h00_ne : combTransferMatrix 2 (Real.pi / 4) 2 0 0 ≠ 0 := by
    intro h0
    rw [h0, star_zero] at h11_eq
    exact h11_ne h11_eq
  refine ⟨?_, ?_⟩
  · refine ⟨(combTransferMatrix 2 (Real.pi / 4) 2 0 0)⁻¹,
      combTransferMatrix 2 (Real.pi / 4) 2 1 0 *
        (combTransferMatrix 2 (Real.pi / 4) 2 0 0)⁻¹,
      eq27WitnessWavefunction 2 (Real.pi / 4) 2, ?_, ?_⟩
    · have heq : eq27WitnessWavefunction 2 (Real.pi / 4) 2 =
          transferMatrixWavefunction 2 (Real.pi / 4) 2
            ((combTransferMatrix 2 (Real.pi / 4) 2 0 0)⁻¹) 0 := by
        ext x
        rfl
      rw [heq]
      exact transferMatrixWavefunction_isCombSchrodingerSolution hθ hk 2
        ((combTransferMatrix 2 (Real.pi / 4) 2 0 0)⁻¹) 0
    · rw [hasRightScatteringAsymptotics_iff]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · unfold eq27WitnessWavefunction
        rw [transferMatrixWavefunction_apply, siteCount_of_lt_zero 2 hx]
        simp
      · rw [mul_one] at hx
        have hm : siteCount 2 x = 2 := by
          refine siteCount_of_le_right ?_
          norm_num at hx ⊢
          exact le_of_lt hx
        have hc0 : combTransferMatrix 2 (Real.pi / 4) 2 0 0 *
            (combTransferMatrix 2 (Real.pi / 4) 2 0 0)⁻¹ = 1 :=
          mul_inv_cancel₀ h00_ne
        unfold eq27WitnessWavefunction
        rw [transferMatrixWavefunction_apply]
        dsimp only
        rw [hm, hc0]
        simp
  · intro t_plus r_plus ψ hsol hasymp
    obtain ⟨hdom, _⟩ := (isCombSchrodingerSolution_iff _ _ _ _ _).mp hsol
    rw [inDeltaPrimeCombDomain_iff] at hdom
    rw [hasRightScatteringAsymptotics_iff] at hasymp
    have hdisj : ∀ i : ℕ, i < 2 → (i : ℝ) * 1 ∉ Set.Ioo (0 : ℝ) 1 := by
      intro i hi ⟨hi1, hi2⟩
      rw [mul_one] at hi1 hi2
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp at hi1 hi2
    obtain ⟨β0, β1, hβ⟩ := exists_planeWave_eqOn isOpen_Ioo isPreconnected_Ioo hk
      (fun x hx => hsol.eq_on_Ioo hdisj hx)
    have hL0 : ψ =ᶠ[nhdsWithin (0 : ℝ) (Set.Iio 0)] planeWave (Real.pi / 4) t_plus 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa [planeWave_apply] using hasymp.1 x hx
    have hR0 : ψ =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] planeWave (Real.pi / 4) β0 β1 := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
      exact hβ x hx
    have hint0 := hdom 0 (by norm_num)
    simp only [Nat.cast_zero, mul_one] at hint0
    obtain ⟨hβ0, hβ1⟩ :=
      (planeWave_interface_of_eventuallyEq hθ hk t_plus 0 β0 β1 hL0 hR0).mp hint0
    have hL1 : ψ =ᶠ[nhdsWithin (1 : ℝ) (Set.Iio 1)] planeWave (Real.pi / 4) β0 β1 := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      exact hβ x hx
    have hR1 : ψ =ᶠ[nhdsWithin (1 : ℝ) (Set.Ioi 1)] planeWave (Real.pi / 4) 1 r_plus := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_gt : (1 : ℝ) < x := Set.mem_Ioi.mp hx
      have hx' : (((2 : ℕ) : ℝ) - 1) * 1 < x := by
        push_cast
        linarith
      simpa [planeWave_apply] using hasymp.2 x hx'
    have hint1 := hdom 1 (by norm_num)
    simp only [Nat.cast_one, mul_one] at hint1
    obtain ⟨h1_eq, _⟩ :=
      (planeWave_interface_of_eventuallyEq hθ hk β0 β1 1 r_plus hL1 hR1).mp hint1
    have hm2_00 : combTransferMatrix 2 (Real.pi / 4) 2 0 0 * t_plus = 1 := by
      rw [hβ0, hβ1] at h1_eq
      simp only [combTransferMatrix_succ, combTransferMatrix_zero, Matrix.one_apply,
        ite_true, ite_false, one_ne_zero, Nat.cast_zero, Nat.cast_one,
        Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -h1_eq
    have htplus_eq : t_plus = star (transmissionAmp 2 (Real.pi / 4) 2) := by
      rw [transmissionAmp_def, invTransmissionAmp_def, h11_eq, star_inv₀, star_star]
      apply mul_left_cancel₀ h00_ne
      rw [hm2_00, mul_inv_cancel₀ h00_ne]
    refine ⟨htplus_eq, ?_⟩
    rw [htplus_eq]
    intro hreal
    have h11_real : star (combTransferMatrix 2 (Real.pi / 4) 2 1 1) =
        combTransferMatrix 2 (Real.pi / 4) 2 1 1 := by
      rw [transmissionAmp_def, invTransmissionAmp_def] at hreal
      have hreal' := congrArg Inv.inv hreal
      simpa only [star_inv₀, inv_inv] using hreal'
    rw [h11_val] at h11_real
    have him := congrArg Complex.im h11_real
    simp at him
    norm_num at him

end Papers.arxiv_2503_23837
