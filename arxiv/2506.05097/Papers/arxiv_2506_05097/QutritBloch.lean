module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Patra, Bihalan Bhattacharya, "A
   study on Heisenberg-Weyl linear maps", arXiv:2506.05097 (v1),
   https://arxiv.org/abs/2506.05097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05097.HWMapDiagonal
public import Papers.arxiv_2506_05097.Observables

/-!
# Qutrit Heisenberg-Weyl Linear Maps, Bloch Vectors, Unitality, and Complete Positivity

Formalizes the first half of the $d = 3$ case study in Section 4.2 (lines 1025–1071 of
`arXiv:2506.05097v1`):
* The nine qutrit Heisenberg-Weyl observables $Q_0, \dots, Q_8$ and linear maps
  $\tilde{\Lambda}(Y) = \sum_{i=0}^8 p_i Q_i Y Q_i$ (Eq. `\label{d=3}`).
* Exact Bloch scalar $R_{00} = \sum_{i=0}^8 p_i$ and 8-component Bloch vectors $t = s$
  (lines 1045–1050).
* **Corollary 4.2** (lines 1055–1060): necessary and sufficient conditions for unitality of
  $\tilde{\Lambda}$.
* **Proposition 4.6** (lines 1064–1070): complete-positivity characterization of unital
  $\tilde{\Lambda}$ and parameter-sum bound $p_1 + p_3 + p_4 + p_5 \le 1 / 2$.

## Main declarations

* `Papers.arxiv_2506_05097.qutritHWObservable`, `Papers.arxiv_2506_05097.qutritHWMap`,
  `Papers.arxiv_2506_05097.qutritBlochVec`: qutrit Heisenberg-Weyl observables, maps, and Bloch
  vector entries.
* `Papers.arxiv_2506_05097.blochScalar_qutritHWMap`,
  `Papers.arxiv_2506_05097.blochColVec_qutritHWMap`,
  `Papers.arxiv_2506_05097.blochRowVec_qutritHWMap`,
  `Papers.arxiv_2506_05097.isUnitalMap_qutritHWMap_iff`: Bloch formulas and Corollary 4.2.
* `Papers.arxiv_2506_05097.isCompletelyPositiveMap_qutritHWMap_iff`,
  `Papers.arxiv_2506_05097.isCompletelyPositiveMap_qutritHWMap_iff_of_unital`,
  `Papers.arxiv_2506_05097.isUnital_and_isCompletelyPositiveMap_qutritHWMap_iff`,
  `Papers.arxiv_2506_05097.qutritHWMap_sum_le_half_iff_p0_nonneg`: Proposition 4.6.

## Source correspondence

* `HW_observables.tex` (`arXiv:2506.05097v1`), Section 4.2
  (lines 1025–1071): Eq. `\label{d=3}`, Corollary 4.2, and Proposition 4.6.
-/

public section

namespace Papers.arxiv_2506_05097

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

/-! ### Qutrit Heisenberg-Weyl observables $Q_0, \dots, Q_8$ and maps $\tilde{\Lambda}$ -/

/-- The nine qutrit Heisenberg-Weyl observables $Q_0, \dots, Q_8$ in row-major order:
$Q_0 = Q_{0,0}$, $Q_1 = Q_{0,1}$, $Q_2 = Q_{0,2}$, $Q_3 = Q_{1,0}$, $Q_4 = Q_{1,1}$,
$Q_5 = Q_{1,2}$, $Q_6 = Q_{2,0}$, $Q_7 = Q_{2,1}$, $Q_8 = Q_{2,2}$ (Section 4.2, line 1026). -/
noncomputable def qutritHWObservable (χ : ℂ) (i : Fin 9) : Matrix (Fin 3) (Fin 3) ℂ :=
  hwObservable 3 χ (hwIndexEquiv 3 i).1.val (hwIndexEquiv 3 i).2.val

theorem qutritHWObservable_def (χ : ℂ) (i : Fin 9) :
    qutritHWObservable χ i =
      hwObservable 3 χ (hwIndexEquiv 3 i).1.val (hwIndexEquiv 3 i).2.val := by rfl

/-- Explicit identification of $Q_0, \dots, Q_8$ with $Q_{k,l}$ for $k, l \in \{0, 1, 2\}$
(line 1026). -/
theorem qutritHWObservable_table (χ : ℂ) :
    qutritHWObservable χ 0 = hwObservable 3 χ 0 0 ∧
      qutritHWObservable χ 1 = hwObservable 3 χ 0 1 ∧
      qutritHWObservable χ 2 = hwObservable 3 χ 0 2 ∧
      qutritHWObservable χ 3 = hwObservable 3 χ 1 0 ∧
      qutritHWObservable χ 4 = hwObservable 3 χ 1 1 ∧
      qutritHWObservable χ 5 = hwObservable 3 χ 1 2 ∧
      qutritHWObservable χ 6 = hwObservable 3 χ 2 0 ∧
      qutritHWObservable χ 7 = hwObservable 3 χ 2 1 ∧
      qutritHWObservable χ 8 = hwObservable 3 χ 2 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · change hwObservable 3 χ (hwIndexEquiv 3 ⟨_, _⟩).1.val (hwIndexEquiv 3 ⟨_, _⟩).2.val = _
      rw [hwIndexEquiv_apply]
      norm_num

/-- Qutrit Heisenberg-Weyl linear map $\tilde{\Lambda}(Y) = \sum_{i=0}^8 p_i Q_i Y Q_i$ on
$M_3(\mathbb{C})$ (Eq. `\label{d=3}`, line 1035). -/
noncomputable def qutritHWMap (χ : ℂ) (p : Fin 9 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun Y := ∑ i : Fin 9, (p i : ℂ) • (qutritHWObservable χ i * Y * qutritHWObservable χ i)
  map_add' Y₁ Y₂ := by simp only [mul_add, add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c Y := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

theorem qutritHWMap_def (χ : ℂ) (p : Fin 9 → ℝ) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    qutritHWMap χ p Y =
      ∑ i : Fin 9, (p i : ℂ) • (qutritHWObservable χ i * Y * qutritHWObservable χ i) := by rfl

@[simp]
theorem qutritHWMap_apply (χ : ℂ) (p : Fin 9 → ℝ) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    qutritHWMap χ p Y =
      ∑ i : Fin 9, (p i : ℂ) • (qutritHWObservable χ i * Y * qutritHWObservable χ i) := by rfl

/-- Identification of `qutritHWMap χ p` with `hwMap 3 χ` under `hwIndexEquiv 3`. -/
theorem qutritHWMap_eq_hwMap (χ : ℂ) (p : Fin 9 → ℝ) :
    qutritHWMap χ p = hwMap 3 χ (fun k l ↦ p ((hwIndexEquiv 3).symm (k, l))) := by
  ext1 Y
  rw [qutritHWMap_apply, hwMap_apply, ← Fintype.sum_prod_type']
  change (∑ i : Fin (3 ^ 2),
      (p i : ℂ) • (qutritHWObservable χ i * Y * qutritHWObservable χ i)) =
    ∑ kl : Fin 3 × Fin 3,
      (p ((hwIndexEquiv 3).symm kl) : ℂ) •
        (hwObservable 3 χ kl.1.val kl.2.val * Y * hwObservable 3 χ kl.1.val kl.2.val)
  rw [← (hwIndexEquiv 3).symm.sum_comp]
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  rw [qutritHWObservable_def, Equiv.apply_symm_apply]

theorem isStarPreservingMap_qutritHWMap (χ : ℂ) (p : Fin 9 → ℝ) :
    Matrix.IsStarPreservingMap (qutritHWMap χ p) := by
  rw [qutritHWMap_eq_hwMap]
  exact isStarPreservingMap_hwMap 3 χ _

/-- Equality of the top Bloch row vector $t$ and left Bloch column vector $s$ for $\tilde{\Lambda}$
(line 1049). -/
theorem blochRowVec_qutritHWMap_eq_blochColVec (B : HermitianONB 3) (χ : ℂ) (p : Fin 9 → ℝ) :
    blochRowVec B B (qutritHWMap χ p) = blochColVec B B (qutritHWMap χ p) := by
  rw [qutritHWMap_eq_hwMap]
  exact blochRowVec_hwMap_eq_blochColVec B χ _

theorem isTracePreservingMap_qutritHWMap_iff_isUnitalMap (χ : ℂ) (p : Fin 9 → ℝ) :
    Matrix.IsTracePreservingMap (qutritHWMap χ p) ↔ IsUnitalMap (qutritHWMap χ p) := by
  rw [qutritHWMap_eq_hwMap]
  exact isTracePreservingMap_hwMap_iff_isUnitalMap 3 χ _

/-- Formula $R_{00} = \sum_{i=0}^8 p_i$ for $\tilde{\Lambda}$ (Section 4.2, line 1046). -/
theorem blochScalar_qutritHWMap {χ : ℂ} (hχ : IsHWPhase χ) (p : Fin 9 → ℝ) :
    blochScalar (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ) (qutritHWMap χ p) =
      ∑ i : Fin 9, p i := by
  rw [qutritHWMap_eq_hwMap, blochScalar_hwMap 3 hχ, ← Fintype.sum_prod_type']
  exact (hwIndexEquiv 3).symm.sum_comp p

/-! ### Exact 8-component Bloch vector $t = s$ and Corollary 4.2 -/

private lemma displacementOp_three_two_mul (k l : ℤ) :
    displacementOp 3 (2 * k) (2 * l) = (-1 : ℂ) ^ (k * l) • displacementOp 3 (-k) (-l) := by
  have hk : (2 * k : ℤ) = -k + ((3 : ℕ) : ℤ) * k := by push_cast; ring
  have hl : (2 * l : ℤ) = -l + ((3 : ℕ) : ℤ) * l := by push_cast; ring
  have hP : (phaseUnitary 3 ^ (2 * k) : Matrix.unitaryGroup (Fin 3) ℂ) =
      phaseUnitary 3 ^ (-k) := by
    conv_lhs => rw [hk]
    rw [zpow_add, zpow_mul, zpow_natCast, phaseUnitary_pow_self 3, one_zpow, mul_one]
  have hS : (shiftUnitary 3 ^ (2 * l) : Matrix.unitaryGroup (Fin 3) ℂ) =
      shiftUnitary 3 ^ (-l) := by
    conv_lhs => rw [hl]
    rw [zpow_add, zpow_mul, zpow_natCast, shiftUnitary_pow_self 3, one_zpow, mul_one]
  rw [displacementOp_def, displacementOp_def, hP, hS, smul_smul]
  congr 1
  have hexp :
      -Real.pi * Complex.I * ((2 * k : ℤ) : ℂ) * ((2 * l : ℤ) : ℂ) / (3 : ℕ) =
        (-(k * l) : ℤ) * (Real.pi * Complex.I) +
          (-Real.pi * Complex.I * ((-k : ℤ) : ℂ) * ((-l : ℤ) : ℂ) / (3 : ℕ)) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  congr 1
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  rcases Int.even_or_odd (k * l) with ⟨q, hq⟩ | ⟨q, hq⟩
  · have h2q : k * l = 2 * q := by omega
    rw [h2q, neg_mul_eq_mul_neg, zpow_mul, zpow_mul]; norm_num
  · rw [hq, show -(2 * q + 1) = 2 * (-q - 1) + 1 by ring, zpow_add₀ hne, zpow_add₀ hne,
      zpow_mul, zpow_mul]; norm_num

private lemma isHWPhase_cube_add_star_cube {χ : ℂ} (hχ : IsHWPhase χ) :
    χ ^ 3 + star χ ^ 3 = (-1 / 2 : ℂ) := by
  rcases isHWPhase_iff.mp hχ with rfl | rfl <;>
    (apply Complex.ext <;> simp [pow_three] <;> norm_num)

private lemma hwObservable_three_sq {χ : ℂ} (hχ : IsHWPhase χ) (k l : ℤ) :
    hwObservable 3 χ k l ^ 2 =
      (-1 : ℂ) ^ (k * l) •
        ((χ ^ 2) • displacementOp 3 (-k) (-l) + (star χ ^ 2) • displacementOp 3 k l) + 1 := by
  rw [hwObservable_sq 3 hχ k l, displacementOp_three_two_mul k l]
  have hneg : displacementOp 3 (-(2 * k)) (-(2 * l)) =
      (-1 : ℂ) ^ (k * l) • displacementOp 3 k l := by
    have h := displacementOp_three_two_mul (-k) (-l)
    have hk : 2 * (-k) = -(2 * k) := by ring
    have hl : 2 * (-l) = -(2 * l) := by ring
    have hkl : (-k) * (-l) = k * l := by ring
    rw [hk, hl, hkl, neg_neg, neg_neg] at h
    exact h
  rw [hneg, smul_add, smul_comm ((-1 : ℂ) ^ (k * l)) (χ ^ 2),
    smul_comm ((-1 : ℂ) ^ (k * l)) (star χ ^ 2)]

private lemma trace_hwObservable_three_cube {χ : ℂ} (hχ : IsHWPhase χ) {k l : Fin 3}
    (hne : (k, l) ≠ (0, 0)) :
    (hwObservable 3 χ k.val l.val * (hwObservable 3 χ k.val l.val ^ 2)).trace =
      ((-3 / 2 : ℝ) * (-1 : ℝ) ^ (k.val * l.val) : ℂ) := by
  have hnot_dvd : ¬ ((3 : ℤ) ∣ (k.val : ℤ) ∧ (3 : ℤ) ∣ (l.val : ℤ)) := by
    rintro ⟨h1, h2⟩
    apply hne
    have hk := k.isLt; have hl := l.isLt
    ext <;> dsimp only <;> omega
  have hnot_2 : ¬ ((3 : ℤ) ∣ 2 * (k.val : ℤ) ∧ (3 : ℤ) ∣ 2 * (l.val : ℤ)) := by
    rintro ⟨h1, h2⟩
    apply hne
    have hk := k.isLt; have hl := l.isLt
    ext <;> dsimp only <;> omega
  have hnot_neg2 : ¬ ((3 : ℤ) ∣ -(2 * (k.val : ℤ)) ∧ (3 : ℤ) ∣ -(2 * (l.val : ℤ))) := by
    simpa [dvd_neg] using hnot_2
  rw [hwObservable_three_sq hχ, mul_add, mul_one, Matrix.trace_add,
    trace_hwObservable_of_not_dvd 3 χ hnot_dvd, add_zero, mul_smul_comm, Matrix.trace_smul]
  rw [hwObservable_eq_add_neg 3 χ k.val l.val]
  have hexp :
      (χ • displacementOp 3 k.val l.val + star χ • displacementOp 3 (-k.val) (-l.val)) *
        ((χ ^ 2) • displacementOp 3 (-k.val) (-l.val) +
          (star χ ^ 2) • displacementOp 3 k.val l.val) =
        (χ ^ 3) • (displacementOp 3 k.val l.val * displacementOp 3 (-k.val) (-l.val)) +
          (star χ ^ 3) • (displacementOp 3 (-k.val) (-l.val) * displacementOp 3 k.val l.val) +
          (χ * star χ ^ 2) • (displacementOp 3 k.val l.val * displacementOp 3 k.val l.val) +
          (star χ * χ ^ 2) •
            (displacementOp 3 (-k.val) (-l.val) * displacementOp 3 (-k.val) (-l.val)) := by
    simp only [add_mul, mul_add, smul_mul_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hDsq : displacementOp 3 k.val l.val * displacementOp 3 k.val l.val =
      displacementOp 3 (2 * (k.val : ℤ)) (2 * (l.val : ℤ)) := by
    simpa [sq] using displacementOp_pow 3 k.val l.val 2
  have hDneg_sq : displacementOp 3 (-k.val) (-l.val) * displacementOp 3 (-k.val) (-l.val) =
      displacementOp 3 (-(2 * (k.val : ℤ))) (-(2 * (l.val : ℤ))) := by
    have h := displacementOp_pow 3 (-k.val) (-l.val) 2
    rw [sq] at h
    convert h using 2 <;> push_cast <;> ring
  rw [hexp, displacementOp_mul_neg_self, displacementOp_neg_mul_self, hDsq, hDneg_sq,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, trace_displacementOp_of_not_dvd 3 hnot_2,
    trace_displacementOp_of_not_dvd 3 hnot_neg2]
  simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_zero, add_zero]
  have h3 : χ ^ 3 * 3 + star χ ^ 3 * 3 = (-3 / 2 : ℂ) := by
    calc
      χ ^ 3 * 3 + star χ ^ 3 * 3 = (χ ^ 3 + star χ ^ 3) * 3 := by ring
      _ = (-3 / 2 : ℂ) := by rw [isHWPhase_cube_add_star_cube hχ]; ring
  rw [h3, ← Nat.cast_mul, zpow_natCast]
  push_cast
  ring

private lemma trace_hwObservable_three_mul_sq_zero {χ : ℂ} (hχ : IsHWPhase χ) {m n k l : Fin 3}
    (hmn : (m, n) ≠ (0, 0)) (hne : (m, n) ≠ (k, l))
    (hsum : ¬ ((m.val + k.val) % 3 = 0 ∧ (n.val + l.val) % 3 = 0)) :
    (hwObservable 3 χ m.val n.val * (hwObservable 3 χ k.val l.val ^ 2)).trace = 0 := by
  have hnot_mn : ¬ ((3 : ℤ) ∣ (m.val : ℤ) ∧ (3 : ℤ) ∣ (n.val : ℤ)) := by
    rintro ⟨h1, h2⟩; apply hmn; have := m.isLt; have := n.isLt
    ext <;> dsimp only <;> omega
  have hnot_sub : ¬ ((3 : ℤ) ∣ (m.val : ℤ) + -(k.val : ℤ) ∧
      (3 : ℤ) ∣ (n.val : ℤ) + -(l.val : ℤ)) := by
    rintro ⟨h1, h2⟩; apply hne
    have := m.isLt; have := n.isLt; have := k.isLt; have := l.isLt
    ext <;> dsimp only <;> omega
  have hnot_sub' : ¬ ((3 : ℤ) ∣ -(m.val : ℤ) + (k.val : ℤ) ∧
      (3 : ℤ) ∣ -(n.val : ℤ) + (l.val : ℤ)) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact hnot_sub ⟨⟨-a, by linarith⟩, ⟨-b, by linarith⟩⟩
  have hnot_add : ¬ ((3 : ℤ) ∣ (m.val : ℤ) + (k.val : ℤ) ∧
      (3 : ℤ) ∣ (n.val : ℤ) + (l.val : ℤ)) := by
    rintro ⟨h1, h2⟩; apply hsum
    have := m.isLt; have := n.isLt; have := k.isLt; have := l.isLt
    omega
  have hnot_add' : ¬ ((3 : ℤ) ∣ -(m.val : ℤ) + -(k.val : ℤ) ∧
      (3 : ℤ) ∣ -(n.val : ℤ) + -(l.val : ℤ)) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact hnot_add ⟨⟨-a, by linarith⟩, ⟨-b, by linarith⟩⟩
  rw [hwObservable_three_sq hχ, mul_add, mul_one, Matrix.trace_add,
    trace_hwObservable_of_not_dvd 3 χ hnot_mn, add_zero, mul_smul_comm, Matrix.trace_smul,
    hwObservable_eq_add_neg 3 χ m.val n.val]
  simp only [add_mul, mul_add, smul_mul_smul, displacementOp_mul, smul_smul, Matrix.trace_add,
    Matrix.trace_smul, trace_displacementOp_of_not_dvd 3 hnot_sub,
    trace_displacementOp_of_not_dvd 3 hnot_sub', trace_displacementOp_of_not_dvd 3 hnot_add,
    trace_displacementOp_of_not_dvd 3 hnot_add', smul_zero, add_zero]

private lemma trace_qutritHWObservable_mul_sq {χ : ℂ} (hχ : IsHWPhase χ)
    (β : TracelessIdx 3) (i : Fin 9) :
    (qutritHWObservable χ β.1 * (qutritHWObservable χ i ^ 2)).trace =
      let mn := hwIndexEquiv 3 β.1
      let kl := hwIndexEquiv 3 i
      if mn = kl then
        ((-3 / 2 : ℝ) * (-1 : ℝ) ^ (mn.1.val * mn.2.val) : ℂ)
      else if (mn.1.val + kl.1.val) % 3 = 0 ∧ (mn.2.val + kl.2.val) % 3 = 0 then
        ((3 / 2 : ℝ) * (-1 : ℝ) ^ (mn.1.val * mn.2.val) : ℂ)
      else 0 := by
  dsimp only
  set mn := hwIndexEquiv 3 β.1
  set kl := hwIndexEquiv 3 i
  have hmn : mn ≠ (0, 0) := by
    intro h0
    apply β.2
    have hinj := (hwIndexEquiv 3).injective (h0.trans (hwIndexEquiv_zero 3).symm)
    exact congrArg Fin.val hinj
  rw [qutritHWObservable_def, qutritHWObservable_def]
  change (hwObservable 3 χ mn.1.val mn.2.val * (hwObservable 3 χ kl.1.val kl.2.val ^ 2)).trace = _
  by_cases heq : mn = kl
  · simp only [heq, ↓reduceIte]
    rw [← heq]
    exact trace_hwObservable_three_cube hχ hmn
  · simp only [heq, ↓reduceIte]
    by_cases hsum : (mn.1.val + kl.1.val) % 3 = 0 ∧ (mn.2.val + kl.2.val) % 3 = 0
    · simp only [hsum, and_self, ↓reduceIte]
      have hcongr : hwObservable 3 χ kl.1.val kl.2.val ^ 2 =
          hwObservable 3 χ (-mn.1.val) (-mn.2.val) ^ 2 := by
        rcases Nat.dvd_of_mod_eq_zero hsum.1 with ⟨a, ha⟩
        rcases Nat.dvd_of_mod_eq_zero hsum.2 with ⟨b, hb⟩
        exact hwObservable_sq_congr 3 χ ⟨a, by omega⟩ ⟨b, by omega⟩
      have hnot_mn : ¬ ((3 : ℤ) ∣ (mn.1.val : ℤ) ∧ (3 : ℤ) ∣ (mn.2.val : ℤ)) := by
        rintro ⟨h1, h2⟩; apply hmn; have := mn.1.isLt; have := mn.2.isLt
        ext <;> dsimp only <;> omega
      have hpair : hwObservable 3 χ mn.1.val mn.2.val ^ 2 +
          hwObservable 3 χ kl.1.val kl.2.val ^ 2 = (2 : ℂ) • 1 := by
        rw [hcongr]
        exact hwObservable_sq_add_neg_sq 3 hχ mn.1.val mn.2.val
      have hcube :
          (hwObservable 3 χ mn.1.val mn.2.val * (hwObservable 3 χ mn.1.val mn.2.val ^ 2)).trace =
            ((-3 / 2 : ℝ) * (-1 : ℝ) ^ (mn.1.val * mn.2.val) : ℂ) :=
        trace_hwObservable_three_cube hχ hmn
      have hmul := congrArg (fun M ↦ (hwObservable 3 χ mn.1.val mn.2.val * M).trace) hpair
      rw [mul_add, Matrix.trace_add, mul_smul_comm, mul_one, Matrix.trace_smul,
        trace_hwObservable_of_not_dvd 3 χ hnot_mn, smul_zero, hcube] at hmul
      calc
        (hwObservable 3 χ mn.1.val mn.2.val * (hwObservable 3 χ kl.1.val kl.2.val ^ 2)).trace =
            -((-3 / 2 : ℝ) * (-1 : ℝ) ^ (mn.1.val * mn.2.val) : ℂ) :=
          eq_neg_of_add_eq_zero_right hmul
        _ = ((3 / 2 : ℝ) * (-1 : ℝ) ^ (mn.1.val * mn.2.val) : ℂ) := by push_cast; ring
    · simp only [hsum, ↓reduceIte]
      exact trace_hwObservable_three_mul_sq_zero hχ hmn heq hsum

/-- Explicit 8-component Bloch vector formula of line 1049 for $\tilde{\Lambda}$:
`((p 2 - p 1)/2, (p 1 - p 2)/2, (p 6 - p 3)/2, (p 4 - p 8)/2, (p 7 - p 5)/2, (p 3 - p 6)/2,
(p 5 - p 7)/2, (p 4 - p 8)/2)` indexed by `β : TracelessIdx 3`. -/
noncomputable def qutritBlochVec (p : Fin 9 → ℝ) (β : TracelessIdx 3) : ℝ :=
  match β.1.val with
  | 1 => (p 2 - p 1) / 2
  | 2 => (p 1 - p 2) / 2
  | 3 => (p 6 - p 3) / 2
  | 4 => (p 4 - p 8) / 2
  | 5 => (p 7 - p 5) / 2
  | 6 => (p 3 - p 6) / 2
  | 7 => (p 5 - p 7) / 2
  | _ => (p 4 - p 8) / 2

private lemma sum_fin_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- Exact formula for the left Bloch column vector $s$ of $\tilde{\Lambda}$ (Section 4.2,
line 1049). -/
theorem blochColVec_qutritHWMap {χ : ℂ} (hχ : IsHWPhase χ) (p : Fin 9 → ℝ)
    (β : TracelessIdx 3) :
    (blochColVec (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ) (qutritHWMap χ p)).ofLp β =
      qutritBlochVec p β := by
  let B := hwHermitianONB 3 hχ
  rw [blochColVec_apply, blochMatrix_apply, B.zero_eq]
  have hBβ : B.elem β.1 = ((1 / Real.sqrt 3 : ℝ) : ℂ) • qutritHWObservable χ β.1 := by
    dsimp only [B, qutritHWObservable]
    simp
  rw [hBβ, map_smul, qutritHWMap_apply, smul_mul_smul, Matrix.trace_smul, Finset.mul_sum,
    Matrix.trace_sum]
  have hsc : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt (3 : ℕ) : ℝ) : ℂ) =
      ((1 / 3 : ℝ) : ℂ) := by
    have hr : (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt (3 : ℕ) : ℝ) = 1 / 3 := by
      rw [Nat.cast_ofNat, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    simpa using congrArg Complex.ofReal hr
  have hterm : ∀ i : Fin 9,
      (qutritHWObservable χ β.1 *
          ((p i : ℂ) • (qutritHWObservable χ i * 1 * qutritHWObservable χ i))).trace =
        (p i : ℂ) * (qutritHWObservable χ β.1 * (qutritHWObservable χ i ^ 2)).trace := by
    intro i
    rw [mul_one, ← sq, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  simp_rw [hterm, trace_qutritHWObservable_mul_sq hχ β]
  rw [hsc, smul_eq_mul]
  rcases β with ⟨⟨b, hb⟩, hb0⟩
  interval_cases b
  · exact absurd rfl hb0
  all_goals
    rw [sum_fin_nine]
    simp only [qutritBlochVec]
    change (((1 / 3 : ℝ) : ℂ) * _).re = _
    simp only [hwIndexEquiv_apply, Prod.mk.injEq, Fin.ext_iff]
    norm_num
    ring

/-- Exact formula for the top Bloch row vector $t$ of $\tilde{\Lambda}$ (Section 4.2, line 1049). -/
theorem blochRowVec_qutritHWMap {χ : ℂ} (hχ : IsHWPhase χ) (p : Fin 9 → ℝ)
    (α : TracelessIdx 3) :
    (blochRowVec (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ) (qutritHWMap χ p)).ofLp α =
      qutritBlochVec p α := by
  rw [blochRowVec_qutritHWMap_eq_blochColVec, blochColVec_qutritHWMap]

/-- **Corollary 4.2** (Section 4.2, lines 1055–1060 of `arXiv:2506.05097v1`): the qutrit
Heisenberg-Weyl linear map $\tilde{\Lambda}$ is unital if and only if
$p_1 = p_2$, $p_3 = p_6$, $p_4 = p_8$, $p_5 = p_7$, and
$p_0 = 1 - 2(p_1 + p_3 + p_4 + p_5)$. -/
theorem isUnitalMap_qutritHWMap_iff {χ : ℂ} (hχ : IsHWPhase χ) (p : Fin 9 → ℝ) :
    IsUnitalMap (qutritHWMap χ p) ↔
      p 1 = p 2 ∧ p 3 = p 6 ∧ p 4 = p 8 ∧ p 5 = p 7 ∧
        p 0 = 1 - 2 * (p 1 + p 3 + p 4 + p 5) := by
  let B := hwHermitianONB 3 hχ
  rw [isUnitalMap_iff_bloch B B (isStarPreservingMap_qutritHWMap χ p),
    blochScalar_qutritHWMap hχ p]
  have hsq1 : Real.sqrt ((3 : ℕ) / (3 : ℕ)) = 1 := by norm_num
  rw [hsq1]
  constructor
  · rintro ⟨hcol, hsum⟩
    have hvec : ∀ β : TracelessIdx 3, qutritBlochVec p β = 0 := fun β ↦ by
      have h0 := congrArg (fun v ↦ v.ofLp β) hcol
      rwa [PiLp.zero_apply, blochColVec_qutritHWMap hχ p β] at h0
    have h12 : (p 2 - p 1) / 2 = 0 := by simpa [qutritBlochVec] using hvec ⟨1, by decide⟩
    have h36 : (p 6 - p 3) / 2 = 0 := by simpa [qutritBlochVec] using hvec ⟨3, by decide⟩
    have h48 : (p 4 - p 8) / 2 = 0 := by simpa [qutritBlochVec] using hvec ⟨4, by decide⟩
    have h57 : (p 7 - p 5) / 2 = 0 := by simpa [qutritBlochVec] using hvec ⟨5, by decide⟩
    rw [sum_fin_nine] at hsum
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hp12, hp36, hp48, hp57, hp0⟩
    refine ⟨?_, ?_⟩
    · ext β
      rw [PiLp.zero_apply, blochColVec_qutritHWMap hχ p β]
      rcases β with ⟨⟨b, hb⟩, hb0⟩
      interval_cases b
      · exact absurd rfl hb0
      all_goals simp only [qutritBlochVec]; linarith
    · rw [sum_fin_nine]
      linarith

/-! ### Proposition 4.6: Unital complete positivity of $\tilde{\Lambda}$ -/

/-- Complete positivity of $\tilde{\Lambda}$ is equivalent to $p_i \ge 0$ for all
$i \in \{0, \dots, 8\}$. -/
theorem isCompletelyPositiveMap_qutritHWMap_iff {χ : ℂ} (hχ : IsHWPhase χ) (p : Fin 9 → ℝ) :
    Matrix.IsCompletelyPositiveMap (qutritHWMap χ p) ↔ ∀ i : Fin 9, 0 ≤ p i := by
  rw [qutritHWMap_eq_hwMap, isCompletelyPositiveMap_hwMap_iff 3 hχ]
  constructor
  · intro h i
    simpa using h (hwIndexEquiv 3 i).1 (hwIndexEquiv 3 i).2
  · intro h k l
    exact h ((hwIndexEquiv 3).symm (k, l))

/-- **Proposition 4.6** (under the standing unitality reduction of line 1062, lines 1064–1070 of
`arXiv:2506.05097v1`): a unital qutrit Heisenberg-Weyl linear map $\tilde{\Lambda}$ is completely
positive if and only if $p_0 \ge 0$, $p_1 \ge 0$, $p_3 \ge 0$, $p_4 \ge 0$, and $p_5 \ge 0$. -/
theorem isCompletelyPositiveMap_qutritHWMap_iff_of_unital {χ : ℂ} (hχ : IsHWPhase χ)
    {p : Fin 9 → ℝ} (hunital : IsUnitalMap (qutritHWMap χ p)) :
    Matrix.IsCompletelyPositiveMap (qutritHWMap χ p) ↔
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 3 ∧ 0 ≤ p 4 ∧ 0 ≤ p 5 := by
  rcases (isUnitalMap_qutritHWMap_iff hχ p).mp hunital with ⟨hp12, hp36, hp48, hp57, _⟩
  rw [isCompletelyPositiveMap_qutritHWMap_iff hχ p]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 3, h 4, h 5⟩
  · rintro ⟨h0, h1, h3, h4, h5⟩ ⟨i, hi⟩
    interval_cases i
    · exact h0
    · exact h1
    · change 0 ≤ p 2; linarith
    · exact h3
    · exact h4
    · exact h5
    · change 0 ≤ p 6; linarith
    · change 0 ≤ p 7; linarith
    · change 0 ≤ p 8; linarith

/-- Joint unitality and complete-positivity characterization of $\tilde{\Lambda}$ for arbitrary
9-parameter weights $p : \mathrm{Fin}\,9 \to \mathbb{R}$. -/
theorem isUnital_and_isCompletelyPositiveMap_qutritHWMap_iff {χ : ℂ} (hχ : IsHWPhase χ)
    (p : Fin 9 → ℝ) :
    IsUnitalMap (qutritHWMap χ p) ∧ Matrix.IsCompletelyPositiveMap (qutritHWMap χ p) ↔
      (p 1 = p 2 ∧ p 3 = p 6 ∧ p 4 = p 8 ∧ p 5 = p 7 ∧
        p 0 = 1 - 2 * (p 1 + p 3 + p 4 + p 5)) ∧
      (0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 3 ∧ 0 ≤ p 4 ∧ 0 ≤ p 5) := by
  constructor
  · rintro ⟨hunital, hcp⟩
    exact ⟨(isUnitalMap_qutritHWMap_iff hχ p).mp hunital,
      (isCompletelyPositiveMap_qutritHWMap_iff_of_unital hχ hunital).mp hcp⟩
  · rintro ⟨hu, hnonneg⟩
    have hunital : IsUnitalMap (qutritHWMap χ p) := (isUnitalMap_qutritHWMap_iff hχ p).mpr hu
    exact ⟨hunital, (isCompletelyPositiveMap_qutritHWMap_iff_of_unital hχ hunital).mpr hnonneg⟩

/-- Second clause of Proposition 4.6 (line 1069): for unital $\tilde{\Lambda}$,
$p_0 \ge 0 \iff p_1 + p_3 + p_4 + p_5 \le 1 / 2$. -/
theorem qutritHWMap_sum_le_half_iff_p0_nonneg {χ : ℂ} (hχ : IsHWPhase χ) {p : Fin 9 → ℝ}
    (hunital : IsUnitalMap (qutritHWMap χ p)) :
    0 ≤ p 0 ↔ p 1 + p 3 + p 4 + p 5 ≤ 1 / 2 := by
  rcases (isUnitalMap_qutritHWMap_iff hχ p).mp hunital with ⟨_, _, _, _, hp0⟩
  constructor <;> intro h <;> linarith

end Papers.arxiv_2506_05097
