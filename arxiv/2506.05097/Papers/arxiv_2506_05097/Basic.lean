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

public import Papers.arxiv_2506_05097.Defs

/-!
# Heisenberg-Weyl Observables, Orthogonality, and Linear Map Foundations

Defines the Heisenberg-Weyl observables $Q_{k,l} = \chi D_{k,l} + \overline{\chi} D_{k,l}^\dagger$,
proves their Hermiticity, tracelessness, modular periodicity, and Hilbert-Schmidt orthogonality,
defines Weyl channels, Heisenberg-Weyl maps, and symmetric paired Heisenberg-Weyl maps, and proves
the eigenvalue equation for $\tilde{\Phi}_{k,l}$ on the Heisenberg-Weyl observable basis.

## Main declarations

* `Papers.arxiv_2506_05097.IsHWPhase`, `Papers.arxiv_2506_05097.hwObservable`:
  Heisenberg-Weyl observables $Q_{k,l} = \chi D_{k,l} + \overline{\chi} D_{k,l}^\dagger$ with
  $\chi = (1 \pm i)/2$.
* `Papers.arxiv_2506_05097.isHWPhase_iff_add_star_and_mul_star`,
  `Papers.arxiv_2506_05097.isHWPhase_of_ortho`: algebraic characterization of $\chi$ and its
  derivation from the orthogonality conditions $Q_{0,0} = I$ and
  $\mathrm{Tr}(Q_{0,1}^\dagger Q_{0,1}) = d$ for $d \ge 3$.
* `Papers.arxiv_2506_05097.trace_conjTranspose_hwObservable_mul`,
  `Papers.arxiv_2506_05097.hwObservable_ne_zero`: Hilbert-Schmidt orthogonality
  $\mathrm{Tr}(Q_{k,l}^\dagger Q_{m,n}) = d \delta_{(k,l),(m,n)}$ and nonvanishing $Q_{k,l} \neq 0$.
* `Papers.arxiv_2506_05097.weylChannel`, `Papers.arxiv_2506_05097.isQuantumChannel_weylChannel`:
  Weyl channels and proof that they are quantum channels.
* `Papers.arxiv_2506_05097.hwMap`, `Papers.arxiv_2506_05097.pairedHWMap`:
  Heisenberg-Weyl linear maps $\Lambda$ and paired maps $\tilde{\Phi}_{k,l}$.
* `Papers.arxiv_2506_05097.pairedHWMap_hwObservable`: eigenvalue equation
  $\tilde{\Phi}_{k,l}(Q_{m,n}) = 2 \cos(2\pi (k n - l m) / d) Q_{m,n}$.

## Source correspondence

* `HW_observables.tex` (`arXiv:2506.05097v1`), Section 2
  (lines 130–136), Section 3 (Definition 3.1, lines 208–220), and Section 4 (Eqs.
  `\label{H.W. map}`, `\label{H.W.1}`, `\label{eigen}`, and Proposition `\label{prop 7}`,
  lines 945–976).
-/

public section

namespace Papers.arxiv_2506_05097

open scoped Matrix ComplexOrder

/-! ### Heisenberg-Weyl observables (Section 3, Definition 3.1) -/

/-- The two admissible phase constants $\chi = (1 \pm i)/2$ defining Heisenberg-Weyl
observables (Definition 3.1). -/
def IsHWPhase (χ : ℂ) : Prop :=
  χ = (1 + Complex.I) / 2 ∨ χ = (1 - Complex.I) / 2

theorem isHWPhase_def (χ : ℂ) :
    IsHWPhase χ = (χ = (1 + Complex.I) / 2 ∨ χ = (1 - Complex.I) / 2) := by rfl

@[simp]
theorem isHWPhase_iff {χ : ℂ} :
    IsHWPhase χ ↔ χ = (1 + Complex.I) / 2 ∨ χ = (1 - Complex.I) / 2 := by rfl

/-- Canonical choice $\chi_+ = (1 + i)/2$ satisfying `IsHWPhase`. -/
noncomputable def hwPhasePlus : ℂ := (1 + Complex.I) / 2

/-- Canonical choice $\chi_- = (1 - i)/2$ satisfying `IsHWPhase`. -/
noncomputable def hwPhaseMinus : ℂ := (1 - Complex.I) / 2

theorem isHWPhase_hwPhasePlus : IsHWPhase hwPhasePlus := Or.inl rfl

theorem isHWPhase_hwPhaseMinus : IsHWPhase hwPhaseMinus := Or.inr rfl

theorem IsHWPhase.add_star {χ : ℂ} (hχ : IsHWPhase χ) : χ + star χ = 1 := by
  rcases hχ with rfl | rfl <;>
  · apply Complex.ext <;> simp <;> norm_num

theorem IsHWPhase.mul_star {χ : ℂ} (hχ : IsHWPhase χ) : χ * star χ = (1 / 2 : ℂ) := by
  rcases hχ with rfl | rfl <;>
  · apply Complex.ext <;> simp <;> norm_num

theorem IsHWPhase.star_mul {χ : ℂ} (hχ : IsHWPhase χ) : star χ * χ = (1 / 2 : ℂ) := by
  rw [mul_comm, hχ.mul_star]

theorem IsHWPhase.sq_add_star_sq {χ : ℂ} (hχ : IsHWPhase χ) : χ ^ 2 + star χ ^ 2 = 0 := by
  rcases hχ with rfl | rfl <;>
  · apply Complex.ext <;> simp [sq] <;> norm_num

theorem IsHWPhase.cube_add_mul_star_sq {χ : ℂ} (hχ : IsHWPhase χ) :
    χ ^ 3 + χ * star χ ^ 2 = 0 := by
  calc
    χ ^ 3 + χ * star χ ^ 2 = χ * (χ ^ 2 + star χ ^ 2) := by ring
    _ = 0 := by rw [hχ.sq_add_star_sq, mul_zero]

theorem IsHWPhase.star_cube_add_sq_mul_star {χ : ℂ} (hχ : IsHWPhase χ) :
    star χ ^ 3 + χ ^ 2 * star χ = 0 := by
  calc
    star χ ^ 3 + χ ^ 2 * star χ = star χ * (χ ^ 2 + star χ ^ 2) := by ring
    _ = 0 := by rw [hχ.sq_add_star_sq, mul_zero]

/-- Characterization of the admissible Heisenberg-Weyl phases: $\chi = (1 \pm i)/2$ if and only if
$\chi + \overline{\chi} = 1$ and $\chi \overline{\chi} = 1/2$. -/
theorem isHWPhase_iff_add_star_and_mul_star {χ : ℂ} :
    IsHWPhase χ ↔ χ + star χ = 1 ∧ χ * star χ = (1 / 2 : ℂ) := by
  constructor
  · intro hχ
    exact ⟨hχ.add_star, hχ.mul_star⟩
  · rintro ⟨hadd, hmul⟩
    have hre : χ.re = 1 / 2 := by
      have h := congrArg Complex.re hadd
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.one_re] at h
      linarith
    have him_sq : χ.im ^ 2 = 1 / 4 := by
      have h := congrArg Complex.re hmul
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.div_ofNat_re, Complex.one_re] at h
      nlinarith
    have him : χ.im = 1 / 2 ∨ χ.im = -(1 / 2) := by
      have hfac : (χ.im - 1 / 2) * (χ.im + 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases him with him | him
    · left
      apply Complex.ext <;> simp [hre, him]
    · right
      apply Complex.ext <;> simp [hre, him]; norm_num

/-- Heisenberg-Weyl observable $Q_{k,l} = \chi D_{k,l} + \overline{\chi} D_{k,l}^\dagger$
acting on $\mathbb{C}^d$ (Definition 3.1 of `arXiv:2506.05097v1`). -/
noncomputable def hwObservable (d : ℕ) [NeZero d] (χ : ℂ) (k l : ℤ) :
    Matrix (Fin d) (Fin d) ℂ :=
  χ • displacementOp d k l + star χ • (displacementOp d k l)ᴴ

theorem hwObservable_def (d : ℕ) [NeZero d] (χ : ℂ) (k l : ℤ) :
    hwObservable d χ k l = χ • displacementOp d k l + star χ • (displacementOp d k l)ᴴ := by rfl

theorem hwObservable_eq_add_neg (d : ℕ) [NeZero d] (χ : ℂ) (k l : ℤ) :
    hwObservable d χ k l = χ • displacementOp d k l + star χ • displacementOp d (-k) (-l) := by
  rw [hwObservable_def, conjTranspose_displacementOp]

/-- Every Heisenberg-Weyl observable $Q_{k,l}$ is Hermitian ($Q_{k,l}^\dagger = Q_{k,l}$). -/
theorem isHermitian_hwObservable (d : ℕ) [NeZero d] (χ : ℂ) (k l : ℤ) :
    (hwObservable d χ k l).IsHermitian := by
  rw [Matrix.IsHermitian, hwObservable_def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, star_star, add_comm]

@[simp]
theorem conjTranspose_hwObservable (d : ℕ) [NeZero d] (χ : ℂ) (k l : ℤ) :
    (hwObservable d χ k l)ᴴ = hwObservable d χ k l :=
  isHermitian_hwObservable d χ k l

theorem hwObservable_zero_zero (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ) :
    hwObservable d χ 0 0 = 1 := by
  rw [hwObservable_def, displacementOp_zero_zero, Matrix.conjTranspose_one, ← add_smul,
    hχ.add_star, one_smul]

/-- Every non-identity Heisenberg-Weyl observable ($d \nmid k$ or $d \nmid l$) is traceless. -/
theorem trace_hwObservable_of_not_dvd (d : ℕ) [NeZero d] (χ : ℂ) {k l : ℤ}
    (h : ¬ ((d : ℤ) ∣ k ∧ (d : ℤ) ∣ l)) :
    (hwObservable d χ k l).trace = 0 := by
  have hneg : ¬ ((d : ℤ) ∣ -k ∧ (d : ℤ) ∣ -l) := by
    simpa [dvd_neg] using h
  rw [hwObservable_eq_add_neg, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_displacementOp_of_not_dvd d h, trace_displacementOp_of_not_dvd d hneg]
  simp

private lemma neg_one_zpow_eq_one_or_neg_one (m : ℤ) :
    (-1 : ℤ) ^ m.natAbs = 1 ∨ (-1 : ℤ) ^ m.natAbs = -1 := by
  rcases Nat.even_or_odd m.natAbs with hev | hodd
  · exact Or.inl (Even.neg_one_pow hev)
  · exact Or.inr (Odd.neg_one_pow hodd)

private lemma complex_neg_one_zpow_eq_natAbs (m : ℤ) :
    (-1 : ℂ) ^ (-m) = ((-1 : ℤ) ^ m.natAbs : ℤ) := by
  let a : ℕ := m.natAbs
  have ha : m.natAbs = a := rfl
  rcases Int.natAbs_eq m with hm | hm
  · rw [ha] at hm ⊢
    rw [hm, zpow_neg, zpow_natCast]
    rcases neg_one_zpow_eq_one_or_neg_one m with h1 | h1
    · rw [ha] at h1
      have hc : (-1 : ℂ) ^ a = 1 := by exact_mod_cast h1
      rw [hc, h1]; simp
    · rw [ha] at h1
      have hc : (-1 : ℂ) ^ a = -1 := by exact_mod_cast h1
      rw [hc, h1]; norm_num
  · have hneg : -m = (a : ℤ) := by omega
    rw [ha, hneg, zpow_natCast]
    push_cast; rfl

/-- Periodicity of displacement operators modulo $d$: shifting indices by multiples of $d$
changes $D_{k,l}$ at most by a sign $(-1)^m$. -/
theorem displacementOp_congr_sign (d : ℕ) [NeZero d] {k₁ l₁ k₂ l₂ : ℤ}
    (hk : (d : ℤ) ∣ k₁ - k₂) (hl : (d : ℤ) ∣ l₁ - l₂) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      displacementOp d k₁ l₁ = (ε : ℂ) • displacementOp d k₂ l₂ := by
  rcases hk with ⟨a, ha⟩
  rcases hl with ⟨b, hb⟩
  have hk₁ : k₁ = k₂ + (d : ℤ) * a := by linarith
  have hl₁ : l₁ = l₂ + (d : ℤ) * b := by linarith
  subst hk₁ hl₁
  let m : ℤ := a * l₂ + b * k₂ + (d : ℤ) * a * b
  refine ⟨(-1 : ℤ) ^ m.natAbs, neg_one_zpow_eq_one_or_neg_one m, ?_⟩
  have hP : (phaseUnitary d ^ (k₂ + (d : ℤ) * a) : Matrix.unitaryGroup (Fin d) ℂ) =
      phaseUnitary d ^ k₂ := by
    rw [zpow_add, zpow_mul, zpow_natCast, phaseUnitary_pow_self, one_zpow, mul_one]
  have hS : (shiftUnitary d ^ (l₂ + (d : ℤ) * b) : Matrix.unitaryGroup (Fin d) ℂ) =
      shiftUnitary d ^ l₂ := by
    rw [zpow_add, zpow_mul, zpow_natCast, shiftUnitary_pow_self, one_zpow, mul_one]
  rw [displacementOp_def, displacementOp_def, hP, hS, smul_smul]
  congr 1
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hexp :
      -Real.pi * Complex.I * (k₂ + (d : ℤ) * a : ℤ) * (l₂ + (d : ℤ) * b : ℤ) / d =
        (-m : ℤ) * (Real.pi * Complex.I) + (-Real.pi * Complex.I * k₂ * l₂ / d) := by
    simp only [m]
    push_cast
    field_simp [hd]
    ring
  rw [hexp, Complex.exp_add]
  congr 1
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I, complex_neg_one_zpow_eq_natAbs]

/-- Periodicity of Heisenberg-Weyl observables modulo $d$: congruent indices give equal or
opposite observables, hence identical squares and conjugation actions. -/
theorem hwObservable_congr_sign (d : ℕ) [NeZero d] (χ : ℂ) {k₁ l₁ k₂ l₂ : ℤ}
    (hk : (d : ℤ) ∣ k₁ - k₂) (hl : (d : ℤ) ∣ l₁ - l₂) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      hwObservable d χ k₁ l₁ = (ε : ℂ) • hwObservable d χ k₂ l₂ := by
  rcases displacementOp_congr_sign d hk hl with ⟨ε, hε, hD⟩
  refine ⟨ε, hε, ?_⟩
  rw [hwObservable_def, hwObservable_def, hD, Matrix.conjTranspose_smul]
  rcases hε with rfl | rfl <;> simp

theorem hwObservable_sq_congr (d : ℕ) [NeZero d] (χ : ℂ) {k₁ l₁ k₂ l₂ : ℤ}
    (hk : (d : ℤ) ∣ k₁ - k₂) (hl : (d : ℤ) ∣ l₁ - l₂) :
    hwObservable d χ k₁ l₁ ^ 2 = hwObservable d χ k₂ l₂ ^ 2 := by
  rcases hwObservable_congr_sign d χ hk hl with ⟨ε, hε, hQ⟩
  rcases hε with rfl | rfl <;> simp [hQ, sq]

theorem hwObservable_sandwich_congr (d : ℕ) [NeZero d] (χ : ℂ) {k₁ l₁ k₂ l₂ : ℤ}
    (hk : (d : ℤ) ∣ k₁ - k₂) (hl : (d : ℤ) ∣ l₁ - l₂) (Y : Matrix (Fin d) (Fin d) ℂ) :
    hwObservable d χ k₁ l₁ * Y * hwObservable d χ k₁ l₁ =
      hwObservable d χ k₂ l₂ * Y * hwObservable d χ k₂ l₂ := by
  rcases hwObservable_congr_sign d χ hk hl with ⟨ε, hε, hQ⟩
  rcases hε with rfl | rfl <;> simp [hQ]

private lemma trace_displacementOp_neg (d : ℕ) [NeZero d] (p q : ℤ) :
    (displacementOp d (-p) (-q)).trace = (displacementOp d p q).trace := by
  by_cases h : (d : ℤ) ∣ p ∧ (d : ℤ) ∣ q
  · rcases displacementOp_congr_sign d (k₁ := p) (k₂ := 0) (l₁ := q) (l₂ := 0)
        (by simpa using h.1) (by simpa using h.2) with ⟨ε, hε, hD⟩
    rw [← conjTranspose_displacementOp, hD, displacementOp_zero_zero]
    rcases hε with rfl | rfl <;> simp
  · have hneg : ¬ ((d : ℤ) ∣ -p ∧ (d : ℤ) ∣ -q) := by simpa [dvd_neg] using h
    rw [trace_displacementOp_of_not_dvd d hneg, trace_displacementOp_of_not_dvd d h]

private lemma fin_eq_of_dvd_sub {d : ℕ} {a b : Fin d}
    (h : (d : ℤ) ∣ (a.val : ℤ) + -(b.val : ℤ)) : a = b := by
  apply Fin.ext
  rcases h with ⟨q, hq⟩
  have halt : (a.val : ℤ) < d := Int.ofNat_lt.mpr a.isLt
  have hblt : (b.val : ℤ) < d := Int.ofNat_lt.mpr b.isLt
  have hane : (0 : ℤ) ≤ a.val := Int.natCast_nonneg _
  have hbne : (0 : ℤ) ≤ b.val := Int.natCast_nonneg _
  have hq_le : q ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have h1 : (1 : ℤ) ≤ q := hpos
    nlinarith
  have hq_ge : 0 ≤ q := by
    by_contra hneg
    push Not at hneg
    have h1 : q ≤ -1 := by omega
    nlinarith
  have hq0 : q = 0 := le_antisymm hq_le hq_ge
  subst hq0
  omega

/-- Hilbert-Schmidt orthogonality of Heisenberg-Weyl observables on $\{0, \dots, d-1\}^2$:
$\mathrm{Tr}(Q_{k,l}^\dagger Q_{m,n}) = d \delta_{(k,l),(m,n)}$. -/
theorem trace_conjTranspose_hwObservable_mul (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    (k l m n : Fin d) :
    ((hwObservable d χ k.val l.val)ᴴ * hwObservable d χ m.val n.val).trace =
      if k = m ∧ l = n then (d : ℂ) else 0 := by
  rw [conjTranspose_hwObservable, hwObservable_eq_add_neg d χ k.val l.val,
    hwObservable_eq_add_neg d χ m.val n.val]
  have hexpand :
      (χ • displacementOp d k.val l.val + star χ • displacementOp d (-k.val) (-l.val)) *
        (χ • displacementOp d m.val n.val + star χ • displacementOp d (-m.val) (-n.val)) =
        (χ ^ 2) • (displacementOp d k.val l.val * displacementOp d m.val n.val) +
          (star χ ^ 2) •
            (displacementOp d (-k.val) (-l.val) * displacementOp d (-m.val) (-n.val)) +
          (χ * star χ) • (displacementOp d k.val l.val * displacementOp d (-m.val) (-n.val)) +
          (star χ * χ) • (displacementOp d (-k.val) (-l.val) * displacementOp d m.val n.val) := by
    simp only [add_mul, mul_add, smul_mul_smul, sq]
    abel
  rw [hexpand, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    hχ.mul_star, hχ.star_mul]
  have hsame_sq :
      (χ ^ 2) • (displacementOp d k.val l.val * displacementOp d m.val n.val).trace +
        (star χ ^ 2) •
          (displacementOp d (-k.val) (-l.val) * displacementOp d (-m.val) (-n.val)).trace = 0 := by
    rw [displacementOp_mul, displacementOp_mul, Matrix.trace_smul, Matrix.trace_smul]
    have hph2 :
        ((-(k.val : ℤ) : ℤ) : ℂ) * ((-(n.val : ℤ) : ℤ) : ℂ) -
            ((-(l.val : ℤ) : ℤ) : ℂ) * ((-(m.val : ℤ) : ℤ) : ℂ) =
          ((k.val : ℤ) : ℂ) * ((n.val : ℤ) : ℂ) - ((l.val : ℤ) : ℂ) * ((m.val : ℤ) : ℂ) := by
      push_cast; ring
    have hneg_idx :
        displacementOp d (-(k.val : ℤ) + -(m.val : ℤ)) (-(l.val : ℤ) + -(n.val : ℤ)) =
          displacementOp d (-((k.val : ℤ) + m.val)) (-((l.val : ℤ) + n.val)) := by
      congr 1 <;> ring
    rw [hph2, hneg_idx, trace_displacementOp_neg]
    simp only [smul_eq_mul]
    set trVal : ℂ :=
      Complex.exp
          (Real.pi * Complex.I *
            (((k.val : ℤ) : ℂ) * ((n.val : ℤ) : ℂ) -
              ((l.val : ℤ) : ℂ) * ((m.val : ℤ) : ℂ)) / d) *
        (displacementOp d ((k.val : ℤ) + m.val) ((l.val : ℤ) + n.val)).trace
    calc
      χ ^ 2 * trVal + star χ ^ 2 * trVal = (χ ^ 2 + star χ ^ 2) * trVal := by ring
      _ = 0 := by rw [hχ.sq_add_star_sq, zero_mul]
  rw [hsame_sq, zero_add]
  by_cases hklmn : k = m ∧ l = n
  · rcases hklmn with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, displacementOp_mul_neg_self, displacementOp_neg_mul_self,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  · simp only [hklmn, ↓reduceIte]
    have hnot1 : ¬ ((d : ℤ) ∣ (k.val : ℤ) + -(m.val : ℤ) ∧
        (d : ℤ) ∣ (l.val : ℤ) + -(n.val : ℤ)) := by
      rintro ⟨hdk, hdl⟩
      exact hklmn ⟨fin_eq_of_dvd_sub hdk, fin_eq_of_dvd_sub hdl⟩
    have hnot2 : ¬ ((d : ℤ) ∣ -(k.val : ℤ) + (m.val : ℤ) ∧
        (d : ℤ) ∣ -(l.val : ℤ) + (n.val : ℤ)) := by
      rintro ⟨hdk, hdl⟩
      apply hnot1
      refine ⟨?_, ?_⟩
      · rcases hdk with ⟨q, hq⟩; exact ⟨-q, by linarith⟩
      · rcases hdl with ⟨q, hq⟩; exact ⟨-q, by linarith⟩
    rw [displacementOp_mul, displacementOp_mul, Matrix.trace_smul, Matrix.trace_smul,
      trace_displacementOp_of_not_dvd d hnot1, trace_displacementOp_of_not_dvd d hnot2]
    simp

/-- Every Heisenberg-Weyl observable $Q_{k,l}$ is nonzero, confirming that the eigenvectors
appearing in `pairedHWMap_hwObservable` are genuine nonzero eigenvectors. -/
theorem hwObservable_ne_zero (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ) (k l : ℤ) :
    hwObservable d χ k l ≠ 0 := by
  have hdpos : (0 : ℤ) < d := Int.natCast_pos.mpr (NeZero.pos d)
  let k' : Fin d := ⟨(k % (d : ℤ)).toNat, by
    have hlt : k % (d : ℤ) < d := Int.emod_lt_of_pos k hdpos
    have hnn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (ne_of_gt hdpos)
    omega⟩
  let l' : Fin d := ⟨(l % (d : ℤ)).toNat, by
    have hlt : l % (d : ℤ) < d := Int.emod_lt_of_pos l hdpos
    have hnn : 0 ≤ l % (d : ℤ) := Int.emod_nonneg l (ne_of_gt hdpos)
    omega⟩
  have hk : (d : ℤ) ∣ k - (k'.val : ℤ) := by
    have hnn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (ne_of_gt hdpos)
    have hk' : (k'.val : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg hnn
    rw [hk']
    exact ⟨k / d, by have := Int.mul_ediv_add_emod k d; linarith⟩
  have hl : (d : ℤ) ∣ l - (l'.val : ℤ) := by
    have hnn : 0 ≤ l % (d : ℤ) := Int.emod_nonneg l (ne_of_gt hdpos)
    have hl' : (l'.val : ℤ) = l % (d : ℤ) := Int.toNat_of_nonneg hnn
    rw [hl']
    exact ⟨l / d, by have := Int.mul_ediv_add_emod l d; linarith⟩
  rcases hwObservable_congr_sign d χ hk hl with ⟨ε, hε, hQ⟩
  intro hzero
  have hQ' : hwObservable d χ k'.val l'.val = 0 := by
    rcases hε with rfl | rfl
    · simpa [hQ] using hzero
    · have hneg : -hwObservable d χ k'.val l'.val = 0 := by simpa [hQ] using hzero
      exact neg_eq_zero.mp hneg
  have htr := trace_conjTranspose_hwObservable_mul d hχ k' l' k' l'
  simp only [and_self, ↓reduceIte, hQ', mul_zero, Matrix.trace_zero] at htr
  exact Nat.cast_ne_zero.mpr (NeZero.ne d) htr.symm

/-- Derivation of the admissible phase constants $\chi = (1 \pm i)/2$ from the orthogonality
conditions: $Q_{0,0} = I$ forces $\chi + \overline{\chi} = 1$, and
$\mathrm{Tr}(Q_{0,1}^\dagger Q_{0,1}) = d$ for $d \ge 3$ forces $\chi \overline{\chi} = 1/2$. -/
theorem isHWPhase_of_ortho {d : ℕ} [NeZero d] (hd : 3 ≤ d) {χ : ℂ}
    (h0 : hwObservable d χ 0 0 = 1)
    (h1 : ((hwObservable d χ 0 1)ᴴ * hwObservable d χ 0 1).trace = (d : ℂ)) :
    IsHWPhase χ := by
  rw [isHWPhase_iff_add_star_and_mul_star]
  have hadd : χ + star χ = 1 := by
    rw [hwObservable_def, displacementOp_zero_zero, Matrix.conjTranspose_one, ← add_smul] at h0
    have h00 :=
      congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M ⟨0, NeZero.pos d⟩ ⟨0, NeZero.pos d⟩) h0
    simpa [Matrix.smul_apply, smul_eq_mul] using h00
  refine ⟨hadd, ?_⟩
  rw [conjTranspose_hwObservable, hwObservable_eq_add_neg d χ 0 1] at h1
  have hexpand :
      (χ • displacementOp d 0 1 + star χ • displacementOp d (-0) (-1)) *
        (χ • displacementOp d 0 1 + star χ • displacementOp d (-0) (-1)) =
        (χ ^ 2) • (displacementOp d 0 1 * displacementOp d 0 1) +
          (star χ ^ 2) • (displacementOp d (-0) (-1) * displacementOp d (-0) (-1)) +
          (χ * star χ) • (displacementOp d 0 1 * displacementOp d (-0) (-1)) +
          (star χ * χ) • (displacementOp d (-0) (-1) * displacementOp d 0 1) := by
    simp only [add_mul, mul_add, smul_mul_smul, sq]
    abel
  rw [hexpand, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    displacementOp_mul, displacementOp_mul, Matrix.trace_smul, Matrix.trace_smul,
    displacementOp_mul_neg_self, displacementOp_neg_mul_self, Matrix.trace_one,
    Fintype.card_fin] at h1
  have hndvd2 : ¬ ((d : ℤ) ∣ (0 : ℤ) + 0 ∧ (d : ℤ) ∣ (1 : ℤ) + 1) := by
    rintro ⟨_, ⟨q, hq⟩⟩
    have hd3 : (3 : ℤ) ≤ d := by exact_mod_cast hd
    rcases le_or_gt q 0 with hq0 | hq1
    · have : (d : ℤ) * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hq0
      omega
    · have : (3 : ℤ) ≤ (d : ℤ) * q := by nlinarith
      omega
  have hndvd_neg2 : ¬ ((d : ℤ) ∣ -(0 : ℤ) + -(0 : ℤ) ∧ (d : ℤ) ∣ -(1 : ℤ) + -(1 : ℤ)) := by
    rintro ⟨_, ⟨q, hq⟩⟩
    have hd3 : (3 : ℤ) ≤ d := by exact_mod_cast hd
    rcases lt_or_ge q 0 with hq0 | hq1
    · have : (d : ℤ) * q ≤ -3 := by nlinarith
      omega
    · have : 0 ≤ (d : ℤ) * q := mul_nonneg (by omega) hq1
      omega
  rw [trace_displacementOp_of_not_dvd d hndvd2,
    trace_displacementOp_of_not_dvd d hndvd_neg2] at h1
  simp only [smul_eq_mul, mul_zero, zero_add] at h1
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hmul2 : (2 * (χ * star χ) - 1) * (d : ℂ) = 0 := by
    linear_combination h1
  have h2 : 2 * (χ * star χ) - 1 = 0 := (mul_eq_zero.mp hmul2).resolve_right hd_ne
  linear_combination h2 / 2

/-! ### Weyl channels and Heisenberg-Weyl linear maps (Sections 2 and 4) -/

/-- Weyl channel $\Lambda_W(Y) = \sum_{k,l=0}^{d-1} p_{k,l} W_{k,l} Y W_{k,l}^\dagger$ on
$B(\mathbb{C}^d)$ (Section 2, line 131). -/
noncomputable def weylChannel (d : ℕ) [NeZero d] (p : Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  ∑ k : Fin d, ∑ l : Fin d, (p k l : ℂ) • Matrix.unitaryChannel (weylOp d k.val l.val)

theorem weylChannel_def (d : ℕ) [NeZero d] (p : Fin d → Fin d → ℝ) :
    weylChannel d p =
      ∑ k : Fin d, ∑ l : Fin d,
        (p k l : ℂ) • Matrix.unitaryChannel (weylOp d k.val l.val) := by rfl

@[simp]
theorem weylChannel_apply (d : ℕ) [NeZero d] (p : Fin d → Fin d → ℝ)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    weylChannel d p Y =
      ∑ k : Fin d, ∑ l : Fin d,
        (p k l : ℂ) • (weylOp d k.val l.val * Y * (weylOp d k.val l.val)ᴴ) := by
  simp [weylChannel_def, LinearMap.sum_apply, Matrix.unitaryChannel_apply]

/-- A convex combination of Weyl unitaries ($p_{k,l} \ge 0$, $\sum_{k,l} p_{k,l} = 1$) is a
quantum channel (`Matrix.IsQuantumChannel`, i.e. completely positive and trace-preserving;
Section 2, lines 131–134). -/
theorem isQuantumChannel_weylChannel (d : ℕ) [NeZero d] {p : Fin d → Fin d → ℝ}
    (hp_nonneg : ∀ k l, 0 ≤ p k l) (hp_sum : ∑ k : Fin d, ∑ l : Fin d, p k l = 1) :
    Matrix.IsQuantumChannel (weylChannel d p) := by
  let K : Fin d × Fin d → Matrix (Fin d) (Fin d) ℂ := fun kl ↦
    (Real.sqrt (p kl.1 kl.2) : ℂ) • weylOp d kl.1.val kl.2.val
  have heq : weylChannel d p = Matrix.krausChannel K := by
    ext1 Y
    rw [weylChannel_apply, Matrix.krausChannel_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hp_nonneg k l)]
  rw [heq]
  apply Matrix.isQuantumChannel_krausChannel
  rw [Fintype.sum_prod_type]
  have hunit : ∀ k l : Fin d,
      (K (k, l))ᴴ * K (k, l) = (p k l : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro k l
    have hw := (Matrix.mem_unitaryGroup_iff'.mp (weylOp_mem_unitaryGroup d k.val l.val))
    rw [Matrix.star_eq_conjTranspose] at hw
    simp only [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      smul_mul_smul, hw, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nonneg k l)]
  simp_rw [hunit, ← Finset.sum_smul, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one, one_smul]

/-- Heisenberg-Weyl linear map $\Lambda(Y) = \sum_{k,l=0}^{d-1} p_{k,l} Q_{k,l} Y Q_{k,l}$ on
$B(\mathbb{C}^d)$ (Section 4, Eq. `\label{H.W. map}`). -/
noncomputable def hwMap (d : ℕ) [NeZero d] (χ : ℂ) (p : Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun Y := ∑ k : Fin d, ∑ l : Fin d,
    (p k l : ℂ) • (hwObservable d χ k.val l.val * Y * hwObservable d χ k.val l.val)
  map_add' Y₁ Y₂ := by
    simp only [mul_add, add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c Y := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_comm]

theorem hwMap_def (d : ℕ) [NeZero d] (χ : ℂ) (p : Fin d → Fin d → ℝ)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    hwMap d χ p Y =
      ∑ k : Fin d, ∑ l : Fin d,
        (p k l : ℂ) • (hwObservable d χ k.val l.val * Y * hwObservable d χ k.val l.val) := by rfl

@[simp]
theorem hwMap_apply (d : ℕ) [NeZero d] (χ : ℂ) (p : Fin d → Fin d → ℝ)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    hwMap d χ p Y =
      ∑ k : Fin d, ∑ l : Fin d,
        (p k l : ℂ) • (hwObservable d χ k.val l.val * Y * hwObservable d χ k.val l.val) := by rfl

/-- Symmetric paired Heisenberg-Weyl linear map
$\tilde{\Phi}_{k,l}(Y) = Q_{k,l} Y Q_{k,l} + Q_{-k,-l} Y Q_{-k,-l}$
(Theorem 4.1 `\label{theorem1}` and Eq. `\label{H.W.1}`). -/
noncomputable def pairedHWMap (d : ℕ) [NeZero d] (χ : ℂ) (k l : ℤ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun Y := hwObservable d χ k l * Y * hwObservable d χ k l +
    hwObservable d χ (-k) (-l) * Y * hwObservable d χ (-k) (-l)
  map_add' Y₁ Y₂ := by
    simp only [mul_add, add_mul]
    abel
  map_smul' c Y := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_add]

theorem pairedHWMap_def (d : ℕ) [NeZero d] (χ : ℂ) (k l : ℤ)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    pairedHWMap d χ k l Y =
      hwObservable d χ k l * Y * hwObservable d χ k l +
        hwObservable d χ (-k) (-l) * Y * hwObservable d χ (-k) (-l) := by rfl

@[simp]
theorem pairedHWMap_apply (d : ℕ) [NeZero d] (χ : ℂ) (k l : ℤ)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    pairedHWMap d χ k l Y =
      hwObservable d χ k l * Y * hwObservable d χ k l +
        hwObservable d χ (-k) (-l) * Y * hwObservable d χ (-k) (-l) := by rfl

/-- Expansion of $\tilde{\Phi}_{k,l}(Y)$ into unitary displacement conjugations:
$Q_{k,l} Y Q_{k,l} + Q_{-k,-l} Y Q_{-k,-l} = D_{k,l} Y D_{-k,-l} + D_{-k,-l} Y D_{k,l}$. -/
theorem pairedHWMap_eq_displacement_sum (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    (k l : ℤ) (Y : Matrix (Fin d) (Fin d) ℂ) :
    pairedHWMap d χ k l Y =
      displacementOp d k l * Y * displacementOp d (-k) (-l) +
        displacementOp d (-k) (-l) * Y * displacementOp d k l := by
  rw [pairedHWMap_apply, hwObservable_eq_add_neg d χ k l, hwObservable_eq_add_neg d χ (-k) (-l),
    neg_neg, neg_neg]
  set A := displacementOp d k l
  set B := displacementOp d (-k) (-l)
  have hexp :
      (χ • A + star χ • B) * Y * (χ • A + star χ • B) +
        (χ • B + star χ • A) * Y * (χ • B + star χ • A) =
        (χ ^ 2 + star χ ^ 2) • (A * Y * A + B * Y * B) +
          (χ * star χ + star χ * χ) • (A * Y * B + B * Y * A) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sq, smul_add, add_smul]
    abel
  rw [hexp, hχ.sq_add_star_sq, zero_smul, zero_add, hχ.mul_star, hχ.star_mul]
  have h1 : (1 / 2 : ℂ) + 1 / 2 = 1 := by ring
  rw [h1, one_smul]

private lemma displacementOp_conj_displacementOp (d : ℕ) [NeZero d] (p q r s : ℤ) :
    displacementOp d p q * displacementOp d r s * displacementOp d (-p) (-q) =
      Complex.exp (2 * Real.pi * Complex.I * ((p * s - q * r : ℤ) : ℂ) / d) •
        displacementOp d r s := by
  rw [displacementOp_mul, smul_mul_assoc, displacementOp_mul, smul_smul, ← Complex.exp_add]
  have hidx₁ : p + r + -p = r := by ring
  have hidx₂ : q + s + -q = s := by ring
  rw [hidx₁, hidx₂]
  congr 2
  push_cast
  ring

/-- Eigenvalue equation for the paired Heisenberg-Weyl map (Proposition `\label{prop 7}`,
lines 945–976 of `arXiv:2506.05097v1`):
$\tilde{\Phi}_{k,l}(Q_{m,n}) = 2 \cos(2\pi (k n - l m) / d) \, Q_{m,n}$. -/
theorem pairedHWMap_hwObservable (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    (k l m n : ℤ) :
    pairedHWMap d χ k l (hwObservable d χ m n) =
      (2 * Real.cos (2 * Real.pi * (k * n - l * m : ℤ) / d) : ℂ) • hwObservable d χ m n := by
  rw [pairedHWMap_eq_displacement_sum d hχ k l, hwObservable_eq_add_neg d χ m n]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have h1 := displacementOp_conj_displacementOp d k l m n
  have h2 := displacementOp_conj_displacementOp d (-k) (-l) m n
  have h3 := displacementOp_conj_displacementOp d k l (-m) (-n)
  have h4 := displacementOp_conj_displacementOp d (-k) (-l) (-m) (-n)
  rw [neg_neg, neg_neg] at h2 h4
  rw [h1, h2, h3, h4]
  set θ : ℝ := 2 * Real.pi * (k * n - l * m : ℤ) / d
  have hcos :
      Complex.exp (2 * Real.pi * Complex.I * ((k * n - l * m : ℤ) : ℂ) / d) +
        Complex.exp (2 * Real.pi * Complex.I * ((-k * n - -l * m : ℤ) : ℂ) / d) =
        (2 * Real.cos θ : ℂ) := by
    have hp : 2 * Real.pi * Complex.I * ((k * n - l * m : ℤ) : ℂ) / d = (θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    have hm :
        2 * Real.pi * Complex.I * ((-k * n - -l * m : ℤ) : ℂ) / d = -(θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    rw [hp, hm, Complex.ofReal_cos, Complex.cos]
    ring
  have hcos_neg :
      Complex.exp (2 * Real.pi * Complex.I * ((k * -n - l * -m : ℤ) : ℂ) / d) +
        Complex.exp (2 * Real.pi * Complex.I * ((-k * -n - -l * -m : ℤ) : ℂ) / d) =
        (2 * Real.cos θ : ℂ) := by
    have heq₁ : (k * -n - l * -m : ℤ) = (-k * n - -l * m : ℤ) := by ring
    have heq₂ : (-k * -n - -l * -m : ℤ) = (k * n - l * m : ℤ) := by ring
    rw [heq₁, heq₂, add_comm, hcos]
  calc
    χ • (Complex.exp (2 * Real.pi * Complex.I * ((k * n - l * m : ℤ) : ℂ) / d) •
          displacementOp d m n) +
        star χ • (Complex.exp (2 * Real.pi * Complex.I * ((k * -n - l * -m : ℤ) : ℂ) / d) •
          displacementOp d (-m) (-n)) +
      (χ • (Complex.exp (2 * Real.pi * Complex.I * ((-k * n - -l * m : ℤ) : ℂ) / d) •
          displacementOp d m n) +
        star χ • (Complex.exp (2 * Real.pi * Complex.I * ((-k * -n - -l * -m : ℤ) : ℂ) / d) •
          displacementOp d (-m) (-n))) =
        (Complex.exp (2 * Real.pi * Complex.I * ((k * n - l * m : ℤ) : ℂ) / d) +
            Complex.exp (2 * Real.pi * Complex.I * ((-k * n - -l * m : ℤ) : ℂ) / d)) •
          (χ • displacementOp d m n) +
        (Complex.exp (2 * Real.pi * Complex.I * ((k * -n - l * -m : ℤ) : ℂ) / d) +
            Complex.exp (2 * Real.pi * Complex.I * ((-k * -n - -l * -m : ℤ) : ℂ) / d)) •
          (star χ • displacementOp d (-m) (-n)) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    _ = (2 * Real.cos θ : ℂ) •
          (χ • displacementOp d m n + star χ • displacementOp d (-m) (-n)) := by
      rw [hcos, hcos_neg, smul_add]

end Papers.arxiv_2506_05097
