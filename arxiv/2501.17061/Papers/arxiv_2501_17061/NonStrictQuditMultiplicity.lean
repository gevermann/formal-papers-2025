module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianfeng Feng, Tianqi Xiao, Yu Wang,
   Shengshi Pang, Farhan Hanif, Xiaoqi Zhou, Qi Zhao, M. S. Kim, Jinzhao Sun, "Two measurement
   bases are asymptotically informationally complete for any pure state tomography",
   arXiv:2501.17061 (v1), https://arxiv.org/abs/2501.17061v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17061.QuditTomography
public import Papers.arxiv_2501_17061.NonStrictMultiplicity

import PaperLib.NumberTheory.Transcendental.ElementaryValues

/-!
# Non-Strict Informational Completeness and Transcendental Multiplicity for Qudit Schemes

This module establishes the general qudit form of Theorem 3 from
Feng et al. (`arXiv:2501.17061v1`), proving that for **every** qudit dimension $d \ge 2$ and
**every** non-degenerate algebraic phase assignment $\theta : \mathrm{Fin}\,d \to \mathbb{R}$,
`quditTwoBases d θ` is not strictly informationally complete on $\mathbb{P}_A$ relative to
$\mathbb{P}$:

1. **QFT conjugation symmetry**: proves `star_qftEntry_neg` and defines `quditReflectedState`,
   showing that replacing $z_k = e^{-i\theta_k}\psi_k$ by $\overline{z_{-k \bmod d}}$ preserves
   every QFT Born probability (`quditReflectedState_same_secondBasis`) while preserving
   computational-basis probabilities whenever $|\psi_{-k}| = |\psi_k|$.
2. **Failure of strict informational completeness for all $d \ge 2$**: proves
   `not_isStrictlyInfoCompleteWrt_quditTwoBases`.
3. **Uniform overlap bound across infinitely many algebraic qudit states**: proves
   `quditTwoBases_exists_infinite_nonStrict_with_overlap_bound`, exhibiting $\beta > 0$ and
   infinitely many pairwise non-phase-equivalent algebraic qudit states $\psi_m \in \mathbb{P}_A$
   paired with transcendental states $\psi'_m \in \mathbb{P}_{\overline{A}}$ satisfying
   $\|\langle \psi'_m, \psi_m \rangle\| < 1 - \beta$.

## Main declarations

- `Papers.arxiv_2501_17061.quditReflectedState`: QFT-conjugation reflected partner state on
  `EuclideanSpace ℂ (Fin d)`.
- `Papers.arxiv_2501_17061.not_isStrictlyInfoCompleteWrt_quditTwoBases`: failure of strict
  informational completeness for `quditTwoBases d θ` across all $d \ge 2$.
- `Papers.arxiv_2501_17061.quditTwoBases_exists_infinite_nonStrict_with_overlap_bound`:
  infinitely many algebraic qudit states with transcendental duplicates bounded away from unit
  overlap.
- `Papers.arxiv_2501_17061.not_isInfoCompleteWrt_quditTwoBases_two_const`: counterexample at
  $d = 2$ showing that $\theta_0 \ne \theta_1$ cannot be omitted from Conditions A.1–A.2.

## Source correspondence

- `main_arxiv_r1.tex` (`arXiv:2501.17061v1`):
  - Methods (`\label{thm:many_solution}`, lines 1154–1197) and Supplementary Information §4
    (lines 2328–2384): `quditReflectedState`, `not_isStrictlyInfoCompleteWrt_quditTwoBases`,
    `quditTwoBases_exists_infinite_nonStrict_with_overlap_bound`.
  - Supplementary Information §1.2 (`\label{A1A2}`, lines 1894–1899):
    `not_isInfoCompleteWrt_quditTwoBases_two_const`.

## Formalization Notes

- Conditions A.1–A.2 (`\label{A1A2}`, `arXiv:2501.17061v1`, `main_arxiv_r1.tex:1894–1899`) hold
  vacuously at $d = 2$ for $\theta = (0, 0)$, for which `quditTwoBases 2 (fun _ ↦ 0)` fails to
  distinguish $(|0\rangle \pm i|1\rangle)/\sqrt{2} \in \mathbb{P}_A$
  (`not_isInfoCompleteWrt_quditTwoBases_two_const`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17061

open scoped BigOperators InnerProductSpace

section QuditNonStrictness

private lemma norm_eq_one_of_sq_d {H : Type*} [SeminormedAddCommGroup H] {x : H}
    (hx : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

private lemma star_qftEntry_neg (d : ℕ) [NeZero d] (k j : Fin d) :
    star (qftEntry d (-k) j) = qftEntry d k j := by
  rw [star_qftEntry, qftEntry_def]
  congr 1
  have hsum_mod : (((-k).val : ℤ) + (k.val : ℤ)) % (d : ℤ) = 0 := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hneg_val : (-k).val = d - k.val := by
        rw [Fin.val_neg, ite_eq_right hk0]
      rw [hneg_val]
      push_cast [Nat.cast_sub k.isLt.le]
      simp
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hsum_mod
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have harg : -(2 * Real.pi * Complex.I * (((-k).val * j.val : ℕ) : ℂ) / (d : ℂ)) =
      2 * Real.pi * Complex.I * ((k.val * j.val : ℕ) : ℂ) / (d : ℂ) -
        ((m * (j.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hmC : (((-k).val : ℂ) + (k.val : ℂ)) = (d : ℂ) * (m : ℂ) := by exact_mod_cast hm
    have hmul : -(((-k).val : ℂ) * (j.val : ℂ)) =
        (k.val : ℂ) * (j.val : ℂ) - (d : ℂ) * ((m : ℂ) * (j.val : ℂ)) := by
      calc -(((-k).val : ℂ) * (j.val : ℂ))
        _ = -((((-k).val : ℂ) + (k.val : ℂ) - (k.val : ℂ)) * (j.val : ℂ)) := by ring
        _ = -(((d : ℂ) * (m : ℂ) - (k.val : ℂ)) * (j.val : ℂ)) := by rw [hmC]
        _ = (k.val : ℂ) * (j.val : ℂ) - (d : ℂ) * ((m : ℂ) * (j.val : ℂ)) := by ring
    push_cast
    calc -(2 * Real.pi * Complex.I * (((-k).val : ℂ) * (j.val : ℂ)) / (d : ℂ))
      _ = 2 * Real.pi * Complex.I * (-(((-k).val : ℂ) * (j.val : ℂ))) / (d : ℂ) := by ring
      _ = 2 * Real.pi * Complex.I *
            ((k.val : ℂ) * (j.val : ℂ) - (d : ℂ) * ((m : ℂ) * (j.val : ℂ))) / (d : ℂ) := by
          rw [hmul]
      _ = 2 * Real.pi * Complex.I * ((k.val : ℂ) * (j.val : ℂ)) / (d : ℂ) -
            ((m : ℂ) * (j.val : ℂ)) * (2 * Real.pi * Complex.I) := by
          field_simp [hdC]
  rw [harg, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- QFT-conjugation reflected partner state on `EuclideanSpace ℂ (Fin d)`:
$\psi'_k = e^{i(\theta_k + \theta_{-k \bmod d})} \overline{\psi_{-k \bmod d}}$. -/
noncomputable def quditReflectedState (d : ℕ) (θ : Fin d → ℝ)
    (ψ : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun k : Fin d ↦
    Complex.exp (Complex.I * ((θ k + θ (-k) : ℝ) : ℂ)) * starRingEnd ℂ (ψ.ofLp (-k)))

private lemma quditReflectedState_same_secondBasis (d : ℕ) [NeZero d] (θ : Fin d → ℝ)
    (ψ : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    basisProb (quditSecondBasis d θ) (quditReflectedState d θ ψ) j =
      basisProb (quditSecondBasis d θ) ψ j := by
  rw [basisProb_quditSecondBasis, basisProb_quditSecondBasis]
  let z : EuclideanSpace ℂ (Fin d) := diagPhaseLinearMap (fun k ↦ -θ k) ψ
  let z' : EuclideanSpace ℂ (Fin d) := diagPhaseLinearMap (fun k ↦ -θ k) (quditReflectedState d θ ψ)
  have hz' : ∀ k : Fin d, z'.ofLp k = starRingEnd ℂ (z.ofLp (-k)) := fun k ↦ by
    change Complex.exp (Complex.I * ((-θ k : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((θ k + θ (-k) : ℝ) : ℂ)) * starRingEnd ℂ (ψ.ofLp (-k))) =
      starRingEnd ℂ (Complex.exp (Complex.I * ((-θ (-k) : ℝ) : ℂ)) * ψ.ofLp (-k))
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hinner_eq : ∀ u : EuclideanSpace ℂ (Fin d),
      ⟪stdBasis (Fin d) j, (qftEquiv d).symm u⟫_ℂ =
        ∑ k : Fin d, star (qftEntry d k j) * u.ofLp k := fun u ↦ by
    rw [stdBasis_def, EuclideanSpace.basisFun_inner, qftEquiv_symm_apply]
  rw [hinner_eq z', hinner_eq z]
  have hconj_sum : (∑ k : Fin d, star (qftEntry d k j) * z'.ofLp k) =
      starRingEnd ℂ (∑ k : Fin d, star (qftEntry d k j) * z.ofLp k) := by
    simp_rw [hz', map_sum, map_mul, ← Complex.star_def, star_star]
    refine Fintype.sum_equiv (Equiv.neg (Fin d)) _ _ fun k ↦ ?_
    simp only [Equiv.neg_apply]
    rw [← star_qftEntry_neg, star_star]
  rw [hconj_sum, Complex.norm_conj]

private lemma quditReflectedState_same_stdBasis_of_symm (d : ℕ) (θ : Fin d → ℝ)
    (ψ : EuclideanSpace ℂ (Fin d)) (hsymm : ∀ k : Fin d, ‖ψ.ofLp (-k)‖ = ‖ψ.ofLp k‖)
    (j : Fin d) :
    basisProb (stdBasis (Fin d)) (quditReflectedState d θ ψ) j =
      basisProb (stdBasis (Fin d)) ψ j := by
  simp only [basisProb_apply, stdBasis_def, EuclideanSpace.basisFun_inner, quditReflectedState,
    norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj,
    hsymm j]

private lemma fin_one_val_of_three_le {d : ℕ} [NeZero d] (hd : 3 ≤ d) :
    (1 : Fin d).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_neg_one_val_of_three_le {d : ℕ} [NeZero d] (hd : 3 ≤ d) :
    (-1 : Fin d).val = d - 1 := by
  have h1 : (1 : Fin d) ≠ 0 := fun h ↦ by
    have hv := congr_arg Fin.val h
    rw [fin_one_val_of_three_le hd, Fin.val_zero] at hv
    omega
  rw [Fin.val_neg, fin_one_val_of_three_le hd, ite_eq_right h1]

private lemma quditReflected_three_comp_properties (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (θ : Fin d → ℝ) (hθ : NonDegenerateAngles θ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hsum : a ^ 2 + 2 * b ^ 2 = 1) (ha_alg : IsAlgebraic ℚ a) (hb_alg : IsAlgebraic ℚ b) :
    let ψ : EuclideanSpace ℂ (Fin d) :=
      WithLp.toLp 2 (fun k : Fin d ↦
        if k = 0 then (a : ℂ) else if k = 1 ∨ k = -1 then (b : ℂ) else 0)
    let ψ' := quditReflectedState d θ ψ
    let Δθ : ℝ := θ 1 + θ (-1) - 2 * θ 0
    ψ ∈ algebraicPureStates (Fin d) ∧
    ψ' ∈ transcendentalPureStates (Fin d) ∧
    ¬ GlobalPhaseEquiv ψ ψ' ∧
    SameMeasurementOutcomes (quditTwoBases d θ) ψ ψ' ∧
    ‖⟪ψ', ψ⟫_ℂ‖ ^ 2 = 1 - 4 * a ^ 2 * b ^ 2 * (1 - Real.cos Δθ) ∧
    IsAlgebraic ℚ Δθ ∧ Δθ ≠ 0 := by
  have h0v : (0 : Fin d).val = 0 := rfl
  have h1v := fin_one_val_of_three_le hd
  have hm1v := fin_neg_one_val_of_three_le hd
  have h01 : (0 : Fin d) ≠ 1 := fun h ↦ by have := congr_arg Fin.val h; omega
  have h0m1 : (0 : Fin d) ≠ -1 := fun h ↦ by have := congr_arg Fin.val h; omega
  have h1m1 : (1 : Fin d) ≠ -1 := fun h ↦ by have := congr_arg Fin.val h; omega
  obtain ⟨hθ_alg, _, hθ_abs⟩ := (nonDegenerateAngles_iff θ).mp hθ
  let Δθ : ℝ := θ 1 + θ (-1) - 2 * θ 0
  have hΔθ_alg : IsAlgebraic ℚ Δθ :=
    ((hθ_alg 1).add (hθ_alg (-1))).sub ((isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).mul (hθ_alg 0))
  have hΔθ_ne : Δθ ≠ 0 := by
    intro h0
    have heq_abs : |θ 0 - θ 1| = |θ 0 - θ (-1)| := by
      have hdiff : θ 0 - θ (-1) = -(θ 0 - θ 1) := by linarith [h0]
      rw [hdiff, abs_neg]
    have hlt1 : (0 : Fin d) < 1 := by rw [Fin.lt_def]; omega
    have hltm1 : (0 : Fin d) < -1 := by rw [Fin.lt_def]; omega
    exact hθ_abs 0 1 0 (-1) hlt1 hltm1 (fun hp ↦ h1m1 (congr_arg Prod.snd hp)) heq_abs
  let ψ : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 (fun k : Fin d ↦
      if k = 0 then (a : ℂ) else if k = 1 ∨ k = -1 then (b : ℂ) else 0)
  let ψ' := quditReflectedState d θ ψ
  have hsymm : ∀ k : Fin d, ‖ψ.ofLp (-k)‖ = ‖ψ.ofLp k‖ := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hnk0 : -k ≠ 0 := by simp [hk0]
      by_cases hk1 : k = 1 ∨ k = -1
      · have hnk1 : -k = 1 ∨ -k = -1 := by rcases hk1 with rfl | rfl <;> simp
        simp only [ψ, hk0, hnk0, hk1, hnk1, ite_false, ite_true]
      · have hnk1 : ¬ (-k = 1 ∨ -k = -1) := fun h ↦ hk1 (by
          rcases h with h | h
          · exact Or.inr (by simpa using congr_arg Neg.neg h)
          · exact Or.inl (by simpa using congr_arg Neg.neg h))
        simp only [ψ, hk0, hnk0, hk1, hnk1, ite_false]
  have hsame : SameMeasurementOutcomes (quditTwoBases d θ) ψ ψ' := fun b_idx j ↦ by
    fin_cases b_idx
    · exact (quditReflectedState_same_stdBasis_of_symm d θ ψ hsymm j).symm
    · exact (quditReflectedState_same_secondBasis d θ ψ j).symm
  have hsum_3_real : ∀ f : Fin d → ℝ, (∀ k, k ≠ 0 → k ≠ 1 → k ≠ -1 → f k = 0) →
      ∑ k : Fin d, f k = f 0 + f 1 + f (-1) := fun f hf ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0),
      ← Finset.add_sum_erase (Finset.univ.erase 0) _
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩)]
    have hrem : ∑ k ∈ (Finset.univ.erase 0).erase 1, f k = f (-1) := by
      refine Finset.sum_eq_single (-1) ?_ ?_
      · intro k hk hkm1
        have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        exact hf k hk0 hk1 hkm1
      · intro hmem
        exact False.elim (hmem (Finset.mem_erase.mpr
          ⟨h1m1.symm, Finset.mem_erase.mpr ⟨h0m1.symm, Finset.mem_univ (-1)⟩⟩))
    rw [hrem]; ring
  have hψ_norm : QuantumInformation.IsNormalizedState ψ := by
    rw [QuantumInformation.isNormalizedState_iff]
    apply norm_eq_one_of_sq_d
    rw [EuclideanSpace.norm_sq_eq, hsum_3_real _ (fun k hk0 hk1 hkm1 ↦ by simp [ψ, hk0, hk1, hkm1])]
    simp only [ψ, ite_true, h01.symm, h0m1.symm, ite_false, true_or, or_true,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith [hsum]
  have hψ'_norm : QuantumInformation.IsNormalizedState ψ' := by
    rw [QuantumInformation.isNormalizedState_iff]
    apply norm_eq_one_of_sq_d
    have hsum_prob :
        ∑ j : Fin d, basisProb (stdBasis (Fin d)) ψ' j =
          ∑ j : Fin d, basisProb (stdBasis (Fin d)) ψ j :=
      Finset.sum_congr rfl fun j _ ↦ (hsame 0 j).symm
    rw [sum_basisProb_eq_norm_sq, sum_basisProb_eq_norm_sq, hψ_norm.norm_eq_one, one_pow]
      at hsum_prob
    exact hsum_prob
  have hval0 : ψ'.ofLp 0 = Complex.exp (Complex.I * ((2 * θ 0 : ℝ) : ℂ)) * (a : ℂ) := by
    simp only [ψ', quditReflectedState, neg_zero, ψ, ite_true, Complex.conj_ofReal]
    congr 2; push_cast; ring
  have hval1 : ψ'.ofLp 1 = Complex.exp (Complex.I * ((θ 1 + θ (-1) : ℝ) : ℂ)) * (b : ℂ) := by
    simp only [ψ', quditReflectedState, ψ, h1m1.symm, h0m1.symm, ite_false, ite_true,
      or_true, Complex.conj_ofReal]
  have hψ_alg : ψ ∈ algebraicPureStates (Fin d) := by
    refine ⟨hψ_norm, fun k ↦ ?_⟩
    dsimp [ψ]
    split_ifs
    · exact ha_alg.algebraMap (A := ℂ)
    · exact hb_alg.algebraMap (A := ℂ)
    · exact isAlgebraic_zero
  have hψ'_trans : ψ' ∈ transcendentalPureStates (Fin d) := by
    refine ⟨hψ'_norm, fun halg ↦ ?_⟩
    have h0 := halg 0
    have h1 := halg 1
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hratio : Complex.exp (Complex.I * (Δθ : ℂ)) =
        ((a : ℂ) / (b : ℂ)) * (ψ'.ofLp 1 / ψ'.ofLp 0) := by
      rw [hval0, hval1]
      have hexp : Complex.exp (Complex.I * ((θ 1 + θ (-1) : ℝ) : ℂ)) /
          Complex.exp (Complex.I * ((2 * θ 0 : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (Δθ : ℂ)) := by
        rw [← Complex.exp_sub]; congr 1; dsimp [Δθ]; push_cast; ring
      calc Complex.exp (Complex.I * (Δθ : ℂ))
        _ = Complex.exp (Complex.I * ((θ 1 + θ (-1) : ℝ) : ℂ)) /
              Complex.exp (Complex.I * ((2 * θ 0 : ℝ) : ℂ)) := hexp.symm
        _ = ((a : ℂ) / (b : ℂ)) *
              ((Complex.exp (Complex.I * ((θ 1 + θ (-1) : ℝ) : ℂ)) * (b : ℂ)) /
                (Complex.exp (Complex.I * ((2 * θ 0 : ℝ) : ℂ)) * (a : ℂ))) := by
              field_simp [haC, hbC]
    have hexp_alg : IsAlgebraic ℚ (Complex.exp (Complex.I * (Δθ : ℂ))) := by
      rw [hratio, div_eq_mul_inv, div_eq_mul_inv]
      exact ((ha_alg.algebraMap (A := ℂ)).mul (hb_alg.algebraMap (A := ℂ)).inv).mul (h1.mul h0.inv)
    have hcos_alg := (isAlgebraic_iff_re_im.mp hexp_alg).1
    have hre_eq : (Complex.exp (Complex.I * (Δθ : ℂ))).re = Real.cos Δθ := by
      rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    exact Real.transcendental_rat_cos_of_isAlgebraic hΔθ_ne hΔθ_alg (hre_eq ▸ hcos_alg)
  have hcos_lt : Real.cos Δθ < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 ↦ ?_
    exact Real.transcendental_rat_cos_of_isAlgebraic hΔθ_ne hΔθ_alg (h1 ▸ isAlgebraic_one)
  have hnot_eq : ¬ GlobalPhaseEquiv ψ ψ' := by
    intro heq
    obtain ⟨γ, hγ⟩ := (globalPhaseEquiv_def _ _).mp heq
    have h0 := congr_fun (congrArg WithLp.ofLp hγ) 0
    have h1 := congr_fun (congrArg WithLp.ofLp hγ) 1
    have hψ0 : ψ.ofLp 0 = (a : ℂ) := by simp [ψ]
    have hψ1 : ψ.ofLp 1 = (b : ℂ) := by simp [ψ, h01.symm]
    simp only [PiLp.smul_apply, smul_eq_mul, hval0, hval1, hψ0, hψ1] at h0 h1
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hγ0 : Complex.exp (Complex.I * (γ : ℂ)) =
        Complex.exp (Complex.I * ((2 * θ 0 : ℝ) : ℂ)) :=
      (mul_right_cancel₀ haC h0).symm
    have hγ1 : Complex.exp (Complex.I * (γ : ℂ)) =
        Complex.exp (Complex.I * ((θ 1 + θ (-1) : ℝ) : ℂ)) :=
      (mul_right_cancel₀ hbC h1).symm
    have hexp_one : Complex.exp (Complex.I * (Δθ : ℂ)) = 1 := by
      have hdiv := congrArg (· / Complex.exp (Complex.I * ((2 * θ 0 : ℝ) : ℂ)))
        (hγ1.symm.trans hγ0)
      rw [div_self (Complex.exp_ne_zero _), ← Complex.exp_sub] at hdiv
      have hsub : Complex.I * ((θ 1 + θ (-1) : ℝ) : ℂ) - Complex.I * ((2 * θ 0 : ℝ) : ℂ) =
          Complex.I * (Δθ : ℂ) := by dsimp [Δθ]; push_cast; ring
      rwa [hsub] at hdiv
    have hcos1 : Real.cos Δθ = 1 := by
      have hre := congr_arg Complex.re hexp_one
      rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re] at hre
      linarith
    linarith [hcos_lt, hcos1]
  have hip : ‖⟪ψ', ψ⟫_ℂ‖ ^ 2 = 1 - 4 * a ^ 2 * b ^ 2 * (1 - Real.cos Δθ) := by
    have hinner : ⟪ψ', ψ⟫_ℂ =
        Complex.exp (-(Complex.I * ((2 * θ 0 : ℝ) : ℂ))) *
          (((a ^ 2 : ℝ) : ℂ) +
            ((2 * b ^ 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (Δθ : ℂ)))) := by
      rw [PiLp.inner_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0),
        ← Finset.add_sum_erase (Finset.univ.erase 0) _
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩)]
      have hrem : ∑ k ∈ (Finset.univ.erase 0).erase 1, ⟪ψ'.ofLp k, ψ.ofLp k⟫_ℂ =
          ⟪ψ'.ofLp (-1), ψ.ofLp (-1)⟫_ℂ := by
        refine Finset.sum_eq_single (-1) ?_ ?_
        · intro k hk hkm1
          have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hk0' : ψ.ofLp k = 0 := by simp [ψ, hk0, hk1, hkm1]
          simp [hk0']
        · intro hmem
          exact False.elim (hmem (Finset.mem_erase.mpr
            ⟨h1m1.symm, Finset.mem_erase.mpr ⟨h0m1.symm, Finset.mem_univ (-1)⟩⟩))
      rw [hrem]
      have h0 : ⟪ψ'.ofLp 0, ψ.ofLp 0⟫_ℂ =
          ((a ^ 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((2 * θ 0 : ℝ) : ℂ))) := by
        rw [RCLike.inner_apply, hval0]
        simp only [ψ, ite_true, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
        push_cast; ring_nf
      have h1 : ⟪ψ'.ofLp 1, ψ.ofLp 1⟫_ℂ =
          ((b ^ 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((θ 1 + θ (-1) : ℝ) : ℂ))) := by
        rw [RCLike.inner_apply, hval1]
        simp only [ψ, h01.symm, ite_false, ite_true, true_or, map_mul, Complex.conj_ofReal,
          ← Complex.exp_conj, Complex.conj_I]
        push_cast; ring_nf
      have hm1 : ⟪ψ'.ofLp (-1), ψ.ofLp (-1)⟫_ℂ =
          ((b ^ 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((θ 1 + θ (-1) : ℝ) : ℂ))) := by
        have hvalm1 : ψ'.ofLp (-1) =
            Complex.exp (Complex.I * ((θ (-1) + θ 1 : ℝ) : ℂ)) * (b : ℂ) := by
          simp only [ψ', quditReflectedState, neg_neg, ψ, h01.symm, ite_false, ite_true, true_or,
            Complex.conj_ofReal]
        rw [RCLike.inner_apply, hvalm1]
        simp only [ψ, h0m1.symm, ite_false, ite_true, or_true, map_mul, Complex.conj_ofReal,
          ← Complex.exp_conj, Complex.conj_I]
        push_cast; ring_nf
      rw [h0, h1, hm1]
      have hexp_fac : Complex.exp (-(Complex.I * ((θ 1 + θ (-1) : ℝ) : ℂ))) =
          Complex.exp (-(Complex.I * ((2 * θ 0 : ℝ) : ℂ))) *
            Complex.exp (-(Complex.I * (Δθ : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; dsimp [Δθ]; push_cast; ring
      rw [hexp_fac]; push_cast; ring
    rw [hinner, norm_mul, mul_pow]
    have hpref : ‖Complex.exp (-(Complex.I * ((2 * θ 0 : ℝ) : ℂ)))‖ ^ 2 = 1 := by
      have heq : -(Complex.I * ((2 * θ 0 : ℝ) : ℂ)) = ((-2 * θ 0 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [hpref, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hexp_neg : Complex.exp (-(Complex.I * (Δθ : ℂ))) =
        (Real.cos Δθ : ℂ) - (Real.sin Δθ : ℂ) * Complex.I := by
      have heq : -(Complex.I * (Δθ : ℂ)) = ((-Δθ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg, Complex.ofReal_neg]; ring
    rw [hexp_neg]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
      Complex.mul_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one, zero_sub]
    have h1 : (a ^ 2 + 2 * b ^ 2) ^ 2 = 1 := by rw [hsum, one_pow]
    have h2 := Real.cos_sq_add_sin_sq Δθ
    have h3 : (2 * b ^ 2) ^ 2 * (Real.cos Δθ ^ 2 + Real.sin Δθ ^ 2) = (2 * b ^ 2) ^ 2 := by
      rw [h2, mul_one]
    nlinarith [h1, h3]
  exact ⟨hψ_alg, hψ'_trans, hnot_eq, hsame, hip, hΔθ_alg, hΔθ_ne⟩

/-- **Failure of Strict Informational Completeness for `quditTwoBases`**: for every qudit
dimension $d \ge 2$ and every non-degenerate phase assignment $\theta : \mathrm{Fin}\,d \to
\mathbb{R}$, `quditTwoBases d θ` is not strictly informationally complete on $\mathbb{P}_A$
relative to $\mathbb{P}$. -/
theorem not_isStrictlyInfoCompleteWrt_quditTwoBases (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (θ : Fin d → ℝ) (hθ : NonDegenerateAngles θ) :
    ¬ IsStrictlyInfoCompleteWrt (quditTwoBases d θ) (algebraicPureStates (Fin d))
      (pureStates (Fin d)) := by
  intro hstrict
  rcases eq_or_lt_of_le hd with rfl | hd3
  · obtain ⟨hθ_alg, hθ_ne, _⟩ := (nonDegenerateAngles_iff θ).mp hθ
    let ψ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ))
    let ψ' := quditReflectedState 2 θ ψ
    have hneg1 : (-1 : Fin 2) = (1 : Fin 2) := by
      ext; rw [Fin.val_neg]; rfl
    have hsymm : ∀ k : Fin 2, ‖ψ.ofLp (-k)‖ = ‖ψ.ofLp k‖ := fun k ↦ by
      fin_cases k <;> simp [hneg1]
    have hsame : SameMeasurementOutcomes (quditTwoBases 2 θ) ψ ψ' := fun b j ↦ by
      fin_cases b
      · exact (quditReflectedState_same_stdBasis_of_symm 2 θ ψ hsymm j).symm
      · exact (quditReflectedState_same_secondBasis 2 θ ψ j).symm
    have hψ_norm : QuantumInformation.IsNormalizedState ψ := by
      rw [QuantumInformation.isNormalizedState_iff]
      apply norm_eq_one_of_sq_d
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ψ]; norm_num
    have hψ_alg : ψ ∈ algebraicPureStates (Fin 2) := by
      refine ⟨hψ_norm, fun k ↦ ?_⟩
      fin_cases k
      · dsimp [ψ]
        have h35 : (3 / 5 : ℂ) = algebraMap ℚ ℂ (3 / 5) := by norm_num
        rw [h35]
        exact isAlgebraic_algebraMap (3 / 5)
      · dsimp [ψ]
        have h45 : (4 / 5 : ℂ) = algebraMap ℚ ℂ (4 / 5) := by norm_num
        rw [h45]
        exact isAlgebraic_algebraMap (4 / 5)
    have hψ'_pure : ψ' ∈ pureStates (Fin 2) := by
      rw [mem_pureStates_iff, isPureState_iff]
      apply norm_eq_one_of_sq_d
      have hsum_prob :
          ∑ j : Fin 2, basisProb (stdBasis (Fin 2)) ψ' j =
            ∑ j : Fin 2, basisProb (stdBasis (Fin 2)) ψ j :=
        Finset.sum_congr rfl fun j _ ↦ (hsame 0 j).symm
      rw [sum_basisProb_eq_norm_sq, sum_basisProb_eq_norm_sq, hψ_norm.norm_eq_one, one_pow]
        at hsum_prob
      exact hsum_prob
    obtain ⟨γ, hγ⟩ := (globalPhaseEquiv_def _ _).mp (hstrict ψ hψ_alg ψ' hψ'_pure hsame)
    have h0 := congr_fun (congrArg WithLp.ofLp hγ) 0
    have h1 := congr_fun (congrArg WithLp.ofLp hγ) 1
    simp only [PiLp.smul_apply, smul_eq_mul, ψ', quditReflectedState, neg_zero, hneg1, ψ,
      ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, map_div₀, map_ofNat] at h0 h1
    have h35 : ((3 / 5 : ℝ) : ℂ) ≠ 0 := by norm_num
    have h45 : ((4 / 5 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hγ0 : Complex.exp (Complex.I * (γ : ℂ)) =
        Complex.exp (Complex.I * ((θ 0 + θ 0 : ℝ) : ℂ)) :=
      (mul_right_cancel₀ h35 (by simpa using h0)).symm
    have hγ1 : Complex.exp (Complex.I * (γ : ℂ)) =
        Complex.exp (Complex.I * ((θ 1 + θ 1 : ℝ) : ℂ)) :=
      (mul_right_cancel₀ h45 (by simpa using h1)).symm
    have hexp1 : Complex.exp (Complex.I * ((2 * (θ 1 - θ 0) : ℝ) : ℂ)) = 1 := by
      have hdiv := congrArg (· / Complex.exp (Complex.I * ((θ 0 + θ 0 : ℝ) : ℂ)))
        (hγ1.symm.trans hγ0)
      rw [div_self (Complex.exp_ne_zero _), ← Complex.exp_sub] at hdiv
      have hsub : Complex.I * ((θ 1 + θ 1 : ℝ) : ℂ) - Complex.I * ((θ 0 + θ 0 : ℝ) : ℂ) =
          Complex.I * ((2 * (θ 1 - θ 0) : ℝ) : ℂ) := by push_cast; ring
      rwa [hsub] at hdiv
    have hcos1 : Real.cos (2 * (θ 1 - θ 0)) = 1 := by
      have hre := congr_arg Complex.re hexp1
      rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re] at hre
      linarith
    have hne : 2 * (θ 1 - θ 0) ≠ 0 :=
      mul_ne_zero two_ne_zero fun h ↦ hθ_ne 0 1 Fin.zero_lt_one (by linarith)
    have halg : IsAlgebraic ℚ (2 * (θ 1 - θ 0)) :=
      (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).mul ((hθ_alg 1).sub (hθ_alg 0))
    exact Real.transcendental_rat_cos_of_isAlgebraic hne halg (hcos1 ▸ isAlgebraic_one)
  · have h := quditReflected_three_comp_properties d hd3 θ hθ (1 / 3) (2 / 3)
      (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [show (1 / 3 : ℝ) = ((1 / 3 : ℚ) : ℝ) by norm_num]
        exact isAlgebraic_ratCast ℚ (1 / 3))
      (by
        rw [show (2 / 3 : ℝ) = ((2 / 3 : ℚ) : ℝ) by norm_num]
        exact isAlgebraic_ratCast ℚ (2 / 3))
    exact h.2.2.1 (hstrict _ h.1 _ h.2.1.1 h.2.2.2.1)

private def ell2CosRat (t : ℚ) : ℚ := (1 - 2 * t ^ 2) / (1 + 2 * t ^ 2)
private def ell2SinRat (t : ℚ) : ℚ := (2 * t) / (1 + 2 * t ^ 2)

private lemma ell2CosSinRat_sq (t : ℚ) : ell2CosRat t ^ 2 + 2 * ell2SinRat t ^ 2 = 1 := by
  have hd : (1 : ℚ) + 2 * t ^ 2 ≠ 0 := by positivity
  simp only [ell2CosRat, ell2SinRat]
  field_simp [hd]; ring

/-- **Theorem 3 (Part 2) for `quditTwoBases`**: for every qudit dimension $d \ge 2$ and
non-degenerate phase assignment $\theta : \mathrm{Fin}\,d \to \mathbb{R}$, there exist $\beta > 0$
and infinitely many pairwise non-phase-equivalent algebraic pure states $\psi_m \in \mathbb{P}_A$
each paired with a transcendental pure state $\psi'_m \in \mathbb{P}_{\overline{A}}$ having
identical measurement outcomes under `quditTwoBases d θ` and overlap
$\|\langle \psi'_m, \psi_m \rangle\| < 1 - \beta$. -/
theorem quditTwoBases_exists_infinite_nonStrict_with_overlap_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (θ : Fin d → ℝ) (hθ : NonDegenerateAngles θ) :
    ∃ (β : ℝ) (ψ ψ' : ℕ → EuclideanSpace ℂ (Fin d)),
      0 < β ∧
      (∀ m, ψ m ∈ algebraicPureStates (Fin d)) ∧
      (∀ m, ψ' m ∈ transcendentalPureStates (Fin d)) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ¬ GlobalPhaseEquiv (ψ m₁) (ψ m₂)) ∧
      (∀ m, SameMeasurementOutcomes (quditTwoBases d θ) (ψ m) (ψ' m)) ∧
      (∀ m, ‖⟪ψ' m, ψ m⟫_ℂ‖ < 1 - β) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · let e : (Fin 1 → Bool) ≃ Fin 2 := finBoolEquivFinPow 1
    let θq : (Fin 1 → Bool) → ℝ := fun x ↦ θ (e x)
    have hθq : NonDegeneratePairwiseAngles θq := by
      obtain ⟨h1, h2, h3⟩ :=
        (nonDegeneratePairwiseAngles_iff θ).mp ((nonDegenerateAngles_iff_pairwise θ).mp hθ)
      refine (nonDegeneratePairwiseAngles_iff θq).mpr ⟨fun x ↦ h1 (e x),
        fun x y hxy ↦ h2 (e x) (e y) (e.injective.ne hxy), fun x y x' y' hxy hx'y' hp ↦ ?_⟩
      refine h3 (e x) (e y) (e x') (e y') (e.injective.ne hxy) (e.injective.ne hx'y') fun heq ↦ ?_
      apply hp; ext z
      have hz := Finset.ext_iff.mp heq (e z)
      simp only [Finset.mem_insert, Finset.mem_singleton, e.injective.eq_iff] at hz ⊢
      exact hz
    obtain ⟨β, ψq, ψq', hβ, hψq_alg, hψq'_trans, hneq, hsame_q, hip_q⟩ :=
      qubitTwoBases_exists_infinite_nonStrict_with_overlap_bound 1 θq hθq
    let ψ : ℕ → EuclideanSpace ℂ (Fin 2) := fun m ↦ qubitEquivQudit 1 (ψq m)
    let ψ' : ℕ → EuclideanSpace ℂ (Fin 2) := fun m ↦ qubitEquivQudit 1 (ψq' m)
    have hbasis1 : ∀ (φ : QuantumInformation.QubitSpace 1) (j : Fin 2),
        basisProb (quditSecondBasis 2 θ) (qubitEquivQudit 1 φ) j =
          basisProb (qubitSecondBasis 1 θq) φ (e.symm j) := by
      intro φ j
      rw [basisProb_quditSecondBasis, qubitSecondBasis_def, basisProb_unitaryBasis]
      let u₁ := diagPhaseLinearMap (fun k ↦ -θ k) (qubitEquivQudit 1 φ)
      let u₂ := diagPhaseLinearMap (fun x ↦ -θq x) φ
      have hcoord : ∀ x : Fin 1 → Bool, u₁.ofLp (e x) = u₂.ofLp x := fun x ↦ by
        simp only [u₁, u₂, diagPhaseLinearMap_apply, qubitEquivQudit_apply, e,
          Equiv.symm_apply_apply, θq]
      rw [stdBasis_def, stdBasis_def, EuclideanSpace.basisFun_inner,
        EuclideanSpace.basisFun_inner, qftEquiv_symm_apply]
      change ‖∑ k : Fin 2, star (qftEntry 2 k j) * u₁.ofLp k‖ ^ 2 =
        ‖((hadamardTensorEquiv 1).symm ((qubitDiagPhaseEquiv θq).symm φ)).ofLp (e.symm j)‖ ^ 2
      rw [hadamardTensorEquiv_symm, hadamardTensorEquiv_apply, hadamardTensorLinearMap_apply]
      change ‖∑ k : Fin 2, star (qftEntry 2 k j) * u₁.ofLp k‖ ^ 2 =
        ‖((Real.sqrt (2 ^ 1 : ℝ) : ℝ)⁻¹ : ℂ) *
          ∑ y : Fin 1 → Bool, ((-1 : ℂ) ^ bitDot (e.symm j) y) * u₂.ofLp y‖ ^ 2
      have hsum_eq : (∑ k : Fin 2, star (qftEntry 2 k j) * u₁.ofLp k) =
          ((Real.sqrt (2 : ℝ) : ℝ)⁻¹ : ℂ) *
            ∑ y : Fin 1 → Bool, ((-1 : ℂ) ^ bitDot (e.symm j) y) * u₂.ofLp y := by
        rw [Finset.mul_sum]
        refine (Fintype.sum_equiv e _ _ fun y ↦ ?_).symm
        rw [hcoord y, star_qftEntry]
        have he0 : e (fun _ ↦ false) = 0 := finBoolEquivFinPow_false 1
        have he1 : e (fun _ ↦ true) = 1 := rfl
        have hej : e.symm (0 : Fin 2) = (fun _ ↦ false) := e.symm_apply_eq.mpr he0.symm
        have hej1 : e.symm (1 : Fin 2) = (fun _ ↦ true) := e.symm_apply_eq.mpr he1.symm
        have hy' : y = fun _ ↦ y 0 := by ext i; fin_cases i; rfl
        have hey : e y = if y 0 then 1 else 0 := by
          by_cases hy : y 0
          · have hy1 : y = fun _ ↦ true := by rw [hy']; ext; exact hy
            simp [hy1, he1]
          · have hy0 : y = fun _ ↦ false := by rw [hy']; ext; exact Bool.eq_false_iff.mpr hy
            simp [hy0, he0]
        fin_cases j
        · simp [hey, bitDot_apply, hej]
        · dsimp only
          have h1eq : (⟨1, by decide⟩ : Fin 2) = (1 : Fin 2) := rfl
          have hbd : bitDot (fun _ : Fin 1 ↦ true) y = if y 0 then 1 else 0 := by
            rw [bitDot_apply, Fin.sum_univ_one]; simp
          rw [h1eq, hej1, hbd]
          by_cases hy : y 0
          · have hpi1 : Complex.exp (-(2 * Real.pi * Complex.I / 2)) = -1 := by
              have harg : -(2 * Real.pi * Complex.I / 2) = -(Real.pi * Complex.I) := by ring
              rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
            simp [hey, hy, hpi1]
          · simp [hey, hy]
      rw [hsum_eq]; simp
    refine ⟨β, ψ, ψ', hβ, ?_, ?_, ?_, ?_, ?_⟩
    · intro m; exact (qubitEquivQudit_mem_algebraicPureStates_iff 1 (ψq m)).mpr (hψq_alg m)
    · intro m
      refine ⟨(qubitEquivQudit_isNormalizedState_iff 1 (ψq' m)).mpr (hψq'_trans m).1, fun h ↦ ?_⟩
      exact (hψq'_trans m).2 ((qubitEquivQudit_isAlgebraicState_iff 1 (ψq' m)).mp h)
    · intro m₁ m₂ hm heq
      apply hneq m₁ m₂ hm
      obtain ⟨γ, hγ⟩ := (globalPhaseEquiv_def _ _).mp heq
      refine (globalPhaseEquiv_def _ _).mpr ⟨γ, ?_⟩
      apply (qubitEquivQudit 1).injective
      simpa [LinearIsometryEquiv.map_smul] using hγ
    · intro m b j
      fin_cases b
      · change basisProb (stdBasis (Fin 2)) (ψ m) j =
          basisProb (stdBasis (Fin 2)) (ψ' m) j
        have h0 := hsame_q m 0 (e.symm j)
        simp only [qubitTwoBases_zero, basisProb_apply, stdBasis_def,
          EuclideanSpace.basisFun_inner] at h0
        simp only [basisProb_apply, stdBasis_def, EuclideanSpace.basisFun_inner, ψ, ψ',
          qubitEquivQudit_apply]
        simpa [e] using h0
      · change basisProb (quditSecondBasis 2 θ) (ψ m) j =
          basisProb (quditSecondBasis 2 θ) (ψ' m) j
        exact (hbasis1 (ψq m) j).trans ((hsame_q m 1 (e.symm j)).trans (hbasis1 (ψq' m) j).symm)
    · intro m
      have hip : ⟪ψ' m, ψ m⟫_ℂ = ⟪ψq' m, ψq m⟫_ℂ :=
        (qubitEquivQudit 1).inner_map_map (ψq' m) (ψq m)
      rw [hip]; exact hip_q m
  · let a : ℕ → ℝ := fun m ↦ (ell2CosRat (pythRatParam m) : ℝ)
    let b : ℕ → ℝ := fun m ↦ (ell2SinRat (pythRatParam m) : ℝ)
    have ha_bounds : ∀ m, (47 / 97 : ℝ) ≤ a m ∧ a m ≤ 1 := fun m ↦ by
      obtain ⟨hlt, hle⟩ := pythRatParam_bounds m
      have hd_pos : (0 : ℝ) < 1 + 2 * (pythRatParam m : ℝ) ^ 2 := by positivity
      have hnum : 1 - 2 * (5 / 12 : ℝ) ^ 2 ≤ 1 - 2 * (pythRatParam m : ℝ) ^ 2 := by nlinarith
      have hden : 1 + 2 * (pythRatParam m : ℝ) ^ 2 ≤ 1 + 2 * (5 / 12 : ℝ) ^ 2 := by nlinarith
      have hq1 : (47 / 97 : ℝ) * (1 + 2 * (5 / 12 : ℝ) ^ 2) ≤
          1 - 2 * (5 / 12 : ℝ) ^ 2 := by norm_num
      have ha_eq : a m = (1 - 2 * (pythRatParam m : ℝ) ^ 2) /
          (1 + 2 * (pythRatParam m : ℝ) ^ 2) := by
        dsimp [a, ell2CosRat]; push_cast; rfl
      rw [ha_eq]
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hd_pos]; nlinarith [hnum, hden, hq1]
      · rw [div_le_one hd_pos]; nlinarith [sq_nonneg (pythRatParam m : ℝ)]
    have hb_bounds : ∀ m, (48 / 97 : ℝ) ≤ b m := fun m ↦ by
      obtain ⟨hlt, hle⟩ := pythRatParam_bounds m
      have hd_pos : (0 : ℝ) < 1 + 2 * (pythRatParam m : ℝ) ^ 2 := by positivity
      have hden : 1 + 2 * (pythRatParam m : ℝ) ^ 2 ≤ 1 + 2 * (5 / 12 : ℝ) ^ 2 := by nlinarith
      have hq1 : (48 / 97 : ℝ) * (1 + 2 * (5 / 12 : ℝ) ^ 2) ≤ 2 * (1 / 3 : ℝ) := by norm_num
      have hb_eq : b m = (2 * (pythRatParam m : ℝ)) / (1 + 2 * (pythRatParam m : ℝ) ^ 2) := by
        dsimp [b, ell2SinRat]; push_cast; rfl
      rw [hb_eq, le_div_iff₀ hd_pos]
      nlinarith [hlt, hden, hq1]
    have hsum_sq : ∀ m, a m ^ 2 + 2 * b m ^ 2 = 1 := fun m ↦ by
      have hq := congr_arg (Rat.cast (K := ℝ)) (ell2CosSinRat_sq (pythRatParam m))
      simpa [a, b] using hq
    let ψ : ℕ → EuclideanSpace ℂ (Fin d) := fun m ↦
      WithLp.toLp 2 (fun k : Fin d ↦
        if k = 0 then (a m : ℂ) else if k = 1 ∨ k = -1 then (b m : ℂ) else 0)
    let ψ' : ℕ → EuclideanSpace ℂ (Fin d) := fun m ↦ quditReflectedState d θ (ψ m)
    have hprop := fun m ↦ quditReflected_three_comp_properties d hd3 θ hθ (a m) (b m)
      (by linarith [(ha_bounds m).1]) (by linarith [hb_bounds m]) (hsum_sq m)
      (isAlgebraic_ratCast ℚ (A := ℝ) (ell2CosRat (pythRatParam m)))
      (isAlgebraic_ratCast ℚ (A := ℝ) (ell2SinRat (pythRatParam m)))
    let Δθ := θ 1 + θ (-1) - 2 * θ 0
    have hΔθ_alg : IsAlgebraic ℚ Δθ := (hprop 0).2.2.2.2.2.1
    have hΔθ_ne : Δθ ≠ 0 := (hprop 0).2.2.2.2.2.2
    have hcos_lt : Real.cos Δθ < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 ↦ ?_
      exact Real.transcendental_rat_cos_of_isAlgebraic hΔθ_ne hΔθ_alg (h1 ▸ isAlgebraic_one)
    let c : ℝ := 4 * (47 / 97) ^ 2 * (48 / 97) ^ 2 * (1 - Real.cos Δθ)
    have hc_pos : 0 < c := by have h1 := sub_pos.mpr hcos_lt; positivity
    have hc_le_one : c ≤ 1 := by
      dsimp [c]
      have h2 : 1 - Real.cos Δθ ≤ 2 := by linarith [Real.neg_one_le_cos Δθ]
      have hval : 4 * (47 / 97 : ℝ) ^ 2 * (48 / 97 : ℝ) ^ 2 * 2 ≤ 1 := by norm_num
      nlinarith [hval, h2]
    let β : ℝ := (1 - Real.sqrt (1 - c)) / 2
    have hβ_pos : 0 < β := by
      dsimp [β]
      have hlt : Real.sqrt (1 - c) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
      linarith
    refine ⟨β, ψ, ψ', hβ_pos, fun m ↦ (hprop m).1, fun m ↦ (hprop m).2.1, ?_,
      fun m ↦ (hprop m).2.2.2.1, ?_⟩
    · intro m₁ m₂ hm heq
      have h0 := basisProb_eq_of_globalPhaseEquiv (stdBasis (Fin d)) heq 0
      simp only [basisProb_apply, stdBasis_def, EuclideanSpace.basisFun_inner, ψ, ite_true,
        Complex.norm_real, Real.norm_eq_abs, sq_abs] at h0
      have ha_eq : a m₁ = a m₂ :=
        (sq_eq_sq₀ (by linarith [(ha_bounds m₁).1]) (by linarith [(ha_bounds m₂).1])).mp h0
      have hq_eq : ell2CosRat (pythRatParam m₁) = ell2CosRat (pythRatParam m₂) :=
        Rat.cast_injective ha_eq
      have ht1_nn : (0 : ℚ) ≤ pythRatParam m₁ := by
        exact_mod_cast (by linarith [(pythRatParam_bounds m₁).1] : (0 : ℝ) ≤ pythRatParam m₁)
      have ht2_nn : (0 : ℚ) ≤ pythRatParam m₂ := by
        exact_mod_cast (by linarith [(pythRatParam_bounds m₂).1] : (0 : ℝ) ≤ pythRatParam m₂)
      have hsq_eq : pythRatParam m₁ ^ 2 = pythRatParam m₂ ^ 2 := by
        have hd1 : (1 : ℚ) + 2 * pythRatParam m₁ ^ 2 ≠ 0 := by positivity
        have hd2 : (1 : ℚ) + 2 * pythRatParam m₂ ^ 2 ≠ 0 := by positivity
        simp only [ell2CosRat] at hq_eq
        rw [div_eq_div_iff hd1 hd2] at hq_eq
        linarith
      exact hm (pythRatParam_injective ((sq_eq_sq₀ ht1_nn ht2_nn).mp hsq_eq))
    · intro m
      have hsq_ip := (hprop m).2.2.2.2.1
      have h1 : 0 < 1 - Real.cos Δθ := sub_pos.mpr hcos_lt
      have ha_sq : (47 / 97 : ℝ) ^ 2 ≤ a m ^ 2 := by have := (ha_bounds m).1; nlinarith
      have hb_sq : (48 / 97 : ℝ) ^ 2 ≤ b m ^ 2 := by have := hb_bounds m; nlinarith
      have hprod_ge : 4 * (47 / 97 : ℝ) ^ 2 * (48 / 97 : ℝ) ^ 2 ≤ 4 * a m ^ 2 * b m ^ 2 := by
        nlinarith [ha_sq, hb_sq]
      have hsub_ge : c ≤ 4 * a m ^ 2 * b m ^ 2 * (1 - Real.cos Δθ) := by
        dsimp [c]; exact mul_le_mul_of_nonneg_right hprod_ge h1.le
      have hsq_le : ‖⟪ψ' m, ψ m⟫_ℂ‖ ^ 2 ≤ 1 - c := by linarith [hsq_ip]
      have hsqrt : ‖⟪ψ' m, ψ m⟫_ℂ‖ ≤ Real.sqrt (1 - c) :=
        le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
          (by rw [Real.sq_sqrt (by linarith [hc_le_one])]; exact hsq_le)
      dsimp [β] at hβ_pos ⊢; linarith

/-- Counterexample at $d = 2$ showing that $\theta_0 \ne \theta_1$ cannot be omitted from
conditions A.1–A.2: for $\theta = (0, 0)$, both A.1 and A.2 hold (with
$\theta_0 = 0$), yet `quditTwoBases 2 (fun _ ↦ 0)` fails to distinguish the algebraic pure states
$(|0\rangle + i|1\rangle)/\sqrt{2}$ and $(|0\rangle - i|1\rangle)/\sqrt{2}$ in $\mathbb{P}_A$. -/
theorem not_isInfoCompleteWrt_quditTwoBases_two_const :
    let θ : Fin 2 → ℝ := fun _ ↦ 0
    (∀ i, IsAlgebraic ℚ (θ i)) ∧
    (∀ s l s' l' : Fin 2,
      s < l → s' < l' → (s, l) ≠ (s', l') → |θ s - θ l| ≠ |θ s' - θ l'|) ∧
    ¬ IsInfoCompleteWrt (quditTwoBases 2 θ) (algebraicPureStates (Fin 2)) := by
  refine ⟨fun _ ↦ isAlgebraic_zero, ?_, fun hIC ↦ ?_⟩
  · intro s l s' l' hsl hs'l' hne
    fin_cases s <;> fin_cases l <;> fin_cases s' <;> fin_cases l' <;> simp_all
  · let c : ℂ := ((Real.sqrt (2 : ℝ) : ℝ)⁻¹ : ℂ)
    let ψ₁ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then c else c * Complex.I)
    let ψ₂ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then c else -(c * Complex.I))
    have hc_norm : ‖c‖ ^ 2 = 1 / 2 := by
      dsimp [c]; rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hc_alg : IsAlgebraic ℚ c := by
      have hsq : IsAlgebraic ℚ ((Real.sqrt (2 : ℝ)) ^ 2) := by
        rw [Real.sq_sqrt (by norm_num)]; exact isAlgebraic_natCast 2
      exact ((hsq.of_pow two_pos).algebraMap (A := ℂ)).inv
    have hI_alg : IsAlgebraic ℚ Complex.I :=
      isAlgebraic_iff_re_im.mpr ⟨by simp [isAlgebraic_zero], by simp [isAlgebraic_one]⟩
    have hψ₁ : ψ₁ ∈ algebraicPureStates (Fin 2) := by
      refine ⟨?_, fun k ↦ ?_⟩
      · rw [QuantumInformation.isNormalizedState_iff]
        have hsq : ‖ψ₁‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [ψ₁, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false,
            norm_mul, Complex.norm_I, mul_one, hc_norm]; norm_num
        nlinarith [norm_nonneg ψ₁]
      · fin_cases k <;> simp [ψ₁, hc_alg, hc_alg.mul hI_alg]
    have hψ₂ : ψ₂ ∈ algebraicPureStates (Fin 2) := by
      refine ⟨?_, fun k ↦ ?_⟩
      · rw [QuantumInformation.isNormalizedState_iff]
        have hsq : ‖ψ₂‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [ψ₂, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false,
            norm_neg, norm_mul, Complex.norm_I, mul_one, hc_norm]; norm_num
        nlinarith [norm_nonneg ψ₂]
      · fin_cases k <;> simp [ψ₂, hc_alg, (hc_alg.mul hI_alg).neg]
    have hψ₂_eq : ψ₂ = quditReflectedState 2 (fun _ ↦ 0) ψ₁ := by
      ext k; fin_cases k <;> simp [quditReflectedState, ψ₁, ψ₂, c]
    have hsame : SameMeasurementOutcomes (quditTwoBases 2 (fun _ ↦ 0)) ψ₁ ψ₂ := by
      intro b j
      rw [hψ₂_eq]
      fin_cases b
      · change basisProb (stdBasis (Fin 2)) ψ₁ j =
          basisProb (stdBasis (Fin 2)) (quditReflectedState 2 (fun _ ↦ 0) ψ₁) j
        refine (quditReflectedState_same_stdBasis_of_symm 2 (fun _ ↦ 0) ψ₁ (fun k ↦ ?_) j).symm
        fin_cases k <;> rfl
      · change basisProb (quditSecondBasis 2 (fun _ ↦ 0)) ψ₁ j =
          basisProb (quditSecondBasis 2 (fun _ ↦ 0)) (quditReflectedState 2 (fun _ ↦ 0) ψ₁) j
        exact (quditReflectedState_same_secondBasis 2 (fun _ ↦ 0) ψ₁ j).symm
    obtain ⟨γ, hγ⟩ := (globalPhaseEquiv_def ψ₁ ψ₂).mp (hIC ψ₁ hψ₁ ψ₂ hψ₂ hsame)
    have h0 := congr_fun (congrArg WithLp.ofLp hγ) 0
    have h1 := congr_fun (congrArg WithLp.ofLp hγ) 1
    simp only [PiLp.smul_apply, smul_eq_mul, ψ₁, ψ₂, ite_true, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, ite_false] at h0 h1
    have hc_ne : c ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
    have hexp1 : Complex.exp (Complex.I * (γ : ℂ)) = 1 :=
      (mul_right_cancel₀ hc_ne (by simpa using h0)).symm
    rw [hexp1, one_mul] at h1
    exact mul_ne_zero two_ne_zero (mul_ne_zero hc_ne Complex.I_ne_zero) (by linear_combination -h1)

end QuditNonStrictness

end Papers.arxiv_2501_17061
