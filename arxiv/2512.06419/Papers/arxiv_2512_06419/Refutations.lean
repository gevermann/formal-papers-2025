/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sujoy Majumder,
   Nabadwip Sarkar, Ming-Sheng Liu, "Multidimensional analogues of the improved Bohr's
   inequality", arXiv:2512.06419, https://arxiv.org/abs/2512.06419. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06419.Defs
public import Papers.arxiv_2512_06419.Background1D
public import Papers.arxiv_2512_06419.PolydiskLemmas
public import PaperLib.Analysis.SeveralComplexVariables.BohrRadius.Defs

/-!
# Literal Statement Refutations for `arXiv:2512.06419`

Formalizes zero-`sorry`, standard-Lean-axioms disproofs of the literal statement errors in
`arXiv:2512.06419` (`P4-Aha_Maj_Sar-25-11-2025.tex`):

1. **Weak $\mathbb{P}\Delta(0; 1/n)$ hypothesis error (`L195–196, L207, L213`)**: a $2048$-variable
   Walsh–Hadamard bilinear form `walshFun` is entire, satisfies $|f(z)| \le 1$ on
   $\mathbb{P}\Delta(0; 1/n)$, yet violates Theorems 2.1, 2.2, and 2.3 (both repaired and literal
   functionals) on $z_j = \rho$ with $r_j = |z_j|$.
2. **Double-counted $|a_0|$ in printed $\mathcal{B}(z, r)$ and $\mathcal{C}_f(r)$ (`L208, L215`)**:
   `functionalB_literal` and `functionalC_literal` fail even under `IsBoundedByOneOnPolydisc n f`
   at $f \equiv 4/5$, $z = 0$, $r = 0$ for every $n \ge 1$.

For the dimension-$n \ge 2$ extremal failures and non-sharpness proofs, see
`Papers/arxiv_2512_06419/ExtremalRefutations.lean` and
`Papers/arxiv_2512_06419/NonSharpness.lean`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open Finset.Nat (antidiagonalTuple mem_antidiagonalTuple)
open scoped ComplexConjugate

namespace Papers.arxiv_2512_06419

/-! ### Section 1: Walsh–Hadamard Counterexample to the `PΔ(0; 1/n)` Hypothesis (E1) -/

private abbrev WalshBits := Fin 10 → Bool

private noncomputable def walshEquiv : WalshBits ≃ Fin 1024 :=
  Fintype.equivFinOfCardEq (by norm_num [Fintype.card_fun])

private noncomputable def leftIdx (u : WalshBits) : Fin 2048 :=
  ⟨(walshEquiv u).1, Nat.lt_trans (walshEquiv u).isLt (by norm_num)⟩

private noncomputable def rightIdx (v : WalshBits) : Fin 2048 :=
  ⟨1024 + (walshEquiv v).1, by have := (walshEquiv v).isLt; omega⟩

private lemma leftIdx_injective : Function.Injective leftIdx := fun _ _ h ↦ by
  apply walshEquiv.injective
  apply Fin.ext
  simpa [leftIdx] using congrArg Fin.val h

private lemma rightIdx_injective : Function.Injective rightIdx := fun _ _ h ↦ by
  apply walshEquiv.injective
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp [rightIdx] at this
  omega

private lemma leftIdx_ne_rightIdx (u v : WalshBits) : leftIdx u ≠ rightIdx v := by
  intro h
  have hu := (walshEquiv u).isLt
  have := congrArg Fin.val h
  dsimp [leftIdx, rightIdx] at this
  omega

private def walshBit (a b : Bool) : ℝ := if a && b then -1 else 1

private def walshSign (u v : WalshBits) : ℝ := ∏ i : Fin 10, walshBit (u i) (v i)

private lemma abs_walshSign (u v : WalshBits) : |walshSign u v| = 1 := by
  rw [walshSign, Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  cases u i <;> cases v i <;> simp [walshBit]

private lemma sum_bool_walshBit_mul (b₁ b₂ : Bool) :
    ∑ a : Bool, walshBit a b₁ * walshBit a b₂ = if b₁ = b₂ then 2 else 0 := by
  cases b₁ <;> cases b₂ <;> norm_num [walshBit, Fintype.sum_bool]

private lemma sum_walshSign_mul (v w : WalshBits) :
    ∑ u : WalshBits, walshSign u v * walshSign u w = if v = w then 1024 else 0 := by
  have hprod : (∑ u : WalshBits, walshSign u v * walshSign u w) =
      ∏ i : Fin 10, ∑ b : Bool, walshBit b (v i) * walshBit b (w i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [walshSign, Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [sum_bool_walshBit_mul]
  by_cases hvw : v = w
  · subst hvw; simp; norm_num
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hvw
    simp only [hvw, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private noncomputable def walshDeg (u v : WalshBits) : Fin 2048 →₀ ℕ :=
  Finsupp.single (leftIdx u) 1 + Finsupp.single (rightIdx v) 1

private lemma walshDeg_injective :
    Function.Injective (fun p : WalshBits × WalshBits ↦ walshDeg p.1 p.2) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  have hL : walshDeg u₁ v₁ (leftIdx u₁) = walshDeg u₂ v₂ (leftIdx u₁) :=
    congrArg (· (leftIdx u₁)) h
  simp only [walshDeg, Finsupp.add_apply, Finsupp.single_apply,
    (leftIdx_ne_rightIdx u₁ v₁).symm, ↓reduceIte, add_zero] at hL
  have hu : u₁ = u₂ := by
    by_cases h1 : leftIdx u₂ = leftIdx u₁
    · exact (leftIdx_injective h1).symm
    · have h2 : rightIdx v₂ ≠ leftIdx u₁ := (leftIdx_ne_rightIdx u₁ v₂).symm
      simp [h1, h2] at hL
  subst hu
  have hR : walshDeg u₁ v₁ (rightIdx v₁) = walshDeg u₁ v₂ (rightIdx v₁) :=
    congrArg (· (rightIdx v₁)) h
  simp only [walshDeg, Finsupp.add_apply, Finsupp.single_apply,
    leftIdx_ne_rightIdx u₁ v₁, ↓reduceIte, zero_add] at hR
  have hv : v₁ = v₂ := by
    by_cases h1 : rightIdx v₂ = rightIdx v₁
    · exact (rightIdx_injective h1).symm
    · simp [h1] at hR
  exact Prod.ext rfl hv

private noncomputable def walshPoly : MvPolynomial (Fin 2048) ℂ :=
  ∑ u : WalshBits, ∑ v : WalshBits,
    MvPolynomial.monomial (walshDeg u v) (128 * (walshSign u v : ℂ))

private noncomputable def walshFun (z : Fin 2048 → ℂ) : ℂ :=
  MvPolynomial.eval z walshPoly

private lemma walshFun_eq (z : Fin 2048 → ℂ) :
    walshFun z = 128 * ∑ u : WalshBits,
      z (leftIdx u) * ∑ v : WalshBits, (walshSign u v : ℂ) * z (rightIdx v) := by
  simp only [walshFun, walshPoly, map_sum, MvPolynomial.eval_monomial]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hprod : (walshDeg u v).prod (fun j e ↦ z j ^ e) = z (leftIdx u) * z (rightIdx v) := by
    rw [walshDeg, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun j e ↦ z j ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun j e ↦ z j ^ e) (pow_zero _), pow_one, pow_one]
  rw [hprod]; ring

private lemma walshFun_differentiableOn :
    DifferentiableOn ℂ walshFun (Complex.lpUnitBall ⊤ 2048) := by
  have hd : Differentiable ℂ walshFun := by
    rw [show walshFun = fun z : Fin 2048 → ℂ ↦ 128 * ∑ u : WalshBits,
        z (leftIdx u) * ∑ v : WalshBits, (walshSign u v : ℂ) * z (rightIdx v) from
      funext walshFun_eq]
    fun_prop
  exact hd.differentiableOn

private lemma walshFun_norm_le_one {z : Fin 2048 → ℂ}
    (hz : z ∈ scaledPolydisc 2048 (1 / (2048 : ℝ))) : ‖walshFun z‖ ≤ 1 := by
  have hzb : ∀ j : Fin 2048, ‖z j‖ ≤ 1 / (2048 : ℝ) := fun j ↦
    (mem_scaledPolydisc_iff.mp hz j).le
  let x : WalshBits → ℂ := fun u ↦ z (leftIdx u)
  let y : WalshBits → ℂ := fun v ↦ z (rightIdx v)
  let S : WalshBits → ℂ := fun u ↦ ∑ v : WalshBits, (walshSign u v : ℂ) * y v
  have hx_sq : ∑ u : WalshBits, ‖x u‖ ^ 2 ≤ 1 / (4096 : ℝ) := by
    calc ∑ u : WalshBits, ‖x u‖ ^ 2
        ≤ ∑ _ : WalshBits, (1 / (2048 : ℝ)) ^ 2 := Finset.sum_le_sum fun u _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hzb (leftIdx u)) 2
      _ = 1 / 4096 := by
          rw [Finset.sum_const, Finset.card_univ, show Fintype.card WalshBits = 1024 by
            norm_num [Fintype.card_fun], nsmul_eq_mul]
          norm_num
  have hS_complex : ∑ u : WalshBits, S u * starRingEnd ℂ (S u) =
      (1024 : ℂ) * ∑ v : WalshBits, y v * starRingEnd ℂ (y v) := by
    have hstep (u : WalshBits) : S u * starRingEnd ℂ (S u) =
        ∑ v : WalshBits, ∑ w : WalshBits,
          ((walshSign u v * walshSign u w : ℝ) : ℂ) * (y v * starRingEnd ℂ (y w)) := by
      simp only [S, map_sum, map_mul, Complex.conj_ofReal]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      push_cast; ring
    simp_rw [hstep]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hinner : (∑ u : WalshBits, ∑ w : WalshBits,
        ((walshSign u v * walshSign u w : ℝ) : ℂ) * (y v * starRingEnd ℂ (y w))) =
        ∑ w : WalshBits, (∑ u : WalshBits, ((walshSign u v * walshSign u w : ℝ) : ℂ)) *
          (y v * starRingEnd ℂ (y w)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [Finset.sum_mul]
    rw [hinner]
    refine (Finset.sum_eq_single v (fun w _ hne ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ v) h)).trans ?_
    · have h0 : (∑ u : WalshBits, ((walshSign u v * walshSign u w : ℝ) : ℂ)) = 0 := by
        rw [← Complex.ofReal_sum, sum_walshSign_mul]
        simp [hne.symm]
      rw [h0, zero_mul]
    · have h1 : (∑ u : WalshBits, ((walshSign u v * walshSign u v : ℝ) : ℂ)) = (1024 : ℂ) := by
        rw [← Complex.ofReal_sum, sum_walshSign_mul]
        simp
      rw [h1]
  have hS_sq : ∑ u : WalshBits, ‖S u‖ ^ 2 ≤ 1 / (4 : ℝ) := by
    have heq : (∑ u : WalshBits, ‖S u‖ ^ 2) = 1024 * ∑ v : WalshBits, ‖y v‖ ^ 2 := by
      have hre := congrArg Complex.re hS_complex
      simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        ← Complex.ofReal_sum, show (1024 : ℂ) = ((1024 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_mul] at hre
      exact hre
    rw [heq]
    calc (1024 : ℝ) * ∑ v : WalshBits, ‖y v‖ ^ 2
        ≤ 1024 * ∑ _ : WalshBits, (1 / (2048 : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun v _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hzb (rightIdx v)) 2)
          (by norm_num)
      _ = 1 / 4 := by
          rw [Finset.sum_const, Finset.card_univ, show Fintype.card WalshBits = 1024 by
            norm_num [Fintype.card_fun], nsmul_eq_mul]
          norm_num
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun u ↦ ‖x u‖) (fun u ↦ ‖S u‖)
  have hsum_sq : (∑ u : WalshBits, ‖x u‖ * ‖S u‖) ^ 2 ≤ (1 / (128 : ℝ)) ^ 2 :=
    hcs.trans ((mul_le_mul hx_sq hS_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by norm_num)).trans_eq (by norm_num))
  have hsum_le : ∑ u : WalshBits, ‖x u‖ * ‖S u‖ ≤ 1 / (128 : ℝ) := by
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset WalshBits))
      fun u _ ↦ mul_nonneg (norm_nonneg (x u)) (norm_nonneg (S u))]
  rw [walshFun_eq, norm_mul, show ‖(128 : ℂ)‖ = 128 by norm_num]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_))
    (by norm_num)).trans (by linarith)
  simpa only [norm_mul] using le_rfl

private noncomputable def walshAlpha (u v : WalshBits) : Fin 2048 → ℕ :=
  fun j ↦ walshDeg u v j

private lemma walshAlpha_mem_antidiagonalTuple (u v : WalshBits) :
    walshAlpha u v ∈ antidiagonalTuple 2048 2 := by
  rw [mem_antidiagonalTuple]
  simp [walshAlpha, walshDeg, Finset.sum_add_distrib]

private lemma walshAlpha_injective :
    Function.Injective (fun p : WalshBits × WalshBits ↦ walshAlpha p.1 p.2) := fun _ _ h ↦
  walshDeg_injective (Finsupp.ext (congrFun h))

private lemma norm_holomorphicTaylorCoeff_walshFun (u₀ v₀ : WalshBits) :
    ‖Complex.holomorphicTaylorCoeff walshFun 0 (walshAlpha u₀ v₀)‖ = 128 := by
  rw [show walshFun = fun z ↦ MvPolynomial.eval z walshPoly from rfl,
    Complex.holomorphicTaylorCoeff_mvPolynomial_eval]
  have hsym : Finsupp.equivFunOnFinite.symm (walshAlpha u₀ v₀) = walshDeg u₀ v₀ :=
    Finsupp.ext fun _ ↦ rfl
  rw [hsym, walshPoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hval : (∑ u : WalshBits, ∑ v : WalshBits,
      if walshDeg u v = walshDeg u₀ v₀ then 128 * (walshSign u v : ℂ) else 0) =
      128 * (walshSign u₀ v₀ : ℂ) := by
    refine (Finset.sum_eq_single u₀ (fun u _ hu ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ u₀) h)).trans ?_
    · refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hne : walshDeg u v ≠ walshDeg u₀ v₀ := fun h ↦
        hu (congrArg Prod.fst (walshDeg_injective (a₁ := (u, v)) (a₂ := (u₀, v₀)) h))
      simp only [hne, ↓reduceIte]
    · refine (Finset.sum_eq_single v₀ (fun v _ hv ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ v₀) h)).trans (by simp)
      have hne : walshDeg u₀ v ≠ walshDeg u₀ v₀ := fun h ↦
        hv (congrArg Prod.snd (walshDeg_injective (a₁ := (u₀, v)) (a₂ := (u₀, v₀)) h))
      simp only [hne, ↓reduceIte]
  rw [hval, norm_mul, show ‖(128 : ℂ)‖ = 128 by norm_num, Complex.norm_real,
    Real.norm_eq_abs, abs_walshSign, mul_one]

private lemma polydiscTailMajorant_walshFun_sum_ge {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    (134217728 : ℝ) * ρ ^ 2 ≤ ∑ α ∈ antidiagonalTuple 2048 2,
      ‖Complex.holomorphicTaylorCoeff walshFun 0 α‖ *
        ∏ j : Fin 2048, ‖(fun _ : Fin 2048 ↦ (ρ : ℂ)) j‖ ^ α j := by
  let g : (Fin 2048 → ℕ) → ℝ := fun α ↦
    ‖Complex.holomorphicTaylorCoeff walshFun 0 α‖ *
      ∏ j : Fin 2048, ‖(fun _ : Fin 2048 ↦ (ρ : ℂ)) j‖ ^ α j
  change (134217728 : ℝ) * ρ ^ 2 ≤ ∑ α ∈ antidiagonalTuple 2048 2, g α
  have hg_nn (α : Fin 2048 → ℕ) : 0 ≤ g α :=
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hlhs : (134217728 : ℝ) * ρ ^ 2 = ∑ u : WalshBits, ∑ v : WalshBits, g (walshAlpha u v) := by
    have hterm (u v : WalshBits) : g (walshAlpha u v) = 128 * ρ ^ 2 := by
      dsimp [g]
      rw [norm_holomorphicTaylorCoeff_walshFun]
      have hp : (∏ j : Fin 2048, ‖(fun _ : Fin 2048 ↦ (ρ : ℂ)) j‖ ^ (walshAlpha u v j)) =
          ρ ^ 2 := by
        simp_rw [Complex.norm_of_nonneg hρ0, Finset.prod_pow_eq_pow_sum,
          mem_antidiagonalTuple.mp (walshAlpha_mem_antidiagonalTuple u v)]
      rw [hp]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ,
      show Fintype.card WalshBits = 1024 by norm_num [Fintype.card_fun], nsmul_eq_mul]
    rw [← mul_assoc, ← mul_assoc]
    norm_num
  have hsum_eq : (∑ u : WalshBits, ∑ v : WalshBits, g (walshAlpha u v)) =
      ∑ α ∈ antidiagonalTuple 2048 2,
        ∑ u : WalshBits, ∑ v : WalshBits, (if walshAlpha u v = α then g α else 0) := by
    have heach (u v : WalshBits) : g (walshAlpha u v) =
        ∑ α ∈ antidiagonalTuple 2048 2, (if walshAlpha u v = α then g α else 0) := by
      rw [Finset.sum_ite_eq, ite_eq_left (walshAlpha_mem_antidiagonalTuple u v)]
    simp_rw [heach]
    calc ∑ u : WalshBits, ∑ v : WalshBits,
          ∑ α ∈ antidiagonalTuple 2048 2, (if walshAlpha u v = α then g α else 0)
        = ∑ u : WalshBits, ∑ α ∈ antidiagonalTuple 2048 2, ∑ v : WalshBits,
            (if walshAlpha u v = α then g α else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ α ∈ antidiagonalTuple 2048 2, ∑ u : WalshBits, ∑ v : WalshBits,
            (if walshAlpha u v = α then g α else 0) := Finset.sum_comm
  rw [hlhs, hsum_eq]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  by_cases hex : ∃ u₀ v₀ : WalshBits, walshAlpha u₀ v₀ = α
  · obtain ⟨u₀, v₀, rfl⟩ := hex
    rw [Finset.sum_eq_single u₀ (fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦ by
        rw [ite_eq_right fun h ↦ hu (congrArg Prod.fst
          (walshAlpha_injective (a₁ := (u, v)) (a₂ := (u₀, v₀)) h))])
      (fun h ↦ absurd (Finset.mem_univ u₀) h)]
    rw [Finset.sum_eq_single v₀ (fun v _ hv ↦ by
        rw [ite_eq_right fun h ↦ hv (congrArg Prod.snd
          (walshAlpha_injective (a₁ := (u₀, v)) (a₂ := (u₀, v₀)) h))])
      (fun h ↦ absurd (Finset.mem_univ v₀) h), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦
      ite_eq_right fun h ↦ hex ⟨u, v, h⟩]
    exact hg_nn α

private lemma polydiscTailMajorant_walshFun_ge {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (134217728 : ℝ) * ρ ^ 2 ≤ polydiscTailMajorant walshFun (fun _ ↦ (ρ : ℂ)) := by
  let z : Fin 2048 → ℂ := fun _ ↦ (ρ : ℂ)
  have hz_mem : z ∈ Complex.lpUnitBall ⊤ 2048 :=
    (Complex.lpUnitBall_top_eq_pi_ball 2048).symm ▸ fun _ _ ↦ by
      rwa [mem_ball_zero_iff, Complex.norm_of_nonneg hρ0]
  have hs := summable_polydiscTailMajorant walshFun_differentiableOn hz_mem
  have hterm : (∑ α ∈ antidiagonalTuple 2048 2,
      ‖Complex.holomorphicTaylorCoeff walshFun 0 α‖ * ∏ j : Fin 2048, ‖z j‖ ^ α j) ≤
      polydiscTailMajorant walshFun z := by
    rw [polydiscTailMajorant_def]
    exact hs.le_tsum 1 fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  exact (polydiscTailMajorant_walshFun_sum_ge hρ0).trans hterm

/-- Standard-Lean-axioms refutation of Theorem 2.1 (`\label{Th-2.1}`,
`P4-Aha_Maj_Sar-25-11-2025.tex:195–200`) under the paper's literal boundedness hypothesis on the
shrunk polydisc `scaledPolydisc n (1 / n)`. -/
theorem theorem2_1_scaledPolydisc_refutation :
    ¬ ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ),
      1 ≤ n →
      DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n) →
      MapsTo f (scaledPolydisc n (1 / (n : ℝ))) (closedBall (0 : ℂ) 1) →
      z ∈ scaledPolydisc n (1 / (n : ℝ)) →
      (∀ j : Fin n, ‖z j‖ ≤ 1 / (3 * (n : ℝ))) →
      r = (fun j ↦ ‖z j‖) →
      functionalA f z r ≤ 1 := by
  intro hall
  let ρ : ℝ := 1 / (3 * (2048 : ℝ))
  let z : Fin 2048 → ℂ := fun _ ↦ (ρ : ℂ)
  let r : Fin 2048 → ℝ := fun j ↦ ‖z j‖
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; norm_num
  have hz_sc : z ∈ scaledPolydisc 2048 (1 / (2048 : ℝ)) :=
    mem_scaledPolydisc_iff.mpr fun _ ↦ by
      dsimp [z, ρ]; rw [Complex.norm_of_nonneg (by positivity)]; norm_num
  have hz_mem : z ∈ Complex.lpUnitBall ⊤ 2048 :=
    (Complex.lpUnitBall_top_eq_pi_ball 2048).symm ▸ fun _ _ ↦ by
      rw [mem_ball_zero_iff]; dsimp [z, ρ]; rw [Complex.norm_of_nonneg (by positivity)]; norm_num
  have hb := hall 2048 walshFun z r (by norm_num) walshFun_differentiableOn
    (fun _ hw ↦ mem_closedBall_zero_iff.mpr (walshFun_norm_le_one hw))
    hz_sc (fun _ ↦ by dsimp [z, ρ]; rw [Complex.norm_of_nonneg (by positivity)]) rfl
  have hgt : 1 < functionalA walshFun z r := by
    rw [functionalA_def,
      polydiscBohrMajorant_eq_norm_zero_add_tail walshFun_differentiableOn hz_mem]
    have htail := polydiscTailMajorant_walshFun_ge hρ0 hρ1
    have harea : 0 ≤ polydiscAreaSum walshFun r := polydiscAreaSum_nonneg _ _
    have hnum : 1 < (134217728 : ℝ) * ρ ^ 2 := by dsimp [ρ]; norm_num
    linarith [norm_nonneg (walshFun 0),
      mul_nonneg lam₁_pos.le (sq_nonneg (polydiscAreaSum walshFun r))]
  linarith

/-- Standard-Lean-axioms refutation of Theorem 2.2 (`\label{Th-2.2}`,
`P4-Aha_Maj_Sar-25-11-2025.tex:207–210`) under the paper's literal boundedness hypothesis on
`scaledPolydisc n (1 / n)` (for both `functionalB` and `functionalB_literal`). -/
theorem theorem2_2_scaledPolydisc_refutation :
    (¬ ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ),
      1 ≤ n →
      DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n) →
      MapsTo f (scaledPolydisc n (1 / (n : ℝ))) (closedBall (0 : ℂ) 1) →
      z ∈ scaledPolydisc n (1 / (n : ℝ)) →
      (∀ j : Fin n, ‖z j‖ ≤ 1 / (3 * (n : ℝ))) →
      r = (fun j ↦ ‖z j‖) →
      functionalB f z r ≤ 1) ∧
    (¬ ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ),
      1 ≤ n →
      DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n) →
      MapsTo f (scaledPolydisc n (1 / (n : ℝ))) (closedBall (0 : ℂ) 1) →
      z ∈ scaledPolydisc n (1 / (n : ℝ)) →
      (∀ j : Fin n, ‖z j‖ ≤ 1 / (3 * (n : ℝ))) →
      r = (fun j ↦ ‖z j‖) →
      functionalB_literal f z r ≤ 1) := by
  let ρ : ℝ := 1 / (3 * (2048 : ℝ))
  let z : Fin 2048 → ℂ := fun _ ↦ (ρ : ℂ)
  let r : Fin 2048 → ℝ := fun j ↦ ‖z j‖
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; norm_num
  have hz_sc : z ∈ scaledPolydisc 2048 (1 / (2048 : ℝ)) :=
    mem_scaledPolydisc_iff.mpr fun _ ↦ by
      dsimp [z, ρ]; rw [Complex.norm_of_nonneg (by positivity)]; norm_num
  have hz_mem : z ∈ Complex.lpUnitBall ⊤ 2048 :=
    (Complex.lpUnitBall_top_eq_pi_ball 2048).symm ▸ fun _ _ ↦ by
      rw [mem_ball_zero_iff]; dsimp [z, ρ]; rw [Complex.norm_of_nonneg (by positivity)]; norm_num
  have htail := polydiscTailMajorant_walshFun_ge hρ0 hρ1
  have hnum : 1 < (134217728 : ℝ) * ρ ^ 2 := by dsimp [ρ]; norm_num
  have harea : 0 ≤ polydiscAreaSum walshFun r := polydiscAreaSum_nonneg _ _
  refine ⟨fun hall ↦ ?_, fun hall ↦ ?_⟩
  · have hb := hall 2048 walshFun z r (by norm_num) walshFun_differentiableOn
      (fun _ hw ↦ mem_closedBall_zero_iff.mpr (walshFun_norm_le_one hw))
      hz_sc (fun _ ↦ by dsimp [z, ρ]; rw [Complex.norm_of_nonneg (by positivity)]) rfl
    rw [functionalB_def] at hb
    linarith [sq_nonneg ‖walshFun z‖,
      mul_nonneg lam₂_pos.le (sq_nonneg (polydiscAreaSum walshFun r))]
  · have hb := hall 2048 walshFun z r (by norm_num) walshFun_differentiableOn
      (fun _ hw ↦ mem_closedBall_zero_iff.mpr (walshFun_norm_le_one hw))
      hz_sc (fun _ ↦ by dsimp [z, ρ]; rw [Complex.norm_of_nonneg (by positivity)]) rfl
    rw [functionalB_literal_def, functionalA_def,
      polydiscBohrMajorant_eq_norm_zero_add_tail walshFun_differentiableOn hz_mem] at hb
    linarith [sq_nonneg ‖walshFun z‖, norm_nonneg (walshFun 0),
      mul_nonneg lam₁_pos.le (sq_nonneg (polydiscAreaSum walshFun r))]

/-- Standard-Lean-axioms refutation of Theorem 2.3 (`\label{Th-2.3}`,
`P4-Aha_Maj_Sar-25-11-2025.tex:213–217`) under the paper's literal boundedness hypothesis on
`scaledPolydisc n (1 / n)` (for both `functionalC` and `functionalC_literal`). -/
theorem theorem2_3_scaledPolydisc_refutation :
    (¬ ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ),
      1 ≤ n →
      DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n) →
      MapsTo f (scaledPolydisc n (1 / (n : ℝ))) (closedBall (0 : ℂ) 1) →
      z ∈ scaledPolydisc n (1 / (n : ℝ)) →
      (∀ j : Fin n, ‖z j‖ ≤ r₀ / (n : ℝ)) →
      r = (fun j ↦ ‖z j‖) →
      functionalC f z r ≤ 1) ∧
    (¬ ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ),
      1 ≤ n →
      DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n) →
      MapsTo f (scaledPolydisc n (1 / (n : ℝ))) (closedBall (0 : ℂ) 1) →
      z ∈ scaledPolydisc n (1 / (n : ℝ)) →
      (∀ j : Fin n, ‖z j‖ ≤ r₀ / (n : ℝ)) →
      r = (fun j ↦ ‖z j‖) →
      functionalC_literal f z r ≤ 1) := by
  let ρ : ℝ := r₀ / (2048 : ℝ)
  let z : Fin 2048 → ℂ := fun _ ↦ (ρ : ℂ)
  let r : Fin 2048 → ℝ := fun j ↦ ‖z j‖
  have hρ0 : 0 ≤ ρ := div_nonneg r₀_pos.le (by norm_num)
  have hρ1 : ρ < 1 := (div_lt_one (by norm_num)).mpr (r₀_lt_one.trans (by norm_num))
  have hz_sc : z ∈ scaledPolydisc 2048 (1 / (2048 : ℝ)) :=
    mem_scaledPolydisc_iff.mpr fun _ ↦ by
      dsimp [z, ρ]; rw [Complex.norm_of_nonneg hρ0]
      exact div_lt_div_of_pos_right r₀_lt_one (by norm_num)
  have hz_mem : z ∈ Complex.lpUnitBall ⊤ 2048 :=
    (Complex.lpUnitBall_top_eq_pi_ball 2048).symm ▸ fun _ _ ↦ by
      rw [mem_ball_zero_iff]; dsimp [z, ρ]; rwa [Complex.norm_of_nonneg hρ0]
  have htail := polydiscTailMajorant_walshFun_ge hρ0 hρ1
  have h5 : Real.sqrt 5 < 287 / 128 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hnum : 1 < (134217728 : ℝ) * ρ ^ 2 := by
    have hr2 : (134217728 : ℝ) * ρ ^ 2 = 32 * r₀ ^ 2 := by dsimp [ρ]; ring
    rw [hr2, r₀_sq]
    linarith
  have harea : 0 ≤ polydiscAreaSum walshFun r := polydiscAreaSum_nonneg _ _
  refine ⟨fun hall ↦ ?_, fun hall ↦ ?_⟩
  · have hb := hall 2048 walshFun z r (by norm_num) walshFun_differentiableOn
      (fun _ hw ↦ mem_closedBall_zero_iff.mpr (walshFun_norm_le_one hw))
      hz_sc (fun _ ↦ by dsimp [z, ρ]; rw [Complex.norm_of_nonneg hρ0]) rfl
    rw [functionalC_def] at hb
    linarith [norm_nonneg (walshFun z), mul_nonneg p₀_pos.le harea]
  · have hb := hall 2048 walshFun z r (by norm_num) walshFun_differentiableOn
      (fun _ hw ↦ mem_closedBall_zero_iff.mpr (walshFun_norm_le_one hw))
      hz_sc (fun _ ↦ by dsimp [z, ρ]; rw [Complex.norm_of_nonneg hρ0]) rfl
    rw [functionalC_literal_def, functionalA_def,
      polydiscBohrMajorant_eq_norm_zero_add_tail walshFun_differentiableOn hz_mem] at hb
    linarith [norm_nonneg (walshFun z), norm_nonneg (walshFun 0),
      mul_nonneg lam₁_pos.le (sq_nonneg (polydiscAreaSum walshFun r)), mul_nonneg p₀_pos.le harea]

/-! ### Section 2: Double-Counted Literal Formulas `B(z, r)` and `C_f(r)` (E2) -/

/-- Standard-Lean-axioms disproof of the literal printed inequality `functionalB_literal f z r ≤ 1`
in Theorem 2.2 (`P4-Aha_Maj_Sar-25-11-2025.tex:208`), even under `IsBoundedByOneOnPolydisc n f`. -/
theorem theorem2_2_literal_refutation :
    ¬ ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ),
      1 ≤ n →
      IsBoundedByOneOnPolydisc n f →
      (∀ j : Fin n, ‖z j‖ ≤ 1 / (3 * (n : ℝ))) →
      r = (fun j ↦ ‖z j‖) →
      functionalB_literal f z r ≤ 1 := by
  intro hall
  let f : (Fin 1 → ℂ) → ℂ := fun _ ↦ (4 / 5 : ℂ)
  have hf : IsBoundedByOneOnPolydisc 1 f := (isBoundedByOneOnPolydisc_def _ _).mpr
    ⟨differentiableOn_const _, fun _ _ ↦ by rw [mem_closedBall_zero_iff]; norm_num [f]⟩
  have hb := hall 1 f 0 0 le_rfl hf (fun _ ↦ by simp) (by ext j; simp)
  have htail : polydiscTailMajorant f 0 = 0 := by
    rw [show (0 : Fin 1 → ℂ) = fun _ ↦ ((0 : ℝ) : ℂ) by ext; rfl,
      polydiscTailMajorant_const_real f le_rfl]
    simp [zero_pow (Nat.succ_ne_zero _)]
  have harea : polydiscAreaSum f 0 = 0 := by
    rw [show (0 : Fin 1 → ℝ) = fun _ ↦ 0 by rfl, polydiscAreaSum_const]
    have hp (k : ℕ) : (0 : ℝ) ^ (2 * (k + 1)) = 0 := zero_pow (by omega)
    simp [hp]
  rw [functionalB_literal_def, functionalA_def,
    polydiscBohrMajorant_eq_norm_zero_add_tail hf.differentiableOn
      (Complex.zero_mem_lpUnitBall bot_lt_top 1),
    htail, harea] at hb
  norm_num [f] at hb

/-- Standard-Lean-axioms disproof of the literal printed inequality `functionalC_literal f z r ≤ 1`
in Theorem 2.3 (`P4-Aha_Maj_Sar-25-11-2025.tex:215`), even under `IsBoundedByOneOnPolydisc n f`. -/
theorem theorem2_3_literal_refutation :
    ¬ ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ),
      1 ≤ n →
      IsBoundedByOneOnPolydisc n f →
      (∀ j : Fin n, ‖z j‖ ≤ r₀ / (n : ℝ)) →
      r = (fun j ↦ ‖z j‖) →
      functionalC_literal f z r ≤ 1 := by
  intro hall
  let f : (Fin 1 → ℂ) → ℂ := fun _ ↦ (4 / 5 : ℂ)
  have hf : IsBoundedByOneOnPolydisc 1 f := (isBoundedByOneOnPolydisc_def _ _).mpr
    ⟨differentiableOn_const _, fun _ _ ↦ by rw [mem_closedBall_zero_iff]; norm_num [f]⟩
  have hb := hall 1 f 0 0 le_rfl hf (fun _ ↦ by simpa using r₀_pos.le) (by ext j; simp)
  have htail : polydiscTailMajorant f 0 = 0 := by
    rw [show (0 : Fin 1 → ℂ) = fun _ ↦ ((0 : ℝ) : ℂ) by ext; rfl,
      polydiscTailMajorant_const_real f le_rfl]
    simp [zero_pow (Nat.succ_ne_zero _)]
  have harea : polydiscAreaSum f 0 = 0 := by
    rw [show (0 : Fin 1 → ℝ) = fun _ ↦ 0 by rfl, polydiscAreaSum_const]
    have hp (k : ℕ) : (0 : ℝ) ^ (2 * (k + 1)) = 0 := zero_pow (by omega)
    simp [hp]
  rw [functionalC_literal_def, functionalA_def,
    polydiscBohrMajorant_eq_norm_zero_add_tail hf.differentiableOn
      (Complex.zero_mem_lpUnitBall bot_lt_top 1),
    htail, harea] at hb
  norm_num [f] at hb

end Papers.arxiv_2512_06419
