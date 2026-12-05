module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Ladecký, Ivana Pultarová, François
   Bignonnet, Indre Jödicke, Jan Zeman, Lars Pastewka, "Jacobi-accelerated FFT-based solver for
   smooth high-contrast data", arXiv:2508.02613, https://arxiv.org/abs/2508.02613. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02613.OneDEigenClustering

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Counterexamples for Appendix A Errata (`Ladecky_et_al_arxiv.tex`)

Formal verification of the two Appendix A spectral counterexamples in Ladecký et al.,
`arXiv:2508.02613` (`Ladecky_et_al_arxiv.tex`), proved on canonical carriers under standard Lean
axioms (errata #1–#5 live in `ErrataFormulationAndAlgs.lean`):

6. **Non-periodicity gap in Lemma 1** (`L1475-1487, L1558-1577`): for smooth
   non-periodic `c(x) = 1 + 3x` on `[0, 1]` (`c(0) ≠ c(1)`), the periodic Fourier subspace `V_α`
   yields unbounded relative Rayleigh error `≥ Ω(N^{1/3})` as `N → ∞`.
7. **Coefficient sensitivity and two-tail cutoff in Remark 1 (`\label{rmk1}`, `L1591-1592`)**:
   Remark 1 explicitly caveats: *"However, minimum of `c` and magnitudes of `c'` and `c''`
   influence the condition number as well."* In addition, the `- 1` in Lemma 1's dimension
   `dim V_α = 1000 - 2⌊1000^{1/3}/2⌋ - 1 = 989` removes the `1`-dimensional constant kernel mode
   `ker K_0` (`1000 → 999` on `E₀^⊥`), leaving a codimension-`10` subspace `V_α ⊂ E₀^⊥`
   (`dirichletLowCutoff 1000 (1/3) = 10`); two-sided Courant–Fischer excludes `10` smallest and
   `10` largest eigenvalues on `E₀^⊥` (`979` interior modes, rather than `11` across both ends or
   `10` at the top only). Illustrating the `c, c', c''` caveat on `1`-periodic
   `c(x) = 2 + cos(4π x)` (`1 ≤ c ≤ 3`), `rmk1_counterexample_at_1000` shows that literally
   dropping only the `10` largest eigenvalues leaves `λ_0 < 3 / 4` (`|λ_0 - 1| > 1 / 4 > 1 / 100`)
   and `λ_{988} ≥ 999 / 1000`, so `λ_{988} / λ_0 > 333 / 250 > 101 / 99`.
-/

public section

namespace Papers.arxiv_2508_02613

open Matrix
open scoped BigOperators MatrixOrder

section SpectralCounterexamples

private lemma dotProduct_periodicSymTridiag_zero_diag {N : ℕ} (hN : 2 ≤ N) (b v : Fin N → ℝ) :
    dotProduct v (Matrix.periodicSymTridiag N (fun _ ↦ 0) b *ᵥ v) =
      2 * ∑ i : Fin N, b i * v i * v ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
  let nxt : Fin N → Fin N := fun i ↦ ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
  let prv : Fin N → Fin N := fun i ↦ ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  have hprv_succ : ∀ i : Fin N, ((prv i).1 + 1) % N = i.1 := fun i ↦ by
    dsimp [prv]
    rw [Nat.mod_add_mod, show i.1 + N - 1 + 1 = i.1 + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  have hprv_nxt : ∀ i : Fin N, nxt (prv i) = i := fun i ↦ Fin.ext (hprv_succ i)
  have hnxt_prv : ∀ i : Fin N, prv (nxt i) = i := fun i ↦ Fin.ext <| by
    dsimp [nxt, prv]
    rw [show (i.1 + 1) % N + N - 1 = (i.1 + 1) % N + (N - 1) by omega, Nat.mod_add_mod,
      show i.1 + 1 + (N - 1) = i.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hprv_iff : ∀ i j : Fin N, (j.1 + 1) % N = i.1 ↔ j = prv i := fun i j ↦
    ⟨fun h ↦ by simpa [hnxt_prv] using congrArg prv (Fin.ext h : nxt j = i),
     fun h ↦ h ▸ hprv_succ i⟩
  have hmul : ∀ i : Fin N, (Matrix.periodicSymTridiag N (fun _ ↦ 0) b *ᵥ v) i =
      b i * v (nxt i) + b (prv i) * v (prv i) := fun i ↦ by
    have hpt : ∀ j : Fin N, Matrix.periodicSymTridiag N (fun _ ↦ 0) b i j * v j =
        (if j = nxt i then b i * v (nxt i) else 0) +
          (if j = prv i then b (prv i) * v (prv i) else 0) := fun j ↦ by
      rw [Matrix.periodicSymTridiag_def, Matrix.of_apply]
      by_cases hji : j = i
      · subst hji
        have hnxt_ne : nxt j ≠ j := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp [nxt] at hv
          by_cases h1 : j.1 + 1 < N
          · rw [Nat.mod_eq_of_lt h1] at hv; omega
          · rw [show j.1 + 1 = N by omega, Nat.mod_self] at hv; omega
        have hprv_ne : prv j ≠ j := fun h ↦ hnxt_ne (by simpa [hprv_nxt] using congrArg nxt h.symm)
        simp [hnxt_ne.symm, hprv_ne.symm]
      · have hij : i ≠ j := Ne.symm hji
        have h1 : (i.1 + 1) % N = j.1 ↔ j = nxt i := ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by rw [h]⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), add_mul]
        have ha : (if (i.1 + 1) % N = j.1 then b i else 0) * v j =
            if j = nxt i then b i * v (nxt i) else 0 := by
          by_cases hn : j = nxt i
          · simp [h1.mpr hn, hn]
          · simp [mt h1.mp hn, hn]
        have hb' : (if (j.1 + 1) % N = i.1 then b j else 0) * v j =
            if j = prv i then b (prv i) * v (prv i) else 0 := by
          by_cases hp : j = prv i
          · simp [hp, hprv_succ i]
          · simp [mt (hprv_iff i j).mp hp, hp]
        rw [ha, hb']
    simp only [Matrix.mulVec, dotProduct, hpt, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hrow : ∀ i : Fin N, v i * (Matrix.periodicSymTridiag N (fun _ ↦ 0) b *ᵥ v) i =
      b i * v i * v (nxt i) + b (prv i) * v (prv i) * v (nxt (prv i)) := fun i ↦ by
    rw [hmul i, hprv_nxt i]; ring
  simp only [dotProduct, hrow, Finset.sum_add_distrib]
  have hperm : (∑ i : Fin N, b (prv i) * v (prv i) * v (nxt (prv i))) =
      ∑ i : Fin N, b i * v i * v (nxt i) :=
    Finset.sum_nbij' prv nxt (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ hprv_nxt i) (fun i _ ↦ hnxt_prv i) (fun _ _ ↦ rfl)
  rw [hperm]; ring

private lemma cLin3_props :
    let c : ℝ → ℝ := fun x ↦ 1 + 3 * x
    ContDiffOn ℝ 2 c (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ c x ∧ |deriv c x| ≤ 3 ∧ |iteratedDeriv 2 c x| ≤ 0) := by
  intro c
  have hcd : ContDiff ℝ 2 c := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hd : ∀ x : ℝ, deriv c x = 3 := fun x ↦ by
    have h : HasDerivAt c (0 + 3 * 1) x :=
      (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).const_mul 3)
    linarith [h.deriv]
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 c x = 0 := fun x ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 1 c = fun _ ↦ (3 : ℝ) from funext fun y ↦ by
      rw [iteratedDeriv_one, hd y]]
    simp
  refine ⟨hcd.contDiffOn, fun x hx ↦ ⟨by dsimp [c]; linarith [hx.1],
    by rw [hd x]; norm_num, by rw [hd2 x]; norm_num⟩⟩

private lemma lemma1_bdry_diff_lower {M : ℕ} (hM6 : 6 ≤ M) (j : ℕ) (hjM : j ≤ M) :
    let c : ℝ → ℝ := fun x ↦ 1 + 3 * x
    let N : ℕ := M ^ 3
    let v := cosMode N (j : ℤ)
    dotProduct v ((oneDKJ c N - oneDK0 N) *ᵥ v) ≥ 1 / 24 := by
  intro c N v
  have hN216 : 216 ≤ N := by
    dsimp [N]
    calc 216 = 6 ^ 3 := by norm_num
      _ ≤ M ^ 3 := Nat.pow_le_pow_left hM6 3
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hb := cLin3_props.2
  have hcd := cLin3_props.1
  have hpos_q : ∀ q : Fin N, 0 < c (quadPoint N q.1) := fun q ↦ lt_of_lt_of_le zero_lt_one
    (hb _ (Set.Ioo_subset_Icc_self (quadPoint_mem_Ioo (by omega) q.2))).1
  let b : Fin N → ℝ := fun i ↦ oneDKJOffDiag c N i + 1
  have hdiff_eq : dotProduct v ((oneDKJ c N - oneDK0 N) *ᵥ v) =
      2 * ∑ i : Fin N, b i * v i * v ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
    rw [oneDKJ_sub_oneDK0_eq_periodicSymTridiag (by omega) hpos_q]
    exact dotProduct_periodicSymTridiag_zero_diag (by omega) b v
  let i0 : Fin N := ⟨0, by omega⟩
  let iL : Fin N := ⟨N - 1, by omega⟩
  have hi0L : i0 ≠ iL := fun h ↦ by
    have := congrArg Fin.val h; dsimp [i0, iL] at this; omega
  let S_int : Finset (Fin N) := (Finset.univ.erase i0).erase iL
  have hsplit_sum : (∑ i : Fin N, b i * v i * v ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩) =
      b i0 * v i0 * v ⟨1, by omega⟩ + b iL * v iL * v i0 +
        ∑ i ∈ S_int, b i * v i * v ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0L.symm, Finset.mem_univ iL⟩)]
    have h0_mod : (⟨(i0.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp [i0]; exact Nat.mod_eq_of_lt (by omega))
    have hL_mod : (⟨(iL.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = i0 :=
      Fin.ext (by dsimp [iL, i0]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self])
    rw [h0_mod, hL_mod]; ring
  have hcos_bnd : 1 / 2 ≤ Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
    have hθ_nn : 0 ≤ 2 * Real.pi * (j : ℝ) / (N : ℝ) := by positivity
    have hθ_le : 2 * Real.pi * (j : ℝ) / (N : ℝ) ≤ Real.pi / 3 := by
      have hM_ge6 : (6 : ℝ) ≤ M := by exact_mod_cast hM6
      have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hjM
      have hN_ge : 6 * (M : ℝ) ≤ (N : ℝ) := by
        dsimp [N]; push_cast; nlinarith [show (36 : ℝ) ≤ (M : ℝ) ^ 2 by nlinarith]
      rw [div_le_div_iff₀ hN_pos (by norm_num)]
      nlinarith [Real.pi_pos]
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hθ_nn, hθ_le.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_le
  have hv_pair0 : v i0 * v ⟨1, by omega⟩ = Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
    simp [v, cosMode_apply, i0]
  have hv_pairL : v iL * v i0 = Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
    simp only [v, cosMode_apply, iL, i0, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
      mul_one]
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have harg : 2 * Real.pi * ((j : ℤ) : ℝ) * ((N : ℝ) - 1) / (N : ℝ) =
        -(2 * Real.pi * (j : ℝ) / (N : ℝ)) + ((j : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hb0_ge : 1 - 2.02 / 3.16 ≤ b i0 := by
    dsimp [b]; rw [oneDKJOffDiag_apply]
    have hprev : (i0.1 + N - 1) % N = N - 1 := by
      dsimp [i0]; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hsucc : (i0.1 + 1) % N = 1 := by
      dsimp [i0]; exact Nat.mod_eq_of_lt (by omega)
    rw [hprev, hsucc]
    have hsum1 : c (quadPoint N (N - 1)) + c (quadPoint N 0) = 5 := by
      dsimp [c]; simp only [quadPoint_apply, Nat.cast_zero, zero_add]
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; field_simp; ring
    have hsum2 : c (quadPoint N 0) + c (quadPoint N 1) = 2 + 6 / (N : ℝ) := by
      dsimp [c]; simp only [quadPoint_apply, Nat.cast_zero, zero_add, Nat.cast_one]
      field_simp; ring
    have hnum_le : 2 * c (quadPoint N 0) ≤ 2.02 := by
      dsimp [c]; simp only [quadPoint_apply, Nat.cast_zero, zero_add]
      have : (3 : ℝ) / (N : ℝ) ≤ 0.02 := by
        rw [div_le_iff₀ hN_pos]; linarith [show (216 : ℝ) ≤ N by exact_mod_cast hN216]
      rw [show 2 * (1 + 3 * ((1 / 2 : ℝ) / (N : ℝ))) = 2 + 3 / (N : ℝ) by ring]
      linarith
    have hden_ge : 3.16 ≤ Real.sqrt (5 * (2 + 6 / (N : ℝ))) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.16)]
      apply Real.sqrt_le_sqrt
      have h6N : (0 : ℝ) < 6 / (N : ℝ) := by positivity
      linarith
    have hdiv_le : 2 * c (quadPoint N 0) / Real.sqrt (5 * (2 + 6 / (N : ℝ))) ≤ 2.02 / 3.16 :=
      div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge
    change -(2 * c (quadPoint N 0)) / Real.sqrt ((c (quadPoint N (N - 1)) + c (quadPoint N 0)) *
      (c (quadPoint N 0) + c (quadPoint N 1))) + 1 ≥ 1 - 2.02 / 3.16
    rw [hsum1, hsum2, neg_div]
    linarith
  have hbL_ge : 1 - 8 / 6.3 ≤ b iL := by
    dsimp [b]; rw [oneDKJOffDiag_apply]
    have hprev : (iL.1 + N - 1) % N = N - 2 := by
      dsimp [iL]; rw [show N - 1 + N - 1 = (N - 2) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hsucc : (iL.1 + 1) % N = 0 := by
      dsimp [iL]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [hprev, hsucc]
    have hsum1 : c (quadPoint N (N - 2)) + c (quadPoint N (N - 1)) = 8 - 6 / (N : ℝ) := by
      dsimp [c]; simp only [quadPoint_apply]
      rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_two,
        Nat.cast_one]
      field_simp; ring
    have hsum2 : c (quadPoint N (N - 1)) + c (quadPoint N 0) = 5 := by
      dsimp [c]; simp only [quadPoint_apply, Nat.cast_zero, zero_add]
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; field_simp; ring
    have hnum_le : 2 * c (quadPoint N (N - 1)) ≤ 8 := by
      dsimp [c]; simp only [quadPoint_apply]
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [show 2 * (1 + 3 * (((N : ℝ) - 1 + 1 / 2) / (N : ℝ))) = 8 - 3 / (N : ℝ) by
        field_simp; ring]
      linarith [show 0 < 3 / (N : ℝ) by positivity]
    have hden_ge : 6.3 ≤ Real.sqrt ((8 - 6 / (N : ℝ)) * 5) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6.3)]
      apply Real.sqrt_le_sqrt
      have : 6 / (N : ℝ) ≤ 6 / 216 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hN216)
      linarith
    have hdiv_le : 2 * c (quadPoint N (N - 1)) / Real.sqrt ((8 - 6 / (N : ℝ)) * 5) ≤ 8 / 6.3 :=
      div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge
    change -(2 * c (quadPoint N (N - 1))) / Real.sqrt ((c (quadPoint N (N - 2)) +
      c (quadPoint N (N - 1))) * (c (quadPoint N (N - 1)) + c (quadPoint N 0))) + 1 ≥ 1 - 8 / 6.3
    rw [hsum1, hsum2, neg_div]
    linarith
  have hbdry_ge : 1 / 12 ≤ 2 * (b i0 * (v i0 * v ⟨1, by omega⟩) + b iL * (v iL * v i0)) := by
    rw [hv_pair0, hv_pairL, ← add_mul]
    have hb_sum : 1 / 12 ≤ b i0 + b iL := by linarith
    nlinarith
  have hint_bd : |2 * ∑ i ∈ S_int, b i * v i * v ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩| ≤
      1 / 24 := by
    have hterm : ∀ i ∈ S_int, |b i * v i * v ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩| ≤
        9 / 2 * (meshStep N) ^ 2 := fun i hi ↦ by
      have hiL : i ≠ iL := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hi1 : 1 ≤ i.1 := by
        by_contra h0; exact hi0 (Fin.ext (by dsimp [i0]; omega))
      have hiN : i.1 + 1 < N := by
        by_contra hL; exact hiL (Fin.ext (by dsimp [iL]; have := i.2; omega))
      have hb_le := abs_oneDKJOffDiag_add_one_le zero_lt_one hcd hb hi1 hiN
      have hcst : offDiagQuadraticConst 1 3 0 = 9 / 2 := by
        rw [offDiagQuadraticConst_apply]; norm_num
      rw [hcst] at hb_le
      have hbi : |b i| ≤ 9 / 2 * (meshStep N) ^ 2 := hb_le
      have hv1 : |v i| ≤ 1 := by dsimp [v]; rw [cosMode_apply]; exact Real.abs_cos_le_one _
      have hv2 : |v ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩| ≤ 1 := by
        dsimp [v]; rw [cosMode_apply]; exact Real.abs_cos_le_one _
      rw [abs_mul, abs_mul]
      calc |b i| * |v i| * |v ⟨(i.1 + 1) % N, _⟩|
          ≤ (9 / 2 * (meshStep N) ^ 2) * 1 * 1 :=
            mul_le_mul (mul_le_mul hbi hv1 (abs_nonneg _) (by positivity))
              hv2 (abs_nonneg _) (by positivity)
        _ = 9 / 2 * (meshStep N) ^ 2 := by ring
    have hcard : (S_int.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ S_int).trans_eq (Fintype.card_fin N)
    rw [abs_mul, abs_of_pos two_pos]
    calc 2 * |∑ i ∈ S_int, b i * v i * v ⟨(i.1 + 1) % N, _⟩|
        ≤ 2 * ∑ i ∈ S_int, |b i * v i * v ⟨(i.1 + 1) % N, _⟩| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
      _ ≤ 2 * ∑ _i ∈ S_int, (9 / 2 * (meshStep N) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) zero_le_two
      _ = (S_int.card : ℝ) * (9 * (meshStep N) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (N : ℝ) * (9 * (meshStep N) ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 9 / (N : ℝ) := by rw [meshStep_apply]; field_simp
      _ ≤ 1 / 24 := by
          rw [div_le_div_iff₀ hN_pos (by norm_num)]
          exact_mod_cast (by omega : 9 * 24 ≤ 1 * N)
  rw [hdiff_eq, hsplit_sum, mul_add, mul_add]
  have h1 := (abs_le.mp hint_bd).1
  linarith [show b i0 * v i0 * v ⟨1, by omega⟩ = b i0 * (v i0 * v ⟨1, by omega⟩) by ring,
    show b iL * v iL * v i0 = b iL * (v iL * v i0) by ring]

/-- Non-periodicity gap of Lemma 1 on the periodic Fourier subspace `V_α`
(`Ladecky_et_al_arxiv.tex:1475-1487, 1558-1577`): for smooth non-periodic `c(x) = 1 + 3x` on
`[0, 1]` (`c(0) ≠ c(1)`), the boundary jump prevents `O(h^{2α}) + O(h)` clustering on `V_α`,
making the relative Rayleigh error unbounded (`> C` and `> C (h^{2/3} + h)`) as `N → ∞`. -/
theorem lemma1_fourierSubspace_fails_without_periodicity (C : ℝ) :
    let c : ℝ → ℝ := fun x ↦ 1 + 3 * x
    ContDiffOn ℝ 2 c (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ c x ∧ |deriv c x| ≤ 3 ∧ |iteratedDeriv 2 c x| ≤ 0) ∧
    c 0 ≠ c 1 ∧
    ∃ N : ℕ, 3 ≤ N ∧ ∃ v ∈ fourierSpectralSubspace N (1 / 3),
      v ≠ 0 ∧ 0 < dotProduct v (oneDK0 N *ᵥ v) ∧
      C < |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| ∧
      C * ((meshStep N) ^ (2 * (1 / 3 : ℝ)) + meshStep N) <
        |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| := by
  intro c
  refine ⟨cLin3_props.1, cLin3_props.2, by norm_num [c], ?_⟩
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (96 * Real.pi ^ 2 * (2 * |C| + 1) + 6)
  let M : ℕ := max 6 M₀
  have hM6 : 6 ≤ M := le_max_left _ _
  have hM_gt : 96 * Real.pi ^ 2 * (2 * |C| + 1) < (M : ℝ) := by
    have hlt : 96 * Real.pi ^ 2 * (2 * |C| + 1) < (M₀ : ℝ) := by linarith
    exact lt_of_lt_of_le hlt (by exact_mod_cast le_max_right 6 M₀)
  let N : ℕ := M ^ 3
  have hN216 : 216 ≤ N := by
    dsimp [N]
    calc 216 = 6 ^ 3 := by norm_num
      _ ≤ M ^ 3 := Nat.pow_le_pow_left hM6 3
  have hNrpow : (N : ℝ) ^ (1 / 3 : ℝ) = (M : ℝ) := by
    dsimp [N]
    rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg M)]
    norm_num
  let j : ℕ := Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ) / 2) + 1
  have hj_lo : Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ) / 2) < j := Nat.lt_succ_self _
  have hj_leM : (j : ℝ) ≤ (M : ℝ) := by
    have hfl : (Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ) / 2) : ℝ) ≤ (M : ℝ) / 2 := by
      rw [← hNrpow]; exact Nat.floor_le (by positivity)
    have hM_ge6 : (6 : ℝ) ≤ M := by exact_mod_cast hM6
    dsimp [j]; push_cast; linarith
  have hj_nat : j ≤ M := by exact_mod_cast hj_leM
  have hj_half : 2 * j ≤ N := by
    dsimp [N]
    have hM2 : 2 ≤ M ^ 2 := by nlinarith
    calc 2 * j ≤ 2 * M := by omega
      _ ≤ M ^ 2 * M := Nat.mul_le_mul_right M hM2
      _ = M ^ 3 := by ring
  let v : Fin N → ℝ := cosMode N (j : ℤ)
  have hv_mem : v ∈ fourierSpectralSubspace N (1 / 3) := by
    rw [fourierSpectralSubspace_def]
    refine Submodule.subset_span ⟨Sum.inl ⟨j, Finset.mem_Ioc.mpr ⟨hj_lo, by omega⟩⟩, rfl⟩
  have hv0 : v ≠ 0 := cosMode_ne_zero (by omega) _
  have hvv_pos : 1 ≤ dotProduct v v := by
    have h0 : v ⟨0, by omega⟩ = 1 := by simp [v, cosMode_apply]
    have hle : (v ⟨0, by omega⟩) ^ 2 ≤ ∑ i : Fin N, v i * v i :=
      Finset.single_le_sum (f := fun i : Fin N ↦ v i * v i) (fun _ _ ↦ mul_self_nonneg _)
        (Finset.mem_univ _) |>.trans_eq' (by ring)
    rw [h0, one_pow] at hle; exact hle
  have hvv_le : dotProduct v v ≤ (N : ℝ) := by
    calc dotProduct v v = ∑ i : Fin N, v i * v i := rfl
      _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have := Real.cos_sq_le_one (2 * Real.pi * ((j : ℤ) : ℝ) * (i.1 : ℝ) / (N : ℝ))
          simpa [v, cosMode_apply, sq] using this
      _ = (N : ℝ) := by simp
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have heig_pos : 0 < oneDK0Eigenval N (j : ℤ) := by
    rw [oneDK0Eigenval_eq_four_sin_sq]
    have harg_pos : 0 < Real.pi * ((j : ℤ) : ℝ) / (N : ℝ) := by
      have : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      positivity
    have harg_le : Real.pi * ((j : ℤ) : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hN_pos two_pos]
      have : (2 : ℝ) * (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj_half
      push_cast; nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi * ((j : ℤ) : ℝ) / (N : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])
    positivity
  have heig_ub : oneDK0Eigenval N (j : ℤ) ≤ 4 * Real.pi ^ 2 * (M : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
    rw [oneDK0Eigenval_eq_four_sin_sq]
    have hsin : |Real.sin (Real.pi * ((j : ℤ) : ℝ) / (N : ℝ))| ≤
        |Real.pi * ((j : ℤ) : ℝ) / (N : ℝ)| := Real.abs_sin_le_abs
    have hsq : Real.sin (Real.pi * ((j : ℤ) : ℝ) / (N : ℝ)) ^ 2 ≤
        (Real.pi * (M : ℝ) / (N : ℝ)) ^ 2 := by
      rw [← sq_abs (Real.sin _)]
      calc |Real.sin (Real.pi * ((j : ℤ) : ℝ) / (N : ℝ))| ^ 2
          ≤ |Real.pi * ((j : ℤ) : ℝ) / (N : ℝ)| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsin 2
        _ = (Real.pi * (j : ℝ) / (N : ℝ)) ^ 2 := by rw [sq_abs]; push_cast; rfl
        _ ≤ (Real.pi * (M : ℝ) / (N : ℝ)) ^ 2 := by gcongr
    calc 4 * Real.sin (Real.pi * ((j : ℤ) : ℝ) / (N : ℝ)) ^ 2
        ≤ 4 * (Real.pi * (M : ℝ) / (N : ℝ)) ^ 2 := by gcongr
      _ = 4 * Real.pi ^ 2 * (M : ℝ) ^ 2 / (N : ℝ) ^ 2 := by ring
  have hvK0v_pos : 0 < dotProduct v (oneDK0 N *ᵥ v) := by
    rw [oneDK0_mulVec_cosMode (by omega), dotProduct_smul, smul_eq_mul]
    exact mul_pos heig_pos (by linarith)
  have hvK0v_ub : dotProduct v (oneDK0 N *ᵥ v) ≤ 4 * Real.pi ^ 2 / (M : ℝ) := by
    rw [oneDK0_mulVec_cosMode (by omega), dotProduct_smul, smul_eq_mul]
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    calc oneDK0Eigenval N (j : ℤ) * dotProduct v v
        ≤ (4 * Real.pi ^ 2 * (M : ℝ) ^ 2 / (N : ℝ) ^ 2) * (N : ℝ) :=
          mul_le_mul heig_ub hvv_le (by linarith) (by positivity)
      _ = 4 * Real.pi ^ 2 / (M : ℝ) := by dsimp [N]; push_cast; field_simp
  have hdiff_ge : 1 / 24 ≤ dotProduct v ((oneDKJ c N - oneDK0 N) *ᵥ v) :=
    lemma1_bdry_diff_lower hM6 j hj_nat
  have hrel_ge : (M : ℝ) / (96 * Real.pi ^ 2) ≤
      |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| := by
    have hquot : dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1 =
        dotProduct v ((oneDKJ c N - oneDK0 N) *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, sub_div, div_self hvK0v_pos.ne']
    have hdiff_nn : 0 ≤ dotProduct v ((oneDKJ c N - oneDK0 N) *ᵥ v) := by linarith
    have hdiv : (1 / 24 : ℝ) / (4 * Real.pi ^ 2 / (M : ℝ)) ≤
        dotProduct v ((oneDKJ c N - oneDK0 N) *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) :=
      div_le_div₀ hdiff_nn hdiff_ge hvK0v_pos hvK0v_ub
    have hid : (1 / 24 : ℝ) / (4 * Real.pi ^ 2 / (M : ℝ)) = (M : ℝ) / (96 * Real.pi ^ 2) := by
      field_simp; ring
    rw [hid] at hdiv
    rw [hquot]
    exact hdiv.trans (le_abs_self _)
  have hbd1 : C < |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| := by
    have : C < (M : ℝ) / (96 * Real.pi ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : C ≤ 2 * |C| := by linarith [le_abs_self C, abs_nonneg C]
      have h2 : C < 2 * |C| + 1 := by linarith
      exact (mul_lt_mul_of_pos_right h2 (by positivity)).trans (by linarith)
    exact lt_of_lt_of_le this hrel_ge
  have hbd2 : C * ((meshStep N) ^ (2 * (1 / 3 : ℝ)) + meshStep N) <
      |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| := by
    have hstep_pos : 0 < meshStep N := meshStep_pos (by omega)
    have hsum_le : (meshStep N) ^ (2 * (1 / 3 : ℝ)) + meshStep N ≤ 2 := by
      have h1 : (meshStep N) ^ (2 * (1 / 3 : ℝ)) ≤ 1 :=
        Real.rpow_le_one hstep_pos.le (meshStep_le_one N) (by norm_num)
      linarith [meshStep_le_one N]
    have hsum_nn : 0 ≤ (meshStep N) ^ (2 * (1 / 3 : ℝ)) + meshStep N :=
      add_nonneg (Real.rpow_nonneg hstep_pos.le _) hstep_pos.le
    have : C * ((meshStep N) ^ (2 * (1 / 3 : ℝ)) + meshStep N) < (M : ℝ) / (96 * Real.pi ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have hC_le : C * ((meshStep N) ^ (2 * (1 / 3 : ℝ)) + meshStep N) ≤ 2 * |C| := by
        calc C * ((meshStep N) ^ (2 * (1 / 3 : ℝ)) + meshStep N)
            ≤ |C| * ((meshStep N) ^ (2 * (1 / 3 : ℝ)) + meshStep N) :=
              mul_le_mul_of_nonneg_right (le_abs_self C) hsum_nn
          _ ≤ |C| * 2 := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg C)
          _ = 2 * |C| := by ring
      have hlt2 : C * ((meshStep N) ^ (2 * (1 / 3 : ℝ)) + meshStep N) < 2 * |C| + 1 := by linarith
      exact (mul_lt_mul_of_pos_right hlt2 (by positivity)).trans (by linarith)
    exact lt_of_lt_of_le this hrel_ge
  exact ⟨N, by omega, v, hv_mem, hv0, hvK0v_pos, hbd1, hbd2⟩

/-- Smooth `1`-periodic coefficient `c(x) = 2 + cos(4π x)` (`1 ≤ c ≤ 3`) at `N = 1000`,
`α = 1 / 3`, illustrating Remark 1's (`\label{rmk1}`, `L1591-1592`) own caveat (*"However,
minimum of `c` and magnitudes of `c'` and `c''` influence the condition number as well"*) when
dropping only the `10` largest eigenvalues on `E₀^⊥`: `ker K_0` reduces dimension `1000 → 999` on
`E₀^⊥`, while Lemma 1's codimension-`10` subspace `V_α ⊂ E₀^⊥` (`dim V_α = 989`,
`dirichletLowCutoff 1000 (1/3) = 10`) yields two-sided exclusions of `10` smallest and `10`
largest eigenvalues on `E₀^⊥` (`979` interior modes, not `11` across both ends or `10` at the top
only). -/
noncomputable def rmk1CounterexampleCoeff (x : ℝ) : ℝ :=
  2 + Real.cos (4 * Real.pi * x)

/-- Definitional unfolding of `rmk1CounterexampleCoeff`. -/
theorem rmk1CounterexampleCoeff_def (x : ℝ) :
    rmk1CounterexampleCoeff x = 2 + Real.cos (4 * Real.pi * x) := by
  unfold rmk1CounterexampleCoeff; rfl

/-- Smoothness, `1`-periodicity, and uniform `[1, 3]` bounds of `rmk1CounterexampleCoeff`. -/
theorem rmk1CounterexampleCoeff_props :
    ContDiff ℝ 2 rmk1CounterexampleCoeff ∧
    Function.Periodic rmk1CounterexampleCoeff 1 ∧
    ∀ x : ℝ, 1 ≤ rmk1CounterexampleCoeff x ∧ rmk1CounterexampleCoeff x ≤ 3 := by
  refine ⟨contDiff_const.add ((contDiff_const.mul contDiff_id).cos), fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [rmk1CounterexampleCoeff_def, rmk1CounterexampleCoeff_def,
      show 4 * Real.pi * (x + 1) = 4 * Real.pi * x + 2 * (2 * Real.pi) by ring]
    simpa using Real.cos_add_nat_mul_two_pi (4 * Real.pi * x) 2
  · rw [rmk1CounterexampleCoeff_def]
    exact ⟨by linarith [Real.neg_one_le_cos (4 * Real.pi * x)],
      by linarith [Real.cos_le_one (4 * Real.pi * x)]⟩

private lemma rmk1_offDiag_params (i : Fin 1000) :
    let φ : ℝ := Real.pi / 250
    let u : ℝ := Real.pi * (2 * (i.1 : ℝ) + 1) / 500
    let c := rmk1CounterexampleCoeff
    let ci := c (quadPoint 1000 i.1)
    let α := (Real.cos φ - 1) * Real.cos u / (2 * ci)
    let β := Real.sin φ * Real.sin u / (2 * ci)
    let δ := 2 * α + α ^ 2 - β ^ 2
    ci = 2 + Real.cos u ∧
    c (quadPoint 1000 ((i.1 + 999) % 1000)) = 2 + Real.cos (u - φ) ∧
    c (quadPoint 1000 ((i.1 + 1) % 1000)) = 2 + Real.cos (u + φ) ∧
    |α| ≤ 1 / 15000 ∧ |β| ≤ 1 / 125 ∧ |δ| ≤ 1 / 5000 ∧
    oneDKJOffDiag c 1000 i + 1 = 1 - 1 / Real.sqrt (1 + δ) ∧
    |oneDKJOffDiag c 1000 i + 1| ≤ 1 / 1000 ∧
    |oneDKJOffDiag c 1000 i + 1 - (α - β ^ 2 / 2)| ≤ 1 / 5000000 := by
  intro φ u c ci α β δ
  have hci_eq : ci = 2 + Real.cos u := by
    dsimp [ci, c]; rw [rmk1CounterexampleCoeff_def, quadPoint_apply]
    rw [show 4 * Real.pi * (((i.1 : ℝ) + 1 / 2) / (1000 : ℕ)) = u by
      dsimp [u]; ring]
  have hprev_eq : c (quadPoint 1000 ((i.1 + 999) % 1000)) = 2 + Real.cos (u - φ) := by
    dsimp [c]; rw [rmk1CounterexampleCoeff_def, quadPoint_apply]
    by_cases hi0 : i.1 = 0
    · have hm : (i.1 + 999) % 1000 = 999 := by rw [hi0]
      rw [hm]
      have harg' : 4 * Real.pi * (((999 : ℕ) + 1 / 2 : ℝ) / (1000 : ℕ)) =
          u - φ + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [u, φ]; rw [hi0]; push_cast; ring
      rw [harg', Real.cos_add_int_mul_two_pi]
    · have hm : (i.1 + 999) % 1000 = i.1 - 1 := by
        rw [show i.1 + 999 = (i.1 - 1) + 1000 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hm, Nat.cast_sub (Nat.pos_of_ne_zero hi0), Nat.cast_one]
      rw [show 4 * Real.pi * (((i.1 : ℝ) - 1 + 1 / 2) / (1000 : ℕ)) = u - φ by
        dsimp [u, φ]; ring]
  have hsucc_eq : c (quadPoint 1000 ((i.1 + 1) % 1000)) = 2 + Real.cos (u + φ) := by
    dsimp [c]; rw [rmk1CounterexampleCoeff_def, quadPoint_apply]
    by_cases hiL : i.1 + 1 < 1000
    · rw [Nat.mod_eq_of_lt hiL]
      rw [show 4 * Real.pi * ((((i.1 + 1 : ℕ) : ℝ) + 1 / 2) / (1000 : ℕ)) = u + φ by
        dsimp [u, φ]; push_cast; ring]
    · have hi9 : i.1 = 999 := by omega
      have hm : (i.1 + 1) % 1000 = 0 := by rw [hi9]
      rw [hm, Nat.cast_zero, zero_add]
      have harg : 4 * Real.pi * ((1 / 2 : ℝ) / (1000 : ℕ)) =
          u + φ + ((-2 : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [u, φ]; rw [hi9]; push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
  have hφ_pos : 0 < φ := by dsimp [φ]; positivity
  have hφ_ub : φ < 0.016 := by dsimp [φ]; linarith [Real.pi_lt_four]
  have hsin_le : |Real.sin φ| ≤ 0.016 :=
    (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hφ_pos]; linarith)
  have hcos_sub_ge : -(0.000128 : ℝ) ≤ Real.cos φ - 1 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := φ)
    nlinarith
  have hcos_sub_abs : |Real.cos φ - 1| ≤ 0.000128 := abs_le.mpr
    ⟨hcos_sub_ge, by linarith [Real.cos_le_one φ]⟩
  have hci_ge : 1 ≤ ci := (rmk1CounterexampleCoeff_props.2.2 _).1
  have hα_bd : |α| ≤ 1 / 15000 := by
    dsimp [α]; rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < 2 * ci)]
    calc |Real.cos φ - 1| * |Real.cos u| / (2 * ci)
        ≤ (0.000128 * 1) / 2 :=
          div_le_div₀ (by positivity) (mul_le_mul hcos_sub_abs (Real.abs_cos_le_one u)
            (abs_nonneg _) (by norm_num)) (by norm_num) (by linarith)
      _ ≤ 1 / 15000 := by norm_num
  have hβ_bd : |β| ≤ 1 / 125 := by
    dsimp [β]; rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < 2 * ci)]
    calc |Real.sin φ| * |Real.sin u| / (2 * ci)
        ≤ (0.016 * 1) / 2 :=
          div_le_div₀ (by positivity) (mul_le_mul hsin_le (Real.abs_sin_le_one u)
            (abs_nonneg _) (by norm_num)) (by norm_num) (by linarith)
      _ ≤ 1 / 125 := by norm_num
  have hδ_bd : |δ| ≤ 1 / 5000 := by
    have hα2 : α ^ 2 ≤ (1 / 15000 : ℝ) ^ 2 := by
      rw [← sq_abs α]; exact pow_le_pow_left₀ (abs_nonneg α) hα_bd 2
    have hβ2 : β ^ 2 ≤ (1 / 125 : ℝ) ^ 2 := by
      rw [← sq_abs β]; exact pow_le_pow_left₀ (abs_nonneg β) hβ_bd 2
    calc |δ| = |2 * α + (α ^ 2 - β ^ 2)| := by dsimp [δ]; ring_nf
      _ ≤ |2 * α| + |α ^ 2 - β ^ 2| := abs_add_le _ _
      _ ≤ 2 * |α| + (α ^ 2 + β ^ 2) := by
          rw [abs_mul, abs_of_pos two_pos]
          linarith [abs_sub (α ^ 2) (β ^ 2), abs_of_nonneg (sq_nonneg α),
            abs_of_nonneg (sq_nonneg β)]
      _ ≤ 1 / 5000 := by linarith
  have hs_pos : 9 / 10 ≤ Real.sqrt (1 + δ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hδ_bd).1])
  have hs_le : Real.sqrt (1 + δ) ≤ 11 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10)]
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hδ_bd).2])
  have hprod : (c (quadPoint 1000 ((i.1 + 999) % 1000)) + ci) *
      (ci + c (quadPoint 1000 ((i.1 + 1) % 1000))) = 4 * ci ^ 2 * (1 + δ) := by
    rw [hprev_eq, hsucc_eq, hci_eq, Real.cos_sub, Real.cos_add]
    have hci_ne : ci ≠ 0 := by linarith
    dsimp [δ, α, β]
    rw [hci_eq]
    have hne' : (2 + Real.cos u) ≠ 0 := by linarith [Real.neg_one_le_cos u]
    field_simp; ring
  have hoff_eq : oneDKJOffDiag c 1000 i + 1 = 1 - 1 / Real.sqrt (1 + δ) := by
    rw [oneDKJOffDiag_apply]
    change -(2 * ci) / Real.sqrt ((c (quadPoint 1000 ((i.1 + 999) % 1000)) + ci) *
      (ci + c (quadPoint 1000 ((i.1 + 1) % 1000)))) + 1 = _
    rw [hprod, Real.sqrt_mul (by positivity), show 4 * ci ^ 2 = (2 * ci) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
    have hci_ne : ci ≠ 0 := by linarith
    have hs_ne : Real.sqrt (1 + δ) ≠ 0 := by linarith
    field_simp; ring
  let s := Real.sqrt (1 + δ)
  have hs_sq : s ^ 2 = 1 + δ := Real.sq_sqrt (by linarith [(abs_le.mp hδ_bd).1])
  have hs_ne : s ≠ 0 := by linarith
  have hs1_ne : s + 1 ≠ 0 := by linarith
  have hδ_eq : δ = s ^ 2 - 1 := by linarith
  have hb_bd : |oneDKJOffDiag c 1000 i + 1| ≤ 1 / 1000 := by
    rw [hoff_eq]
    change |1 - 1 / s| ≤ 1 / 1000
    have hid : 1 - 1 / s = δ / (s * (s + 1)) := by
      rw [hδ_eq]; field_simp; ring
    have hs_prod_pos : 0 < s * (s + 1) := by nlinarith
    rw [hid, abs_div, abs_of_pos hs_prod_pos]
    have hden : 1 ≤ s * (s + 1) := by nlinarith
    calc |δ| / (s * (s + 1)) ≤ |δ| / 1 := div_le_div_of_nonneg_left (abs_nonneg δ) zero_lt_one hden
      _ = |δ| := div_one _
      _ ≤ 1 / 1000 := by linarith
  have herr_bd : |oneDKJOffDiag c 1000 i + 1 - (α - β ^ 2 / 2)| ≤ 1 / 5000000 := by
    rw [hoff_eq]
    change |1 - 1 / s - (α - β ^ 2 / 2)| ≤ 1 / 5000000
    have hid : 1 - 1 / s - (α - β ^ 2 / 2) =
        -(δ ^ 2 * (s + 2) / (2 * s * (s + 1) ^ 2)) + α ^ 2 / 2 := by
      have h1 : 1 - 1 / s - δ / 2 = -(s - 1) ^ 2 * (s + 2) / (2 * s) := by
        rw [hδ_eq]; field_simp; ring
      have h2 : s - 1 = δ / (s + 1) := by rw [hδ_eq]; field_simp; ring
      have h3 : δ / 2 - (α - β ^ 2 / 2) = α ^ 2 / 2 := by dsimp [δ]; ring
      rw [show 1 - 1 / s - (α - β ^ 2 / 2) = (1 - 1 / s - δ / 2) + (δ / 2 - (α - β ^ 2 / 2))
        by ring, h1, h2, h3]
      field_simp
    rw [hid]
    have hδ2 : δ ^ 2 ≤ (1 / 5000 : ℝ) ^ 2 := by
      rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg δ) hδ_bd 2
    have hα2 : α ^ 2 ≤ (1 / 15000 : ℝ) ^ 2 := by
      rw [← sq_abs α]; exact pow_le_pow_left₀ (abs_nonneg α) hα_bd 2
    have ht1 : |-(δ ^ 2 * (s + 2) / (2 * s * (s + 1) ^ 2))| ≤ 4 * δ ^ 2 := by
      have hnum_nn : 0 ≤ δ ^ 2 * (s + 2) := mul_nonneg (sq_nonneg _) (by linarith)
      rw [abs_neg, abs_div, abs_of_nonneg hnum_nn,
        abs_of_pos (by positivity : 0 < 2 * s * (s + 1) ^ 2)]
      have hnum : δ ^ 2 * (s + 2) ≤ δ ^ 2 * 4 := by nlinarith [sq_nonneg δ]
      have hden : (1 : ℝ) ≤ 2 * s * (s + 1) ^ 2 := by nlinarith
      calc δ ^ 2 * (s + 2) / (2 * s * (s + 1) ^ 2)
          ≤ δ ^ 2 * 4 / 1 := div_le_div₀ (by positivity) hnum zero_lt_one hden
        _ = 4 * δ ^ 2 := by ring
    calc |-(δ ^ 2 * (s + 2) / (2 * s * (s + 1) ^ 2)) + α ^ 2 / 2|
        ≤ |-(δ ^ 2 * (s + 2) / (2 * s * (s + 1) ^ 2))| + |α ^ 2 / 2| := abs_add_le _ _
      _ ≤ 4 * δ ^ 2 + α ^ 2 / 2 := by
          rw [abs_of_nonneg (show 0 ≤ α ^ 2 / 2 by positivity)]; linarith
      _ ≤ 1 / 5000000 := by linarith
  exact ⟨hci_eq, hprev_eq, hsucc_eq, hα_bd, hβ_bd, hδ_bd, hoff_eq, hb_bd, herr_bd⟩

private lemma cos_u_shift_250 (i : Fin 1000) :
    let u := fun k : Fin 1000 ↦ Real.pi * (2 * (k.1 : ℝ) + 1) / 500
    let j : Fin 1000 := ⟨(i.1 + 250) % 1000, Nat.mod_lt _ (by omega)⟩
    Real.cos (u j) = -Real.cos (u i) ∧ Real.sin (u j) ^ 2 = Real.sin (u i) ^ 2 := by
  intro u j
  have hc : Real.cos (u j) = -Real.cos (u i) := by
    by_cases hlt : i.1 + 250 < 1000
    · have hj : j.1 = i.1 + 250 := Nat.mod_eq_of_lt hlt
      have harg : u j = u i + Real.pi := by dsimp [u]; rw [hj]; push_cast; ring
      rw [harg, Real.cos_add_pi]
    · have hj : j.1 = i.1 - 750 := by
        dsimp [j]; rw [show i.1 + 250 = (i.1 - 750) + 1000 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have harg : u j = u i + Real.pi + ((-2 : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [u]; rw [hj, Nat.cast_sub (by omega : 750 ≤ i.1)]; push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  refine ⟨hc, ?_⟩
  rw [Real.sin_sq, Real.sin_sq, hc, neg_sq]

private lemma cos_u_shift_125_sq (i : Fin 1000) :
    let u := fun k : Fin 1000 ↦ Real.pi * (2 * (k.1 : ℝ) + 1) / 500
    let j : Fin 1000 := ⟨(i.1 + 125) % 1000, Nat.mod_lt _ (by omega)⟩
    Real.cos (u i) ^ 2 + Real.cos (u j) ^ 2 = 1 := by
  intro u j
  have hc : Real.cos (u j) = -Real.sin (u i) := by
    by_cases hlt : i.1 + 125 < 1000
    · have hj : j.1 = i.1 + 125 := Nat.mod_eq_of_lt hlt
      have harg : u j = u i + Real.pi / 2 := by dsimp [u]; rw [hj]; push_cast; ring
      rw [harg, Real.cos_add_pi_div_two]
    · have hj : j.1 = i.1 - 875 := by
        dsimp [j]; rw [show i.1 + 125 = (i.1 - 875) + 1000 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have harg : u j = u i + Real.pi / 2 + ((-2 : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [u]; rw [hj, Nat.cast_sub (by omega : 875 ≤ i.1)]; push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi_div_two]
  rw [hc, neg_sq, Real.cos_sq_add_sin_sq]

private lemma cos1_pair_prod (i : Fin 1000) :
    let v := cosMode 1000 1
    let φ : ℝ := Real.pi / 250
    let u : ℝ := Real.pi * (2 * (i.1 : ℝ) + 1) / 500
    2 * v i * v ⟨(i.1 + 1) % 1000, Nat.mod_lt _ (by omega)⟩ =
      Real.cos (φ / 2) + Real.cos u := by
  intro v φ u
  have h1 : 2 * Real.pi * ((1 : ℤ) : ℝ) * (i.1 : ℝ) / (1000 : ℕ) = u / 2 - φ / 4 := by
    dsimp [u, φ]; push_cast; ring
  have h2 : 2 * Real.pi * ((1 : ℤ) : ℝ) * (((i.1 + 1) % 1000 : ℕ) : ℝ) / (1000 : ℕ) =
      u / 2 + φ / 4 ∨
      2 * Real.pi * ((1 : ℤ) : ℝ) * (((i.1 + 1) % 1000 : ℕ) : ℝ) / (1000 : ℕ) =
        u / 2 + φ / 4 + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by
    by_cases hlt : i.1 + 1 < 1000
    · left; rw [Nat.mod_eq_of_lt hlt]; dsimp [u, φ]; push_cast; ring
    · right; have hi9 : i.1 = 999 := by omega
      rw [show (i.1 + 1) % 1000 = 0 by rw [hi9], Nat.cast_zero, mul_zero, zero_div]
      dsimp [u, φ]; rw [hi9]; push_cast; ring
  have hv1 : v i = Real.cos (u / 2 - φ / 4) := by dsimp [v]; rw [cosMode_apply, h1]
  have hv2 : v ⟨(i.1 + 1) % 1000, Nat.mod_lt _ (by omega)⟩ = Real.cos (u / 2 + φ / 4) := by
    dsimp [v]; rw [cosMode_apply]
    rcases h2 with h | h <;> rw [h]
    rw [Real.cos_add_int_mul_two_pi]
  have h1p : Real.cos (u / 2 - φ / 4) * Real.cos (u / 2 + φ / 4) =
      Real.cos (u / 2) ^ 2 * Real.cos (φ / 4) ^ 2 -
      Real.sin (u / 2) ^ 2 * Real.sin (φ / 4) ^ 2 := by
    rw [Real.cos_sub, Real.cos_add]; ring
  have hcos_u : Real.cos u = Real.cos (u / 2) ^ 2 - Real.sin (u / 2) ^ 2 := by
    have := Real.cos_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at this
    nlinarith [Real.cos_sq_add_sin_sq (u / 2)]
  have hcos_f : Real.cos (φ / 2) = Real.cos (φ / 4) ^ 2 - Real.sin (φ / 4) ^ 2 := by
    have := Real.cos_two_mul (φ / 4)
    rw [show 2 * (φ / 4) = φ / 2 by ring] at this
    nlinarith [Real.cos_sq_add_sin_sq (φ / 4)]
  rw [hv1, hv2, mul_assoc, h1p, hcos_u, hcos_f, Real.sin_sq (u / 2), Real.sin_sq (φ / 4)]
  ring

private lemma rmk1_pair_bound (x c₀ φ : ℝ) (hx : x ^ 2 ≤ 1) (hc0_ge : 0.99 ≤ c₀)
    (hc0_le : c₀ ≤ 1) (h1mcos : 0.49 * φ ^ 2 ≤ 1 - Real.cos φ)
    (hsin2 : 0.98 * φ ^ 2 ≤ Real.sin φ ^ 2) :
    -((1 - Real.cos φ) * (2 - c₀) * x ^ 2 / (4 - x ^ 2)) +
      -(Real.sin φ ^ 2 / 8 * (1 - x ^ 2) * (c₀ * (8 + 2 * x ^ 2) - 8 * x ^ 2) /
        (4 - x ^ 2) ^ 2) ≤
      -(0.96 * (1 / 16 + 3 / 64 * x ^ 2) * φ ^ 2) := by
  have h4mx2 : 0 < 4 - x ^ 2 := by nlinarith
  have h2mc0 : 1 ≤ 2 - c₀ := by linarith
  have ht1 : 0.49 * φ ^ 2 * x ^ 2 / (4 - x ^ 2) ≤
      (1 - Real.cos φ) * (2 - c₀) * x ^ 2 / (4 - x ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ h4mx2.le
    calc 0.49 * φ ^ 2 * x ^ 2 = (0.49 * φ ^ 2 * 1) * x ^ 2 := by ring
      _ ≤ ((1 - Real.cos φ) * (2 - c₀)) * x ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h1mcos h2mc0 zero_le_one (by linarith [Real.cos_le_one φ]))
          (sq_nonneg x)
  have ht2 : 0.98 * φ ^ 2 / 8 * (1 - x ^ 2) * (0.99 * (8 + 2 * x ^ 2) - 8 * x ^ 2) /
      (4 - x ^ 2) ^ 2 ≤ Real.sin φ ^ 2 / 8 * (1 - x ^ 2) *
        (c₀ * (8 + 2 * x ^ 2) - 8 * x ^ 2) / (4 - x ^ 2) ^ 2 := by
    have h1x : 0 ≤ 1 - x ^ 2 := by linarith
    have hc0_l : 0.99 * (8 + 2 * x ^ 2) - 8 * x ^ 2 ≤ c₀ * (8 + 2 * x ^ 2) - 8 * x ^ 2 := by
      gcongr
    have hc0_pos : 0 ≤ 0.99 * (8 + 2 * x ^ 2) - 8 * x ^ 2 := by nlinarith
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsin2 (by norm_num))
      h1x) hc0_l hc0_pos (by positivity)
  have hpoly : 0.96 * (1 / 16 + 3 / 64 * x ^ 2) ≤
      0.49 * x ^ 2 / (4 - x ^ 2) +
      0.98 / 8 * (1 - x ^ 2) * (0.99 * (8 + 2 * x ^ 2) - 8 * x ^ 2) / (4 - x ^ 2) ^ 2 := by
    rw [div_add_div _ _ h4mx2.ne' (pow_ne_zero 2 h4mx2.ne'), le_div_iff₀ (by positivity)]
    let t := x ^ 2
    have ht_nn : 0 ≤ t := sq_nonneg x
    have ht_le : t ≤ 1 := hx
    have hdiff : ((0.49 * t * (4 - t) ^ 2 +
        (4 - t) * (0.98 / 8 * (1 - t) * (0.99 * (8 + 2 * t) - 8 * t))) -
        0.96 * (1 / 16 + 3 / 64 * t) * ((4 - t) * (4 - t) ^ 2)) =
        (4 - t) * (0.0102 + 0.01235 * t + 0.50245 * t ^ 2 + 0.045 * t ^ 2 * (1 - t)) := by
      ring
    have hterm_nn : 0 ≤ 0.0102 + 0.01235 * t + 0.50245 * t ^ 2 + 0.045 * t ^ 2 * (1 - t) := by
      have ht3 : 0 ≤ t ^ 2 * (1 - t) := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht_le)
      linarith [sq_nonneg t]
    have hprod_nn : 0 ≤ (4 - t) * (0.0102 + 0.01235 * t + 0.50245 * t ^ 2 +
        0.045 * t ^ 2 * (1 - t)) := mul_nonneg (by change 0 ≤ 4 - x ^ 2; linarith) hterm_nn
    linarith [hdiff]
  have hpoly_mul : 0.96 * (1 / 16 + 3 / 64 * x ^ 2) * φ ^ 2 ≤
      0.49 * φ ^ 2 * x ^ 2 / (4 - x ^ 2) +
      0.98 * φ ^ 2 / 8 * (1 - x ^ 2) * (0.99 * (8 + 2 * x ^ 2) - 8 * x ^ 2) /
        (4 - x ^ 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hpoly (sq_nonneg φ)
    linarith [show (0.49 * x ^ 2 / (4 - x ^ 2) + 0.98 / 8 * (1 - x ^ 2) *
        (0.99 * (8 + 2 * x ^ 2) - 8 * x ^ 2) / (4 - x ^ 2) ^ 2) * φ ^ 2 =
      0.49 * φ ^ 2 * x ^ 2 / (4 - x ^ 2) + 0.98 * φ ^ 2 / 8 * (1 - x ^ 2) *
        (0.99 * (8 + 2 * x ^ 2) - 8 * x ^ 2) / (4 - x ^ 2) ^ 2 by ring]
  linarith

private lemma rmk1_eigen0_lt :
    let hA := isHermitian_precondReducedOp rmk1CounterexampleCoeff 1000
    hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ < 3 / 4 := by
  intro hA
  let c := rmk1CounterexampleCoeff
  let φ : ℝ := Real.pi / 250
  let u : Fin 1000 → ℝ := fun i ↦ Real.pi * (2 * (i.1 : ℝ) + 1) / 500
  let b : Fin 1000 → ℝ := fun i ↦ oneDKJOffDiag c 1000 i + 1
  have hpos_q : ∀ q : Fin 1000, 0 < c (quadPoint 1000 q.1) := fun q ↦
    lt_of_lt_of_le zero_lt_one (rmk1CounterexampleCoeff_props.2.2 _).1
  let v := cosMode 1000 1
  have hv_mean : dotProduct v (fun _ ↦ 1) = 0 := by
    have h1 : (fun _ : Fin 1000 ↦ (1 : ℝ)) = cosMode 1000 0 := by ext; simp [cosMode_apply]
    rw [h1, dotProduct_comm]
    exact dotProduct_cosMode_cosMode (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
  have hv0 : v ≠ 0 := cosMode_ne_zero (by omega) _
  have hle_eig := precondReducedOp_eigenvaluesInc_zero_le (c := c) (by omega : 2 ≤ 1000) hv_mean hv0
  have hsum_cos_sq : ∑ i : Fin 1000, Real.cos (u i) ^ 2 = 500 := by
    let sh : Fin 1000 ≃ Fin 1000 :=
      { toFun := fun i ↦ ⟨(i.1 + 125) % 1000, Nat.mod_lt _ (by omega)⟩
        invFun := fun i ↦ ⟨(i.1 + 875) % 1000, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i ↦ Fin.ext <| by
          dsimp only
          rw [Nat.mod_add_mod, show i.1 + 125 + 875 = i.1 + 1000 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.2]
        right_inv := fun i ↦ Fin.ext <| by
          dsimp only
          rw [Nat.mod_add_mod, show i.1 + 875 + 125 = i.1 + 1000 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.2] }
    have h2 : ∑ i : Fin 1000, Real.cos (u (sh i)) ^ 2 = ∑ i : Fin 1000, Real.cos (u i) ^ 2 :=
      Fintype.sum_equiv sh (fun i ↦ Real.cos (u (sh i)) ^ 2)
        (fun i ↦ Real.cos (u i) ^ 2) (fun _ ↦ rfl)
    have hadd : 2 * ∑ i : Fin 1000, Real.cos (u i) ^ 2 =
        ∑ i : Fin 1000, (Real.cos (u i) ^ 2 + Real.cos (u (sh i)) ^ 2) := by
      rw [Finset.sum_add_distrib, h2]; ring
    have hconst : ∑ i : Fin 1000, (Real.cos (u i) ^ 2 + Real.cos (u (sh i)) ^ 2) = 1000 := by
      simp_rw [show ∀ i : Fin 1000, Real.cos (u i) ^ 2 + Real.cos (u (sh i)) ^ 2 = 1 from
        fun i ↦ cos_u_shift_125_sq i]
      simp
    linarith
  have hvv_eq : dotProduct v v = 500 := by
    have hsum_cos2 : ∑ i : Fin 1000, Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) * (i.1 : ℝ) / 1000) =
        0 := by
      have h1 : (fun _ : Fin 1000 ↦ (1 : ℝ)) = cosMode 1000 0 := by ext; simp [cosMode_apply]
      have hdot := dotProduct_cosMode_cosMode (by omega : 2 ≤ 1000) le_rfl (by omega)
        (by omega) (by omega) (by omega : (0 : ℤ) ≠ 2)
      rw [← h1] at hdot
      simpa [dotProduct, cosMode_apply] using hdot
    have hpt : ∀ i : Fin 1000, v i * v i =
        (1 + Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) * (i.1 : ℝ) / 1000)) / 2 := fun i ↦ by
      simp only [v, cosMode_apply, ← sq]
      have := Real.cos_two_mul (2 * Real.pi * ((1 : ℤ) : ℝ) * (i.1 : ℝ) / (1000 : ℕ))
      rw [show 2 * (2 * Real.pi * ((1 : ℤ) : ℝ) * (i.1 : ℝ) / (1000 : ℕ)) =
        2 * Real.pi * ((2 : ℤ) : ℝ) * (i.1 : ℝ) / 1000 by push_cast; ring] at this
      nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * ((1 : ℤ) : ℝ) * (i.1 : ℝ) / (1000 : ℕ))]
    calc dotProduct v v = ∑ i : Fin 1000, v i * v i := rfl
      _ = ∑ i : Fin 1000, (1 + Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) * (i.1 : ℝ) / 1000)) / 2 :=
        Finset.sum_congr rfl fun i _ ↦ hpt i
      _ = (∑ _i : Fin 1000, (1 : ℝ) / 2) +
          (∑ i : Fin 1000, Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) * (i.1 : ℝ) / 1000)) / 2 := by
        simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      _ = 500 := by rw [hsum_cos2]; simp; norm_num
  have hvK0v_pos : 0 < dotProduct v (oneDK0 1000 *ᵥ v) := by
    rw [oneDK0_mulVec_cosMode (by omega), dotProduct_smul, smul_eq_mul, hvv_eq,
      oneDK0Eigenval_eq_four_sin_sq]
    have hsin_pos : 0 < Real.sin (Real.pi * ((1 : ℤ) : ℝ) / (1000 : ℕ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by rw [div_lt_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_pos])
    positivity
  have hφ_pos : 0 < φ := by dsimp [φ]; positivity
  have hφ_ub : φ < 0.016 := by dsimp [φ]; linarith [Real.pi_lt_four]
  have hφ_lb : 0.012 ≤ φ := by dsimp [φ]; linarith [Real.pi_gt_three]
  have hvK0v_ub : dotProduct v (oneDK0 1000 *ᵥ v) ≤ 125 * φ ^ 2 := by
    rw [oneDK0_mulVec_cosMode (by omega), dotProduct_smul, smul_eq_mul, hvv_eq,
      oneDK0Eigenval_eq_four_sin_sq]
    have hsin : |Real.sin (Real.pi * ((1 : ℤ) : ℝ) / (1000 : ℕ))| ≤
        |Real.pi * ((1 : ℤ) : ℝ) / (1000 : ℕ)| := Real.abs_sin_le_abs
    have hsq : Real.sin (Real.pi * ((1 : ℤ) : ℝ) / (1000 : ℕ)) ^ 2 ≤ (φ / 4) ^ 2 := by
      rw [← sq_abs (Real.sin _)]
      have heq : |Real.pi * ((1 : ℤ) : ℝ) / (1000 : ℕ)| = φ / 4 := by
        rw [abs_of_pos (by positivity)]; dsimp [φ]; push_cast; ring
      rw [← heq]; exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith
  have hsin_hf : 0.99 * (φ / 2) ≤ Real.sin (φ / 2) := by
    have hs := Real.sin_gt_sub_cube (by positivity : 0 < φ / 2)
    nlinarith [sq_nonneg φ]
  have h1mcos : 0.49 * φ ^ 2 ≤ 1 - Real.cos φ := by
    have hcos : 1 - Real.cos φ = 2 * Real.sin (φ / 2) ^ 2 := by
      have := Real.cos_two_mul (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at this
      nlinarith [Real.cos_sq_add_sin_sq (φ / 2)]
    rw [hcos]
    nlinarith [sq_nonneg (Real.sin (φ / 2) - 0.99 * (φ / 2))]
  have hsin_f : 0.99 * φ ≤ Real.sin φ := by
    have hs := Real.sin_gt_sub_cube hφ_pos
    nlinarith [sq_nonneg φ]
  have hsin2 : 0.98 * φ ^ 2 ≤ Real.sin φ ^ 2 := by
    nlinarith [sq_nonneg (Real.sin φ - 0.99 * φ)]
  have hc0_ge : 0.99 ≤ Real.cos (φ / 2) := by
    have := Real.one_sub_sq_div_two_le_cos (x := φ / 2)
    nlinarith
  have hc0_le : Real.cos (φ / 2) ≤ 1 := Real.cos_le_one _
  let αf : Fin 1000 → ℝ := fun i ↦ (Real.cos φ - 1) * Real.cos (u i) /
    (2 * c (quadPoint 1000 i.1))
  let βf : Fin 1000 → ℝ := fun i ↦ Real.sin φ * Real.sin (u i) /
    (2 * c (quadPoint 1000 i.1))
  let p_v : Fin 1000 → ℝ := fun i ↦ 2 * v i * v ⟨(i.1 + 1) % 1000, Nat.mod_lt _ (by omega)⟩
  have hdiff_eq : dotProduct v ((oneDKJ c 1000 - oneDK0 1000) *ᵥ v) =
      ∑ i : Fin 1000, b i * p_v i := by
    rw [oneDKJ_sub_oneDK0_eq_periodicSymTridiag (by omega) hpos_q,
      dotProduct_periodicSymTridiag_zero_diag (by omega) b v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [p_v]; ring
  have herr_sum : |∑ i : Fin 1000, (b i - (αf i - βf i ^ 2 / 2)) * p_v i| ≤ 0.0004 := by
    have hterm : ∀ i : Fin 1000, |(b i - (αf i - βf i ^ 2 / 2)) * p_v i| ≤ 2 / 5000000 :=
      fun i ↦ by
        have hb1 := (rmk1_offDiag_params i).2.2.2.2.2.2.2.2
        have hp1 : |p_v i| ≤ 2 := by
          dsimp [p_v]; rw [abs_mul, abs_mul, abs_of_pos two_pos]
          have hv1 : |v i| ≤ 1 := by dsimp [v]; rw [cosMode_apply]; exact Real.abs_cos_le_one _
          have hv2 : |v ⟨(i.1 + 1) % 1000, Nat.mod_lt _ (by omega)⟩| ≤ 1 := by
            dsimp [v]; rw [cosMode_apply]; exact Real.abs_cos_le_one _
          calc 2 * |v i| * |v ⟨(i.1 + 1) % 1000, _⟩| ≤ 2 * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hv1 zero_le_two)
                  hv2 (abs_nonneg _) (by norm_num)
            _ = 2 := by ring
        rw [abs_mul]
        calc |b i - (αf i - βf i ^ 2 / 2)| * |p_v i|
            ≤ (1 / 5000000) * 2 := mul_le_mul hb1 hp1 (abs_nonneg _) (by norm_num)
          _ = 2 / 5000000 := by ring
    calc |∑ i : Fin 1000, (b i - (αf i - βf i ^ 2 / 2)) * p_v i|
        ≤ ∑ i : Fin 1000, |(b i - (αf i - βf i ^ 2 / 2)) * p_v i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 1000, (2 / 5000000 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 0.0004 := by simp; norm_num
  let sh2 : Fin 1000 ≃ Fin 1000 :=
    { toFun := fun i ↦ ⟨(i.1 + 250) % 1000, Nat.mod_lt _ (by omega)⟩
      invFun := fun i ↦ ⟨(i.1 + 750) % 1000, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ Fin.ext <| by
        dsimp only
        rw [Nat.mod_add_mod, show i.1 + 250 + 750 = i.1 + 1000 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.2]
      right_inv := fun i ↦ Fin.ext <| by
        dsimp only
        rw [Nat.mod_add_mod, show i.1 + 750 + 250 = i.1 + 1000 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.2] }
  have hpair_le : ∀ i : Fin 1000,
      (αf i - βf i ^ 2 / 2) * p_v i + (αf (sh2 i) - βf (sh2 i) ^ 2 / 2) * p_v (sh2 i) ≤
        -(0.96 * (1 / 16 + 3 / 64 * Real.cos (u i) ^ 2) * φ ^ 2) := fun i ↦ by
    let x := Real.cos (u i)
    let c₀ := Real.cos (φ / 2)
    have hx_bd : x ^ 2 ≤ 1 := Real.cos_sq_le_one (u i)
    have hx_mem : -1 ≤ x ∧ x ≤ 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hci_eq : c (quadPoint 1000 i.1) = 2 + x := (rmk1_offDiag_params i).1
    have hsh_c : c (quadPoint 1000 (sh2 i).1) = 2 + Real.cos (u (sh2 i)) :=
      (rmk1_offDiag_params (sh2 i)).1
    have hsh_cos : Real.cos (u (sh2 i)) = -x := (cos_u_shift_250 i).1
    have hsh_sin2 : Real.sin (u (sh2 i)) ^ 2 = Real.sin (u i) ^ 2 := (cos_u_shift_250 i).2
    have hcj_eq : c (quadPoint 1000 (sh2 i).1) = 2 - x := by
      rw [hsh_c, hsh_cos]; ring
    have hp_i : p_v i = c₀ + x := cos1_pair_prod i
    have hp_sh : p_v (sh2 i) = c₀ + Real.cos (u (sh2 i)) := cos1_pair_prod (sh2 i)
    have hp_j : p_v (sh2 i) = c₀ - x := by rw [hp_sh, hsh_cos]; ring
    have hsin_i : Real.sin (u i) ^ 2 = 1 - x ^ 2 := by
      dsimp [x]; linarith [Real.cos_sq_add_sin_sq (u i)]
    have hsin_j : Real.sin (u (sh2 i)) ^ 2 = 1 - x ^ 2 := by
      rw [hsh_sin2, hsin_i]
    have h2px : 0 < 2 + x := by linarith [hx_mem.1]
    have h2mx : 0 < 2 - x := by linarith [hx_mem.2]
    have h4mx2 : 4 - x ^ 2 ≠ 0 := by nlinarith
    have hx_eq : Real.cos (u i) = x := rfl
    have hα_pair : αf i * p_v i + αf (sh2 i) * p_v (sh2 i) =
        -((1 - Real.cos φ) * (2 - c₀) * x ^ 2 / (4 - x ^ 2)) := by
      dsimp [αf]; rw [hci_eq, hcj_eq, hp_i, hp_j, hsh_cos, hx_eq]
      field_simp [h2px.ne', h2mx.ne', h4mx2]; ring
    have hβ_pair : (-βf i ^ 2 / 2) * p_v i + (-βf (sh2 i) ^ 2 / 2) * p_v (sh2 i) =
        -(Real.sin φ ^ 2 / 8 * (1 - x ^ 2) * (c₀ * (8 + 2 * x ^ 2) - 8 * x ^ 2) /
          (4 - x ^ 2) ^ 2) := by
      dsimp [βf]; rw [hci_eq, hcj_eq, hp_i, hp_j]
      have heq1 : (Real.sin φ * Real.sin (u i) / (2 * (2 + x))) ^ 2 =
          Real.sin φ ^ 2 * (1 - x ^ 2) / (4 * (2 + x) ^ 2) := by
        field_simp [h2px.ne']; rw [hsin_i]; ring
      have heq2 : (Real.sin φ * Real.sin (u (sh2 i)) / (2 * (2 - x))) ^ 2 =
          Real.sin φ ^ 2 * (1 - x ^ 2) / (4 * (2 - x) ^ 2) := by
        field_simp [h2mx.ne']; rw [hsin_j]; ring
      rw [heq1, heq2]
      field_simp [h2px.ne', h2mx.ne', h4mx2]; ring
    have hid_all : (αf i - βf i ^ 2 / 2) * p_v i +
        (αf (sh2 i) - βf (sh2 i) ^ 2 / 2) * p_v (sh2 i) =
        (αf i * p_v i + αf (sh2 i) * p_v (sh2 i)) +
        ((-βf i ^ 2 / 2) * p_v i + (-βf (sh2 i) ^ 2 / 2) * p_v (sh2 i)) := by ring
    rw [hid_all, hα_pair, hβ_pair]
    exact rmk1_pair_bound x c₀ φ hx_bd hc0_ge hc0_le h1mcos hsin2
  have hmain_sum : ∑ i : Fin 1000, (αf i - βf i ^ 2 / 2) * p_v i ≤ -41.25 * φ ^ 2 := by
    let g : Fin 1000 → ℝ := fun i ↦ (αf i - βf i ^ 2 / 2) * p_v i
    have hsh : ∑ i : Fin 1000, g (sh2 i) = ∑ i : Fin 1000, g i :=
      Fintype.sum_equiv sh2 _ _ fun _ ↦ rfl
    have h2sum : 2 * ∑ i : Fin 1000, g i = ∑ i : Fin 1000, (g i + g (sh2 i)) := by
      rw [Finset.sum_add_distrib, hsh]; ring
    have hle_sum : ∑ i : Fin 1000, (g i + g (sh2 i)) ≤
        ∑ i : Fin 1000, -(0.96 * (1 / 16 + 3 / 64 * Real.cos (u i) ^ 2) * φ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ hpair_le i
    have hrhs : ∑ i : Fin 1000, -(0.96 * (1 / 16 + 3 / 64 * Real.cos (u i) ^ 2) * φ ^ 2) =
        -82.5 * φ ^ 2 := by
      simp_rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, ← Finset.mul_sum,
        hsum_cos_sq]
      norm_num
    linarith
  have hdiff_ub : dotProduct v ((oneDKJ c 1000 - oneDK0 1000) *ᵥ v) < -(1 / 4) * (125 * φ ^ 2) := by
    have hsum_split : ∑ i : Fin 1000, b i * p_v i =
        (∑ i : Fin 1000, (b i - (αf i - βf i ^ 2 / 2)) * p_v i) +
        ∑ i : Fin 1000, (αf i - βf i ^ 2 / 2) * p_v i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff_eq, hsum_split]
    have herr1 := (abs_le.mp herr_sum).2
    have hφ2_lb : 0.000144 ≤ φ ^ 2 := by nlinarith
    linarith
  have hquot_lt : dotProduct v (oneDKJ c 1000 *ᵥ v) / dotProduct v (oneDK0 1000 *ᵥ v) < 3 / 4 := by
    have hid : dotProduct v (oneDKJ c 1000 *ᵥ v) / dotProduct v (oneDK0 1000 *ᵥ v) =
        1 + dotProduct v ((oneDKJ c 1000 - oneDK0 1000) *ᵥ v) /
          dotProduct v (oneDK0 1000 *ᵥ v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, sub_div, div_self hvK0v_pos.ne']; ring
    rw [hid]
    have hdiv : dotProduct v ((oneDKJ c 1000 - oneDK0 1000) *ᵥ v) /
        dotProduct v (oneDK0 1000 *ᵥ v) < -(1 / 4) := by
      rw [div_lt_iff₀ hvK0v_pos]
      nlinarith
    linarith
  exact lt_of_le_of_lt hle_eig hquot_lt

private lemma rmk1_eigen988_ge :
    let hA := isHermitian_precondReducedOp rmk1CounterexampleCoeff 1000
    999 / 1000 ≤ hA.eigenvaluesInc ⟨988, by rw [Fintype.card_fin]; omega⟩ := by
  intro hA
  let c := rmk1CounterexampleCoeff
  let b : Fin 1000 → ℝ := fun i ↦ oneDKJOffDiag c 1000 i + 1
  have hpos_q : ∀ q : Fin 1000, 0 < c (quadPoint 1000 q.1) := fun q ↦
    lt_of_lt_of_le zero_lt_one (rmk1CounterexampleCoeff_props.2.2 _).1
  have hb_bd : ∀ i : Fin 1000, |b i| ≤ 1 / 1000 := fun i ↦ (rmk1_offDiag_params i).2.2.2.2.2.2.2.1
  let u_B : Fin 251 → Fin 1000 → ℝ := fun r ↦ cosMode 1000 ((250 + r.1 : ℕ) : ℤ)
  let B_v : Submodule ℝ (Fin 1000 → ℝ) := Submodule.span ℝ (Set.range u_B)
  have hmean_B : ∀ v ∈ B_v, dotProduct v (fun _ ↦ 1) = 0 := fun v hv ↦ by
    have h1 : (fun _ : Fin 1000 ↦ (1 : ℝ)) = cosMode 1000 0 := by ext; simp [cosMode_apply]
    rw [h1]
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_dotProduct, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [smul_dotProduct, hx, smul_eq_mul, mul_zero]) hv
    rintro _ ⟨r, rfl⟩
    rw [dotProduct_comm]
    exact dotProduct_cosMode_cosMode (by omega) le_rfl (Int.natCast_nonneg _) (by omega)
      (by exact_mod_cast (by omega : 2 * (250 + r.1) ≤ 1000))
      (by exact_mod_cast (by omega : 0 ≠ 250 + r.1))
  have hdim_B : 11 ≤ Module.finrank ℝ B_v := by
    have hne_B : ∀ r, u_B r ≠ 0 := fun _ ↦ cosMode_ne_zero (by omega) _
    have horth_B : Pairwise fun r₁ r₂ ↦ dotProduct (u_B r₁) (u_B r₂) = 0 := fun r₁ r₂ hne ↦
      dotProduct_cosMode_cosMode (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast (by omega : 2 * (250 + r₁.1) ≤ 1000))
        (by exact_mod_cast (by omega : 2 * (250 + r₂.1) ≤ 1000))
        (fun h ↦ hne (Fin.ext (by exact_mod_cast (by have := congrArg id h; omega : r₁.1 = r₂.1))))
    have hli : LinearIndependent ℝ u_B := by
      classical
      rw [linearIndependent_iff']
      intro s g hg j hj
      have hdot : dotProduct (∑ k ∈ s, g k • u_B k) (u_B j) = 0 := by rw [hg, zero_dotProduct]
      rw [sum_dotProduct] at hdot
      simp_rw [smul_dotProduct, smul_eq_mul] at hdot
      rw [Finset.sum_eq_single_of_mem j hj (fun k _ hki ↦ by rw [horth_B hki, mul_zero])]
        at hdot
      have hself : dotProduct (u_B j) (u_B j) ≠ 0 := fun h0 ↦ hne_B j <| funext fun r ↦
        mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          mul_self_nonneg _).mp h0 r (Finset.mem_univ r))
      exact (mul_eq_zero.mp hdot).resolve_right hself
    rw [show B_v = Submodule.span ℝ (Set.range u_B) from rfl, finrank_span_eq_card hli,
      Fintype.card_fin]
    omega
  have hray_B : ∀ v ∈ B_v, v ≠ 0 →
      999 / 1000 ≤ dotProduct v (oneDKJ c 1000 *ᵥ v) / dotProduct v (oneDK0 1000 *ᵥ v) := by
    intro v hv hv0
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨coeff, rfl⟩
    have horth_B : Pairwise fun r₁ r₂ ↦ dotProduct (u_B r₁) (u_B r₂) = 0 := fun r₁ r₂ hne ↦
      dotProduct_cosMode_cosMode (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast (by omega : 2 * (250 + r₁.1) ≤ 1000))
        (by exact_mod_cast (by omega : 2 * (250 + r₂.1) ≤ 1000))
        (fun h ↦ hne (Fin.ext (by exact_mod_cast (by have := congrArg id h; omega : r₁.1 = r₂.1))))
    have hdot_sum : ∀ (a d : Fin 251 → ℝ),
        dotProduct (∑ j, a j • u_B j) (∑ k, d k • u_B k) =
          ∑ j, (a j * d j) * dotProduct (u_B j) (u_B j) := fun a d ↦ by
      simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [horth_B hkj]; ring)
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      ring
    have hvv := hdot_sum coeff coeff
    have hvKv : dotProduct (∑ j, coeff j • u_B j) (oneDK0 1000 *ᵥ ∑ j, coeff j • u_B j) =
        ∑ j, (coeff j * (coeff j * oneDK0Eigenval 1000 ((250 + j.1 : ℕ) : ℤ))) *
          dotProduct (u_B j) (u_B j) := by
      rw [Matrix.mulVec_sum]
      have hmul : (∑ j, oneDK0 1000 *ᵥ (coeff j • u_B j)) =
          ∑ j, (coeff j * oneDK0Eigenval 1000 ((250 + j.1 : ℕ) : ℤ)) • u_B j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec_smul, oneDK0_mulVec_cosMode (by omega), smul_smul]
      rw [hmul, hdot_sum coeff _]
    have hK0_ge : 2 * dotProduct (∑ j, coeff j • u_B j) (∑ j, coeff j • u_B j) ≤
        dotProduct (∑ j, coeff j • u_B j) (oneDK0 1000 *ᵥ ∑ j, coeff j • u_B j) := by
      rw [hvv, hvKv, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have heig2 : 2 ≤ oneDK0Eigenval 1000 ((250 + j.1 : ℕ) : ℤ) := by
        rw [oneDK0Eigenval_apply]
        have hcos0 : Real.cos (2 * Real.pi * (((250 + j.1 : ℕ) : ℤ) : ℝ) / (1000 : ℕ)) ≤ 0 := by
          have h1 : Real.pi / 2 ≤ 2 * Real.pi * (((250 + j.1 : ℕ) : ℤ) : ℝ) / (1000 : ℕ) := by
            have hge : (250 : ℝ) ≤ (250 + j.1 : ℕ) := by
              exact_mod_cast (by omega : 250 ≤ 250 + j.1)
            push_cast at hge ⊢; rw [le_div_iff₀ (by norm_num)]; nlinarith [Real.pi_pos]
          have h2 : 2 * Real.pi * (((250 + j.1 : ℕ) : ℤ) : ℝ) / (1000 : ℕ) ≤ Real.pi := by
            have hle : ((250 + j.1 : ℕ) : ℝ) ≤ 500 := by
              exact_mod_cast (by omega : 250 + j.1 ≤ 500)
            push_cast at hle ⊢; rw [div_le_iff₀ (by norm_num)]; nlinarith [Real.pi_pos]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le h1
            (h2.trans (by linarith [Real.pi_pos]))
        linarith
      have hw : 0 ≤ coeff j * coeff j * dotProduct (u_B j) (u_B j) :=
        mul_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      calc 2 * (coeff j * coeff j * dotProduct (u_B j) (u_B j))
          ≤ oneDK0Eigenval 1000 ((250 + j.1 : ℕ) : ℤ) *
              (coeff j * coeff j * dotProduct (u_B j) (u_B j)) :=
            mul_le_mul_of_nonneg_right heig2 hw
        _ = (coeff j * (coeff j * oneDK0Eigenval 1000 ((250 + j.1 : ℕ) : ℤ))) *
              dotProduct (u_B j) (u_B j) := by ring
    have hvv_pos : 0 < dotProduct (∑ j, coeff j • u_B j) (∑ j, coeff j • u_B j) := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun h0 ↦
        hv0 (funext fun r ↦ mul_self_eq_zero.mp ?_)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp h0.symm r
        (Finset.mem_univ r)
    have hdiff_le :
        |dotProduct (∑ j, coeff j • u_B j) ((oneDKJ c 1000 - oneDK0 1000) *ᵥ
            ∑ j, coeff j • u_B j)| ≤
          (2 / 1000) * dotProduct (∑ j, coeff j • u_B j) (∑ j, coeff j • u_B j) := by
      let w := ∑ j, coeff j • u_B j
      rw [oneDKJ_sub_oneDK0_eq_periodicSymTridiag (by omega) hpos_q,
        dotProduct_periodicSymTridiag_zero_diag (by omega) b w]
      let nxt : Fin 1000 → Fin 1000 := fun i ↦ ⟨(i.1 + 1) % 1000, Nat.mod_lt _ (by omega)⟩
      let prv : Fin 1000 → Fin 1000 := fun i ↦ ⟨(i.1 + 999) % 1000, Nat.mod_lt _ (by omega)⟩
      have hnxt_prv : ∀ i : Fin 1000, prv (nxt i) = i := fun i ↦ Fin.ext <| by
        dsimp [nxt, prv]
        rw [Nat.mod_add_mod, show i.1 + 1 + 999 = i.1 + 1000 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.2]
      have hprv_nxt : ∀ i : Fin 1000, nxt (prv i) = i := fun i ↦ Fin.ext <| by
        dsimp [nxt, prv]
        rw [Nat.mod_add_mod, show i.1 + 999 + 1 = i.1 + 1000 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.2]
      have hsum_nxt : ∑ i : Fin 1000, w (nxt i) ^ 2 = dotProduct w w := by
        have heq : ∑ i : Fin 1000, w (nxt i) ^ 2 = ∑ i : Fin 1000, w i ^ 2 :=
          Fintype.sum_equiv ⟨nxt, prv, hnxt_prv, hprv_nxt⟩
            (fun i ↦ w (nxt i) ^ 2) (fun i ↦ w i ^ 2) (fun _ ↦ rfl)
        rw [heq]; simp [dotProduct, sq]
      have hsum_w : ∑ i : Fin 1000, w i ^ 2 = dotProduct w w := by simp [dotProduct, sq]
      rw [abs_mul, abs_of_pos two_pos]
      calc 2 * |∑ i : Fin 1000, b i * w i * w (nxt i)|
          ≤ 2 * ∑ i : Fin 1000, |b i * w i * w (nxt i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
        _ ≤ 2 * ∑ i : Fin 1000, (1 / 1000 : ℝ) * (w i ^ 2 + w (nxt i) ^ 2) / 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
            have hb1 := hb_bd i
            have h2 : 2 * (|w i| * |w (nxt i)|) ≤ w i ^ 2 + w (nxt i) ^ 2 := by
              nlinarith [sq_nonneg (|w i| - |w (nxt i)|), sq_abs (w i), sq_abs (w (nxt i))]
            rw [abs_mul, abs_mul]
            calc |b i| * |w i| * |w (nxt i)|
                ≤ (1 / 1000 : ℝ) * (|w i| * |w (nxt i)|) := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hb1 (by positivity)
              _ ≤ (1 / 1000 : ℝ) * ((w i ^ 2 + w (nxt i) ^ 2) / 2) := by gcongr; linarith
              _ = (1 / 1000 : ℝ) * (w i ^ 2 + w (nxt i) ^ 2) / 2 := by ring
        _ = (1 / 1000 : ℝ) * ((∑ i : Fin 1000, w i ^ 2) + ∑ i : Fin 1000, w (nxt i) ^ 2) := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
            ring
        _ = (2 / 1000 : ℝ) * dotProduct w w := by rw [hsum_w, hsum_nxt]; ring
    have hK0_pos : 0 < dotProduct (∑ j, coeff j • u_B j)
        (oneDK0 1000 *ᵥ ∑ j, coeff j • u_B j) := by linarith
    have hquot_ge : dotProduct (∑ j, coeff j • u_B j) (oneDKJ c 1000 *ᵥ ∑ j, coeff j • u_B j) /
        dotProduct (∑ j, coeff j • u_B j) (oneDK0 1000 *ᵥ ∑ j, coeff j • u_B j) =
        1 + dotProduct (∑ j, coeff j • u_B j) ((oneDKJ c 1000 - oneDK0 1000) *ᵥ
          ∑ j, coeff j • u_B j) /
          dotProduct (∑ j, coeff j • u_B j) (oneDK0 1000 *ᵥ ∑ j, coeff j • u_B j) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, sub_div, div_self hK0_pos.ne']; ring
    rw [hquot_ge]
    have hlo := (abs_le.mp hdiff_le).1
    have hdiv_ge : -(1 / 1000 : ℝ) ≤
        dotProduct (∑ j, coeff j • u_B j) ((oneDKJ c 1000 - oneDK0 1000) *ᵥ
          ∑ j, coeff j • u_B j) /
          dotProduct (∑ j, coeff j • u_B j) (oneDK0 1000 *ᵥ ∑ j, coeff j • u_B j) := by
      rw [le_div_iff₀ hK0_pos]; nlinarith
    linarith
  exact precondReducedOp_le_eigenvaluesInc_of_subspace (by omega) B_v hmean_B
    (k := ⟨988, by rw [Fintype.card_fin]; omega⟩) (by dsimp; omega) hray_B

/-- **Remark 1 clarification and quantitative witness (`\label{rmk1}`,
`Ladecky_et_al_arxiv.tex:1591-1592`)**: for `1`-periodic `c(x) = 2 + cos(4π x)` (`1 ≤ c ≤ 3`) at
`N = 1000`, `α = 1 / 3`, acknowledging Remark 1's own caveat (*"However, minimum of `c` and
magnitudes of `c'` and `c''` influence the condition number as well"*):
1. The `1`-dimensional constant kernel mode `ker K_0` reduces dimension `1000 → 999` on `E₀^⊥`,
   inside which Lemma 1's subspace `V_α ⊂ E₀^⊥` has codimension
   `dirichletLowCutoff 1000 (1/3) = 10` (`dim V_α = 1000 - 2 * ⌊1000^(1/3) / 2⌋ - 1 = 989`). By
   two-sided Courant–Fischer, this excludes `10` smallest (`λ_0..λ_9`) and `10` largest
   (`λ_{989}..λ_{998}`) eigenvalues on `E₀^⊥` (leaving `979` interior modes, rather than `11`
   across both ends or `10` at the top only);
2. Illustrating the `c, c', c''` sensitivity, literally dropping only the `10` largest eigenvalues
   (`λ_{989}..λ_{998}`) leaves `λ_0 < 3 / 4` (`|λ_0 - 1| > 1 / 4 > 1 / 100`) and
   `λ_{988} ≥ 999 / 1000`, so `λ_{988} / λ_0 > 333 / 250 > 101 / 99`. -/
theorem rmk1_counterexample_at_1000 :
    let hA := isHermitian_precondReducedOp rmk1CounterexampleCoeff 1000
    dirichletLowCutoff 1000 (1 / 3) = 10 ∧
    1000 - 2 * Nat.floor ((1000 : ℝ) ^ (1 / 3 : ℝ) / 2) - 1 = 989 ∧
    hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ < 3 / 4 ∧
    1 / 100 < |hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ - 1| ∧
    999 / 1000 ≤ hA.eigenvaluesInc ⟨988, by rw [Fintype.card_fin]; omega⟩ ∧
    101 / 99 < hA.eigenvaluesInc ⟨988, by rw [Fintype.card_fin]; omega⟩ /
      hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
  intro hA
  obtain ⟨h1000, _, _, _⟩ := remark1_example_values
  have hfl : Nat.floor ((1000 : ℝ) ^ (1 / 3 : ℝ) / 2) = 5 := by
    rw [h1000, show (10 : ℝ) / 2 = ((5 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  have hfl' : Nat.floor (((1000 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / 2) = 5 := by
    simpa using hfl
  have hcut : dirichletLowCutoff 1000 (1 / 3) = 10 := by
    rw [dirichletLowCutoff_apply, hfl']
  have hdim_num : 1000 - 2 * Nat.floor ((1000 : ℝ) ^ (1 / 3 : ℝ) / 2) - 1 = 989 := by
    rw [hfl]
  have hpos_q : ∀ q : Fin 1000, 0 < rmk1CounterexampleCoeff (quadPoint 1000 q.1) := fun q ↦
    lt_of_lt_of_le zero_lt_one (rmk1CounterexampleCoeff_props.2.2 _).1
  have hlam0_lt : hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ < 3 / 4 := rmk1_eigen0_lt
  have hlam988_ge : 999 / 1000 ≤ hA.eigenvaluesInc ⟨988, by rw [Fintype.card_fin]; omega⟩ :=
    rmk1_eigen988_ge
  have hlam0_pos : 0 < hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
    let hP := posDef_precondReducedOp (by omega : 2 ≤ 1000) hpos_q
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 999)))
    let k0 : Fin (Fintype.card (Fin 999)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
    have hk : hA.eigenvaluesInc k0 = hP.isHermitian.eigenvalues (e k0.rev) := by
      change hA.eigenvalues₀ k0.rev = hP.isHermitian.eigenvalues₀ (e.symm (e k0.rev))
      rw [Equiv.symm_apply_apply]
    rw [show (⟨0, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin 999))) = k0 from rfl,
      hk]
    exact hP.eigenvalues_pos _
  have hdist : 1 / 100 < |hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ - 1| := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  have hcond : 101 / 99 < hA.eigenvaluesInc ⟨988, by rw [Fintype.card_fin]; omega⟩ /
      hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
    rw [lt_div_iff₀ hlam0_pos]; nlinarith
  exact ⟨hcut, hdim_num, hlam0_lt, hdist, hlam988_ge, hcond⟩

end SpectralCounterexamples

end Papers.arxiv_2508_02613
