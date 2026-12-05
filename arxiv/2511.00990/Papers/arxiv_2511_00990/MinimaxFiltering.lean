module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Filtering of periodically correlated processes", arXiv:2511.00990,
   https://arxiv.org/abs/2511.00990. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00990.ClassicFiltering

/-!
# Minimax (Robust) Filtering and Conditional Extremum Characterizations

Formalization of Section 4 of Iryna Dubovets'ka and Mykhailo Moklyachuk,
*Filtering of periodically correlated processes* (`arXiv:2511.00990`):

- **Conditional extremum characterizations** (`\label{lem1}`,
  `\label{eq18}`–`\label{eq21}`): `lemma_4_1_signal`, `lemma_4_1_noise`, `lemma_4_1`,
  `lemma_4_2`, `lemma_4_3`.
- **Saddle-point theory and linear MSE functional** (Section 4, lines 342–352):
  `saddlePoint_of_sup_mse`, `saddlePoint_sSup_eq`, `saddlePoint_implies_minimax`,
  `saddlePoint_implies_leastFavorable`, `optSpecCharSignal_eq_optSpecCharNoise`,
  `mse_at_optimal_linear_repr`.

## Source correspondence

- `\label{lem1}`: `lemma_4_1_signal`, `lemma_4_1_noise`,
  `lemma_4_1`
- `\label{lem2}`: `lemma_4_2`
- `\label{lem3}`: `lemma_4_3`
- Section 4 saddle-point relations & `\label{eq22}`: `saddlePoint_of_sup_mse`,
  `saddlePoint_implies_minimax`, `saddlePoint_implies_leastFavorable`,
  `optSpecCharSignal_eq_optSpecCharNoise`, `mse_at_optimal_linear_repr`
-/

@[expose] public section

open scoped ComplexConjugate ENNReal
open MeasureTheory

namespace Papers.arxiv_2511_00990

/-! ### 1. Nonnegativity of MSE and Saddle-Point Theory (Section 4) -/

/-- Nonnegativity of `meanSquareError` under positive semidefinite spectral densities. -/
theorem meanSquareError_nonneg {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hf : ∀ (lam : ℝ) (x : SeqL2), 0 ≤ (inner ℂ x (f lam x)).re)
    (hg : ∀ (lam : ℝ) (x : SeqL2), 0 ≤ (inner ℂ x (g lam x)).re)
    (a h : ℕ → SeqL2) :
    0 ≤ meanSquareError f g a h := by
  rw [meanSquareError_def]
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hint1 : 0 ≤ ∫ lam in (-Real.pi)..Real.pi,
      spectralQuadForm f (fun l ↦ causalSpecEval a l - causalSpecEval h l) lam :=
    intervalIntegral.integral_nonneg hle fun lam _ ↦ hf lam _
  have hint2 : 0 ≤ ∫ lam in (-Real.pi)..Real.pi,
      spectralQuadForm g (causalSpecEval h) lam :=
    intervalIntegral.integral_nonneg hle fun lam _ ↦ hg lam _
  exact add_nonneg (mul_nonneg hpi hint1) (mul_nonneg hpi hint2)

/-- Lower bound `optimalMSE f g a ≤ meanSquareError f g a h` for any admissible causal filter `h`
in `L₂⁻(f + g)` under positive semidefinite spectral densities. -/
theorem optimalMSE_le_meanSquareError {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hf : ∀ (lam : ℝ) (x : SeqL2), 0 ≤ (inner ℂ x (f lam x)).re)
    (hg : ∀ (lam : ℝ) (x : SeqL2), 0 ≤ (inner ℂ x (g lam x)).re)
    (a : ℕ → SeqL2) {h : ℕ → SeqL2} (hh : IsCausalAdmissible (fun lam ↦ f lam + g lam) h) :
    optimalMSE f g a ≤ meanSquareError f g a h := by
  rw [optimalMSE_def]
  refine csInf_le ⟨0, ?_⟩ ⟨h, hh, rfl⟩
  rintro _ ⟨u, _, rfl⟩
  exact meanSquareError_nonneg hf hg a u

/-- Sufficient condition for a saddle point on `H_D × (D_f × D_g)` via the conditional extremum
problem (22) (`\label{eq22}`, lines 342–347). -/
theorem saddlePoint_of_sup_mse {Df Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2))}
    {a h0 : ℕ → SeqL2} {f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hh0 : h0 ∈ commonCausalClass Df Dg) (hf0 : f0 ∈ Df) (hg0 : g0 ∈ Dg)
    (h_opt : ∀ h ∈ commonCausalClass Df Dg, meanSquareError f0 g0 a h0 ≤ meanSquareError f0 g0 a h)
    (h_sup : ∀ f ∈ Df, ∀ g ∈ Dg, meanSquareError f g a h0 ≤ meanSquareError f0 g0 a h0) :
    IsSaddlePoint Df Dg a h0 f0 g0 :=
  ⟨hh0, hf0, hg0, h_sup, h_opt⟩

/-- At a saddle point `(h⁰; f⁰, g⁰)`, the worst-case mean-square error of `h⁰` over `D_f × D_g`
equals `Δ(h⁰; f⁰, g⁰)` (`Section 4`, lines 302–304, 342–344). -/
theorem saddlePoint_sSup_eq {Df Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2))}
    {a h0 : ℕ → SeqL2} {f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hsad : IsSaddlePoint Df Dg a h0 f0 g0) :
    sSup {meanSquareError f g a h0 | (f ∈ Df) (g ∈ Dg)} = meanSquareError f0 g0 a h0 := by
  refine IsGreatest.csSup_eq ⟨⟨f0, hsad.2.1, g0, hsad.2.2.1, rfl⟩, ?_⟩
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact hsad.2.2.2.1 f hf g hg

/-- Every saddle point `(h⁰; f⁰, g⁰)` yields a minimax (robust) spectral characteristic `h⁰`
(`\label{def4}`, lines 342–344). -/
theorem saddlePoint_implies_minimax {Df Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2))}
    {a h0 : ℕ → SeqL2} {f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hsad : IsSaddlePoint Df Dg a h0 f0 g0) :
    IsMinimaxSpecChar Df Dg a h0 := by
  refine ⟨hsad.1, ⟨meanSquareError f0 g0 a h0, ?_⟩, fun h hh hbdd ↦ ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    exact hsad.2.2.2.1 f hf g hg
  · rw [saddlePoint_sSup_eq hsad]
    exact (hsad.2.2.2.2 h hh).trans (le_csSup hbdd ⟨f0, hsad.2.1, g0, hsad.2.2.1, rfl⟩)

/-- Every saddle point `(h⁰; f⁰, g⁰)` whose filter `h⁰` achieves `optimalMSE f⁰ g⁰ a` yields a
least favorable pair `(f⁰, g⁰)` in `D_f × D_g` (`\label{def3}`, lines 342–347). -/
theorem saddlePoint_implies_leastFavorable {Df Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2))}
    {a h0 : ℕ → SeqL2} {f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hsad : IsSaddlePoint Df Dg a h0 f0 g0)
    (hDf_psd : ∀ f ∈ Df, ∀ (lam : ℝ) (x : SeqL2), 0 ≤ (inner ℂ x (f lam x)).re)
    (hDg_psd : ∀ g ∈ Dg, ∀ (lam : ℝ) (x : SeqL2), 0 ≤ (inner ℂ x (g lam x)).re)
    (h_opt0 : meanSquareError f0 g0 a h0 = optimalMSE f0 g0 a) :
    IsLeastFavorable Df Dg f0 g0 (fun f g ↦ optimalMSE f g a) := by
  refine ⟨hsad.2.1, hsad.2.2.1, fun f hf g hg ↦ ?_⟩
  calc optimalMSE f g a
      ≤ meanSquareError f g a h0 :=
        optimalMSE_le_meanSquareError (hDf_psd f hf) (hDg_psd g hg) a (hsad.1 f hf g hg)
    _ ≤ meanSquareError f0 g0 a h0 := hsad.2.2.2.1 f hf g hg
    _ = optimalMSE f0 g0 a := h_opt0

/-! ### 2. Conditional Extremum Characterizations: Lemmas 4.1–4.3 (`\label{lem1}`–`\label{lem3}`) -/

/-- **Lemma 4.1 (Signal-factorized extremum problem (18))**:
Characterization of least favorable spectral densities `(f⁰, g⁰) ∈ D_f × D_g` via the
conditional extremum problem `‖Φ a‖² - ‖B^* Φ^* Φ a‖² → sup` subject to
`f = Φ Φ^* ∈ D_f` and `g = D D^* - Φ Φ^* ∈ D_g`. -/
theorem lemma_4_1_signal {M : ℕ}
    {Df Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2))}
    {f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d0 phi0 : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam0 PhiLam0 : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam0 : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hf0_mem : f0 ∈ Df) (hg0_mem : g0 ∈ Dg)
    (hfg0 : AdmitsCanonicalFactorization (fun lam ↦ f0 lam + g0 lam) d0 DLam0)
    (hf0 : AdmitsCanonicalFactorization f0 phi0 PhiLam0)
    (hb0 : IsInverseCausalFilter b0 BLam0 DLam0)
    (hdom0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PhiLam0 lam)) = PhiLam0 lam)
    (hd0_l1 : Summable (fun u ↦ ‖d0 u‖))
    (hphi0_l1 : Summable (fun u ↦ ‖phi0 u‖))
    (hb0_l1 : Summable (fun u ↦ ‖b0 u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a)
    (hD_fac : ∀ f ∈ Df, ∀ g ∈ Dg,
      ∃ (d phi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
        (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
        (DLam PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2))
        (BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)),
        AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam ∧
        AdmitsCanonicalFactorization f phi PhiLam ∧
        IsInverseCausalFilter b BLam DLam ∧
        (∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam) ∧
        Summable (fun u ↦ ‖d u‖) ∧ Summable (fun u ↦ ‖phi u‖) ∧ Summable (fun u ↦ ‖b u‖)) :
    IsLeastFavorable Df Dg f0 g0 (fun f g ↦ optimalMSE f g a) ↔
      ∀ (d phi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
        (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
        (DLam PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2))
        (BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M))
        (f g : ℝ → (SeqL2 →L[ℂ] SeqL2)),
        AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam →
        AdmitsCanonicalFactorization f phi PhiLam →
        IsInverseCausalFilter b BLam DLam →
        (∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam) →
        Summable (fun u ↦ ‖d u‖) →
        Summable (fun u ↦ ‖phi u‖) →
        Summable (fun u ↦ ‖b u‖) →
        (∀ lam : ℝ, g lam =
          (DLam lam).comp (ContinuousLinearMap.adjoint (DLam lam)) -
            (PhiLam lam).comp (ContinuousLinearMap.adjoint (PhiLam lam))) →
        f ∈ Df → g ∈ Dg →
        optMSESignal a b phi ≤ optMSESignal a b0 phi0 := by
  have hopt0 := optimalMSE_eq_optMSESignal hfg0 hf0 hb0 hdom0 hd0_l1 hphi0_l1 hb0_l1 ha
  refine ⟨fun hLF d phi b DLam PhiLam BLam f g hfg hf hb hdom hd_l1 hphi_l1 hb_l1 _ hf_m hg_m ↦ ?_,
    fun hsup ↦ ⟨hf0_mem, hg0_mem, fun f hf_m g hg_m ↦ ?_⟩⟩
  · have hopt := optimalMSE_eq_optMSESignal hfg hf hb hdom hd_l1 hphi_l1 hb_l1 ha
    have hle : optimalMSE f g a ≤ optimalMSE f0 g0 a := hLF.2.2 f hf_m g hg_m
    rw [hopt, hopt0] at hle
    exact hle
  · rcases hD_fac f hf_m g hg_m with
      ⟨d, phi, b, DLam, PhiLam, BLam, hfg, hf, hb, hdom, hd_l1, hphi_l1, hb_l1⟩
    have hopt := optimalMSE_eq_optMSESignal hfg hf hb hdom hd_l1 hphi_l1 hb_l1 ha
    have hg_sub : ∀ lam : ℝ, g lam =
        (DLam lam).comp (ContinuousLinearMap.adjoint (DLam lam)) -
          (PhiLam lam).comp (ContinuousLinearMap.adjoint (PhiLam lam)) := fun lam ↦ by
      rw [← hfg.factor_eq lam, ← hf.factor_eq lam, add_sub_cancel_left]
    change optimalMSE f g a ≤ optimalMSE f0 g0 a
    rw [hopt, hopt0]
    exact hsup d phi b DLam PhiLam BLam f g hfg hf hb hdom hd_l1 hphi_l1 hb_l1 hg_sub hf_m hg_m

/-- **Lemma 4.1 (Noise-factorized extremum problem (19))**:
Characterization of least favorable spectral densities `(f⁰, g⁰) ∈ D_f × D_g` via the
conditional extremum problem `‖Ψ a‖² - ‖B^* Ψ^* Ψ a‖² → sup` subject to
`g = Ψ Ψ^* ∈ D_g` and `f = D D^* - Ψ Ψ^* ∈ D_f`. -/
theorem lemma_4_1_noise {M : ℕ}
    {Df Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2))}
    {f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d0 psi0 : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam0 PsiLam0 : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam0 : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hf0_mem : f0 ∈ Df) (hg0_mem : g0 ∈ Dg)
    (hfg0 : AdmitsCanonicalFactorization (fun lam ↦ f0 lam + g0 lam) d0 DLam0)
    (hg0 : AdmitsCanonicalFactorization g0 psi0 PsiLam0)
    (hb0 : IsInverseCausalFilter b0 BLam0 DLam0)
    (hdom0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PsiLam0 lam)) = PsiLam0 lam)
    (hd0_l1 : Summable (fun u ↦ ‖d0 u‖))
    (hpsi0_l1 : Summable (fun u ↦ ‖psi0 u‖))
    (hb0_l1 : Summable (fun u ↦ ‖b0 u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a)
    (hD_fac : ∀ f ∈ Df, ∀ g ∈ Dg,
      ∃ (d psi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
        (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
        (DLam PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2))
        (BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)),
        AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam ∧
        AdmitsCanonicalFactorization g psi PsiLam ∧
        IsInverseCausalFilter b BLam DLam ∧
        (∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PsiLam lam)) = PsiLam lam) ∧
        Summable (fun u ↦ ‖d u‖) ∧ Summable (fun u ↦ ‖psi u‖) ∧ Summable (fun u ↦ ‖b u‖)) :
    IsLeastFavorable Df Dg f0 g0 (fun f g ↦ optimalMSE f g a) ↔
      ∀ (d psi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
        (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
        (DLam PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2))
        (BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M))
        (f g : ℝ → (SeqL2 →L[ℂ] SeqL2)),
        AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam →
        AdmitsCanonicalFactorization g psi PsiLam →
        IsInverseCausalFilter b BLam DLam →
        (∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PsiLam lam)) = PsiLam lam) →
        Summable (fun u ↦ ‖d u‖) →
        Summable (fun u ↦ ‖psi u‖) →
        Summable (fun u ↦ ‖b u‖) →
        (∀ lam : ℝ, f lam =
          (DLam lam).comp (ContinuousLinearMap.adjoint (DLam lam)) -
            (PsiLam lam).comp (ContinuousLinearMap.adjoint (PsiLam lam))) →
        f ∈ Df → g ∈ Dg →
        optMSENoise a b psi ≤ optMSENoise a b0 psi0 := by
  have hopt0 := optimalMSE_eq_optMSENoise hfg0 hg0 hb0 hdom0 hd0_l1 hpsi0_l1 hb0_l1 ha
  refine ⟨fun hLF d psi b DLam PsiLam BLam f g hfg hg hb hdom hd_l1 hpsi_l1 hb_l1 _ hf_m hg_m ↦ ?_,
    fun hsup ↦ ⟨hf0_mem, hg0_mem, fun f hf_m g hg_m ↦ ?_⟩⟩
  · have hopt := optimalMSE_eq_optMSENoise hfg hg hb hdom hd_l1 hpsi_l1 hb_l1 ha
    have hle : optimalMSE f g a ≤ optimalMSE f0 g0 a := hLF.2.2 f hf_m g hg_m
    rw [hopt, hopt0] at hle
    exact hle
  · rcases hD_fac f hf_m g hg_m with
      ⟨d, psi, b, DLam, PsiLam, BLam, hfg, hg, hb, hdom, hd_l1, hpsi_l1, hb_l1⟩
    have hopt := optimalMSE_eq_optMSENoise hfg hg hb hdom hd_l1 hpsi_l1 hb_l1 ha
    have hf_sub : ∀ lam : ℝ, f lam =
        (DLam lam).comp (ContinuousLinearMap.adjoint (DLam lam)) -
          (PsiLam lam).comp (ContinuousLinearMap.adjoint (PsiLam lam)) := fun lam ↦ by
      rw [← hfg.factor_eq lam, ← hg.factor_eq lam, add_sub_cancel_right]
    change optimalMSE f g a ≤ optimalMSE f0 g0 a
    rw [hopt, hopt0]
    exact hsup d psi b DLam PsiLam BLam f g hfg hg hb hdom hd_l1 hpsi_l1 hb_l1 hf_sub hf_m hg_m

/-- **Lemma 4.1 (Combined disjunctive sufficiency)**:
If `(f⁰, g⁰) ∈ D_f × D_g` admits canonical factorizations (7)–(9) and solves either conditional
extremum problem (18) or conditional extremum problem (19), then `(f⁰, g⁰)` is least favorable
in `D_f × D_g`. -/
theorem lemma_4_1 {M : ℕ}
    {Df Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2))}
    {f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d0 phi0 psi0 : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam0 PhiLam0 PsiLam0 : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam0 : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hf0_mem : f0 ∈ Df) (hg0_mem : g0 ∈ Dg)
    (hfg0 : AdmitsCanonicalFactorization (fun lam ↦ f0 lam + g0 lam) d0 DLam0)
    (hf0 : AdmitsCanonicalFactorization f0 phi0 PhiLam0)
    (hg0 : AdmitsCanonicalFactorization g0 psi0 PsiLam0)
    (hb0 : IsInverseCausalFilter b0 BLam0 DLam0)
    (hdom_phi0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PhiLam0 lam)) = PhiLam0 lam)
    (hdom_psi0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PsiLam0 lam)) = PsiLam0 lam)
    (hd0_l1 : Summable (fun u ↦ ‖d0 u‖))
    (hphi0_l1 : Summable (fun u ↦ ‖phi0 u‖))
    (hpsi0_l1 : Summable (fun u ↦ ‖psi0 u‖))
    (hb0_l1 : Summable (fun u ↦ ‖b0 u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a)
    (h_ext :
      (∀ f ∈ Df, ∀ g ∈ Dg, optimalMSE f g a ≤ optMSESignal a b0 phi0) ∨
      (∀ f ∈ Df, ∀ g ∈ Dg, optimalMSE f g a ≤ optMSENoise a b0 psi0)) :
    IsLeastFavorable Df Dg f0 g0 (fun f g ↦ optimalMSE f g a) := by
  refine ⟨hf0_mem, hg0_mem, fun f hf_m g hg_m ↦ ?_⟩
  change optimalMSE f g a ≤ optimalMSE f0 g0 a
  rcases h_ext with hsig | hnoi
  · rw [optimalMSE_eq_optMSESignal hfg0 hf0 hb0 hdom_phi0 hd0_l1 hphi0_l1 hb0_l1 ha]
    exact hsig f hf_m g hg_m
  · rw [optimalMSE_eq_optMSENoise hfg0 hg0 hb0 hdom_psi0 hd0_l1 hpsi0_l1 hb0_l1 ha]
    exact hnoi f hf_m g hg_m

/-- **Lemma 4.2 (Known signal spectral density)**:
When `f` is fixed and admits canonical factorization (8), `g⁰ ∈ D_g` with `f + g⁰ = D⁰ (D⁰)^*`
is least favorable in `{f} × D_g` if and only if `(d⁰, b⁰)` minimizes
`‖B^* Φ^* Φ a‖²` (`seqNormSq (invFilterAdjConv b (adjCausalConv phi (causalConv phi a)))`)
over factorizations with `g = D D^* - f ∈ D_g`. -/
theorem lemma_4_2 {M : ℕ}
    {Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2))}
    {f g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d0 phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam0 PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam0 : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hg0_mem : g0 ∈ Dg)
    (hfg0 : AdmitsCanonicalFactorization (fun lam ↦ f lam + g0 lam) d0 DLam0)
    (hf : AdmitsCanonicalFactorization f phi PhiLam)
    (hb0 : IsInverseCausalFilter b0 BLam0 DLam0)
    (hdom0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PhiLam lam)) = PhiLam lam)
    (hd0_l1 : Summable (fun u ↦ ‖d0 u‖))
    (hphi_l1 : Summable (fun u ↦ ‖phi u‖))
    (hb0_l1 : Summable (fun u ↦ ‖b0 u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a)
    (hDg_fac : ∀ g ∈ Dg,
      ∃ (d : ℕ → (InnovSpace M →L[ℂ] SeqL2))
        (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
        (DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2))
        (BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)),
        AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam ∧
        IsInverseCausalFilter b BLam DLam ∧
        (∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam) ∧
        Summable (fun u ↦ ‖d u‖) ∧ Summable (fun u ↦ ‖b u‖)) :
    IsLeastFavorable {f} Dg f g0 (fun f' g' ↦ optimalMSE f' g' a) ↔
      ∀ (d : ℕ → (InnovSpace M →L[ℂ] SeqL2))
        (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
        (DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2))
        (BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M))
        (g : ℝ → (SeqL2 →L[ℂ] SeqL2)),
        AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam →
        IsInverseCausalFilter b BLam DLam →
        (∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam) →
        Summable (fun u ↦ ‖d u‖) →
        Summable (fun u ↦ ‖b u‖) →
        (∀ lam : ℝ, g lam =
          (DLam lam).comp (ContinuousLinearMap.adjoint (DLam lam)) - f lam) →
        g ∈ Dg →
        seqNormSq (invFilterAdjConv b0 (adjCausalConv phi (causalConv phi a))) ≤
          seqNormSq (invFilterAdjConv b (adjCausalConv phi (causalConv phi a))) := by
  have hopt0 := optimalMSE_eq_optMSESignal hfg0 hf hb0 hdom0 hd0_l1 hphi_l1 hb0_l1 ha
  refine ⟨fun hLF d b DLam BLam g hfg hb hdom hd_l1 hb_l1 _ hg_m ↦ ?_,
    fun hinf ↦ ⟨Set.mem_singleton f, hg0_mem, fun f' hf' g hg_m ↦ ?_⟩⟩
  · have hopt := optimalMSE_eq_optMSESignal hfg hf hb hdom hd_l1 hphi_l1 hb_l1 ha
    have hle : optimalMSE f g a ≤ optimalMSE f g0 a := hLF.2.2 f (Set.mem_singleton f) g hg_m
    rw [hopt, hopt0, optMSESignal_def, optMSESignal_def] at hle
    linarith
  · rw [Set.mem_singleton_iff.mp hf']
    rcases hDg_fac g hg_m with ⟨d, b, DLam, BLam, hfg, hb, hdom, hd_l1, hb_l1⟩
    have hopt := optimalMSE_eq_optMSESignal hfg hf hb hdom hd_l1 hphi_l1 hb_l1 ha
    have hg_sub : ∀ lam : ℝ, g lam =
        (DLam lam).comp (ContinuousLinearMap.adjoint (DLam lam)) - f lam := fun lam ↦ by
      rw [← hfg.factor_eq lam, add_sub_cancel_left]
    have hle := hinf d b DLam BLam g hfg hb hdom hd_l1 hb_l1 hg_sub hg_m
    change optimalMSE f g a ≤ optimalMSE f g0 a
    rw [hopt, hopt0, optMSESignal_def, optMSESignal_def]
    linarith

/-- **Lemma 4.3 (Known noise spectral density)**:
When `g` is fixed and admits canonical factorization (9), `f⁰ ∈ D_f` with `f⁰ + g = D⁰ (D⁰)^*`
is least favorable in `D_f × {g}` if and only if `(d⁰, b⁰)` minimizes
`‖B^* Ψ^* Ψ a‖²` (`seqNormSq (invFilterAdjConv b (adjCausalConv psi (causalConv psi a)))`)
over factorizations with `f = D D^* - g ∈ D_f`. -/
theorem lemma_4_3 {M : ℕ}
    {Df : Set (ℝ → (SeqL2 →L[ℂ] SeqL2))}
    {f0 g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d0 psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam0 PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam0 : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hf0_mem : f0 ∈ Df)
    (hfg0 : AdmitsCanonicalFactorization (fun lam ↦ f0 lam + g lam) d0 DLam0)
    (hg : AdmitsCanonicalFactorization g psi PsiLam)
    (hb0 : IsInverseCausalFilter b0 BLam0 DLam0)
    (hdom0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PsiLam lam)) = PsiLam lam)
    (hd0_l1 : Summable (fun u ↦ ‖d0 u‖))
    (hpsi_l1 : Summable (fun u ↦ ‖psi u‖))
    (hb0_l1 : Summable (fun u ↦ ‖b0 u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a)
    (hDf_fac : ∀ f ∈ Df,
      ∃ (d : ℕ → (InnovSpace M →L[ℂ] SeqL2))
        (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
        (DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2))
        (BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)),
        AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam ∧
        IsInverseCausalFilter b BLam DLam ∧
        (∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PsiLam lam)) = PsiLam lam) ∧
        Summable (fun u ↦ ‖d u‖) ∧ Summable (fun u ↦ ‖b u‖)) :
    IsLeastFavorable Df {g} f0 g (fun f' g' ↦ optimalMSE f' g' a) ↔
      ∀ (d : ℕ → (InnovSpace M →L[ℂ] SeqL2))
        (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
        (DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2))
        (BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M))
        (f : ℝ → (SeqL2 →L[ℂ] SeqL2)),
        AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam →
        IsInverseCausalFilter b BLam DLam →
        (∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PsiLam lam)) = PsiLam lam) →
        Summable (fun u ↦ ‖d u‖) →
        Summable (fun u ↦ ‖b u‖) →
        (∀ lam : ℝ, f lam =
          (DLam lam).comp (ContinuousLinearMap.adjoint (DLam lam)) - g lam) →
        f ∈ Df →
        seqNormSq (invFilterAdjConv b0 (adjCausalConv psi (causalConv psi a))) ≤
          seqNormSq (invFilterAdjConv b (adjCausalConv psi (causalConv psi a))) := by
  have hopt0 := optimalMSE_eq_optMSENoise hfg0 hg hb0 hdom0 hd0_l1 hpsi_l1 hb0_l1 ha
  refine ⟨fun hLF d b DLam BLam f hfg hb hdom hd_l1 hb_l1 _ hf_m ↦ ?_,
    fun hinf ↦ ⟨hf0_mem, Set.mem_singleton g, fun f hf_m g' hg' ↦ ?_⟩⟩
  · have hopt := optimalMSE_eq_optMSENoise hfg hg hb hdom hd_l1 hpsi_l1 hb_l1 ha
    have hle : optimalMSE f g a ≤ optimalMSE f0 g a := hLF.2.2 f hf_m g (Set.mem_singleton g)
    rw [hopt, hopt0, optMSENoise_def, optMSENoise_def] at hle
    linarith
  · rw [Set.mem_singleton_iff.mp hg']
    rcases hDf_fac f hf_m with ⟨d, b, DLam, BLam, hfg, hb, hdom, hd_l1, hb_l1⟩
    have hopt := optimalMSE_eq_optMSENoise hfg hg hb hdom hd_l1 hpsi_l1 hb_l1 ha
    have hf_sub : ∀ lam : ℝ, f lam =
        (DLam lam).comp (ContinuousLinearMap.adjoint (DLam lam)) - g lam := fun lam ↦ by
      rw [← hfg.factor_eq lam, add_sub_cancel_right]
    have hle := hinf d b DLam BLam f hfg hb hdom hd_l1 hb_l1 hf_sub hf_m
    change optimalMSE f g a ≤ optimalMSE f0 g a
    rw [hopt, hopt0, optMSENoise_def, optMSENoise_def]
    linarith

/-! ### 3. Linear Representation of `Δ(h(f⁰, g⁰); f, g)` (Section 4) -/

private lemma invOpTranspose_norm_le {M : ℕ} (B : SeqL2 →L[ℂ] InnovSpace M) :
    ‖invOpTranspose B‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_
  rw [invOpTranspose_apply, norm_conjSeqL2]
  exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by simp)

/-- Frequency-domain evaluation of the causal inverse-filter convolution
`j ↦ ∑_{l=0}^j b(j - l)ᵀ z_l` (`Section 3`). -/
theorem causalSpecEval_invOpTranspose_conv {M : ℕ}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hb : IsInverseCausalFilter b BLam DLam)
    (hb_l1 : Summable (fun u ↦ ‖b u‖))
    {z : ℕ → InnovSpace M} (hz_l1 : Summable (fun l ↦ ‖z l‖)) (lam : ℝ) :
    causalSpecEval
        (fun j ↦ ∑ l ∈ Finset.range (j + 1), invOpTranspose (b (j - l)) (z l)) lam =
      invOpTranspose (BLam lam)
        (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) • z l) := by
  let invT : (SeqL2 →L[ℂ] InnovSpace M) →L[ℂ] (InnovSpace M →L[ℂ] SeqL2) :=
    LinearMap.mkContinuous
      { toFun := invOpTranspose
        map_add' := fun S T ↦ by
          ext v : 1
          simp [invOpTranspose_apply]
        map_smul' := fun c T ↦ by
          ext v : 1
          simp [invOpTranspose_apply, ContinuousLinearMap.adjoint.map_smulₛₗ] }
      1 fun T ↦ by simpa using invOpTranspose_norm_le T
  have hsum_b :
      HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • invOpTranspose (b u))
        (invOpTranspose (BLam lam)) := by
    have hop : ∀ u : ℕ,
        Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • invOpTranspose (b u) =
          invT (Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • b u) := fun u ↦ by simp [invT]
    simp_rw [hop]
    exact invT.hasSum (hb.hasSum_freq lam)
  have hnorm_b :
      Summable (fun u : ℕ ↦
        ‖Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • invOpTranspose (b u)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun u ↦ by
        rw [norm_exp_neg_I_smul]
        exact invOpTranspose_norm_le _) hb_l1
  have hz_sum :
      HasSum (fun l : ℕ ↦ Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) • z l)
        (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) • z l) :=
    (summable_exp_neg_I_smul hz_l1 lam).hasSum
  have hprod :=
    hasSum_antidiagonal_clm (ContinuousLinearMap.apply ℂ SeqL2).flip
      hsum_b hz_sum hnorm_b (by simpa only [norm_exp_neg_I_smul] using hz_l1)
  have hcongr : HasSum
      (fun j : ℕ ↦
        Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) •
          ∑ l ∈ Finset.range (j + 1), invOpTranspose (b (j - l)) (z l))
      (invOpTranspose (BLam lam)
        (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) • z l)) := by
    refine hprod.congr_fun fun j ↦ ?_
    rw [← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    have hrange := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun l u ↦
        ((ContinuousLinearMap.apply ℂ SeqL2).flip
            (Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • invOpTranspose (b u)))
          (Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) • z l)) j
    rw [hrange, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply,
      smul_apply, map_smul, smul_smul]
    have hjl : ((j - l : ℕ) : ℂ) + (l : ℂ) = (j : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    have hexp :
        Complex.exp (-Complex.I * ((j - l : ℕ) : ℂ) * (lam : ℂ)) *
          Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) =
        Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination -Complex.I * (lam : ℂ) * hjl
    rw [mul_comm (Complex.exp _), hexp]
  rw [causalSpecEval_def]
  exact hcongr.tsum_eq

/-- Pointwise agreement `optSpecCharSignal a b⁰ φ⁰ = optSpecCharNoise a b⁰ ψ⁰` of the signal-
and noise-factorized optimal characteristics whenever `A(e^{iλ})` lies in the range of
`(D⁰(λ) b⁰(λ))ᵀ` (`Section 3`). -/
theorem optSpecCharSignal_eq_optSpecCharNoise {M : ℕ}
    {f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d0 phi0 psi0 : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam0 PhiLam0 PsiLam0 : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam0 : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hfg0 : AdmitsCanonicalFactorization (fun lam ↦ f0 lam + g0 lam) d0 DLam0)
    (hf0 : AdmitsCanonicalFactorization f0 phi0 PhiLam0)
    (hg0 : AdmitsCanonicalFactorization g0 psi0 PsiLam0)
    (hb0 : IsInverseCausalFilter b0 BLam0 DLam0)
    (hdom_phi0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PhiLam0 lam)) = PhiLam0 lam)
    (hdom_psi0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PsiLam0 lam)) = PsiLam0 lam)
    (hd0_l1 : Summable (fun u ↦ ‖d0 u‖))
    (hphi0_l1 : Summable (fun u ↦ ‖phi0 u‖))
    (hpsi0_l1 : Summable (fun u ↦ ‖psi0 u‖))
    (hb0_l1 : Summable (fun u ↦ ‖b0 u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a)
    (hcov : ∀ lam : ℝ,
      invOpTranspose (BLam0 lam) (opTranspose (DLam0 lam) (causalSpecEval a lam)) =
        causalSpecEval a lam) :
    optSpecCharSignal a b0 phi0 = optSpecCharNoise a b0 psi0 := by
  let hSig := optSpecCharSignal a b0 phi0
  let hNoi := optSpecCharNoise a b0 psi0
  have hSig_l1 : Summable (fun j ↦ ‖hSig j‖) :=
    summable_norm_optSpecCharSignal a b0 phi0 hb0_l1 hphi0_l1 ha.1
  have hNoi_l1 : Summable (fun j ↦ ‖hNoi j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
      (ha.1.add (summable_norm_optSpecCharSignal a b0 psi0 hb0_l1 hpsi0_l1 ha.1))
  have ht_sig := theorem_3_1_signal hfg0 hf0 hb0 hdom_phi0 hd0_l1 hphi0_l1 hb0_l1 ha
  have ht_noi := theorem_3_1_noise hfg0 hg0 hb0 hdom_psi0 hd0_l1 hpsi0_l1 hb0_l1 ha
  have hmse_eq := optMSESignal_eq_optMSENoise hfg0 hf0 hg0 hb0 hdom_phi0 hdom_psi0
    hd0_l1 hphi0_l1 hpsi0_l1 hb0_l1 ha
  have hconv_eq : causalConv d0 hNoi = causalConv d0 hSig :=
    (ht_sig.2.2 hNoi hNoi_l1).mp (ht_noi.2.1.trans hmse_eq.symm)
  have hd_sig := hasCausalConvSpec_of_summable_norm hfg0 hd0_l1 hSig_l1
  have hd_noi := hasCausalConvSpec_of_summable_norm hfg0 hd0_l1 hNoi_l1
  have hSf_l1 : Summable (fun l ↦
      ‖invFilterAdjConv b0 (adjCausalConv phi0 (causalConv phi0 a)) l‖) :=
    summable_norm_invFilterAdjConv b0 _ hb0_l1
      (summable_norm_adjCausalConv phi0 _ hphi0_l1
        (hasCausalConvSpec_of_summable_norm hf0 hphi0_l1 ha.1).summable)
  have hSg_l1 : Summable (fun l ↦
      ‖invFilterAdjConv b0 (adjCausalConv psi0 (causalConv psi0 a)) l‖) :=
    summable_norm_invFilterAdjConv b0 _ hb0_l1
      (summable_norm_adjCausalConv psi0 _ hpsi0_l1
        (hasCausalConvSpec_of_summable_norm hg0 hpsi0_l1 ha.1).summable)
  have hfreq_eq : ∀ lam : ℝ, causalSpecEval hSig lam = causalSpecEval hNoi lam := by
    intro lam
    have hD_eq : opTranspose (DLam0 lam) (causalSpecEval hNoi lam) =
        opTranspose (DLam0 lam) (causalSpecEval hSig lam) := by
      rw [← (hd_noi.1 lam).tsum_eq, ← (hd_sig.1 lam).tsum_eq, hconv_eq]
    have hBD_eq := congrArg (invOpTranspose (BLam0 lam)) hD_eq
    have hDB_id := opTranspose_comp_invOpTranspose (DLam0 lam) (BLam0 lam) (hb0.left_inv_eq lam)
    have hSig_eval :
        causalSpecEval hSig lam =
          invOpTranspose (BLam0 lam)
            (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
              invFilterAdjConv b0 (adjCausalConv phi0 (causalConv phi0 a)) l) := by
      simpa [hSig, optSpecCharSignal_def] using
        causalSpecEval_invOpTranspose_conv hb0 hb0_l1 hSf_l1 lam
    have hNoi_eval :
        causalSpecEval hNoi lam =
          causalSpecEval a lam -
            invOpTranspose (BLam0 lam)
              (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
                invFilterAdjConv b0 (adjCausalConv psi0 (causalConv psi0 a)) l) := by
      have hpart := summable_norm_optSpecCharSignal a b0 psi0 hb0_l1 hpsi0_l1 ha.1
      have hsub_tsum :
          causalSpecEval hNoi lam =
            causalSpecEval a lam - causalSpecEval (optSpecCharSignal a b0 psi0) lam := by
        rw [causalSpecEval_def, causalSpecEval_def, causalSpecEval_def]
        have hfn : ∀ j : ℕ,
            Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) • hNoi j =
              Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) • a j -
                Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) •
                  optSpecCharSignal a b0 psi0 j := fun j ↦ by
          dsimp only [hNoi]
          rw [optSpecCharNoise_eq_sub, smul_sub]
        simp_rw [hfn]
        exact (summable_exp_neg_I_smul ha.1 lam).tsum_sub (summable_exp_neg_I_smul hpart lam)
      rw [hsub_tsum]
      congr 1
      simpa [optSpecCharSignal_def] using
        causalSpecEval_invOpTranspose_conv hb0 hb0_l1 hSg_l1 lam
    have hBD_sig :
        invOpTranspose (BLam0 lam) (opTranspose (DLam0 lam) (causalSpecEval hSig lam)) =
          causalSpecEval hSig lam := by
      rw [hSig_eval, ← ContinuousLinearMap.comp_apply (opTranspose (DLam0 lam)), hDB_id,
        ContinuousLinearMap.id_apply]
    have hBD_noi :
        invOpTranspose (BLam0 lam) (opTranspose (DLam0 lam) (causalSpecEval hNoi lam)) =
          causalSpecEval hNoi lam := by
      rw [hNoi_eval, map_sub, map_sub, hcov lam,
        ← ContinuousLinearMap.comp_apply (opTranspose (DLam0 lam)), hDB_id,
        ContinuousLinearMap.id_apply]
    rw [hBD_noi, hBD_sig] at hBD_eq
    exact hBD_eq.symm
  funext j
  refine lp.ext (funext fun n ↦ ?_)
  have h1 : Summable (fun r : ℕ ↦ ‖hSig r n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun r ↦ by
        rw [← inner_seqBasis_left]
        exact (norm_inner_le_norm _ _).trans_eq (by simp))
      hSig_l1
  have h2 : Summable (fun r : ℕ ↦ ‖hNoi r n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun r ↦ by
        rw [← inner_seqBasis_left]
        exact (norm_inner_le_norm _ _).trans_eq (by simp))
      hNoi_l1
  have hfn : ∀ lam : ℝ,
      (∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) * hSig r n) =
        ∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) * hNoi r n := by
    intro lam
    have hs1 := (innerSL ℂ (seqBasis n)).map_tsum (summable_exp_neg_I_smul hSig_l1 lam)
    have hs2 := (innerSL ℂ (seqBasis n)).map_tsum (summable_exp_neg_I_smul hNoi_l1 lam)
    change inner ℂ (seqBasis n) (causalSpecEval hSig lam) = _ at hs1
    change inner ℂ (seqBasis n) (causalSpecEval hNoi lam) = _ at hs2
    rw [hfreq_eq lam] at hs1
    have hc1 :
        (∑' r : ℕ, (innerSL ℂ (seqBasis n))
          (Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) • hSig r)) =
          ∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) * hSig r n :=
      tsum_congr fun r ↦ by simp [innerSL_apply_apply]
    have hc2 :
        (∑' r : ℕ, (innerSL ℂ (seqBasis n))
          (Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) • hNoi r)) =
          ∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) * hNoi r n :=
      tsum_congr fun r ↦ by simp [innerSL_apply_apply]
    rw [← hc1, ← hc2]
    exact hs1.symm.trans hs2
  exact congrFun (scalar_causal_fourier_coeff_unique h1 h2 hfn) j

/-- Linear spectral-integral representation of `Δ(h(f⁰, g⁰); f, g)` (`Section 4`, lines 349–351). -/
theorem mse_at_optimal_linear_repr {M : ℕ}
    {f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d0 phi0 psi0 : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam0 PhiLam0 PsiLam0 : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam0 : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hfg0 : AdmitsCanonicalFactorization (fun lam ↦ f0 lam + g0 lam) d0 DLam0)
    (hf0 : AdmitsCanonicalFactorization f0 phi0 PhiLam0)
    (hg0 : AdmitsCanonicalFactorization g0 psi0 PsiLam0)
    (hb0 : IsInverseCausalFilter b0 BLam0 DLam0)
    (hdom_phi0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PhiLam0 lam)) = PhiLam0 lam)
    (hdom_psi0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PsiLam0 lam)) = PsiLam0 lam)
    (hd0_l1 : Summable (fun u ↦ ‖d0 u‖))
    (hphi0_l1 : Summable (fun u ↦ ‖phi0 u‖))
    (hpsi0_l1 : Summable (fun u ↦ ‖psi0 u‖))
    (hb0_l1 : Summable (fun u ↦ ‖b0 u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a)
    (hcov : ∀ lam : ℝ,
      invOpTranspose (BLam0 lam) (opTranspose (DLam0 lam) (causalSpecEval a lam)) =
        causalSpecEval a lam)
    (f g : ℝ → (SeqL2 →L[ℂ] SeqL2)) :
    let Sf0Lam : ℝ → InnovSpace M := fun lam ↦
      ∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
        invFilterAdjConv b0 (adjCausalConv phi0 (causalConv phi0 a)) l
    let Sg0Lam : ℝ → InnovSpace M := fun lam ↦
      ∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
        invFilterAdjConv b0 (adjCausalConv psi0 (causalConv psi0 a)) l
    meanSquareError f g a (optSpecCharSignal a b0 phi0) =
      ((2 * Real.pi)⁻¹) *
          (∫ lam in (-Real.pi)..Real.pi,
            (inner ℂ (conjInnov (Sg0Lam lam))
              (BLam0 lam (f lam (ContinuousLinearMap.adjoint (BLam0 lam)
                (conjInnov (Sg0Lam lam)))))).re) +
        ((2 * Real.pi)⁻¹) *
          (∫ lam in (-Real.pi)..Real.pi,
            (inner ℂ (conjInnov (Sf0Lam lam))
              (BLam0 lam (g lam (ContinuousLinearMap.adjoint (BLam0 lam)
                (conjInnov (Sf0Lam lam)))))).re) := by
  intro Sf0Lam Sg0Lam
  have heq := optSpecCharSignal_eq_optSpecCharNoise hfg0 hf0 hg0 hb0 hdom_phi0 hdom_psi0
    hd0_l1 hphi0_l1 hpsi0_l1 hb0_l1 ha hcov
  have hSf_l1 : Summable (fun l ↦
      ‖invFilterAdjConv b0 (adjCausalConv phi0 (causalConv phi0 a)) l‖) :=
    summable_norm_invFilterAdjConv b0 _ hb0_l1
      (summable_norm_adjCausalConv phi0 _ hphi0_l1
        (hasCausalConvSpec_of_summable_norm hf0 hphi0_l1 ha.1).summable)
  have hSg_l1 : Summable (fun l ↦
      ‖invFilterAdjConv b0 (adjCausalConv psi0 (causalConv psi0 a)) l‖) :=
    summable_norm_invFilterAdjConv b0 _ hb0_l1
      (summable_norm_adjCausalConv psi0 _ hpsi0_l1
        (hasCausalConvSpec_of_summable_norm hg0 hpsi0_l1 ha.1).summable)
  have hSig_eval : ∀ lam : ℝ,
      causalSpecEval (optSpecCharSignal a b0 phi0) lam =
        invOpTranspose (BLam0 lam) (Sf0Lam lam) := fun lam ↦ by
    simpa [Sf0Lam, optSpecCharSignal_def] using
      causalSpecEval_invOpTranspose_conv hb0 hb0_l1 hSf_l1 lam
  have hSub_eval : ∀ lam : ℝ,
      causalSpecEval a lam - causalSpecEval (optSpecCharSignal a b0 phi0) lam =
        invOpTranspose (BLam0 lam) (Sg0Lam lam) := by
    intro lam
    rw [heq]
    have hpart := summable_norm_optSpecCharSignal a b0 psi0 hb0_l1 hpsi0_l1 ha.1
    have hnoi : causalSpecEval (optSpecCharNoise a b0 psi0) lam =
        causalSpecEval a lam - causalSpecEval (optSpecCharSignal a b0 psi0) lam := by
      rw [causalSpecEval_def, causalSpecEval_def, causalSpecEval_def]
      have hfn : ∀ j : ℕ,
          Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) • optSpecCharNoise a b0 psi0 j =
            Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) • a j -
              Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) •
                optSpecCharSignal a b0 psi0 j := fun j ↦ by
        rw [optSpecCharNoise_eq_sub, smul_sub]
      simp_rw [hfn]
      exact (summable_exp_neg_I_smul ha.1 lam).tsum_sub (summable_exp_neg_I_smul hpart lam)
    rw [hnoi, sub_sub_cancel]
    simpa [Sg0Lam, optSpecCharSignal_def] using
      causalSpecEval_invOpTranspose_conv hb0 hb0_l1 hSg_l1 lam
  have h1 :
      (∫ lam in (-Real.pi)..Real.pi,
        spectralQuadForm f
          (fun l ↦ causalSpecEval a l - causalSpecEval (optSpecCharSignal a b0 phi0) l) lam) =
      ∫ lam in (-Real.pi)..Real.pi,
        (inner ℂ (conjInnov (Sg0Lam lam))
          (BLam0 lam (f lam (ContinuousLinearMap.adjoint (BLam0 lam)
            (conjInnov (Sg0Lam lam)))))).re := by
    refine intervalIntegral.integral_congr fun lam _ ↦ ?_
    rw [spectralQuadForm_def, hSub_eval lam, invOpTranspose_apply, conjSeqL2_conjSeqL2,
      ContinuousLinearMap.adjoint_inner_left]
  have h2 :
      (∫ lam in (-Real.pi)..Real.pi,
        spectralQuadForm g (causalSpecEval (optSpecCharSignal a b0 phi0)) lam) =
      ∫ lam in (-Real.pi)..Real.pi,
        (inner ℂ (conjInnov (Sf0Lam lam))
          (BLam0 lam (g lam (ContinuousLinearMap.adjoint (BLam0 lam)
            (conjInnov (Sf0Lam lam)))))).re := by
    refine intervalIntegral.integral_congr fun lam _ ↦ ?_
    rw [spectralQuadForm_def, hSig_eval lam, invOpTranspose_apply, conjSeqL2_conjSeqL2,
      ContinuousLinearMap.adjoint_inner_left]
  rw [meanSquareError_def, h1, h2]


end Papers.arxiv_2511_00990
