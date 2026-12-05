module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jimmie Adriazola, Wei Zhu, Panayotis
   Kevrekidis, Alejandro Aceves, "Computer Assisted Discovery of Integrability via SILO: Sparse
   Identification of Lax Operators", arXiv:2503.00645 (v1), https://arxiv.org/abs/2503.00645v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.HomogeneousOneDim
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Complex One-Dimensional Sobolev Space and Schwartz Pairing Helpers

Complex Sobolev spaces `MemComplexSobolevOneDim` (`H^k(ℝ; ℂ)`) built from
`TauCeti.MemSobolevOneDim`, Schwartz integration by parts
(`integral_complex_mul_deriv_schwartz`, `integral_complex_mul_iteratedDeriv_two_schwartz`),
variational fundamental lemma (`eq_zero_of_integral_schwartz_mul_eq_zero`), `L^2` and
compactly supported smooth Sobolev embeddings (`integrable_mul_fun`, `integrable_mul_re_of_memLp`,
`memSobolevOneDim_of_contDiff_hasCompactSupport`,
`memComplexSobolevOneDim_of_contDiff_hasCompactSupport`), calculus identities for complex
conjugation and `Complex.normSq`, and the complex Cauchy–Lorentz witness profile
`complexCauchyProfile` supporting the Section 5 NLS Lax pair formalizations of
`arXiv:2503.00645v1`.
-/

namespace Papers.arxiv_2503_00645

open scoped ContDiff SchwartzMap

public section

noncomputable section

/-! ### 1. Complex Sobolev Space `H^k(ℝ; ℂ)` -/

/-- A function `f : ℝ → ℂ` belongs to `H^k(ℝ; ℂ)` when `re f` and `im f` lie in
`TauCeti.MemSobolevOneDim k`. -/
def MemComplexSobolevOneDim (k : ℕ) (f : ℝ → ℂ) : Prop :=
  TauCeti.MemSobolevOneDim k (fun x ↦ (f x).re) ∧
    TauCeti.MemSobolevOneDim k (fun x ↦ (f x).im)

/-- Definitional unfolding of `MemComplexSobolevOneDim`. -/
theorem memComplexSobolevOneDim_def (k : ℕ) (f : ℝ → ℂ) :
    MemComplexSobolevOneDim k f =
      (TauCeti.MemSobolevOneDim k (fun x ↦ (f x).re) ∧
        TauCeti.MemSobolevOneDim k (fun x ↦ (f x).im)) := by rfl

/-- Characterization of `MemComplexSobolevOneDim` in terms of real and imaginary parts. -/
@[simp]
theorem memComplexSobolevOneDim_iff {k : ℕ} {f : ℝ → ℂ} :
    MemComplexSobolevOneDim k f ↔
      TauCeti.MemSobolevOneDim k (fun x ↦ (f x).re) ∧
        TauCeti.MemSobolevOneDim k (fun x ↦ (f x).im) := by exact Iff.rfl

/-- Constructor for `MemComplexSobolevOneDim` from real and imaginary Sobolev memberships. -/
theorem MemComplexSobolevOneDim.mk {k : ℕ} {f : ℝ → ℂ}
    (hre : TauCeti.MemSobolevOneDim k (fun x ↦ (f x).re))
    (him : TauCeti.MemSobolevOneDim k (fun x ↦ (f x).im)) : MemComplexSobolevOneDim k f :=
  ⟨hre, him⟩

/-- The real part of a function in `H^k(ℝ; ℂ)` lies in `H^k(ℝ)`. -/
theorem MemComplexSobolevOneDim.re_memSobolev {k : ℕ} {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim k f) : TauCeti.MemSobolevOneDim k (fun x ↦ (f x).re) := hf.1

/-- The imaginary part of a function in `H^k(ℝ; ℂ)` lies in `H^k(ℝ)`. -/
theorem MemComplexSobolevOneDim.im_memSobolev {k : ℕ} {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim k f) : TauCeti.MemSobolevOneDim k (fun x ↦ (f x).im) := hf.2

/-- Monotonicity of `MemComplexSobolevOneDim` in the Sobolev order. -/
theorem MemComplexSobolevOneDim.mono {m k : ℕ} {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim k f) (hmk : m ≤ k) : MemComplexSobolevOneDim m f :=
  ⟨hf.1.mono hmk, hf.2.mono hmk⟩

/-- Every function in `H^k(ℝ; ℂ)` is `C^k` on `ℝ`. -/
theorem MemComplexSobolevOneDim.contDiff {k : ℕ} {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim k f) : ContDiff ℝ (k : ℕ∞) f := by
  have hsum : (fun x ↦ ((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I) = f :=
    funext fun x ↦ Complex.re_add_im (f x)
  rw [← hsum]
  exact (Complex.ofRealCLM.contDiff.comp hf.1.contDiff).add
    ((Complex.ofRealCLM.contDiff.comp hf.2.contDiff).mul contDiff_const)

/-- Every function in `H^k(ℝ; ℂ)` is continuous on `ℝ`. -/
theorem MemComplexSobolevOneDim.continuous {k : ℕ} {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim k f) : Continuous f := hf.contDiff.continuous

/-- Every function in `H^k(ℝ; ℂ)` with `1 ≤ k` is differentiable on `ℝ`. -/
theorem MemComplexSobolevOneDim.differentiable {k : ℕ} {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim k f) (hk : 1 ≤ k) : Differentiable ℝ f :=
  hf.contDiff.differentiable (by exact_mod_cast (Nat.succ_le_iff.mp hk).ne')

/-- Complex conjugation preserves `H^k(ℝ; ℂ)`. -/
theorem MemComplexSobolevOneDim.star {k : ℕ} {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim k f) : MemComplexSobolevOneDim k (starRingEnd ℂ ∘ f) :=
  ⟨hf.1, hf.2.neg⟩

/-- Negation preserves `H^k(ℝ; ℂ)`. -/
theorem MemComplexSobolevOneDim.neg {k : ℕ} {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim k f) : MemComplexSobolevOneDim k (-f) :=
  ⟨hf.1.neg, hf.2.neg⟩

/-- Addition preserves `H^k(ℝ; ℂ)`. -/
theorem MemComplexSobolevOneDim.add {k : ℕ} {f g : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim k f) (hg : MemComplexSobolevOneDim k g) :
    MemComplexSobolevOneDim k (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- Subtraction preserves `H^k(ℝ; ℂ)`. -/
theorem MemComplexSobolevOneDim.sub {k : ℕ} {f g : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim k f) (hg : MemComplexSobolevOneDim k g) :
    MemComplexSobolevOneDim k (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

/-- Left multiplication by a complex constant preserves `H^k(ℝ; ℂ)`. -/
theorem MemComplexSobolevOneDim.const_mul {k : ℕ} (c : ℂ) {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim k f) : MemComplexSobolevOneDim k (fun x ↦ c * f x) := by
  have hre : (fun x ↦ (c * f x).re) =
      (fun x ↦ c.re * (f x).re) - (fun x ↦ c.im * (f x).im) :=
    funext fun x ↦ Complex.mul_re c (f x)
  have him : (fun x ↦ (c * f x).im) =
      (fun x ↦ c.re * (f x).im) + (fun x ↦ c.im * (f x).re) :=
    funext fun x ↦ Complex.mul_im c (f x)
  exact ⟨hre ▸ (hf.1.const_mul c.re).sub (hf.2.const_mul c.im),
    him ▸ (hf.2.const_mul c.re).add (hf.1.const_mul c.im)⟩

/-- Differentiation lowers Sobolev order in `H^{k+1}(ℝ; ℂ) → H^k(ℝ; ℂ)`. -/
theorem MemComplexSobolevOneDim.deriv {k : ℕ} {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim (k + 1) f) : MemComplexSobolevOneDim k (_root_.deriv f) := by
  have hd := hf.differentiable (Nat.le_add_left 1 k)
  have hre : (fun x ↦ (_root_.deriv f x).re) = _root_.deriv (fun x ↦ (f x).re) :=
    funext fun x ↦ ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt).deriv).symm
  have him : (fun x ↦ (_root_.deriv f x).im) = _root_.deriv (fun x ↦ (f x).im) :=
    funext fun x ↦ ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt).deriv).symm
  exact ⟨hre ▸ hf.1.deriv, him ▸ hf.2.deriv⟩

/-- Iterated differentiation lowers Sobolev order by `m`. -/
theorem MemComplexSobolevOneDim.iteratedDeriv {k : ℕ} (m : ℕ) {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim (k + m) f) :
    MemComplexSobolevOneDim k (_root_.iteratedDeriv m f) := by
  induction m generalizing k with
  | zero => simpa using hf
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (ih (by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hf)).deriv

/-- Every function in `H^k(ℝ; ℂ)` belongs to `L^2(ℝ; ℂ)`. -/
theorem MemComplexSobolevOneDim.memLp {k : ℕ} {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim k f) : MeasureTheory.MemLp f 2 MeasureTheory.volume := by
  have hsum : (fun x ↦ ((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I) = f :=
    funext fun x ↦ Complex.re_add_im (f x)
  rw [← hsum]
  exact (hf.1.memLp.ofReal).add ((hf.2.memLp.ofReal).mul_const Complex.I)

/-- Every function in `H^k(ℝ; ℂ)` with `1 ≤ k` is uniformly bounded on `ℝ`. -/
theorem MemComplexSobolevOneDim.bddAbove_range_norm {k : ℕ} {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim k f) (hk : 1 ≤ k) :
    BddAbove (Set.range fun x ↦ ‖f x‖) := by
  obtain ⟨M₁, hM₁⟩ := hf.1.bddAbove_range_abs hk
  obtain ⟨M₂, hM₂⟩ := hf.2.bddAbove_range_abs hk
  refine ⟨M₁ + M₂, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (Complex.norm_le_abs_re_add_abs_im (f x)).trans
    (add_le_add (hM₁ ⟨x, rfl⟩) (hM₂ ⟨x, rfl⟩))

/-! ### 2. `L^2`, Schwartz, and Compactly Supported Smooth Sobolev Helpers -/

/-- Pointwise product of two functions in `L^2(ℝ; ℂ)` is integrable. -/
theorem integrable_mul_fun {f g : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 MeasureTheory.volume)
    (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    MeasureTheory.Integrable (fun x ↦ f x * g x) MeasureTheory.volume :=
  hf.integrable_mul hg

/-- Iterating `SchwartzMap.derivCLM` computes `iteratedDeriv` pointwise. -/
theorem schwartz_iterated_derivCLM_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k : ℕ) (u : 𝓢(ℝ, F)) (x : ℝ) :
    (((SchwartzMap.derivCLM ℝ F)^[k] u : 𝓢(ℝ, F)) x) = iteratedDeriv k u x := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', SchwartzMap.derivCLM_apply ℝ, iteratedDeriv_succ]
    congr 1; exact funext ih

private lemma memSobolevOneDim_one_of_schwartz (g : 𝓢(ℝ, ℝ)) :
    TauCeti.MemSobolevOneDim 1 g := by
  rw [TauCeti.memSobolevOneDim_one_iff]
  refine ⟨g.smooth 1, g.memLp 2 MeasureTheory.volume, ?_⟩
  have hderiv : deriv (g : ℝ → ℝ) = (SchwartzMap.derivCLM ℝ ℝ g : ℝ → ℝ) :=
    funext fun x ↦ (SchwartzMap.derivCLM_apply ℝ g x).symm
  rw [hderiv]; exact (SchwartzMap.derivCLM ℝ ℝ g).memLp 2 MeasureTheory.volume

/-- Every `k`-th derivative of a complex Schwartz function lies in `L^2(ℝ; ℂ)`. -/
theorem schwartz_iteratedDeriv_memLp (k : ℕ) (u : 𝓢(ℝ, ℂ)) :
    MeasureTheory.MemLp (iteratedDeriv k (u : ℝ → ℂ)) 2 MeasureTheory.volume := by
  have hfun : iteratedDeriv k (u : ℝ → ℂ) = ⇑((SchwartzMap.derivCLM ℝ ℂ)^[k] u) :=
    funext fun x ↦ (schwartz_iterated_derivCLM_apply k u x).symm
  rw [hfun]; exact ((SchwartzMap.derivCLM ℝ ℂ)^[k] u).memLp 2 MeasureTheory.volume

/-- Every real Schwartz function lies in `H^k(ℝ)` for all `k : ℕ`. -/
theorem memSobolevOneDim_of_schwartz_real (k : ℕ) (g : 𝓢(ℝ, ℝ)) :
    TauCeti.MemSobolevOneDim k g := by
  refine TauCeti.memSobolevOneDim_iff.mpr ⟨g.smooth (k : ℕ∞), fun j _ ↦ ?_⟩
  have hfun : iteratedDeriv j g = ⇑((SchwartzMap.derivCLM ℝ ℝ)^[j] g) :=
    funext fun x ↦ (schwartz_iterated_derivCLM_apply j g x).symm
  rw [hfun]; exact ((SchwartzMap.derivCLM ℝ ℝ)^[j] g).memLp 2 MeasureTheory.volume

/-- Every complex Schwartz function lies in `H^k(ℝ; ℂ)` for all `k : ℕ`. -/
theorem memComplexSobolevOneDim_schwartz (k : ℕ) (u : 𝓢(ℝ, ℂ)) :
    MemComplexSobolevOneDim k u := by
  let uRe : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM Complex.reCLM u
  let uIm : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM Complex.imCLM u
  exact ⟨memSobolevOneDim_of_schwartz_real k uRe, memSobolevOneDim_of_schwartz_real k uIm⟩

/-- Every real-valued `C_c^∞(ℝ)` function lies in `H^k(ℝ)` for all `k : ℕ`. -/
theorem memSobolevOneDim_of_contDiff_hasCompactSupport {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (k : ℕ) :
    TauCeti.MemSobolevOneDim k f := by
  let fS : 𝓢(ℝ, ℝ) := hf_supp.toSchwartzMap hf_cd
  have hfun : ∀ x, f x = (fS : ℝ → ℝ) x := fun _ ↦ rfl
  have heq : f = (fS : ℝ → ℝ) := funext hfun
  rw [heq]
  exact memSobolevOneDim_of_schwartz_real k fS

/-- Every complex-valued `C_c^∞(ℝ)` function lies in `H^k(ℝ; ℂ)` for all `k : ℕ`. -/
theorem memComplexSobolevOneDim_of_contDiff_hasCompactSupport {f : ℝ → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (k : ℕ) :
    MemComplexSobolevOneDim k f :=
  MemComplexSobolevOneDim.mk
    (memSobolevOneDim_of_contDiff_hasCompactSupport (Complex.reCLM.contDiff.comp hf_cd)
      (hf_supp.comp_left rfl) k)
    (memSobolevOneDim_of_contDiff_hasCompactSupport (Complex.imCLM.contDiff.comp hf_cd)
      (hf_supp.comp_left rfl) k)

/-- Complex conjugation preserves `L^2(ℝ; ℂ)` membership. -/
theorem memLp_star {g : ℝ → ℂ} (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    MeasureTheory.MemLp (fun x ↦ star (g x)) 2 MeasureTheory.volume :=
  hg.of_le (Complex.conjCLE.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by simp)

/-- For `f ∈ H^1(ℝ; ℂ)`, `x ↦ |f x|^2` belongs to `L^2(ℝ)`. -/
theorem memLp_two_normSq_of_memComplexSobolev {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim 1 f) :
    MeasureTheory.MemLp (fun x ↦ Complex.normSq (f x)) 2 MeasureTheory.volume := by
  have hre : MeasureTheory.MemLp (fun x ↦ (f x).re ^ 2) 2 MeasureTheory.volume := by
    simpa only [sq] using TauCeti.memLp_two_mul_of_bdd_memLp_two
      hf.1.continuous.aestronglyMeasurable (hf.1.bddAbove_range_abs le_rfl) hf.1.memLp
  have him : MeasureTheory.MemLp (fun x ↦ (f x).im ^ 2) 2 MeasureTheory.volume := by
    simpa only [sq] using TauCeti.memLp_two_mul_of_bdd_memLp_two
      hf.2.continuous.aestronglyMeasurable (hf.2.bddAbove_range_abs le_rfl) hf.2.memLp
  have heq : (fun x ↦ Complex.normSq (f x)) = fun x ↦ (f x).re ^ 2 + (f x).im ^ 2 :=
    funext fun x ↦ by simp [Complex.normSq_apply, sq]
  rw [heq]
  exact hre.add him

/-- Real part of `f * star g` is integrable when `f, g ∈ L^2(ℝ; ℂ)`. -/
theorem integrable_mul_re_of_memLp {f g : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 MeasureTheory.volume)
    (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    MeasureTheory.Integrable (fun x ↦ (f x * star (g x)).re) MeasureTheory.volume :=
  Complex.reCLM.integrable_comp (hf.integrable_mul (memLp_star hg))

/-- For `ψ ∈ H^1(ℝ; ℂ)`, the cubic nonlinearity `|ψ|^2 ψ` lies in `H^0(ℝ; ℂ)`. -/
theorem memComplexSobolevOneDim_normSq_mul {ψ : ℝ → ℂ}
    (hψ : MemComplexSobolevOneDim 1 ψ) :
    MemComplexSobolevOneDim 0 (fun x ↦ (Complex.normSq (ψ x) : ℂ) * ψ x) := by
  have hcont : Continuous (fun x ↦ (Complex.normSq (ψ x) : ℂ) * ψ x) :=
    (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hψ.continuous)).mul
      hψ.continuous
  obtain ⟨M, hM⟩ := hψ.bddAbove_range_norm le_rfl
  have hbdd : BddAbove (Set.range fun x ↦ |Complex.normSq (ψ x)|) := by
    refine ⟨M ^ 2, ?_⟩; rintro _ ⟨x, rfl⟩
    dsimp only; rw [abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM ⟨x, rfl⟩) 2
  have hm : MeasureTheory.AEStronglyMeasurable (fun x ↦ Complex.normSq (ψ x))
      MeasureTheory.volume :=
    (Complex.continuous_normSq.comp hψ.continuous).aestronglyMeasurable
  exact ⟨TauCeti.memSobolevOneDim_zero_iff.mpr ⟨Complex.continuous_re.comp hcont, by
      simpa using TauCeti.memLp_two_mul_of_bdd_memLp_two hm hbdd (hψ.1.mono (Nat.zero_le 1)).memLp⟩,
    TauCeti.memSobolevOneDim_zero_iff.mpr ⟨Complex.continuous_im.comp hcont, by
      simpa using TauCeti.memLp_two_mul_of_bdd_memLp_two hm hbdd (hψ.2.mono (Nat.zero_le 1)).memLp⟩⟩

/-! ### 3. Schwartz Integration by Parts and Calculus Identities -/

/-- Integration by parts on `ℝ` for `f ∈ H^1(ℝ; ℂ)` against a Schwartz test function. -/
theorem integral_complex_mul_deriv_schwartz {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim 1 f) (u : 𝓢(ℝ, ℂ)) :
    ∫ x, f x * deriv u x = -∫ x, deriv f x * u x := by
  let uRe : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM Complex.reCLM u
  let uIm : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM Complex.imCLM u
  have huRe := memSobolevOneDim_one_of_schwartz uRe
  have huIm := memSobolevOneDim_one_of_schwartz uIm
  have hdu_re : ∀ x, (deriv (u : ℝ → ℂ) x).re = deriv uRe x := fun x ↦
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (u.differentiable x).hasDerivAt).deriv).symm
  have hdu_im : ∀ x, (deriv (u : ℝ → ℂ) x).im = deriv uIm x := fun x ↦
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (u.differentiable x).hasDerivAt).deriv).symm
  have hdf_re : ∀ x, (deriv f x).re = deriv (fun y ↦ (f y).re) x := fun x ↦
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hf.differentiable le_rfl x).hasDerivAt).deriv).symm
  have hdf_im : ∀ x, (deriv f x).im = deriv (fun y ↦ (f y).im) x := fun x ↦
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
      (hf.differentiable le_rfl x).hasDerivAt).deriv).symm
  have hd1 := schwartz_iteratedDeriv_memLp 1 u; rw [iteratedDeriv_one] at hd1
  have hint_lhs := integrable_mul_fun hf.memLp hd1
  have hint_rhs := integrable_mul_fun hf.deriv.memLp (u.memLp 2 MeasureTheory.volume)
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_lhs,
      Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_rhs]
    simp only [Complex.reCLM_apply, Complex.mul_re, hdu_re, hdu_im, hdf_re, hdf_im]
    have hs1 : (fun x ↦ deriv (fun y ↦ (f y).re) x * (u x).re -
        deriv (fun y ↦ (f y).im) x * (u x).im) =
        fun x ↦ deriv (fun y ↦ (f y).re) x * uRe x - deriv (fun y ↦ (f y).im) x * uIm x := rfl
    rw [hs1, MeasureTheory.integral_sub (f := fun x ↦ (f x).re * deriv uRe x)
          (g := fun x ↦ (f x).im * deriv uIm x)
          (hf.1.memLp.integrable_mul (huRe.memLp_deriv le_rfl))
          (hf.2.memLp.integrable_mul (huIm.memLp_deriv le_rfl)),
        MeasureTheory.integral_sub (f := fun x ↦ deriv (fun y ↦ (f y).re) x * uRe x)
          (g := fun x ↦ deriv (fun y ↦ (f y).im) x * uIm x)
          ((hf.1.memLp_deriv le_rfl).integrable_mul huRe.memLp)
          ((hf.2.memLp_deriv le_rfl).integrable_mul huIm.memLp),
        TauCeti.integral_mul_deriv_eq_neg_integral_deriv_mul hf.1 huRe,
        TauCeti.integral_mul_deriv_eq_neg_integral_deriv_mul hf.2 huIm]
    ring
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_lhs,
      Complex.neg_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_rhs]
    simp only [Complex.imCLM_apply, Complex.mul_im, hdu_re, hdu_im, hdf_re, hdf_im]
    have hs2 : (fun x ↦ deriv (fun y ↦ (f y).re) x * (u x).im +
        deriv (fun y ↦ (f y).im) x * (u x).re) =
        fun x ↦ deriv (fun y ↦ (f y).re) x * uIm x + deriv (fun y ↦ (f y).im) x * uRe x := rfl
    rw [hs2, MeasureTheory.integral_add (f := fun x ↦ (f x).re * deriv uIm x)
          (g := fun x ↦ (f x).im * deriv uRe x)
          (hf.1.memLp.integrable_mul (huIm.memLp_deriv le_rfl))
          (hf.2.memLp.integrable_mul (huRe.memLp_deriv le_rfl)),
        MeasureTheory.integral_add (f := fun x ↦ deriv (fun y ↦ (f y).re) x * uIm x)
          (g := fun x ↦ deriv (fun y ↦ (f y).im) x * uRe x)
          ((hf.1.memLp_deriv le_rfl).integrable_mul huIm.memLp)
          ((hf.2.memLp_deriv le_rfl).integrable_mul huRe.memLp),
        TauCeti.integral_mul_deriv_eq_neg_integral_deriv_mul hf.1 huIm,
        TauCeti.integral_mul_deriv_eq_neg_integral_deriv_mul hf.2 huRe]
    ring

/-- Twice-iterated integration by parts on `ℝ` for `f ∈ H^2(ℝ; ℂ)` against `u : 𝓢(ℝ, ℂ)`. -/
theorem integral_complex_mul_iteratedDeriv_two_schwartz {f : ℝ → ℂ}
    (hf : MemComplexSobolevOneDim 2 f) (u : 𝓢(ℝ, ℂ)) :
    ∫ x, f x * iteratedDeriv 2 (u : ℝ → ℂ) x = ∫ x, iteratedDeriv 2 f x * u x := by
  let du : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ u
  have h1 : ∀ x, iteratedDeriv 2 (u : ℝ → ℂ) x = deriv du x := fun x ↦ by
    rw [← schwartz_iterated_derivCLM_apply 2 u x, Function.iterate_succ_apply',
      Function.iterate_one, SchwartzMap.derivCLM_apply ℝ]
  have h2 : ∀ x, (du : ℝ → ℂ) x = deriv (u : ℝ → ℂ) x := SchwartzMap.derivCLM_apply ℝ u
  have hd2 : deriv (deriv f) = iteratedDeriv 2 f := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp_rw [h1]; rw [integral_complex_mul_deriv_schwartz (hf.mono (by decide)) du]
  simp_rw [h2]; rw [integral_complex_mul_deriv_schwartz hf.deriv u, hd2, neg_neg]

/-- Fundamental lemma of the calculus of variations for continuous `f : ℝ → ℂ` paired with
Schwartz test functions. -/
theorem eq_zero_of_integral_schwartz_mul_eq_zero {f : ℝ → ℂ}
    (hf : Continuous f) (h : ∀ u : 𝓢(ℝ, ℂ), ∫ x, f x * u x = 0) (x : ℝ) : f x = 0 := by
  have hae : ∀ᵐ y ∂MeasureTheory.volume, f y = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable fun g hcd hsupp ↦ ?_
    let u : 𝓢(ℝ, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM (hsupp.toSchwartzMap hcd)
    have hsmul : ∀ y, g y • f y = f y * u y := fun y ↦ by rw [Complex.real_smul, mul_comm]; rfl
    simp_rw [hsmul]; exact h u
  exact congr_fun ((hf.ae_eq_iff_eq MeasureTheory.volume continuous_zero).mp hae) x

/-- Derivative of `iteratedDeriv k f` at `x` when `f` is `C^n` with `k < n`. -/
theorem hasDerivAt_iteratedDeriv_c {f : ℝ → ℂ} {n k : ℕ}
    (hf : ContDiff ℝ (n : ℕ∞) f) (hk : k < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hd : DifferentiableAt ℝ (iteratedDeriv k f) x := by
    induction k generalizing n f with
    | zero =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [iteratedDeriv_zero]
      exact (contDiff_succ_iff_deriv.mp (by simpa [Nat.cast_add] using hf)).1.differentiableAt
    | succ k ih =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hk).ne'
      rw [iteratedDeriv_succ']
      exact ih (by simpa using (contDiff_succ_iff_deriv.mp (by simpa [Nat.cast_add] using hf)).2.2)
        (Nat.lt_of_succ_lt_succ hk)
  rw [iteratedDeriv_succ]; exact hd.hasDerivAt

/-- Complex conjugation commutes with differentiation on `ℝ → ℂ`. -/
theorem deriv_star_comp {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (starRingEnd ℂ ∘ f) x = star (deriv f x) :=
  (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv

/-- Complex conjugation commutes with second iterated differentiation on `C^2` functions. -/
theorem iteratedDeriv_two_star {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    iteratedDeriv 2 (starRingEnd ℂ ∘ f) x = star (iteratedDeriv 2 f x) := by
  have h1 : deriv (starRingEnd ℂ ∘ f) = fun y ↦ star (deriv f y) :=
    funext fun y ↦ deriv_star_comp (hf.differentiable (by decide) y)
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_star_comp ((contDiff_succ_iff_deriv.mp hf).2.2.differentiable one_ne_zero x)

/-- Product rule for `iteratedDeriv 2` of `c * a * b`. -/
theorem iteratedDeriv_two_const_mul_mul (c : ℂ) {a b : ℝ → ℂ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ c * a y * b y) x =
      c * (iteratedDeriv 2 a x * b x + 2 * deriv a x * deriv b x + a x * iteratedDeriv 2 b x) := by
  have ha0 (y : ℝ) : HasDerivAt a (deriv a y) y := by
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_c ha (by decide : 0 < 2) y
  have hb0 (y : ℝ) : HasDerivAt b (deriv b y) y := by
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_c hb (by decide : 0 < 2) y
  have hd1 : deriv (fun y ↦ a y * b y) = fun y ↦ deriv a y * b y + a y * deriv b y := funext fun y ↦
    ((ha0 y).mul (hb0 y)).deriv
  have ha1 : HasDerivAt (deriv a) (iteratedDeriv 2 a x) x := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_c ha (by decide : 1 < 2) x
  have hb1 : HasDerivAt (deriv b) (iteratedDeriv 2 b x) x := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_c hb (by decide : 1 < 2) x
  have heq : (fun y ↦ c * a y * b y) = fun y ↦ c * (a y * b y) := funext fun y ↦ mul_assoc _ _ _
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have hd2 : deriv (fun y ↦ deriv a y * b y + a y * deriv b y) x =
      (iteratedDeriv 2 a x * b x + deriv a x * deriv b x) +
        (deriv a x * deriv b x + a x * iteratedDeriv 2 b x) :=
    ((ha1.mul (hb0 x)).add ((ha0 x).mul hb1)).deriv
  rw [hd2]; ring

/-- Real-variable derivative of `Complex.normSq ∘ ψ`. -/
theorem hasDerivAt_normSq {ψ : ℝ → ℂ} {ψ' : ℂ} {x : ℝ} (hψ : HasDerivAt ψ ψ' x) :
    HasDerivAt (fun y ↦ (Complex.normSq (ψ y) : ℂ)) (ψ' * star (ψ x) + ψ x * star ψ') x := by
  have heq : (fun y ↦ (Complex.normSq (ψ y) : ℂ)) = fun y ↦ ψ y * star (ψ y) :=
    funext fun y ↦ by rw [Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
  rw [heq]; exact hψ.mul (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hψ)

/-- Polarization expansion of `Complex.normSq (a + s * b)` for real `s`. -/
theorem normSq_add_real_mul (a b : ℂ) (s : ℝ) :
    Complex.normSq (a + (s : ℂ) * b) =
      Complex.normSq a + 2 * s * (a * star b).re + s ^ 2 * Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- For real `p ≠ ±1`, the complex denominator `p^2 - 1` is nonzero. -/
theorem complex_sq_sub_one_ne_zero {p : ℝ} (hp1 : p ≠ 1) (hpm1 : p ≠ -1) :
    (p : ℂ) ^ 2 - 1 ≠ 0 := by
  have hmul : ((p : ℂ) - 1) * ((p : ℂ) + 1) ≠ 0 := mul_ne_zero
    (fun h ↦ hp1 (by exact_mod_cast sub_eq_zero.mp h))
    (fun h ↦ hpm1 (by exact_mod_cast add_eq_zero_iff_eq_neg.mp h))
  intro h; apply hmul; linear_combination h

/-! ### 4. Complex Cauchy–Lorentz Witness Profile -/

/-- Complex Cauchy–Lorentz witness profile `x ↦ (1 + x^2)⁻¹ + i d/dx (1 + x^2)⁻¹` lying in
`H^k(ℝ; ℂ)` for every `k : ℕ`. -/
def complexCauchyProfile (x : ℝ) : ℂ :=
  (TauCeti.cauchyProfile x : ℂ) +
    Complex.I * ((deriv TauCeti.cauchyProfile x : ℝ) : ℂ)

/-- Unapplied definitional identity for `complexCauchyProfile`. -/
theorem complexCauchyProfile_def :
    complexCauchyProfile = fun x ↦
      (TauCeti.cauchyProfile x : ℂ) +
        Complex.I * ((deriv TauCeti.cauchyProfile x : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation formula for `complexCauchyProfile`. -/
@[simp]
theorem complexCauchyProfile_apply (x : ℝ) :
    complexCauchyProfile x =
      (TauCeti.cauchyProfile x : ℂ) +
        Complex.I * ((deriv TauCeti.cauchyProfile x : ℝ) : ℂ) := by rfl

/-- Value of `complexCauchyProfile` at `x = 0`: `complexCauchyProfile 0 = 1`. -/
theorem complexCauchyProfile_zero : complexCauchyProfile 0 = 1 := by
  rw [complexCauchyProfile_apply, TauCeti.cauchyProfile_zero, TauCeti.deriv_cauchyProfile 0]
  norm_num

/-- Value of `complexCauchyProfile` at `x = 1`: `complexCauchyProfile 1 = 1 / 2 - i / 2`. -/
theorem complexCauchyProfile_one : complexCauchyProfile 1 = 1 / 2 - Complex.I / 2 := by
  rw [complexCauchyProfile_apply, TauCeti.cauchyProfile_def 1, TauCeti.deriv_cauchyProfile 1]
  norm_num
  ring

/-- `complexCauchyProfile` belongs to `H^k(ℝ; ℂ)` for every `k : ℕ`. -/
theorem memComplexSobolevOneDim_complexCauchyProfile (k : ℕ) :
    MemComplexSobolevOneDim k complexCauchyProfile := by
  have hre : (fun x ↦ (complexCauchyProfile x).re) = TauCeti.cauchyProfile :=
    funext fun x ↦ by simp [complexCauchyProfile_apply]
  have him : (fun x ↦ (complexCauchyProfile x).im) = deriv TauCeti.cauchyProfile :=
    funext fun x ↦ by simp [complexCauchyProfile_apply]
  exact MemComplexSobolevOneDim.mk
    (hre ▸ TauCeti.memSobolevOneDim_cauchyProfile k)
    (him ▸ (TauCeti.memSobolevOneDim_cauchyProfile (k + 1)).deriv)

end

end

end Papers.arxiv_2503_00645
