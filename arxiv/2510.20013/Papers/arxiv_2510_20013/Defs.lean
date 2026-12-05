module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, Xinyuan Xie,
   "Counterexample to majority optimality in NICD with erasures", arXiv:2510.20013,
   https://arxiv.org/abs/2510.20013. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.BooleanFunction.NoiseOperator
public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import PaperLib.Computability.CommunicationComplexity.BooleanFourier
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Definitions for NICD with Erasures on the Boolean Hypercube

Core definitions and structural identities from Section 1 and Section 3 of
Ivanisvili and Xie (`arXiv:2510.20013`): unbiasedness of Boolean functions, unique multilinear
extensions to $[-1, 1]^n$, the binary erasure distribution on $\{-1, 0, 1\}^n$, the erasure NICD
objective $\Phi_p(f) = \mathbb{E}_z[|f(z)|]$, invariance under coordinate sign flips, the noise
stability identity $\mathbb{E}_z[f(z)^2] = \mathrm{Stab}_p(f)$, and majority / signed-majority
functions.

## Main declarations

- `Papers.arxiv_2510_20013.isUnbiased`: unbiasedness $\mathbb{E}_x[f(x)] = 0$ on the uniform
  hypercube.
- `Papers.arxiv_2510_20013.multilinearExt`: multilinear polynomial extension
  $f(z) = \sum_{S} \widehat{f}(S) \prod_{i \in S} z_i$ and its uniqueness and averaging
  representations.
- `Papers.arxiv_2510_20013.erasureWeight`, `Papers.arxiv_2510_20013.erasurePMF`:
  independent ternary erasure distribution with $\Pr[z_i = \pm 1] = p/2$ and $\Pr[z_i = 0] = 1 - p$.
- `Papers.arxiv_2510_20013.erasureObj`: the NICD erasure objective
  $\Phi_p(f) = \mathbb{E}_z[|f(z)|]$ and its invariance under coordinate sign flips.
- `Papers.arxiv_2510_20013.majorityBool`, `Papers.arxiv_2510_20013.signedMajorityBool`,
  `Papers.arxiv_2510_20013.isSignedMajorityBool`: majority functions $\Maj_n$ and their
  coordinate sign-flipped variants.

## Source correspondence

- `Version4-3.tex` (`arXiv:2510.20013`, Section 1, lines 50--76):
  unbiasedness, multilinear extension, binary erasure model, and $\Phi_p(f)$.
- `Version4-3.tex` (`arXiv:2510.20013`, Section 3, lines 98--106):
  identity $\mathbb{E}_z[f(z)^2] = \mathrm{Stab}_p(f)$ and coordinate-flip symmetry.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_20013

open scoped BigOperators BooleanFunction
open BooleanFunction (antipodal cubeExpect cubeExpect_antipodal cubeExpect_neg
  cubeExpect_smul cubeExpect_sum fourierCoeff fourierCoeff_add fourierCoeff_neg
  fourierCoeff_smul fourierCoeff_sub fourierCoeff_walshChar fourierCoeff_zero
  fourier_inversion IsBoolValued noiseStab noiseStab_eq_sum_fourierCoeff_sq walshChar
  walshChar_def)
open CommunicationComplexity (boolSign boolSign_false boolSign_mul_self boolSign_not
  boolSign_true Hypercube xorVec)

/-- Scoped `Fintype` structure on `ι → SignType` over `[Fintype ι]` without requiring
`[DecidableEq ι]`. -/
scoped instance (priority := 900) instFintypeSignCube {ι : Type*} [Fintype ι] :
    Fintype (ι → SignType) :=
  by classical exact Pi.instFintype

/-! ### Unbiased Boolean Functions -/

section Unbiased

variable {ι : Type*} [Fintype ι]

/-- A real-valued function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ is unbiased if its
uniform expectation on the hypercube vanishes: $\mathbb{E}_x[f(x)] = 0$. -/
def isUnbiased (f : (ι → Bool) → ℝ) : Prop :=
  cubeExpect f = 0

/-- Definitional unfolding of `isUnbiased`. -/
lemma isUnbiased_def (f : (ι → Bool) → ℝ) :
    isUnbiased f = (cubeExpect f = 0) := by rfl

@[simp, grind =]
lemma isUnbiased_iff {f : (ι → Bool) → ℝ} :
    isUnbiased f ↔ cubeExpect f = 0 := by rfl

/-- Negating an unbiased function preserves unbiasedness. -/
lemma isUnbiased_neg {f : (ι → Bool) → ℝ} (hf : isUnbiased f) :
    isUnbiased (fun x ↦ -f x) := by
  rw [isUnbiased_iff, cubeExpect_neg, isUnbiased_iff.mp hf, neg_zero]

/-- Any odd function $f(\bar{x}) = -f(x)$ on the hypercube is unbiased. -/
theorem isUnbiased_of_antipodal_neg {f : (ι → Bool) → ℝ}
    (hodd : ∀ x : ι → Bool, f (antipodal x) = -f x) :
    isUnbiased f := by
  have h1 : cubeExpect (fun x ↦ f (antipodal x)) = cubeExpect f := cubeExpect_antipodal f
  have h2 : cubeExpect (fun x ↦ f (antipodal x)) = -cubeExpect f := by
    simp_rw [hodd, cubeExpect_neg]
  rw [isUnbiased_iff]
  linarith

end Unbiased

/-! ### Multilinear Extension on $[-1, 1]^n$ -/

section Multilinear

variable {ι : Type*} [Fintype ι]

/-- The multilinear polynomial extension of $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ to
$z : \iota \to \mathbb{R}$, given by
$f(z) = \sum_{S \subseteq \iota} \widehat{f}(S) \prod_{i \in S} z_i$. -/
def multilinearExt (f : (ι → Bool) → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ S : Finset ι, fourierCoeff f S * ∏ i ∈ S, z i

/-- Definitional unfolding of `multilinearExt`. -/
lemma multilinearExt_def (f : (ι → Bool) → ℝ) (z : ι → ℝ) :
    multilinearExt f z = ∑ S : Finset ι, fourierCoeff f S * ∏ i ∈ S, z i := by rfl

@[simp, grind =]
lemma multilinearExt_zero (z : ι → ℝ) :
    multilinearExt (0 : (ι → Bool) → ℝ) z = 0 := by
  simp [multilinearExt_def, fourierCoeff_zero]

lemma multilinearExt_add (f g : (ι → Bool) → ℝ) (z : ι → ℝ) :
    multilinearExt (fun x ↦ f x + g x) z = multilinearExt f z + multilinearExt g z := by
  simp [multilinearExt_def, fourierCoeff_add, add_mul, Finset.sum_add_distrib]

lemma multilinearExt_sub (f g : (ι → Bool) → ℝ) (z : ι → ℝ) :
    multilinearExt (fun x ↦ f x - g x) z = multilinearExt f z - multilinearExt g z := by
  simp [multilinearExt_def, fourierCoeff_sub, sub_mul, Finset.sum_sub_distrib]

@[simp]
lemma multilinearExt_neg (f : (ι → Bool) → ℝ) (z : ι → ℝ) :
    multilinearExt (fun x ↦ -f x) z = -multilinearExt f z := by
  simp [multilinearExt_def, fourierCoeff_neg, Finset.sum_neg_distrib]

lemma multilinearExt_smul (c : ℝ) (f : (ι → Bool) → ℝ) (z : ι → ℝ) :
    multilinearExt (fun x ↦ c * f x) z = c * multilinearExt f z := by
  simp [multilinearExt_def, fourierCoeff_smul, mul_assoc, Finset.mul_sum]

/-- On embedded hypercube points $z_i = \mathrm{boolSign}(x_i) \in \{-1, 1\}$, `multilinearExt f`
agrees with $f(x)$. -/
theorem multilinearExt_boolSign (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    multilinearExt f (fun i ↦ boolSign (x i)) = f x := by
  rw [multilinearExt_def]
  simp_rw [← walshChar_def]
  exact (fourier_inversion f x).symm

/-- Uniqueness of the multilinear polynomial representation on $\{-1, 1\}^\iota$: any coefficients
$c : \mathrm{Finset}\;\iota \to \mathbb{R}$ whose multilinear polynomial agrees with $f$ on all
hypercube points must equal the Walsh–Fourier coefficients $\widehat{f}(S)$. -/
theorem multilinearExt_unique (c : Finset ι → ℝ) (f : (ι → Bool) → ℝ)
    (h : ∀ x : ι → Bool,
      (∑ S : Finset ι, c S * ∏ i ∈ S, boolSign (x i)) = f x)
    (S : Finset ι) :
    c S = fourierCoeff f S := by
  classical
  have hfun : f = fun x : ι → Bool ↦ ∑ T : Finset ι, c T * walshChar T x := by
    ext x
    simp_rw [walshChar_def]
    exact (h x).symm
  rw [hfun, BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def]
  simp_rw [Finset.sum_mul, mul_assoc, cubeExpect_sum, cubeExpect_smul,
    ← BooleanFunction.cubeInner_def, ← BooleanFunction.fourierCoeff_def, fourierCoeff_walshChar]
  simp [eq_comm]

/-- Averaging representation of the multilinear extension:
$f(z) = \mathbb{E}_x\big[f(x) \prod_{i \in \iota} (1 + z_i \mathrm{boolSign}(x_i))\big]$. -/
theorem multilinearExt_eq_cubeExpect_prod (f : (ι → Bool) → ℝ) (z : ι → ℝ) :
    multilinearExt f z =
      cubeExpect (fun x : ι → Bool ↦ f x * ∏ i : ι, (1 + z i * boolSign (x i))) := by
  have hprod : ∀ x : ι → Bool,
      (∏ i : ι, (1 + z i * boolSign (x i))) =
        ∑ S : Finset ι, (∏ i ∈ S, z i) * walshChar S x := by
    intro x
    rw [Finset.prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib, walshChar_def]
  simp_rw [hprod, Finset.mul_sum, cubeExpect_sum]
  rw [multilinearExt_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hterm : (fun x : ι → Bool ↦ f x * ((∏ i ∈ S, z i) * walshChar S x)) =
      fun x : ι → Bool ↦ (∏ i ∈ S, z i) * (f x * walshChar S x) := by
    ext x
    ring
  rw [hterm, cubeExpect_smul, BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def]
  ring

/-- On $[-1, 1]^\iota$, the multilinear extension of any $[-1, 1]$-bounded function satisfies
$|f(z)| \le 1$. -/
theorem abs_multilinearExt_le_one {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |multilinearExt f z| ≤ 1 := by
  have hnonneg : ∀ x : ι → Bool, 0 ≤ ∏ i : ι, (1 + z i * boolSign (x i)) := by
    intro x
    refine Finset.prod_nonneg fun i _ ↦ ?_
    have h1 : |z i * boolSign (x i)| ≤ 1 := by
      rw [abs_mul, CommunicationComplexity.abs_boolSign, mul_one]
      exact hz i
    linarith [neg_abs_le (z i * boolSign (x i))]
  have hone :
      cubeExpect (fun x : ι → Bool ↦ ∏ i : ι, (1 + z i * boolSign (x i))) = 1 := by
    have h1 := multilinearExt_eq_cubeExpect_prod (fun _ : ι → Bool ↦ (1 : ℝ)) z
    simp only [one_mul] at h1
    rw [← h1, multilinearExt_def, Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      rw [BooleanFunction.fourierCoeff_const]
      simp [hne]
    · intro habs
      exact absurd (Finset.mem_univ ∅) habs
  rw [multilinearExt_eq_cubeExpect_prod]
  refine (BooleanFunction.abs_cubeExpect_le _).trans ?_
  calc
    cubeExpect (fun x ↦ |f x * ∏ i : ι, (1 + z i * boolSign (x i))|)
        ≤ cubeExpect (fun x ↦ ∏ i : ι, (1 + z i * boolSign (x i))) := by
          refine BooleanFunction.cubeExpect_mono fun x ↦ ?_
          rw [abs_mul, abs_of_nonneg (hnonneg x)]
          exact mul_le_of_le_one_left (hnonneg x) (hf x)
    _ = 1 := hone

/-- For any $\{\pm 1\}$-valued Boolean function $f$, $|f(z)| \le 1$ on $[-1, 1]^\iota$. -/
theorem abs_multilinearExt_le_one_of_isBoolValued {f : (ι → Bool) → ℝ} (hf : IsBoolValued f)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |multilinearExt f z| ≤ 1 := by
  refine abs_multilinearExt_le_one (fun x ↦ ?_) hz
  rcases hf x with h1 | h2
  · rw [h1]; norm_num
  · rw [h2]; norm_num

/-- Evaluating the multilinear extension at $z = 0$ yields the empty Fourier coefficient
$\widehat{f}(\emptyset) = \mathbb{E}[f]$. -/
theorem multilinearExt_zero_vec (f : (ι → Bool) → ℝ) :
    multilinearExt f (fun _ ↦ 0) = fourierCoeff f ∅ := by
  rw [multilinearExt_def, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hp : (∏ j ∈ S, (0 : ℝ)) = 0 := Finset.prod_eq_zero hi (rfl : (0 : ℝ) = 0)
    simp [hp]
  · intro habs
    exact absurd (Finset.mem_univ ∅) habs

/-- Evaluating the multilinear extension on a single nonzero coordinate $z = t \cdot e_i$ yields
$\widehat{f}(\emptyset) + \widehat{f}(\{i\})\, t$. -/
theorem multilinearExt_single [DecidableEq ι] (f : (ι → Bool) → ℝ) (i : ι) (t : ℝ) :
    multilinearExt f (Pi.single i t) = fourierCoeff f ∅ + fourierCoeff f {i} * t := by
  rw [multilinearExt_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
  have hempty :
      fourierCoeff f ∅ * (∏ j ∈ (∅ : Finset ι), Pi.single i t j) =
        fourierCoeff f ∅ := by
    simp
  rw [hempty, Finset.sum_eq_single {i}]
  · simp
  · intro S hS hSi
    have hS0 : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    have hex : ∃ j ∈ S, j ≠ i := by
      by_contra hall
      push Not at hall
      apply hSi
      ext j
      simp only [Finset.mem_singleton]
      refine ⟨fun hj ↦ hall j hj, fun hj ↦ ?_⟩
      obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
      have hki : k = i := hall k hk
      rwa [hj, ← hki]
    obtain ⟨j, hjS, hji⟩ := hex
    have hsingle : (Pi.single i t : ι → ℝ) j = 0 := by simp [hji]
    have hp : (∏ k ∈ S, (Pi.single i t : ι → ℝ) k) = 0 := Finset.prod_eq_zero hjS hsingle
    simp [hp]
  · intro habs
    exfalso
    apply habs
    exact Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty i, Finset.mem_univ {i}⟩

end Multilinear

/-! ### Binary Erasure Distribution on $\{-1, 0, 1\}^n$ -/

section Erasure

/-- Single-coordinate probability weight in the binary erasure model with non-erasure
probability $p$: $\Pr[z_i = 0] = 1 - p$ and $\Pr[z_i = \pm 1] = p / 2$. -/
def erasureCoordWeight (p : ℝ) (s : SignType) : ℝ :=
  match s with
  | .zero => 1 - p
  | .neg => p / 2
  | .pos => p / 2

/-- Definitional unfolding of `erasureCoordWeight`. -/
lemma erasureCoordWeight_def (p : ℝ) (s : SignType) :
    erasureCoordWeight p s =
      match s with | .zero => 1 - p | .neg => p / 2 | .pos => p / 2 := by rfl

@[simp, grind =]
lemma erasureCoordWeight_zero (p : ℝ) : erasureCoordWeight p 0 = 1 - p := by rfl

@[simp, grind =]
lemma erasureCoordWeight_neg (p : ℝ) : erasureCoordWeight p (-1) = p / 2 := by rfl

@[simp, grind =]
lemma erasureCoordWeight_pos (p : ℝ) : erasureCoordWeight p 1 = p / 2 := by rfl

lemma erasureCoordWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : SignType) :
    0 ≤ erasureCoordWeight p s := by
  cases s <;> simp <;> linarith

@[simp]
lemma sum_erasureCoordWeight (p : ℝ) :
    ∑ s : SignType, erasureCoordWeight p s = 1 := by
  rw [SignType.univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, erasureCoordWeight_zero, erasureCoordWeight_neg,
    erasureCoordWeight_pos]
  ring

variable {ι : Type*} [Fintype ι]

/-- Product probability weight $\Pr[Z = z] = \prod_{i \in \iota} \Pr[Z_i = z_i]$ of an erasure
pattern $z : \iota \to \mathrm{SignType}$. -/
def erasureWeight (p : ℝ) (z : ι → SignType) : ℝ :=
  ∏ i : ι, erasureCoordWeight p (z i)

/-- Definitional unfolding of `erasureWeight`. -/
lemma erasureWeight_def (p : ℝ) (z : ι → SignType) :
    erasureWeight p z = ∏ i : ι, erasureCoordWeight p (z i) := by rfl

lemma erasureWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ι → SignType) :
    0 ≤ erasureWeight p z :=
  Finset.prod_nonneg fun i _ ↦ erasureCoordWeight_nonneg hp0 hp1 (z i)

@[simp]
theorem sum_erasureWeight_eq_one (p : ℝ) :
    ∑ z : ι → SignType, erasureWeight p z = 1 := by
  classical
  simp_rw [erasureWeight_def]
  rw [← Fintype.prod_sum (fun (_ : ι) (s : SignType) ↦ erasureCoordWeight p s)]
  simp

/-- The set of non-erased coordinates $\{i \in \iota \mid z_i \ne 0\}$ of an erasure pattern $z$. -/
def erasureSupport (z : ι → SignType) : Finset ι :=
  Finset.univ.filter (fun i ↦ z i ≠ 0)

/-- Definitional unfolding of `erasureSupport`. -/
lemma erasureSupport_def (z : ι → SignType) :
    erasureSupport z = Finset.univ.filter (fun i ↦ z i ≠ 0) := by rfl

@[simp, grind =]
lemma mem_erasureSupport_iff {z : ι → SignType} {i : ι} :
    i ∈ erasureSupport z ↔ z i ≠ 0 := by
  simp [erasureSupport_def]

/-- Product weight expressed in terms of the non-erased support cardinality
$k = |\{i : z_i \ne 0\}|$: $\Pr[Z = z] = (p/2)^k (1 - p)^{|\iota| - k}$. -/
theorem erasureWeight_eq_pow (p : ℝ) (z : ι → SignType) :
    erasureWeight p z =
      (p / 2) ^ (erasureSupport z).card *
        (1 - p) ^ (Fintype.card ι - (erasureSupport z).card) := by
  rw [erasureWeight_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ z i ≠ 0)]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i ↦ z i ≠ 0), erasureCoordWeight p (z i)) =
      (p / 2) ^ (erasureSupport z).card := by
    have hterm : ∀ i ∈ Finset.univ.filter (fun i ↦ z i ≠ 0),
        erasureCoordWeight p (z i) = p / 2 := by
      intro i hi
      have hne : z i ≠ 0 := (Finset.mem_filter.mp hi).2
      cases hzi : z i with
      | zero => exact absurd hzi hne
      | neg => rfl
      | pos => rfl
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, erasureSupport_def]
  have h2 : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ z i ≠ 0), erasureCoordWeight p (z i)) =
      (1 - p) ^ (Fintype.card ι - (erasureSupport z).card) := by
    have hterm : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ z i ≠ 0),
        erasureCoordWeight p (z i) = 1 - p := by
      intro i hi
      have heq : z i = 0 := not_ne_iff.mp (Finset.mem_filter.mp hi).2
      simp [heq]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, erasureSupport_def]
    congr 1
    have hsum := Finset.card_filter_add_card_filter_not
      (fun i ↦ z i ≠ 0) (s := (Finset.univ : Finset ι))
    rw [Finset.card_univ] at hsum
    omega
  rw [h1, h2]

/-- The genuine probability mass function `PMF (ι → SignType)` of the binary erasure channel for
$p \in [0, 1]$. -/
def erasurePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (ι → SignType) :=
  ⟨fun z ↦ ENNReal.ofReal (erasureWeight p z), by
    have hsum : (∑ z : ι → SignType, ENNReal.ofReal (erasureWeight p z)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ erasureWeight_nonneg hp0 hp1 z),
        sum_erasureWeight_eq_one, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

lemma erasurePMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ι → SignType) :
    erasurePMF p hp0 hp1 z = ENNReal.ofReal (erasureWeight p z) := by rfl

@[simp]
lemma erasurePMF_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ι → SignType) :
    (erasurePMF p hp0 hp1 z).toReal = erasureWeight p z :=
  ENNReal.toReal_ofReal (erasureWeight_nonneg hp0 hp1 z)

end Erasure

/-! ### NICD Erasure Objective $\Phi_p(f)$ and Coordinate-Flip Symmetries -/

section Objective

variable {ι : Type*} [Fintype ι]

/-- The NICD-with-erasures objective $\Phi_p(f) := \mathbb{E}_z\big[|f(z)|\big]$ where $f(z)$ is
the multilinear extension evaluated at an erasure sample $z \in \{-1, 0, 1\}^\iota$. -/
def erasureObj (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ z : ι → SignType, erasureWeight p z * |multilinearExt f (fun i ↦ (z i : ℝ))|

/-- Definitional unfolding of `erasureObj`. -/
lemma erasureObj_def (p : ℝ) (f : (ι → Bool) → ℝ) :
    erasureObj p f =
      ∑ z : ι → SignType, erasureWeight p z * |multilinearExt f (fun i ↦ (z i : ℝ))| := by rfl

attribute [irreducible] erasureObj

/-- Expressing $\Phi_p(f)$ as the expectation of $|f(Z)|$ against the probability mass function
`erasurePMF p hp0 hp1`. -/
theorem erasureObj_eq_pmf_expect {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) :
    erasureObj p f =
      ∑ z : ι → SignType,
        (erasurePMF p hp0 hp1 z).toReal * |multilinearExt f (fun i ↦ (z i : ℝ))| := by
  simp [erasureObj_def]

/-- Re-indexes the expectation sum in `erasureObj` over the standard `Pi.instFintype` instance
when `[DecidableEq ι]` is available. -/
theorem erasureObj_eq_pi_sum [DecidableEq ι] (p : ℝ) (f : (ι → Bool) → ℝ) :
    erasureObj p f =
      ∑ z : ι → SignType, erasureWeight p z * |multilinearExt f (fun i ↦ (z i : ℝ))| := by
  rw [erasureObj_def]
  convert rfl

lemma erasureObj_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) :
    0 ≤ erasureObj p f := by
  rw [erasureObj_def]
  exact Finset.sum_nonneg fun z _ ↦
    mul_nonneg (erasureWeight_nonneg hp0 hp1 z) (abs_nonneg _)

/-- Negating $f$ leaves $\Phi_p(f)$ unchanged: $\Phi_p(-f) = \Phi_p(f)$. -/
@[simp]
theorem erasureObj_neg (p : ℝ) (f : (ι → Bool) → ℝ) :
    erasureObj p (fun x ↦ -f x) = erasureObj p f := by
  simp [erasureObj_def, multilinearExt_neg]

/-- Flipping coordinate signs $x \mapsto (i \mapsto \mathrm{bne}\;(\varepsilon_i)\;(x_i))$ leaves
$\Phi_p(f)$ invariant. -/
theorem erasureObj_xorVec {n : ℕ} (p : ℝ) (ε : Hypercube n) (f : Hypercube n → ℝ) :
    erasureObj p (fun x ↦ f (xorVec ε x)) = erasureObj p f := by
  let e : (Fin n → SignType) ≃ (Fin n → SignType) :=
    { toFun := fun z i ↦ if ε i then -z i else z i
      invFun := fun z i ↦ if ε i then -z i else z i
      left_inv := fun z ↦ by
        ext i
        dsimp
        cases h : ε i <;> simp
      right_inv := fun z ↦ by
        ext i
        dsimp
        cases h : ε i <;> simp }
  have hw : ∀ z : Fin n → SignType, erasureWeight p (e z) = erasureWeight p z := by
    intro z
    rw [erasureWeight_def, erasureWeight_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [e]
    cases ε i <;> cases z i <;> rfl
  have hml : ∀ z : Fin n → SignType,
      multilinearExt (fun x ↦ f (xorVec ε x)) (fun i ↦ (z i : ℝ)) =
        multilinearExt f (fun i ↦ (e z i : ℝ)) := by
    intro z
    rw [multilinearExt_eq_cubeExpect_prod, multilinearExt_eq_cubeExpect_prod,
      ← BooleanFunction.cubeExpect_comp_equiv (CommunicationComplexity.xorEquiv ε)]
    refine congrArg cubeExpect (funext fun x ↦ ?_)
    simp only [CommunicationComplexity.xorEquiv_apply, CommunicationComplexity.xorVec_cancel_left]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [e]
    cases h : ε i <;> cases z i <;> simp
  rw [erasureObj_def, erasureObj_def]
  refine @Fintype.sum_equiv (Fin n → SignType) (Fin n → SignType) ℝ
    instFintypeSignCube instFintypeSignCube _ e
    (fun z ↦ erasureWeight p z * |multilinearExt (fun x ↦ f (xorVec ε x)) (fun i ↦ (z i : ℝ))|)
    (fun z ↦ erasureWeight p z * |multilinearExt f (fun i ↦ (z i : ℝ))|) fun z ↦ ?_
  rw [hw z, hml z]

/-- Under the binary erasure model, the second moment of the multilinear extension equals the
noise stability: $\mathbb{E}_z[f(z)^2] = \mathrm{Stab}_p(f)$. -/
theorem erasureNoiseStab_eq_noiseStab (p : ℝ) (f : (ι → Bool) → ℝ) :
    (∑ z : ι → SignType, erasureWeight p z * (multilinearExt f (fun i ↦ (z i : ℝ))) ^ 2) =
      noiseStab p f := by
  classical
  have hcoord : ∀ (_i : ι),
      ∑ s : SignType, erasureCoordWeight p s * (s : ℝ) = 0 := by
    intro _
    rw [SignType.univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, erasureCoordWeight_zero, erasureCoordWeight_neg,
      erasureCoordWeight_pos, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one]
    ring
  have hcoordSq : ∀ (_i : ι),
      ∑ s : SignType, erasureCoordWeight p s * ((s : ℝ) * (s : ℝ)) = p := by
    intro _
    rw [SignType.univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, erasureCoordWeight_zero, erasureCoordWeight_neg,
      erasureCoordWeight_pos, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one]
    ring
  have hpair : ∀ S T : Finset ι,
      (∑ z : ι → SignType, erasureWeight p z * ((∏ i ∈ S, (z i : ℝ)) * (∏ i ∈ T, (z i : ℝ)))) =
        if S = T then p ^ S.card else 0 := by
    intro S T
    have hprod : ∀ z : ι → SignType,
        erasureWeight p z * ((∏ i ∈ S, (z i : ℝ)) * (∏ i ∈ T, (z i : ℝ))) =
          ∏ i : ι, erasureCoordWeight p (z i) *
            ((if i ∈ S then (z i : ℝ) else 1) * (if i ∈ T then (z i : ℝ) else 1)) := by
      intro z
      have hS : (∏ i ∈ S, (z i : ℝ)) = ∏ i : ι, if i ∈ S then (z i : ℝ) else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      have hT : (∏ i ∈ T, (z i : ℝ)) = ∏ i : ι, if i ∈ T then (z i : ℝ) else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      rw [erasureWeight_def, hS, hT, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (i : ι) (s : SignType) ↦
      erasureCoordWeight p s *
        ((if i ∈ S then (s : ℝ) else 1) * (if i ∈ T then (s : ℝ) else 1)))]
    by_cases hST : S = T
    · subst hST
      have hfactor : ∀ i : ι,
          (∑ s : SignType, erasureCoordWeight p s *
            ((if i ∈ S then (s : ℝ) else 1) * (if i ∈ S then (s : ℝ) else 1))) =
            if i ∈ S then p else 1 := by
        intro i
        by_cases hi : i ∈ S
        · simp [hi, hcoordSq i]
        · simp [hi, sum_erasureCoordWeight]
      simp_rw [hfactor]
      simp
    · have hex : ∃ i : ι, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
        by_contra hall
        push Not at hall
        apply hST
        ext i
        exact ⟨fun hiS ↦ (hall i).1 hiS, fun hiT ↦ by_contra fun hiS ↦ (hall i).2 hiS hiT⟩
      obtain ⟨i₀, ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩⟩ := hex
      · have hzero : (∑ s : SignType, erasureCoordWeight p s *
            ((if i₀ ∈ S then (s : ℝ) else 1) * (if i₀ ∈ T then (s : ℝ) else 1))) = 0 := by
          simp [hiS, hiT, hcoord i₀]
        have hprod0 : (∏ i : ι, ∑ s : SignType, erasureCoordWeight p s *
            ((if i ∈ S then (s : ℝ) else 1) * (if i ∈ T then (s : ℝ) else 1))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hST)]
        exact hprod0
      · have hzero : (∑ s : SignType, erasureCoordWeight p s *
            ((if i₀ ∈ S then (s : ℝ) else 1) * (if i₀ ∈ T then (s : ℝ) else 1))) = 0 := by
          simp [hiS, hiT, hcoord i₀]
        have hprod0 : (∏ i : ι, ∑ s : SignType, erasureCoordWeight p s *
            ((if i ∈ S then (s : ℝ) else 1) * (if i ∈ T then (s : ℝ) else 1))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hST)]
        exact hprod0
  simp_rw [sq, multilinearExt_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ S : Finset ι,
      (∑ z : ι → SignType, ∑ T : Finset ι,
        erasureWeight p z * (fourierCoeff f S * (∏ i ∈ S, (z i : ℝ)) *
          (fourierCoeff f T * (∏ i ∈ T, (z i : ℝ))))) =
        p ^ S.card * fourierCoeff f S ^ 2 := by
    intro S
    rw [Finset.sum_comm]
    have hT : ∀ T : Finset ι,
        (∑ z : ι → SignType,
          erasureWeight p z * (fourierCoeff f S * (∏ i ∈ S, (z i : ℝ)) *
            (fourierCoeff f T * (∏ i ∈ T, (z i : ℝ))))) =
          if S = T then p ^ S.card * fourierCoeff f S ^ 2 else 0 := by
      intro T
      have hfactor : ∀ z : ι → SignType,
          erasureWeight p z * (fourierCoeff f S * (∏ i ∈ S, (z i : ℝ)) *
            (fourierCoeff f T * (∏ i ∈ T, (z i : ℝ)))) =
            (fourierCoeff f S * fourierCoeff f T) *
              (erasureWeight p z * ((∏ i ∈ S, (z i : ℝ)) * (∏ i ∈ T, (z i : ℝ)))) := by
        intro z
        ring
      simp_rw [hfactor, ← Finset.mul_sum, hpair S T]
      split_ifs with hST
      · subst hST
        ring
      · ring
    simp_rw [hT]
    simp
  simp_rw [hinner]
  rw [noiseStab_eq_sum_fourierCoeff_sq]

end Objective

/-! ### Majority and Signed-Majority Functions -/

section Majority

/-- The $n$-bit majority function $\Maj_n(x) = \sgn(\sum_{i=1}^n \mathrm{boolSign}(x_i))$, taking
value $1$ when $\sum_i \mathrm{boolSign}(x_i) \ge 0$ and $-1$ otherwise. -/
def majorityBool (n : ℕ) (x : Hypercube n) : ℝ :=
  if 0 ≤ ∑ i : Fin n, boolSign (x i) then 1 else -1

/-- Definitional unfolding of `majorityBool`. -/
lemma majorityBool_def (n : ℕ) (x : Hypercube n) :
    majorityBool n x = if 0 ≤ ∑ i : Fin n, boolSign (x i) then 1 else -1 := by rfl

lemma majorityBool_of_nonneg {n : ℕ} {x : Hypercube n}
    (h : 0 ≤ ∑ i : Fin n, boolSign (x i)) : majorityBool n x = 1 := by
  rw [majorityBool_def]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

lemma majorityBool_of_neg {n : ℕ} {x : Hypercube n}
    (h : ∑ i : Fin n, boolSign (x i) < 0) : majorityBool n x = -1 := by
  rw [majorityBool_def]
  exact ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_le.mpr h)

/-- Multiplying $\Maj_n(x)$ by $\sum_{i=1}^n \mathrm{boolSign}(x_i)$ yields
$\bigl|\sum_{i=1}^n \mathrm{boolSign}(x_i)\bigr|$. -/
theorem majorityBool_mul_sum_boolSign (n : ℕ) (x : Hypercube n) :
    majorityBool n x * (∑ i : Fin n, boolSign (x i)) = |∑ i : Fin n, boolSign (x i)| := by
  rw [majorityBool_def]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.mp h)]

/-- `majorityBool n` takes values in $\{\pm 1\}$. -/
theorem isBoolValued_majorityBool (n : ℕ) : IsBoolValued (majorityBool n) := by
  intro x
  rw [majorityBool_def]
  split_ifs <;> simp

/-- For odd $n$, the signed sum $\sum_{i=1}^n \mathrm{boolSign}(x_i)$ is an odd integer and hence
never vanishes. -/
theorem sum_boolSign_ne_zero_of_odd {n : ℕ} (hn : Odd n) (x : Hypercube n) :
    (∑ i : Fin n, boolSign (x i)) ≠ 0 := by
  have hint : ∃ m : ℤ, (∑ i : Fin n, boolSign (x i)) = (m : ℝ) ∧ Even (m + (n : ℤ)) := by
    refine ⟨∑ i : Fin n, if x i then -1 else 1, ?_, ?_⟩
    · push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [CommunicationComplexity.boolSign_def]
    · have hadd : (∑ i : Fin n, if x i then (-1 : ℤ) else 1) + (n : ℤ) =
          ∑ i : Fin n, ((if x i then (-1 : ℤ) else 1) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      rw [hadd]
      refine Finset.even_sum _ fun i _ ↦ ?_
      cases x i <;> decide
  obtain ⟨m, hm, heven⟩ := hint
  rw [hm]
  intro hzero
  have hm0 : m = 0 := Int.cast_eq_zero.mp hzero
  rw [hm0, zero_add] at heven
  obtain ⟨k, hk⟩ := hn
  obtain ⟨r, hr⟩ := heven
  omega

/-- For odd $n$, $\Maj_n(\bar{x}) = -\Maj_n(x)$. -/
theorem majorityBool_antipodal_of_odd {n : ℕ} (hn : Odd n) (x : Hypercube n) :
    majorityBool n (antipodal x) = -majorityBool n x := by
  have hsum : (∑ i : Fin n, boolSign (antipodal x i)) = -(∑ i : Fin n, boolSign (x i)) := by
    simp_rw [BooleanFunction.antipodal_apply, boolSign_not, Finset.sum_neg_distrib]
  have hne := sum_boolSign_ne_zero_of_odd hn x
  rw [majorityBool_def, majorityBool_def, hsum]
  split_ifs with h1 h2
  · exact absurd (le_antisymm (by linarith) h2) hne
  · norm_num
  · norm_num
  · exact absurd (le_antisymm (by linarith) (by linarith)) hne

/-- For odd $n$, $\Maj_n$ is unbiased. -/
theorem isUnbiased_majorityBool_of_odd {n : ℕ} (hn : Odd n) :
    isUnbiased (majorityBool n) :=
  isUnbiased_of_antipodal_neg (majorityBool_antipodal_of_odd hn)

/-- A signed majority function $x \mapsto \Maj_n(\varepsilon_1 x_1, \dots, \varepsilon_n x_n)$
obtained by flipping coordinate signs according to $\varepsilon \in \{\pm 1\}^n$. -/
def signedMajorityBool (n : ℕ) (ε : Hypercube n) (x : Hypercube n) : ℝ :=
  majorityBool n (xorVec ε x)

/-- Definitional unfolding of `signedMajorityBool`. -/
lemma signedMajorityBool_def (n : ℕ) (ε : Hypercube n) (x : Hypercube n) :
    signedMajorityBool n ε x = majorityBool n (xorVec ε x) := by rfl

/-- Every signed majority function takes values in $\{\pm 1\}$. -/
theorem isBoolValued_signedMajorityBool (n : ℕ) (ε : Hypercube n) :
    IsBoolValued (signedMajorityBool n ε) :=
  fun x ↦ isBoolValued_majorityBool n (xorVec ε x)

/-- For odd $n$, every signed majority function is unbiased. -/
theorem isUnbiased_signedMajorityBool_of_odd {n : ℕ} (hn : Odd n) (ε : Hypercube n) :
    isUnbiased (signedMajorityBool n ε) := by
  refine isUnbiased_of_antipodal_neg fun x ↦ ?_
  have hant : xorVec ε (antipodal x) = antipodal (xorVec ε x) := by
    ext i
    rw [CommunicationComplexity.xorVec_apply, BooleanFunction.antipodal_apply,
      BooleanFunction.antipodal_apply, CommunicationComplexity.xorVec_apply, Bool.bne_not]
  rw [signedMajorityBool_def, hant, majorityBool_antipodal_of_odd hn, signedMajorityBool_def]

/-- Signed majority functions have the same erasure objective $\Phi_p$ as $\Maj_n$. -/
theorem erasureObj_signedMajorityBool {n : ℕ} (p : ℝ) (ε : Hypercube n) :
    erasureObj p (signedMajorityBool n ε) = erasureObj p (majorityBool n) :=
  erasureObj_xorVec p ε (majorityBool n)

/-- Predicate asserting that $f : \mathrm{Hypercube}\;n \to \mathbb{R}$ is a signed majority
function $x \mapsto \Maj_n(\varepsilon \cdot x)$ for some sign vector $\varepsilon$. -/
def isSignedMajorityBool (n : ℕ) (f : Hypercube n → ℝ) : Prop :=
  ∃ ε : Hypercube n, f = signedMajorityBool n ε

/-- Definitional unfolding of `isSignedMajorityBool`. -/
lemma isSignedMajorityBool_def (n : ℕ) (f : Hypercube n → ℝ) :
    isSignedMajorityBool n f = (∃ ε : Hypercube n, f = signedMajorityBool n ε) := by rfl

@[simp, grind =]
lemma isSignedMajorityBool_iff {n : ℕ} {f : Hypercube n → ℝ} :
    isSignedMajorityBool n f ↔ ∃ ε : Hypercube n, f = signedMajorityBool n ε := by rfl

/-- $\Maj_n$ itself is a signed majority function (with $\varepsilon = \mathbf{1}$). -/
theorem isSignedMajorityBool_majorityBool (n : ℕ) :
    isSignedMajorityBool n (majorityBool n) :=
  ⟨fun _ ↦ false, funext fun x ↦ by
    simp [signedMajorityBool_def, CommunicationComplexity.xorVec_def]⟩

/-- For odd $n$, $-\Maj_n$ is a signed majority function (with $\varepsilon = -\mathbf{1}$). -/
theorem isSignedMajorityBool_neg_majorityBool {n : ℕ} (hn : Odd n) :
    isSignedMajorityBool n (fun x ↦ -majorityBool n x) := by
  refine ⟨fun _ ↦ true, funext fun x ↦ ?_⟩
  have hxor : xorVec (fun _ : Fin n ↦ true) x = antipodal x := by
    ext i
    rw [CommunicationComplexity.xorVec_apply, BooleanFunction.antipodal_apply]
    simp
  rw [signedMajorityBool_def, hxor, majorityBool_antipodal_of_odd hn]

end Majority

end Papers.arxiv_2510_20013
