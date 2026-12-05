module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yumou Fei and Renato Ferreira Pinto Jr., "On the Spectral Expansion of Monotone Subsets of the
Hypercube", arXiv:2505.02685v2 (submitted 2026-07-03, updated 2026-07-07),
https://arxiv.org/abs/2505.02685. Original paper copyright (c) 2025-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic

/-!
# Core Definitions for Monotone Subsets of the Hypercube and Uniform $L^2$ Spaces

Foundational definitions and basic APIs for real-valued functions on subsets of the Boolean
hypercube $\{0, 1\}^n$, uniform subset moments, censored Dirichlet energy, spectral gap,
$L^2$-distance to monotonicity, upward boundary energy, approximate FKG ratio, and the uniform
expectation Hilbert space $L^2(V)$ over a finite vertex set $V$.

## Main declarations

- `setCoord`, `cubeDensity`, `pos_of_two_le_card_boolCube`: coordinate assignment $x^{i \to b}$,
  uniform hypercube density $\mu(A) = |A| / 2^n$, and positivity of $n$ when $|A| \ge 2$.
- `subsetExpect`, `subsetL2Norm`, `subsetCov`, `subsetVar`, `IsConstOnSubset`,
  `exists_monotone_and_not_isConstOnSubset`: uniform expectation, $L^2$ norm, covariance, variance,
  and constancy predicate on a finite subset $A$.
- `censoredEnergy`, `censoredSpectralGap`, `distToMono`, `exists_monotone_eq_distToMono`,
  `upwardEnergy`, `subsetCorr`, `approxFKGRatio`: censored Dirichlet energy $\mathcal{E}_A(f)$,
  censored spectral gap $\gamma(H_A)$, $L^2$ distance to monotonicity
  $\mathrm{dist}_2^{\mathrm{mono}}(f)$, upward boundary energy $\mathcal{E}^-(f)$,
  correlation ratio $\rho(g, h)$, and approximate FKG ratio $\delta(A)$.
- `UniformL2`, `UniformL2.inner_apply`, `UniformL2.norm_sq_eq`, `UniformL2.toEuclidean`,
  `uniformBasis`, `eq_sum_uniformBasis`: finite-dimensional real Hilbert space $L^2(V)$ equipped
  with the uniform inner product $\langle f, g \rangle = \frac{1}{|V|} \sum_{x \in V} f(x) g(x)$
  and standard vertex basis $e_u$.

## Source correspondence

- Section 1 of `main.tex`:
  - Censored Dirichlet form and spectral gap: `censoredEnergy`, `censoredSpectralGap`.
  - Distance to monotonicity: `distToMono`, `exists_monotone_eq_distToMono`.
  - `\label{def:upward-boundary}`: `setCoord`, `upwardEnergy`.
  - `\label{def:FKG-ratio}`: `approxFKGRatio`.
- Section 3 (`\label{def:rho}`): `subsetCorr`.
- Section 4 notation (`L^2(V)` and vertex basis $e_u$): `UniformL2`, `uniformBasis`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02685

open BooleanFunction
open scoped BigOperators InnerProductSpace

/-! ### Coordinate Assignment on the Boolean Hypercube -/

section SetCoord
variable {n : ℕ}

/-- Coordinate assignment $x^{i \to b}$ on $\mathrm{Fin}\,n \to \mathrm{Bool}$, setting the $i$-th
coordinate of $x$ to $b$ while leaving all other coordinates unchanged. -/
def setCoord (i : Fin n) (b : Bool) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i b

lemma setCoord_def (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    setCoord i b x = Function.update x i b := rfl

@[simp, grind =] lemma setCoord_same (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    setCoord i b x i = b := by rw [setCoord_def, Function.update_self]

lemma setCoord_of_ne {i j : Fin n} (b : Bool) (x : Fin n → Bool) (h : j ≠ i) :
    setCoord i b x j = x j := by rw [setCoord_def, Function.update_of_ne h]

@[simp, grind =] lemma setCoord_setCoord_same (i : Fin n) (b c : Bool) (x : Fin n → Bool) :
    setCoord i b (setCoord i c x) = setCoord i b x := by
  ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [setCoord_of_ne, *]

/-- Setting coordinate $i$ to `false` is pointwise at most setting coordinate $i$ to `true`. -/
lemma setCoord_false_le_setCoord_true (i : Fin n) (x : Fin n → Bool) :
    setCoord i false x ≤ setCoord i true x := fun j ↦ by
  by_cases hj : j = i <;> [subst hj; skip] <;> simp [setCoord_of_ne, *]

/-- Setting coordinate $i$ to `!x i` coincides with `BooleanFunction.flipCoord`. -/
lemma setCoord_not_self (i : Fin n) (x : Fin n → Bool) :
    setCoord i (!x i) x = flipCoord i x := by rw [setCoord_def, flipCoord_def]

@[simp, grind =] lemma setCoord_eq_self (i : Fin n) (x : Fin n → Bool) :
    setCoord i (x i) x = x := by rw [setCoord_def, Function.update_eq_self]

@[simp, grind =] lemma setCoord_flipCoord (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    setCoord i b (flipCoord i x) = setCoord i b x := by
  rw [← setCoord_not_self, setCoord_setCoord_same]

end SetCoord

noncomputable section

/-! ### Hypercube Density -/

section CubeDensity
variable {n : ℕ}

private lemma card_univ_boolCube (n : ℕ) :
    (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp

/-- Uniform density $\mu(A) := |A| / 2^n$ of a finite subset $A \subseteq \{0, 1\}^n$. -/
def cubeDensity (A : Finset (Fin n → Bool)) : ℝ := (A.card : ℝ) / (2 : ℝ) ^ n

lemma cubeDensity_def (A : Finset (Fin n → Bool)) :
    cubeDensity A = (A.card : ℝ) / (2 : ℝ) ^ n := rfl

@[simp] lemma cubeDensity_empty : cubeDensity (∅ : Finset (Fin n → Bool)) = 0 := by
  simp [cubeDensity_def]

@[simp] lemma cubeDensity_univ : cubeDensity (Finset.univ : Finset (Fin n → Bool)) = 1 := by
  rw [cubeDensity_def, card_univ_boolCube, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

lemma cubeDensity_nonneg (A : Finset (Fin n → Bool)) : 0 ≤ cubeDensity A :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

lemma cubeDensity_le_one (A : Finset (Fin n → Bool)) : cubeDensity A ≤ 1 := by
  rw [cubeDensity_def, div_le_one (by positivity)]
  exact_mod_cast (A.card_le_univ.trans_eq (card_univ_boolCube n))

@[simp, grind =] lemma cubeDensity_pos_iff {A : Finset (Fin n → Bool)} :
    0 < cubeDensity A ↔ A.Nonempty := by
  rw [cubeDensity_def, div_pos_iff_of_pos_right (by positivity), Nat.cast_pos, Finset.card_pos]

@[simp, grind =] lemma cubeDensity_eq_one_iff {A : Finset (Fin n → Bool)} :
    cubeDensity A = 1 ↔ A = Finset.univ := by
  rw [cubeDensity_def, div_eq_one_iff_eq (by positivity),
    show (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) by norm_cast, Nat.cast_inj,
    show 2 ^ n = Fintype.card (Fin n → Bool) by simp, Finset.card_eq_iff_eq_univ]

lemma card_eq_two_pow_mul_cubeDensity (A : Finset (Fin n → Bool)) :
    (A.card : ℝ) = (2 : ℝ) ^ n * cubeDensity A := by
  rw [cubeDensity_def, mul_div_cancel₀ _ (by positivity)]

/-- Any subset $A \subseteq \{0, 1\}^n$ with $|A| \ge 2$ forces $0 < n$. -/
theorem pos_of_two_le_card_boolCube {A : Finset (Fin n → Bool)} (hA2 : 2 ≤ A.card) : 0 < n := by
  by_contra! hn
  have hn0 : n = 0 := Nat.le_zero.mp hn
  subst hn0
  have hle : A.card ≤ 2 ^ 0 := A.card_le_univ.trans_eq (card_univ_boolCube 0)
  omega

end CubeDensity

/-! ### Uniform Subset Expectation, $L^2$ Norm, Covariance, Variance, and Constancy -/

section SubsetMoments
variable {α : Type*}

/-- Uniform expectation $\mathbb{E}_{x \in A}[f(x)] := |A|^{-1} \sum_{x \in A} f(x)$ of a function
$f : A \to \mathbb{R}$ over a finite subset $A$. -/
def subsetExpect (A : Finset α) (f : A → ℝ) : ℝ := (∑ x : A, f x) / (A.card : ℝ)

lemma subsetExpect_def (A : Finset α) (f : A → ℝ) :
    subsetExpect A f = (∑ x : A, f x) / (A.card : ℝ) := rfl

lemma subsetExpect_const {A : Finset α} (hA : A.Nonempty) (c : ℝ) :
    subsetExpect A (fun _ ↦ c) = c := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [subsetExpect_def, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    mul_div_cancel_left₀ c hpos.ne']

@[simp] lemma subsetExpect_zero (A : Finset α) : subsetExpect A (fun _ ↦ 0) = 0 := by
  simp [subsetExpect_def]

lemma subsetExpect_add (A : Finset α) (f g : A → ℝ) :
    subsetExpect A (fun x ↦ f x + g x) = subsetExpect A f + subsetExpect A g := by
  simp [subsetExpect_def, Finset.sum_add_distrib, add_div]

lemma subsetExpect_sub (A : Finset α) (f g : A → ℝ) :
    subsetExpect A (fun x ↦ f x - g x) = subsetExpect A f - subsetExpect A g := by
  simp [subsetExpect_def, Finset.sum_sub_distrib, sub_div]

@[simp] lemma subsetExpect_neg (A : Finset α) (f : A → ℝ) :
    subsetExpect A (fun x ↦ -f x) = -subsetExpect A f := by
  simp [subsetExpect_def, Finset.sum_neg_distrib, neg_div]

@[simp] lemma subsetExpect_neg_pi (A : Finset α) (f : A → ℝ) :
    subsetExpect A (-f) = -subsetExpect A f := by
  rw [show (-f : A → ℝ) = fun x ↦ -f x by ext x; simp, subsetExpect_neg]

lemma subsetExpect_smul (A : Finset α) (c : ℝ) (f : A → ℝ) :
    subsetExpect A (fun x ↦ c * f x) = c * subsetExpect A f := by
  simp [subsetExpect_def, ← Finset.mul_sum, mul_div_assoc]

lemma subsetExpect_sum {β : Type*} (A : Finset α) (s : Finset β) (f : β → A → ℝ) :
    subsetExpect A (fun x ↦ ∑ b ∈ s, f b x) = ∑ b ∈ s, subsetExpect A (f b) := by
  simp only [subsetExpect_def, div_eq_mul_inv, ← Finset.sum_mul]; rw [Finset.sum_comm]

lemma subsetExpect_nonneg {A : Finset α} {f : A → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ subsetExpect A f :=
  div_nonneg (Finset.sum_nonneg fun x _ ↦ hf x) (Nat.cast_nonneg _)

lemma subsetExpect_mono {A : Finset α} {f g : A → ℝ} (hfg : ∀ x, f x ≤ g x) :
    subsetExpect A f ≤ subsetExpect A g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ hfg x) (Nat.cast_nonneg _)

lemma subsetExpect_eq_zero_iff_of_nonneg {A : Finset α} (hA : A.Nonempty) {f : A → ℝ}
    (hf : ∀ x, 0 ≤ f x) : subsetExpect A f = 0 ↔ ∀ x, f x = 0 := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [subsetExpect_def, div_eq_zero_iff, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hf x]
  exact ⟨fun h x ↦ h.elim (fun hs ↦ hs x (Finset.mem_univ x)) (fun hc ↦ absurd hc hpos.ne'),
    fun h ↦ Or.inl fun x _ ↦ h x⟩

/-- Uniform $L^2$ norm $\|f\|_{L^2(A)} := \sqrt{\mathbb{E}_{x \in A}[f(x)^2]}$ of $f : A \to
\mathbb{R}$ over $A$. -/
def subsetL2Norm (A : Finset α) (f : A → ℝ) : ℝ :=
  Real.sqrt (subsetExpect A (fun x ↦ f x ^ 2))

lemma subsetL2Norm_def (A : Finset α) (f : A → ℝ) :
    subsetL2Norm A f = Real.sqrt (subsetExpect A (fun x ↦ f x ^ 2)) := rfl

lemma subsetL2Norm_nonneg (A : Finset α) (f : A → ℝ) : 0 ≤ subsetL2Norm A f := Real.sqrt_nonneg _

lemma subsetL2Norm_sq (A : Finset α) (f : A → ℝ) :
    subsetL2Norm A f ^ 2 = subsetExpect A (fun x ↦ f x ^ 2) :=
  Real.sq_sqrt (subsetExpect_nonneg fun _ ↦ sq_nonneg _)

@[simp] lemma subsetL2Norm_neg (A : Finset α) (f : A → ℝ) :
    subsetL2Norm A (fun x ↦ -f x) = subsetL2Norm A f := by simp [subsetL2Norm_def]

@[simp] lemma subsetL2Norm_neg_pi (A : Finset α) (f : A → ℝ) :
    subsetL2Norm A (-f) = subsetL2Norm A f := by
  rw [show (-f : A → ℝ) = fun x ↦ -f x by ext x; simp, subsetL2Norm_neg]

/-- Uniform covariance $\mathrm{Cov}_A[f, g] := \mathbb{E}_{x \in A}[(f(x) - \mathbb{E}_A[f])
(g(x) - \mathbb{E}_A[g])]$ over $A$. -/
def subsetCov (A : Finset α) (f g : A → ℝ) : ℝ :=
  subsetExpect A (fun x ↦ (f x - subsetExpect A f) * (g x - subsetExpect A g))

lemma subsetCov_def (A : Finset α) (f g : A → ℝ) :
    subsetCov A f g =
      subsetExpect A (fun x ↦ (f x - subsetExpect A f) * (g x - subsetExpect A g)) := rfl

/-- Second-moment decomposition $\mathrm{Cov}_A[f, g] = \mathbb{E}_A[fg] -
\mathbb{E}_A[f]\,\mathbb{E}_A[g]$ on a nonempty subset $A$. -/
theorem subsetCov_eq_sub {A : Finset α} (hA : A.Nonempty) (f g : A → ℝ) :
    subsetCov A f g = subsetExpect A (fun x ↦ f x * g x) - subsetExpect A f * subsetExpect A g := by
  rw [subsetCov_def, show (fun x : A ↦ (f x - subsetExpect A f) * (g x - subsetExpect A g)) =
    fun x ↦ ((f x * g x - subsetExpect A g * f x) - subsetExpect A f * g x) +
      subsetExpect A f * subsetExpect A g by funext x; ring,
    subsetExpect_add, subsetExpect_sub, subsetExpect_sub, subsetExpect_smul, subsetExpect_smul,
    subsetExpect_const hA]; ring

lemma subsetCov_comm (A : Finset α) (f g : A → ℝ) : subsetCov A f g = subsetCov A g f := by
  simp only [subsetCov_def, mul_comm]

lemma subsetCov_add_left (A : Finset α) (f₁ f₂ g : A → ℝ) :
    subsetCov A (fun x ↦ f₁ x + f₂ x) g = subsetCov A f₁ g + subsetCov A f₂ g := by
  rw [subsetCov_def, subsetExpect_add, show (fun x : A ↦
    (f₁ x + f₂ x - (subsetExpect A f₁ + subsetExpect A f₂)) * (g x - subsetExpect A g)) =
    fun x ↦ (f₁ x - subsetExpect A f₁) * (g x - subsetExpect A g) +
      (f₂ x - subsetExpect A f₂) * (g x - subsetExpect A g) by funext x; ring,
    subsetExpect_add, ← subsetCov_def, ← subsetCov_def]

lemma subsetCov_add_right (A : Finset α) (f g₁ g₂ : A → ℝ) :
    subsetCov A f (fun x ↦ g₁ x + g₂ x) = subsetCov A f g₁ + subsetCov A f g₂ := by
  rw [subsetCov_comm, subsetCov_add_left, subsetCov_comm A g₁, subsetCov_comm A g₂]

lemma subsetCov_smul_left (A : Finset α) (c : ℝ) (f g : A → ℝ) :
    subsetCov A (fun x ↦ c * f x) g = c * subsetCov A f g := by
  rw [subsetCov_def, subsetExpect_smul, show (fun x : A ↦
    (c * f x - c * subsetExpect A f) * (g x - subsetExpect A g)) =
    fun x ↦ c * ((f x - subsetExpect A f) * (g x - subsetExpect A g)) by funext x; ring,
    subsetExpect_smul, ← subsetCov_def]

lemma subsetCov_smul_right (A : Finset α) (c : ℝ) (f g : A → ℝ) :
    subsetCov A f (fun x ↦ c * g x) = c * subsetCov A f g := by
  rw [subsetCov_comm, subsetCov_smul_left, subsetCov_comm]

@[simp] lemma subsetCov_neg_left (A : Finset α) (f g : A → ℝ) :
    subsetCov A (fun x ↦ -f x) g = -subsetCov A f g := by
  simpa using subsetCov_smul_left A (-1) f g

@[simp] lemma subsetCov_neg_left_pi (A : Finset α) (f g : A → ℝ) :
    subsetCov A (-f) g = -subsetCov A f g := by
  rw [show (-f : A → ℝ) = fun x ↦ -f x by ext x; simp, subsetCov_neg_left]

@[simp] lemma subsetCov_neg_right (A : Finset α) (f g : A → ℝ) :
    subsetCov A f (fun x ↦ -g x) = -subsetCov A f g := by
  simpa using subsetCov_smul_right A (-1) f g

@[simp] lemma subsetCov_neg_right_pi (A : Finset α) (f g : A → ℝ) :
    subsetCov A f (-g) = -subsetCov A f g := by
  rw [show (-g : A → ℝ) = fun x ↦ -g x by ext x; simp, subsetCov_neg_right]

lemma subsetCov_sub_left (A : Finset α) (f₁ f₂ g : A → ℝ) :
    subsetCov A (fun x ↦ f₁ x - f₂ x) g = subsetCov A f₁ g - subsetCov A f₂ g := by
  simpa only [sub_eq_add_neg, subsetCov_neg_left] using
    subsetCov_add_left A f₁ (fun x ↦ -f₂ x) g

lemma subsetCov_sub_right (A : Finset α) (f g₁ g₂ : A → ℝ) :
    subsetCov A f (fun x ↦ g₁ x - g₂ x) = subsetCov A f g₁ - subsetCov A f g₂ := by
  simpa only [sub_eq_add_neg, subsetCov_neg_right] using
    subsetCov_add_right A f g₁ (fun x ↦ -g₂ x)

@[simp] lemma subsetCov_add_const_left (A : Finset α) (f g : A → ℝ) (c : ℝ) :
    subsetCov A (fun x ↦ f x + c) g = subsetCov A f g := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [subsetCov_def, subsetExpect_def]
  · simp only [subsetCov_def, subsetExpect_add, subsetExpect_const hA, add_sub_add_right_eq_sub]

@[simp] lemma subsetCov_add_const_right (A : Finset α) (f g : A → ℝ) (c : ℝ) :
    subsetCov A f (fun x ↦ g x + c) = subsetCov A f g := by
  rw [subsetCov_comm, subsetCov_add_const_left, subsetCov_comm]

/-- Cauchy–Schwarz inequality $|\mathrm{Cov}_A[f, g]| \le \sqrt{\mathrm{Cov}_A[f, f]}\,
\sqrt{\mathrm{Cov}_A[g, g]}$ on any finite subset $A$. -/
theorem abs_subsetCov_le (A : Finset α) (f g : A → ℝ) :
    |subsetCov A f g| ≤ Real.sqrt (subsetCov A f f) * Real.sqrt (subsetCov A g g) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [subsetCov_def, subsetExpect_def]
  · have hN : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    let f' : A → ℝ := fun x ↦ f x - subsetExpect A f
    let g' : A → ℝ := fun x ↦ g x - subsetExpect A g
    have habs : |∑ x : A, f' x * g' x| ≤
        Real.sqrt (∑ x : A, f' x ^ 2) * Real.sqrt (∑ x : A, g' x ^ 2) := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)).trans ?_
      simpa only [sq_abs] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x ↦ |f' x|) (fun x ↦ |g' x|)
    change |subsetExpect A (fun x ↦ f' x * g' x)| ≤
      Real.sqrt (subsetExpect A (fun x ↦ f' x * f' x)) *
        Real.sqrt (subsetExpect A (fun x ↦ g' x * g' x))
    simp_rw [← sq, subsetExpect_def, abs_div, abs_of_pos hN,
      Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), div_mul_div_comm,
      Real.mul_self_sqrt hN.le]
    exact div_le_div_of_nonneg_right habs hN.le

/-- Squared Cauchy–Schwarz inequality $\mathrm{Cov}_A[f, g]^2 \le \mathrm{Cov}_A[f, f]\,
\mathrm{Cov}_A[g, g]$. -/
theorem subsetCov_sq_le (A : Finset α) (f g : A → ℝ) :
    subsetCov A f g ^ 2 ≤ subsetCov A f f * subsetCov A g g := by
  have hmul := pow_le_pow_left₀ (abs_nonneg _) (abs_subsetCov_le A f g) 2
  have hff : 0 ≤ subsetCov A f f := subsetExpect_nonneg fun _ ↦ mul_self_nonneg _
  have hgg : 0 ≤ subsetCov A g g := subsetExpect_nonneg fun _ ↦ mul_self_nonneg _
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hff, Real.sq_sqrt hgg] using hmul

/-- Uniform variance $\mathrm{Var}_A[f] := \mathrm{Cov}_A[f, f]$ of $f : A \to \mathbb{R}$ over
$A$. -/
def subsetVar (A : Finset α) (f : A → ℝ) : ℝ := subsetCov A f f

lemma subsetVar_def (A : Finset α) (f : A → ℝ) : subsetVar A f = subsetCov A f f := rfl

lemma subsetVar_eq_subsetExpect_sub_sq (A : Finset α) (f : A → ℝ) :
    subsetVar A f = subsetExpect A (fun x ↦ (f x - subsetExpect A f) ^ 2) := by
  simp_rw [subsetVar_def, subsetCov_def, sq]

/-- Second-moment formula $\mathrm{Var}_A[f] = \mathbb{E}_A[f^2] - (\mathbb{E}_A[f])^2$ on a
nonempty subset $A$. -/
theorem subsetVar_eq_subsetExpect_sq_sub {A : Finset α} (hA : A.Nonempty) (f : A → ℝ) :
    subsetVar A f = subsetExpect A (fun x ↦ f x ^ 2) - subsetExpect A f ^ 2 := by
  simpa only [subsetVar_def, sq] using subsetCov_eq_sub hA f f

lemma subsetVar_nonneg (A : Finset α) (f : A → ℝ) : 0 ≤ subsetVar A f := by
  rw [subsetVar_eq_subsetExpect_sub_sq]; exact subsetExpect_nonneg fun _ ↦ sq_nonneg _

@[simp] lemma subsetVar_const (A : Finset α) (c : ℝ) : subsetVar A (fun _ ↦ c) = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [subsetVar_def, subsetCov_def, subsetExpect_def]
  · simp [subsetVar_eq_subsetExpect_sub_sq, subsetExpect_const hA]

lemma subsetVar_smul (A : Finset α) (c : ℝ) (f : A → ℝ) :
    subsetVar A (fun x ↦ c * f x) = c ^ 2 * subsetVar A f := by
  rw [subsetVar_def, subsetCov_smul_left, subsetCov_smul_right, ← subsetVar_def]; ring

@[simp] lemma subsetVar_neg (A : Finset α) (f : A → ℝ) :
    subsetVar A (fun x ↦ -f x) = subsetVar A f := by simpa using subsetVar_smul A (-1) f

@[simp] lemma subsetVar_neg_pi (A : Finset α) (f : A → ℝ) :
    subsetVar A (-f) = subsetVar A f := by
  rw [show (-f : A → ℝ) = fun x ↦ -f x by ext x; simp, subsetVar_neg]

@[simp] lemma subsetVar_add_const (A : Finset α) (f : A → ℝ) (c : ℝ) :
    subsetVar A (fun x ↦ f x + c) = subsetVar A f := by
  rw [subsetVar_def, subsetCov_add_const_left, subsetCov_add_const_right, ← subsetVar_def]

@[simp] lemma subsetVar_sub_const (A : Finset α) (f : A → ℝ) (c : ℝ) :
    subsetVar A (fun x ↦ f x - c) = subsetVar A f := by
  simpa only [sub_eq_add_neg] using subsetVar_add_const A f (-c)

lemma subsetVar_add (A : Finset α) (f g : A → ℝ) :
    subsetVar A (fun x ↦ f x + g x) = subsetVar A f + 2 * subsetCov A f g + subsetVar A g := by
  rw [subsetVar_def, subsetCov_add_left, subsetCov_add_right, subsetCov_add_right,
    subsetCov_comm A g f, ← subsetVar_def, ← subsetVar_def]; ring

lemma subsetVar_sub (A : Finset α) (f g : A → ℝ) :
    subsetVar A (fun x ↦ f x - g x) = subsetVar A f - 2 * subsetCov A f g + subsetVar A g := by
  rw [subsetVar_def, subsetCov_sub_left, subsetCov_sub_right, subsetCov_sub_right,
    subsetCov_comm A g f, ← subsetVar_def, ← subsetVar_def]; ring

/-- Exact second-moment identity $\|f - b\|_{L^2(A)}^2 = \mathrm{Var}_A[f] +
(\mathbb{E}_A[f] - b)^2$ on a nonempty subset $A$. -/
theorem subsetL2Norm_sub_const_sq_eq {A : Finset α} (hA : A.Nonempty) (f : A → ℝ) (b : ℝ) :
    subsetL2Norm A (fun x ↦ f x - b) ^ 2 = subsetVar A f + (subsetExpect A f - b) ^ 2 := by
  rw [subsetL2Norm_sq, subsetVar_eq_subsetExpect_sq_sub hA,
    show (fun x : A ↦ (f x - b) ^ 2) =
      fun x ↦ (f x ^ 2 - (2 * b) * f x) + b ^ 2 by funext x; ring,
    subsetExpect_add, subsetExpect_sub, subsetExpect_smul, subsetExpect_const hA]; ring

lemma subsetL2Norm_sub_subsetExpect_sq (A : Finset α) (f : A → ℝ) :
    subsetL2Norm A (fun x ↦ f x - subsetExpect A f) ^ 2 = subsetVar A f := by
  rw [subsetL2Norm_sq, subsetVar_eq_subsetExpect_sub_sq]

/-- Variational bound $\mathrm{Var}_A[f] \le \|f - b\|_{L^2(A)}^2$ for every $b \in \mathbb{R}$ on a
nonempty subset $A$, with equality at $b = \mathbb{E}_A[f]$. -/
theorem subsetVar_le_subsetL2Norm_sub_sq {A : Finset α} (hA : A.Nonempty) (f : A → ℝ) (b : ℝ) :
    subsetVar A f ≤ subsetL2Norm A (fun x ↦ f x - b) ^ 2 := by
  rw [subsetL2Norm_sub_const_sq_eq hA f b]; linarith [sq_nonneg (subsetExpect A f - b)]

/-- Predicate asserting that $f : \alpha \to \mathbb{R}$ is constant across its domain. -/
def IsConstOnSubset (f : α → ℝ) : Prop := ∃ c : ℝ, ∀ x : α, f x = c

lemma isConstOnSubset_def (f : α → ℝ) : IsConstOnSubset f = (∃ c : ℝ, ∀ x : α, f x = c) := rfl

@[simp, grind =] lemma isConstOnSubset_iff {f : α → ℝ} :
    IsConstOnSubset f ↔ ∃ c : ℝ, ∀ x : α, f x = c := Iff.rfl

lemma isConstOnSubset_const (c : ℝ) : IsConstOnSubset (fun _ : α ↦ c) := ⟨c, fun _ ↦ rfl⟩

lemma isConstOnSubset_neg_iff {f : α → ℝ} :
    IsConstOnSubset (fun x ↦ -f x) ↔ IsConstOnSubset f :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨-c, fun x ↦ by linarith [hc x]⟩,
    fun ⟨c, hc⟩ ↦ ⟨-c, fun x ↦ by linarith [hc x]⟩⟩

lemma isConstOnSubset_neg_pi_iff {f : α → ℝ} :
    IsConstOnSubset (-f) ↔ IsConstOnSubset f := by
  rw [show (-f : α → ℝ) = fun x ↦ -f x by ext x; simp, isConstOnSubset_neg_iff]

/-- On a nonempty subset $A$, $\mathrm{Var}_A[f] = 0$ holds if and only if $f$ is constant on
$A$. -/
theorem subsetVar_eq_zero_iff_isConstOnSubset {A : Finset α} (hA : A.Nonempty) {f : A → ℝ} :
    subsetVar A f = 0 ↔ IsConstOnSubset f := by
  constructor
  · intro h0
    rw [subsetVar_eq_subsetExpect_sub_sq,
      subsetExpect_eq_zero_iff_of_nonneg hA (fun _ ↦ sq_nonneg _)] at h0
    exact ⟨subsetExpect A f, fun x ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 x))⟩
  · rintro ⟨c, hc⟩; rw [show f = fun _ ↦ c from funext hc, subsetVar_const]

/-- On a nonempty subset $A$, $\mathrm{Var}_A[f] > 0$ holds if and only if $f$ is non-constant on
$A$. -/
theorem subsetVar_pos_iff_not_isConstOnSubset {A : Finset α} (hA : A.Nonempty) {f : A → ℝ} :
    0 < subsetVar A f ↔ ¬ IsConstOnSubset f := by
  rw [← subsetVar_eq_zero_iff_isConstOnSubset hA, (subsetVar_nonneg A f).lt_iff_ne, ne_comm]

end SubsetMoments

section ExistsMonotoneNonConst
variable {α : Type*} [PartialOrder α]

/-- Every finite subset $A$ of a partially ordered type with $|A| \ge 2$ admits a monotone
non-constant real-valued function $g : A \to \mathbb{R}$. -/
theorem exists_monotone_and_not_isConstOnSubset {A : Finset α} (hA2 : 2 ≤ A.card) :
    ∃ g : A → ℝ, Monotone g ∧ ¬ IsConstOnSubset g := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  let x : A := ⟨a, ha⟩
  let y : A := ⟨b, hb⟩
  have hxy : x ≠ y := fun h ↦ hab (congr_arg Subtype.val h)
  have hnot : ¬ (x ≤ y) ∨ ¬ (y ≤ x) := by
    by_contra! hboth; exact hxy (le_antisymm hboth.1 hboth.2)
  obtain ⟨u, v, huv⟩ : ∃ u v : A, ¬ (u ≤ v) :=
    hnot.elim (fun h ↦ ⟨x, y, h⟩) (fun h ↦ ⟨y, x, h⟩)
  let g : A → ℝ := fun z ↦ by classical exact if u ≤ z then 1 else 0
  refine ⟨g, fun z₁ z₂ hz ↦ ?_, ?_⟩
  · classical
    change (if u ≤ z₁ then (1 : ℝ) else 0) ≤ if u ≤ z₂ then 1 else 0
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (h₁.trans hz) h₂
    · norm_num
    · exact le_rfl
  · rintro ⟨c, hc⟩
    have hu : g u = c := hc u
    have hv : g v = c := hc v
    classical
    change (if u ≤ u then (1 : ℝ) else 0) = c at hu
    change (if u ≤ v then (1 : ℝ) else 0) = c at hv
    simp only [le_rfl, ↓reduceIte, huv] at hu hv; linarith

end ExistsMonotoneNonConst

/-! ### Subset-to-Hypercube Expectation Bridges -/

section SubsetCubeBridge
variable {n : ℕ}

private lemma sum_boolCube_eq_univ (F : (Fin n → Bool) → ℝ) :
    (@Finset.sum (Fin n → Bool) ℝ _ (@Finset.univ (Fin n → Bool) instFintypeBoolCube) F) =
      ∑ x ∈ (Finset.univ : Finset (Fin n → Bool)), F x := by
  congr 1; ext x; simp [@Finset.mem_univ _ instFintypeBoolCube]

private lemma cubeExpect_eq_sum_div (F : (Fin n → Bool) → ℝ) :
    cubeExpect F = (∑ x ∈ (Finset.univ : Finset (Fin n → Bool)), F x) / (2 : ℝ) ^ n := by
  rw [cubeExpect_def, sum_boolCube_eq_univ, Fintype.card_fin]

/-- Expectation of a hypercube function vanishing outside $A$ equals $\mu(A)$ times its
uniform expectation on $A$. -/
lemma cubeExpect_eq_cubeDensity_mul_subsetExpect_of_eq_zero
    (A : Finset (Fin n → Bool)) {F : (Fin n → Bool) → ℝ} (hF : ∀ x ∉ A, F x = 0) :
    cubeExpect F = cubeDensity A * subsetExpect A (fun x ↦ F x.1) := by
  rw [cubeExpect_eq_sum_div]
  have hsum : (∑ x ∈ (Finset.univ : Finset (Fin n → Bool)), F x) = ∑ x : A, F x.1 := by
    rw [Finset.sum_coe_sort A F]
    exact (Finset.sum_subset (Finset.subset_univ A) fun x _ hx ↦ hF x hx).symm
  rw [hsum]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [cubeDensity_def, subsetExpect_def]
  · have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    rw [cubeDensity_def, subsetExpect_def, div_mul_div_comm, mul_comm (A.card : ℝ),
      mul_div_mul_right _ _ hpos.ne']

/-- For a non-negative hypercube function, $\mu(A)$ times its average on $A$ is at most its
average on $\{0, 1\}^n$. -/
lemma cubeDensity_mul_subsetExpect_le_cubeExpect
    (A : Finset (Fin n → Bool)) {F : (Fin n → Bool) → ℝ} (hF : ∀ x, 0 ≤ F x) :
    cubeDensity A * subsetExpect A (fun x ↦ F x.1) ≤ cubeExpect F := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa [cubeDensity_def, subsetExpect_def] using cubeExpect_nonneg hF
  · have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    rw [cubeExpect_eq_sum_div, cubeDensity_def, subsetExpect_def, div_mul_div_comm,
      mul_comm (A.card : ℝ), mul_div_mul_right _ _ hpos.ne', Finset.sum_coe_sort A F]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ ↦ hF x)
      (by positivity)

end SubsetCubeBridge

/-! ### Censored Energy, Spectral Gap, Monotonicity Distance, Upward Energy, and FKG Ratio -/

section CoreFunctionals
variable {n : ℕ}

/-- Censored Dirichlet energy
$\mathcal{E}_A(f) := \frac{1}{4}\,\mathbb{E}_{x \in A}\!\left[\sum_{i=1}^n
(f(x) - f(x^{\oplus i}))^2\,\mathbf{1}_{x^{\oplus i} \in A}\right]$ of $f : A \to \mathbb{R}$. -/
def censoredEnergy (A : Finset (Fin n → Bool)) (f : A → ℝ) : ℝ :=
  (1 / 4 : ℝ) * subsetExpect A (fun x ↦
    ∑ i : Fin n, if h : flipCoord i x.1 ∈ A then (f x - f ⟨flipCoord i x.1, h⟩) ^ 2 else 0)

lemma censoredEnergy_def (A : Finset (Fin n → Bool)) (f : A → ℝ) :
    censoredEnergy A f = (1 / 4 : ℝ) * subsetExpect A (fun x ↦
      ∑ i : Fin n, if h : flipCoord i x.1 ∈ A then (f x - f ⟨flipCoord i x.1, h⟩) ^ 2 else 0) :=
  rfl

lemma censoredEnergy_nonneg (A : Finset (Fin n → Bool)) (f : A → ℝ) :
    0 ≤ censoredEnergy A f :=
  mul_nonneg (by norm_num) (subsetExpect_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

@[simp] lemma censoredEnergy_const (A : Finset (Fin n → Bool)) (c : ℝ) :
    censoredEnergy A (fun _ ↦ c) = 0 := by simp [censoredEnergy_def, subsetExpect_def]

lemma censoredEnergy_smul (A : Finset (Fin n → Bool)) (c : ℝ) (f : A → ℝ) :
    censoredEnergy A (fun x ↦ c * f x) = c ^ 2 * censoredEnergy A f := by
  rw [censoredEnergy_def, censoredEnergy_def]
  have hterm : (fun x : A ↦ ∑ i : Fin n,
      if h : flipCoord i x.1 ∈ A then (c * f x - c * f ⟨flipCoord i x.1, h⟩) ^ 2 else 0) =
      fun x ↦ c ^ 2 * ∑ i : Fin n,
        if h : flipCoord i x.1 ∈ A then (f x - f ⟨flipCoord i x.1, h⟩) ^ 2 else 0 := by
    funext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
  rw [hterm, subsetExpect_smul]; ring

@[simp] lemma censoredEnergy_neg_fun (A : Finset (Fin n → Bool)) (f : A → ℝ) :
    censoredEnergy A (fun x ↦ -f x) = censoredEnergy A f := by
  simpa using censoredEnergy_smul A (-1) f

@[simp] lemma censoredEnergy_neg (A : Finset (Fin n → Bool)) (f : A → ℝ) :
    censoredEnergy A (-f) = censoredEnergy A f := by
  rw [show (-f : A → ℝ) = fun x ↦ -f x by ext x; simp, censoredEnergy_neg_fun]

@[simp] lemma censoredEnergy_add_const (A : Finset (Fin n → Bool)) (f : A → ℝ) (c : ℝ) :
    censoredEnergy A (fun x ↦ f x + c) = censoredEnergy A f := by
  simp only [censoredEnergy_def, add_sub_add_right_eq_sub]

/-- Spectral gap $\gamma(H_A) := \frac{1}{n}\,\inf_{f \notin \mathrm{const}_A}
\frac{\mathcal{E}_A(f)}{\mathrm{Var}_A[f]}$ of the hypercube random walk censored to $A$. -/
noncomputable def censoredSpectralGap (A : Finset (Fin n → Bool)) : ℝ :=
  (1 / (n : ℝ)) * sInf ((fun f : A → ℝ ↦ censoredEnergy A f / subsetVar A f) ''
    {f : A → ℝ | ¬ IsConstOnSubset f})

lemma censoredSpectralGap_def (A : Finset (Fin n → Bool)) :
    censoredSpectralGap A = (1 / (n : ℝ)) *
      sInf ((fun f : A → ℝ ↦ censoredEnergy A f / subsetVar A f) ''
        {f : A → ℝ | ¬ IsConstOnSubset f}) := rfl

lemma censoredSpectralGap_nonneg (A : Finset (Fin n → Bool)) :
    0 ≤ censoredSpectralGap A := by
  rw [censoredSpectralGap_def]
  refine mul_nonneg (by positivity) (Real.sInf_nonneg ?_)
  rintro _ ⟨f, _, rfl⟩; exact div_nonneg (censoredEnergy_nonneg A f) (subsetVar_nonneg A f)

/-- Upper bound on `censoredSpectralGap` from any non-constant test function
$f : A \to \mathbb{R}$. -/
theorem censoredSpectralGap_le_of_not_isConstOnSubset {A : Finset (Fin n → Bool)} {f : A → ℝ}
    (hf : ¬ IsConstOnSubset f) :
    censoredSpectralGap A ≤ (1 / (n : ℝ)) * (censoredEnergy A f / subsetVar A f) := by
  rw [censoredSpectralGap_def]
  have hbdd : BddBelow ((fun g : A → ℝ ↦ censoredEnergy A g / subsetVar A g) ''
      {g : A → ℝ | ¬ IsConstOnSubset g}) :=
    ⟨0, by
      rintro _ ⟨g, _, rfl⟩
      exact div_nonneg (censoredEnergy_nonneg A g) (subsetVar_nonneg A g)⟩
  exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨f, hf, rfl⟩) (by positivity)

/-- Variational characterization of lower bounds $\gamma \le \gamma(H_A)$ on a subset $A \subseteq
\{0, 1\}^n$ with $|A| \ge 2$. -/
theorem le_censoredSpectralGap_iff {A : Finset (Fin n → Bool)} {γ : ℝ} (hA2 : 2 ≤ A.card) :
    γ ≤ censoredSpectralGap A ↔
      ∀ f : A → ℝ, γ * (n : ℝ) * subsetVar A f ≤ censoredEnergy A f := by
  have hn : 0 < n := pos_of_two_le_card_boolCube hA2
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g₀, _, hg₀⟩ := exists_monotone_and_not_isConstOnSubset hA2
  let S : Set ℝ := (fun f : A → ℝ ↦ censoredEnergy A f / subsetVar A f) ''
    {f : A → ℝ | ¬ IsConstOnSubset f}
  have hne : S.Nonempty := ⟨_, g₀, hg₀, rfl⟩
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨g, _, rfl⟩
    exact div_nonneg (censoredEnergy_nonneg A g) (subsetVar_nonneg A g)⟩
  rw [censoredSpectralGap_def, one_div_mul_eq_div, le_div_iff₀ hnR, le_csInf_iff hbdd hne]
  constructor
  · intro h f
    by_cases hf : IsConstOnSubset f
    · rcases hf with ⟨c, hc⟩
      rw [show f = fun _ ↦ c from funext hc, subsetVar_const, censoredEnergy_const, mul_zero]
    · exact (le_div_iff₀ ((subsetVar_pos_iff_not_isConstOnSubset hA).mpr hf)).mp (h _ ⟨f, hf, rfl⟩)
  · rintro h _ ⟨f, hf, rfl⟩
    exact (le_div_iff₀ ((subsetVar_pos_iff_not_isConstOnSubset hA).mpr hf)).mpr (h f)

/-- $L^2$ distance to monotonicity $\mathrm{dist}_2^{\mathrm{mono}}(f) := \inf_{g \in \mathrm{mono}}
\sqrt{\mathbb{E}_{x \in \{0, 1\}^n}[(f(x) - g(x))^2]}$ of $f : \{0, 1\}^n \to \mathbb{R}$. -/
noncomputable def distToMono (f : (Fin n → Bool) → ℝ) : ℝ :=
  sInf ((fun g : (Fin n → Bool) → ℝ ↦ Real.sqrt (cubeExpect (fun x ↦ (f x - g x) ^ 2))) ''
    {g | Monotone g})

lemma distToMono_def (f : (Fin n → Bool) → ℝ) :
    distToMono f =
      sInf ((fun g : (Fin n → Bool) → ℝ ↦ Real.sqrt (cubeExpect (fun x ↦ (f x - g x) ^ 2))) ''
        {g | Monotone g}) := rfl

lemma distToMono_nonneg (f : (Fin n → Bool) → ℝ) : 0 ≤ distToMono f := by
  rw [distToMono_def]; refine Real.sInf_nonneg ?_; rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _

/-- Every monotone function $g : \{0, 1\}^n \to \mathbb{R}$ upper-bounds
`distToMono` by its $L^2$ distance to $f$. -/
theorem distToMono_le_of_monotone (f : (Fin n → Bool) → ℝ) {g : (Fin n → Bool) → ℝ}
    (hg : Monotone g) :
    distToMono f ≤ Real.sqrt (cubeExpect (fun x ↦ (f x - g x) ^ 2)) := by
  rw [distToMono_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩ ⟨g, hg, rfl⟩

lemma distToMono_eq_zero_of_monotone {f : (Fin n → Bool) → ℝ} (hf : Monotone f) :
    distToMono f = 0 :=
  le_antisymm (by simpa using distToMono_le_of_monotone f hf) (distToMono_nonneg f)

/-- Attainment of `distToMono`: for every $f : \{0, 1\}^n \to \mathbb{R}$, there
exists a monotone function $g : \{0, 1\}^n \to \mathbb{R}$ achieving
$\sqrt{\mathbb{E}[(f - g)^2]} = \mathrm{dist}_2^{\mathrm{mono}}(f)$. -/
theorem exists_monotone_eq_distToMono (f : (Fin n → Bool) → ℝ) :
    ∃ g : (Fin n → Bool) → ℝ, Monotone g ∧
      Real.sqrt (cubeExpect (fun x ↦ (f x - g x) ^ 2)) = distToMono f := by
  let x₀ : Fin n → Bool := fun _ ↦ false
  let M : ℝ := (Finset.univ : Finset (Fin n → Bool)).sup' ⟨x₀, Finset.mem_univ x₀⟩
    (fun x ↦ |f x|)
  have hM_abs : ∀ x, |f x| ≤ M := fun x ↦
    Finset.le_sup' (fun y ↦ |f y|) (Finset.mem_univ x)
  have hM_nonneg : 0 ≤ M := (abs_nonneg (f x₀)).trans (hM_abs x₀)
  let K : Set ((Fin n → Bool) → ℝ) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc (-M) M) ∩ {g | Monotone g}
  have hclosed_mono : IsClosed {g : (Fin n → Bool) → ℝ | Monotone g} := by
    have heq : {g : (Fin n → Bool) → ℝ | Monotone g} =
        ⋂ (x : Fin n → Bool) (y : Fin n → Bool) (_ : x ≤ y), {g | g x ≤ g y} := by
      ext g; simp [Monotone]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply x) (continuous_apply y)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right hclosed_mono
  have hK_nonempty : K.Nonempty :=
    ⟨fun _ ↦ 0, fun _ _ ↦ ⟨by linarith, hM_nonneg⟩, monotone_const⟩
  let Φ : ((Fin n → Bool) → ℝ) → ℝ :=
    fun g ↦ Real.sqrt (cubeExpect (fun x ↦ (f x - g x) ^ 2))
  have hΦ_cont : Continuous Φ := by
    have hsum_cont : ∀ s : Finset (Fin n → Bool),
        Continuous (fun g : (Fin n → Bool) → ℝ ↦ ∑ x ∈ s, (f x - g x) ^ 2) := fun s ↦ by
      classical
      refine Finset.induction_on s continuous_const fun x t hxt ih ↦ ?_
      simp_rw [Finset.sum_insert hxt]
      exact ((continuous_const.sub (continuous_apply x)).pow 2).add ih
    refine Real.continuous_sqrt.comp ?_
    simp_rw [cubeExpect_eq_sum_div]
    exact (hsum_cont Finset.univ).div_const _
  obtain ⟨g₀, hg₀K, hg₀_min⟩ := hK_compact.exists_isMinOn hK_nonempty hΦ_cont.continuousOn
  refine ⟨g₀, hg₀K.2, le_antisymm ?_ (distToMono_le_of_monotone f hg₀K.2)⟩
  rw [distToMono_def]
  refine le_csInf ⟨Φ (fun _ ↦ 0), (fun _ ↦ 0), monotone_const, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  let g' : (Fin n → Bool) → ℝ := fun x ↦ max (-M) (min M (g x))
  have hg'K : g' ∈ K :=
    ⟨fun x _ ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
      fun x y hxy ↦ max_le_max_left (-M) (min_le_min_left M (hg hxy))⟩
  have hclamp : ∀ x, (f x - g' x) ^ 2 ≤ (f x - g x) ^ 2 := fun x ↦ by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hM_abs x)
    dsimp [g']
    rcases le_total M (g x) with hMg | hgM
    · rw [min_eq_left hMg, max_eq_right (by linarith : -M ≤ M)]
      have hdiff : (f x - g x) ^ 2 - (f x - M) ^ 2 =
          (g x - M) * ((g x - f x) + (M - f x)) := by ring
      linarith [mul_nonneg (sub_nonneg.mpr hMg) (by linarith : 0 ≤ (g x - f x) + (M - f x))]
    · rw [min_eq_right hgM]
      rcases le_total (-M) (g x) with hnegM | hgnegM
      · rw [max_eq_right hnegM]
      · rw [max_eq_left hgnegM]
        have hdiff : (f x - g x) ^ 2 - (f x - (-M)) ^ 2 =
            (-M - g x) * ((f x - g x) + (f x + M)) := by ring
        linarith [mul_nonneg (sub_nonneg.mpr hgnegM) (by linarith : 0 ≤ (f x - g x) + (f x + M))]
  exact (hg₀_min hg'K).trans (Real.sqrt_le_sqrt (cubeExpect_mono hclamp))

/-- Upward boundary energy
$\mathcal{E}^-(f) := \frac{1}{4}\,\mathbb{E}_{x \in \{0, 1\}^n}\!\left[\sum_{i=1}^n
\min\{0, f(x^{i \to 1}) - f(x^{i \to 0})\}^2\right]$ of $f : \{0, 1\}^n \to \mathbb{R}$. -/
def upwardEnergy (f : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / 4 : ℝ) * cubeExpect (fun x ↦
    ∑ i : Fin n, min 0 (f (setCoord i true x) - f (setCoord i false x)) ^ 2)

lemma upwardEnergy_def (f : (Fin n → Bool) → ℝ) :
    upwardEnergy f = (1 / 4 : ℝ) * cubeExpect (fun x ↦
      ∑ i : Fin n, min 0 (f (setCoord i true x) - f (setCoord i false x)) ^ 2) := rfl

lemma upwardEnergy_nonneg (f : (Fin n → Bool) → ℝ) : 0 ≤ upwardEnergy f :=
  mul_nonneg (by norm_num) (cubeExpect_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma upwardEnergy_eq_zero_of_monotone {f : (Fin n → Bool) → ℝ} (hf : Monotone f) :
    upwardEnergy f = 0 := by
  rw [upwardEnergy_def]
  have hzero : (fun x : Fin n → Bool ↦ ∑ i : Fin n,
      min 0 (f (setCoord i true x) - f (setCoord i false x)) ^ 2) = 0 := by
    ext x; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [min_eq_left (sub_nonneg.mpr (hf (setCoord_false_le_setCoord_true i x))), sq, zero_mul]
  rw [hzero, cubeExpect_zero, mul_zero]

end CoreFunctionals

/-! ### Correlation Ratio and Approximate FKG Ratio -/

section SubsetCorr
variable {α : Type*}

/-- Correlation ratio $\rho(g, h) := \mathrm{Cov}_A[g, h] / \sqrt{\mathrm{Var}_A[g]\,
\mathrm{Var}_A[h]}$ of $g, h : A \to \mathbb{R}$ over a finite subset $A$. -/
noncomputable def subsetCorr (A : Finset α) (g h : A → ℝ) : ℝ :=
  subsetCov A g h / Real.sqrt (subsetVar A g * subsetVar A h)

lemma subsetCorr_def (A : Finset α) (g h : A → ℝ) :
    subsetCorr A g h = subsetCov A g h / Real.sqrt (subsetVar A g * subsetVar A h) := rfl

lemma subsetCorr_comm (A : Finset α) (g h : A → ℝ) :
    subsetCorr A g h = subsetCorr A h g := by
  rw [subsetCorr_def, subsetCorr_def, subsetCov_comm, mul_comm (subsetVar A g)]

/-- Cauchy–Schwarz bound $|\rho(g, h)| \le 1$ for `subsetCorr`. -/
theorem abs_subsetCorr_le_one (A : Finset α) (g h : A → ℝ) :
    |subsetCorr A g h| ≤ 1 := by
  rw [subsetCorr_def]
  rcases eq_or_lt_of_le (mul_nonneg (subsetVar_nonneg A g) (subsetVar_nonneg A h)) with h0 | hpos
  · rw [← h0, Real.sqrt_zero, div_zero, abs_zero]; norm_num
  · have hsqrt : 0 < Real.sqrt (subsetVar A g * subsetVar A h) := Real.sqrt_pos.mpr hpos
    rw [abs_div, abs_of_pos hsqrt, div_le_one hsqrt, Real.sqrt_mul (subsetVar_nonneg A g)]
    exact abs_subsetCov_le A g h

@[simp] lemma subsetCorr_neg_left (A : Finset α) (g h : A → ℝ) :
    subsetCorr A (fun x ↦ -g x) h = -subsetCorr A g h := by
  rw [subsetCorr_def, subsetCorr_def, subsetCov_neg_left, subsetVar_neg, neg_div]

@[simp] lemma subsetCorr_neg_left_pi (A : Finset α) (g h : A → ℝ) :
    subsetCorr A (-g) h = -subsetCorr A g h := by
  rw [show (-g : A → ℝ) = fun x ↦ -g x by ext x; simp, subsetCorr_neg_left]

@[simp] lemma subsetCorr_neg_right (A : Finset α) (g h : A → ℝ) :
    subsetCorr A g (fun x ↦ -h x) = -subsetCorr A g h := by
  rw [subsetCorr_def, subsetCorr_def, subsetCov_neg_right, subsetVar_neg, neg_div]

@[simp] lemma subsetCorr_neg_right_pi (A : Finset α) (g h : A → ℝ) :
    subsetCorr A g (-h) = -subsetCorr A g h := by
  rw [show (-h : A → ℝ) = fun x ↦ -h x by ext x; simp, subsetCorr_neg_right]

end SubsetCorr

section ApproxFKGRatio
variable {n : ℕ}

/-- Approximate FKG ratio
$\delta(A) := \min\left\{0, \inf_{f, g \in \mathrm{mono}_A \setminus \mathrm{const}_A}
\rho(f, g)\right\}$ of a finite subset $A \subseteq \{0, 1\}^n$. -/
noncomputable def approxFKGRatio (A : Finset (Fin n → Bool)) : ℝ :=
  min 0 (sInf ((fun p : (A → ℝ) × (A → ℝ) ↦ subsetCorr A p.1 p.2) ''
    {p | Monotone p.1 ∧ ¬ IsConstOnSubset p.1 ∧ Monotone p.2 ∧ ¬ IsConstOnSubset p.2}))

lemma approxFKGRatio_def (A : Finset (Fin n → Bool)) :
    approxFKGRatio A = min 0 (sInf ((fun p : (A → ℝ) × (A → ℝ) ↦ subsetCorr A p.1 p.2) ''
      {p | Monotone p.1 ∧ ¬ IsConstOnSubset p.1 ∧ Monotone p.2 ∧ ¬ IsConstOnSubset p.2})) := rfl

lemma approxFKGRatio_le_zero (A : Finset (Fin n → Bool)) : approxFKGRatio A ≤ 0 := min_le_left _ _

/-- For every subset $A \subseteq \{0, 1\}^n$ with $|A| \ge 2$, the approximate FKG ratio satisfies
$-1 \le \delta(A)$. -/
theorem neg_one_le_approxFKGRatio {A : Finset (Fin n → Bool)} (hA2 : 2 ≤ A.card) :
    -1 ≤ approxFKGRatio A := by
  obtain ⟨g₀, hg₀_mono, hg₀_nc⟩ := exists_monotone_and_not_isConstOnSubset hA2
  rw [approxFKGRatio_def, le_min_iff]
  refine ⟨by norm_num, le_csInf ⟨_, (g₀, g₀), ⟨hg₀_mono, hg₀_nc, hg₀_mono, hg₀_nc⟩, rfl⟩ ?_⟩
  rintro _ ⟨p, _, rfl⟩
  exact (abs_le.mp (abs_subsetCorr_le_one A p.1 p.2)).1

/-- Upper bound $\delta(A) \le \min\{0, \rho(f, g)\}$ for any pair of non-constant monotone
functions $f, g : A \to \mathbb{R}$. -/
theorem approxFKGRatio_le_min_subsetCorr {A : Finset (Fin n → Bool)} {f g : A → ℝ}
    (hf : Monotone f) (hf_nc : ¬ IsConstOnSubset f)
    (hg : Monotone g) (hg_nc : ¬ IsConstOnSubset g) :
    approxFKGRatio A ≤ min 0 (subsetCorr A f g) := by
  rw [approxFKGRatio_def]
  refine min_le_min_left 0 (csInf_le ?_ ⟨(f, g), ⟨hf, hf_nc, hg, hg_nc⟩, rfl⟩)
  exact ⟨-1, by rintro _ ⟨p, _, rfl⟩; exact (abs_le.mp (abs_subsetCorr_le_one A p.1 p.2)).1⟩

/-- Upper bound $\delta(A) \le \rho(f, g)$ for any pair of non-constant monotone functions
$f, g : A \to \mathbb{R}$. -/
theorem approxFKGRatio_le_subsetCorr {A : Finset (Fin n → Bool)} {f g : A → ℝ}
    (hf : Monotone f) (hf_nc : ¬ IsConstOnSubset f)
    (hg : Monotone g) (hg_nc : ¬ IsConstOnSubset g) :
    approxFKGRatio A ≤ subsetCorr A f g :=
  (approxFKGRatio_le_min_subsetCorr hf hf_nc hg hg_nc).trans (min_le_right _ _)

/-- Characterization of non-positive lower bounds $c \le \delta(A)$ on any subset
$A \subseteq \{0, 1\}^n$ with $|A| \ge 2$. -/
theorem le_approxFKGRatio_iff {A : Finset (Fin n → Bool)} {c : ℝ}
    (hA2 : 2 ≤ A.card) (hc : c ≤ 0) :
    c ≤ approxFKGRatio A ↔
      ∀ f g : A → ℝ, Monotone f → ¬ IsConstOnSubset f →
        Monotone g → ¬ IsConstOnSubset g → c ≤ subsetCorr A f g := by
  obtain ⟨g₀, hg₀_mono, hg₀_nc⟩ := exists_monotone_and_not_isConstOnSubset hA2
  have hbdd : BddBelow ((fun p : (A → ℝ) × (A → ℝ) ↦ subsetCorr A p.1 p.2) ''
      {p | Monotone p.1 ∧ ¬ IsConstOnSubset p.1 ∧ Monotone p.2 ∧ ¬ IsConstOnSubset p.2}) :=
    ⟨-1, by rintro _ ⟨p, _, rfl⟩; exact (abs_le.mp (abs_subsetCorr_le_one A p.1 p.2)).1⟩
  have hne : ((fun p : (A → ℝ) × (A → ℝ) ↦ subsetCorr A p.1 p.2) ''
      {p | Monotone p.1 ∧ ¬ IsConstOnSubset p.1 ∧ Monotone p.2 ∧ ¬ IsConstOnSubset p.2}).Nonempty :=
    ⟨_, (g₀, g₀), ⟨hg₀_mono, hg₀_nc, hg₀_mono, hg₀_nc⟩, rfl⟩
  rw [approxFKGRatio_def, le_min_iff, and_iff_right hc, le_csInf_iff hbdd hne]
  exact ⟨fun h f g hf hf_nc hg hg_nc ↦ h _ ⟨(f, g), ⟨hf, hf_nc, hg, hg_nc⟩, rfl⟩,
    by rintro h _ ⟨⟨f, g⟩, ⟨hf, hf_nc, hg, hg_nc⟩, rfl⟩; exact h f g hf hf_nc hg hg_nc⟩

end ApproxFKGRatio

end

/-! ### Uniform Hilbert Space $L^2(V)$ -/

/-- Space $L^2(V)$ of real-valued functions on $V$, equipped (for finite nonempty $V$) with the
uniform inner product $\langle f, g \rangle = \frac{1}{|V|} \sum_{x \in V} f(x) g(x)$. -/
structure UniformL2 (V : Type*) where
  /-- Construct an element of `UniformL2 V` from its underlying function `V → ℝ`. -/
  ofFn ::
  /-- Underlying function `V → ℝ` of an element of `UniformL2 V`. -/
  toFn : V → ℝ

namespace UniformL2
section Algebraic
variable {V : Type*}

/-- Coercion of an element of `UniformL2 V` to a function `V → ℝ`. -/
instance instFunLike : FunLike (UniformL2 V) V ℝ where
  coe f := f.toFn
  coe_injective f g h := by cases f; cases g; congr

/-- Two elements of `UniformL2 V` are equal if they agree at every vertex. -/
@[ext] theorem ext {f g : UniformL2 V} (h : ∀ x : V, f x = g x) : f = g := DFunLike.ext f g h
@[simp] theorem toFn_eq_coe (f : UniformL2 V) : f.toFn = ⇑f := rfl
@[simp] theorem ofFn_apply (f : V → ℝ) (x : V) : (ofFn f) x = f x := rfl

/-- Pointwise zero vector in `UniformL2 V`. -/
instance instZero : Zero (UniformL2 V) := ⟨⟨0⟩⟩
/-- Pointwise addition in `UniformL2 V`. -/
instance instAdd : Add (UniformL2 V) := ⟨fun f g ↦ ⟨f.toFn + g.toFn⟩⟩
/-- Pointwise negation in `UniformL2 V`. -/
instance instNeg : Neg (UniformL2 V) := ⟨fun f ↦ ⟨-f.toFn⟩⟩
/-- Pointwise subtraction in `UniformL2 V`. -/
instance instSub : Sub (UniformL2 V) := ⟨fun f g ↦ ⟨f.toFn - g.toFn⟩⟩
/-- Pointwise scalar multiplication by a real number in `UniformL2 V`. -/
instance instSMulReal : SMul ℝ (UniformL2 V) := ⟨fun c f ↦ ⟨c • f.toFn⟩⟩
/-- Pointwise scalar multiplication by a natural number in `UniformL2 V`. -/
instance instSMulNat : SMul ℕ (UniformL2 V) := ⟨fun n f ↦ ⟨n • f.toFn⟩⟩
/-- Pointwise scalar multiplication by an integer in `UniformL2 V`. -/
instance instSMulInt : SMul ℤ (UniformL2 V) := ⟨fun n f ↦ ⟨n • f.toFn⟩⟩

@[simp, grind =] theorem zero_apply (x : V) : (0 : UniformL2 V) x = 0 := rfl
@[simp, grind =] theorem add_apply (f g : UniformL2 V) (x : V) : (f + g) x = f x + g x := rfl
@[simp, grind =] theorem neg_apply (f : UniformL2 V) (x : V) : (-f) x = -f x := rfl
@[simp, grind =] theorem sub_apply (f g : UniformL2 V) (x : V) : (f - g) x = f x - g x := rfl
@[simp, grind =] theorem smul_apply (c : ℝ) (f : UniformL2 V) (x : V) : (c • f) x = c * f x := rfl

/-- Pointwise additive commutative group structure on `UniformL2 V`. -/
instance instAddCommGroup : AddCommGroup (UniformL2 V) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real vector space structure on `UniformL2 V`. -/
instance instModuleReal : Module ℝ (UniformL2 V) :=
  DFunLike.coe_injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp, grind =] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → UniformL2 V) (x : V) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]
end Algebraic

section Hilbert

/-- Core uniform expectation inner product structure on `UniformL2 V`. -/
@[instance_reducible]
noncomputable def innerCore (V : Type*) [Fintype V] [Nonempty V] :
    InnerProductSpace.Core ℝ (UniformL2 V) where
  inner f g := (∑ x : V, f x * g x) / (Fintype.card V : ℝ)
  conj_inner_symm f g := by
    simp only [RCLike.conj_to_real]
    exact congrArg (· / _) (Finset.sum_congr rfl fun x _ ↦ mul_comm (g x) (f x))
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real]
    exact div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (f x)) (Nat.cast_nonneg _)
  add_left f g h := by
    rw [← add_div, ← Finset.sum_add_distrib]
    exact congrArg (· / _) (Finset.sum_congr rfl fun x _ ↦ add_mul (f x) (g x) (h x))
  smul_left f g r := by
    simp only [RCLike.conj_to_real, smul_apply]; rw [mul_div_assoc', Finset.mul_sum]
    exact congrArg (· / _) (Finset.sum_congr rfl fun x _ ↦ mul_assoc r (f x) (g x))
  definite f hf := by
    have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : ∑ x : V, f x * f x = 0 := (div_eq_zero_iff.mp hf).resolve_right hcard.ne'
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_self_nonneg (f x)).mp hsum
    ext x; exact mul_self_eq_zero.mp (hall x (Finset.mem_univ x))

/-- Normed additive commutative group structure on `UniformL2 V`. -/
noncomputable instance instNormedAddCommGroup {V : Type*} [Fintype V] [Nonempty V] :
    NormedAddCommGroup (UniformL2 V) := (innerCore V).toNormedAddCommGroup

/-- Uniform expectation real inner product space structure on `UniformL2 V`. -/
noncomputable instance instInnerProductSpace {V : Type*} [Fintype V] [Nonempty V] :
    InnerProductSpace ℝ (UniformL2 V) := InnerProductSpace.ofCore (innerCore V).toCore

/-- Linear isometry equivalence between `UniformL2 V` and `EuclideanSpace ℝ V` via $|V|^{-1/2}$. -/
noncomputable def toEuclidean (V : Type*) [Fintype V] [Nonempty V] :
    UniformL2 V ≃ₗᵢ[ℝ] EuclideanSpace ℝ V where
  toFun f := WithLp.toLp 2 fun x ↦ f x / Real.sqrt (Fintype.card V)
  invFun g := ⟨fun x ↦ Real.sqrt (Fintype.card V) * g x⟩
  map_add' f g := by ext x; simp [add_div]
  map_smul' c f := by ext x; simp [mul_div_assoc]
  left_inv f := by
    have hs : Real.sqrt (Fintype.card V) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    ext x; simp [mul_div_cancel₀ _ hs]
  right_inv g := by
    have hs : Real.sqrt (Fintype.card V) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    ext x; simp [mul_div_cancel_left₀ _ hs]
  norm_map' f := by
    have hnn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      ← real_inner_self_eq_norm_sq, show ⟪f, f⟫_ℝ = (∑ x : V, f x * f x) / (Fintype.card V : ℝ)
        from rfl, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_div, Real.norm_eq_abs]
    rw [div_pow, sq_abs, sq_abs, Real.sq_sqrt hnn, sq]

/-- Finite-dimensionality of `UniformL2 V` over `ℝ` when `V` is finite. -/
instance instFiniteDimensional {V : Type*} [Finite V] : FiniteDimensional ℝ (UniformL2 V) := by
  cases nonempty_fintype V
  by_cases hne : Nonempty V
  · exact Module.Finite.equiv (toEuclidean V).symm.toLinearEquiv
  · have : Subsingleton (UniformL2 V) := ⟨fun f g ↦ ext fun x ↦ False.elim (hne ⟨x⟩)⟩
    infer_instance

section FintypeNonempty
variable {V : Type*} [Fintype V] [Nonempty V]

/-- The inner product on `UniformL2 V` is the average of pointwise products over `V`. -/
theorem inner_apply (f g : UniformL2 V) :
    ⟪f, g⟫_ℝ = (∑ x : V, f x * g x) / (Fintype.card V : ℝ) := rfl

/-- The squared norm on `UniformL2 V` is the average of squared values over `V`. -/
theorem norm_sq_eq (f : UniformL2 V) :
    ‖f‖ ^ 2 = (∑ x : V, f x ^ 2) / (Fintype.card V : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_apply]
  exact congrArg (· / _) (Finset.sum_congr rfl fun x _ ↦ (sq (f x)).symm)

@[simp, grind =] theorem toEuclidean_apply (f : UniformL2 V) (x : V) :
    toEuclidean V f x = f x / Real.sqrt (Fintype.card V) := rfl
@[simp, grind =] theorem toEuclidean_symm_apply (g : EuclideanSpace ℝ V) (x : V) :
    (toEuclidean V).symm g x = Real.sqrt (Fintype.card V) * g x := rfl

/-- Proper metric space structure on `UniformL2 V` transferred from `EuclideanSpace ℝ V`. -/
instance instProperSpace : ProperSpace (UniformL2 V) :=
  (toEuclidean V).symm.isometry.antilipschitzWith.properSpace
    (toEuclidean V).symm.continuous (toEuclidean V).symm.surjective
/-- Completeness of `UniformL2 V` transferred from `EuclideanSpace ℝ V`. -/
instance instCompleteSpace : CompleteSpace (UniformL2 V) :=
  (toEuclidean V).toIsometryEquiv.completeSpace
end FintypeNonempty
end Hilbert
end UniformL2

/-! ### Standard Vertex Basis of `UniformL2 V` -/

/-- Indicator basis vector $e_u \in L^2(V)$ taking value $1$ at $u$ and $0$ elsewhere. -/
noncomputable def uniformBasis {V : Type*} (u : V) : UniformL2 V :=
  ⟨fun v ↦ by classical exact if u = v then 1 else 0⟩
theorem uniformBasis_def {V : Type*} (u : V) :
    uniformBasis u = ⟨fun v ↦ by classical exact if u = v then 1 else 0⟩ := rfl
@[simp] theorem uniformBasis_same {V : Type*} (u : V) : uniformBasis u u = 1 := by
  simp [uniformBasis]
theorem uniformBasis_of_ne {V : Type*} {u v : V} (h : u ≠ v) : uniformBasis u v = 0 := by
  simp [uniformBasis, h]

/-- Coordinate expansion $f = \sum_{u \in V} f(u) e_u$ in `UniformL2 V`. -/
theorem eq_sum_uniformBasis {V : Type*} [Fintype V] (f : UniformL2 V) :
    f = ∑ u : V, f u • uniformBasis u := by
  classical ext v; rw [UniformL2.sum_apply]; simp [uniformBasis]


end Papers.arxiv_2505_02685
