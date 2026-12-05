module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Chapovskyi, A. Petravchuk, "Module
   structure of the Lie algebra $W_n(K)$ over $sl_n(K)$", arXiv:2505.21709,
   https://arxiv.org/abs/2505.21709. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Basic Definitions, Grading, and Divergence Identities for $W_n(\mathbb{K})$

This module defines the Lie algebra $W_n(\mathbb{K}) = \mathrm{Der}_{\mathbb{K}}(\mathbb{K}[x_1,
\dots, x_n])$ of polynomial derivations, the Euler derivation $E_n$, the divergence operator
$\mathrm{div}$, the standard $\mathbb{Z}$-grading $W_n = \bigoplus_{j \ge -1} W_n^{[j]}$, the
linear subalgebra $W_n^{[0]} \simeq \mathfrak{gl}_n(\mathbb{K})$, its divergence-free subalgebra
$M_0 \simeq \mathfrak{sl}_n(\mathbb{K})$, the submodules $M_m$ and $N_m$ of $W_n^{[m]}$, the
affine subalgebra $W_n^{[-1]} \oplus W_n^{[0]}$, the constant-divergence subalgebra $W_c$, and the
Lie-bracket submodule $[S, T]$. It proves the divergence and Euler derivation identities
corresponding to Lemmas 1 and 2 of the paper.

## Main declarations

- `Papers.arxiv_2505_21709.Wn`: the Lie algebra `Derivation K (MvPolynomial (Fin n) K) ...`.
- `Papers.arxiv_2505_21709.euler`: the Euler derivation $E_n = \sum_i x_i \partial_i$.
- `Papers.arxiv_2505_21709.divergence`: the divergence linear map $\mathrm{div} : W_n \to A$.
- `Papers.arxiv_2505_21709.divergence_add`, `divergence_sub`, `divergence_smul`,
  `divergence_lie`: Lemma 1 (`lm:l1`).
- `Papers.arxiv_2505_21709.euler_apply_of_isHomogeneous`, `lie_euler_of_mem_homComp`,
  `divergence_smul_euler`: Lemma 2 (`lm:l2`).
- `Papers.arxiv_2505_21709.homComp`, `directSum_isInternal_homComp`: the standard grading
  $W_n = \bigoplus_{j \ge -1} W_n^{[j]}$.
- `Papers.arxiv_2505_21709.W0Subalgebra`, `glEquivW0`, `M0Subalgebra`, `slEquivM0`:
  isomorphisms $W_n^{[0]} \simeq \mathfrak{gl}_n(\mathbb{K})$ and
  $M_0 \simeq \mathfrak{sl}_n(\mathbb{K})$.
- `Papers.arxiv_2505_21709.divFreeSubmodule`, `eulerMultSubmodule`,
  `divFreeWnSubmodule`, `eulerMultWnSubmodule`: the $W_n^{[0]}$-submodules $M_m$ and $N_m$.
- `Papers.arxiv_2505_21709.affineSubalgebra`, `constDivSubalgebra`, `lieBracketSubmodule`.

## Source correspondence

- `main.tex` (`arXiv:2505.21709`):
  - Section 1 (lines 96-128): $W_n(\mathbb{K})$, $W_n^{[j]}$, $E_n$, $\mathrm{div}$,
    $W_n^{[0]} \simeq \mathfrak{gl}_n(\mathbb{K})$, $M_0 \simeq \mathfrak{sl}_n(\mathbb{K})$.
  - Lemma 1 (`lm:l1`, lines 133-141): `divergence_add`, `divergence_sub`, `divergence_smul`,
    `divergence_lie`.
  - Lemma 2 (`lm:l2`, lines 143-153): `euler_apply_of_isHomogeneous`,
    `lie_euler_of_mem_homComp`, `lie_euler_eq_zero_of_mem_homComp_zero`,
    `divergence_smul_euler`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2505_21709

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

public section

/-- The Lie algebra $W_n(K)$ of all $K$-derivations on the polynomial ring
$K[x_1, \dots, x_n]$. -/
abbrev Wn (K : Type*) [CommRing K] (n : ℕ) :=
  Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)

section BasicIdentities

variable {K : Type*} [CommRing K] {n : ℕ}

private lemma sum_derivation_apply {ι : Type*} (s : Finset ι) (g : ι → Wn K n)
    (f : MvPolynomial (Fin n) K) :
    (∑ i ∈ s, g i) f = ∑ i ∈ s, g i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

private lemma weight_one_eq_degree (s : Fin n →₀ ℕ) :
    Finsupp.weight 1 s = s.degree := by
  rw [Finsupp.degree_eq_weight_one]
  rfl

private lemma isHomogeneous_zero_eq_C {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous 0) :
    f = C (f.coeff 0) := by
  ext s
  by_cases hs : s = 0
  · subst hs
    simp
  · simp only [coeff_C, Ne.symm hs, ↓reduceIte]
    by_contra hne
    have hdeg := hf hne
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] at hdeg
    apply hs
    ext i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hsi
    have hi : i ∈ s.support := Finsupp.mem_support_iff.mpr hsi
    have hle : s i ≤ ∑ x ∈ s.support, s x :=
      Finset.single_le_sum (f := fun x ↦ s x) (fun _ _ ↦ Nat.zero_le _) hi
    omega

/-- Every derivation $D \in W_n(K)$ expands in coordinate form as
$D(f) = \sum_{i=1}^n D(x_i) \frac{\partial f}{\partial x_i}$. -/
theorem derivation_apply_eq_sum_pderiv (D : Wn K n) (f : MvPolynomial (Fin n) K) :
    D f = ∑ i : Fin n, D (X i) * pderiv i f := by
  classical
  let D' : Wn K n := ∑ i : Fin n, D (X i) • pderiv i
  have hDD' : D = D' := by
    apply MvPolynomial.derivation_ext
    intro j
    change D (X j) = (∑ i : Fin n, D (X i) • pderiv i) (X j)
    rw [sum_derivation_apply]
    simp [pderiv_X, Pi.single_apply]
  conv_lhs => rw [hDD']
  change (∑ i : Fin n, D (X i) • pderiv i) f = _
  rw [sum_derivation_apply]
  simp

end BasicIdentities

/-- The Euler derivation $E_n = \sum_{i=1}^n x_i \frac{\partial}{\partial x_i}$ on
$K[x_1, \dots, x_n]$. -/
noncomputable def euler (K : Type*) [CommRing K] (n : ℕ) : Wn K n :=
  MvPolynomial.mkDerivation K (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) K))

section EulerAndDiv

variable {K : Type*} [CommRing K] {n : ℕ}

@[simp]
theorem euler_X (i : Fin n) : euler K n (X i) = X i := by
  simp [euler]

/-- Explicit coordinate formula for the Euler derivation. -/
theorem euler_apply (f : MvPolynomial (Fin n) K) :
    euler K n f = ∑ i : Fin n, X i * pderiv i f := by
  rw [derivation_apply_eq_sum_pderiv]
  simp

end EulerAndDiv

/-- The divergence map $\mathrm{div} : W_n(K) \to K[x_1, \dots, x_n]$ defined by
$\mathrm{div}(D) = \sum_{i=1}^n \frac{\partial}{\partial x_i}(D(x_i))$. -/
noncomputable def divergence (K : Type*) [CommRing K] (n : ℕ) :
    Wn K n →ₗ[K] MvPolynomial (Fin n) K where
  toFun D := ∑ i : Fin n, pderiv i (D (X i))
  map_add' D₁ D₂ := by
    simp [Finset.sum_add_distrib]
  map_smul' c D := by
    simp [Finset.smul_sum]

section DivIdentities

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Evaluation formula for the divergence operator. -/
theorem divergence_apply (D : Wn K n) :
    divergence K n D = ∑ i : Fin n, pderiv i (D (X i)) := by rfl

@[simp]
theorem divergence_euler : divergence K n (euler K n) = C (n : K) := by
  simp [divergence_apply, map_natCast]

@[simp]
theorem divergence_pderiv (i : Fin n) : divergence K n (pderiv (R := K) i) = 0 := by
  classical
  simp only [divergence_apply, pderiv_X]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j = i
  · subst h
    simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne h]

/-- Lemma 1(1a) (`lm:l1`): additivity of the divergence operator. -/
theorem divergence_add (D₁ D₂ : Wn K n) :
    divergence K n (D₁ + D₂) = divergence K n D₁ + divergence K n D₂ :=
  map_add (divergence K n) D₁ D₂

/-- Lemma 1(1b) (`lm:l1`): subtraction identity for the divergence operator. -/
theorem divergence_sub (D₁ D₂ : Wn K n) :
    divergence K n (D₁ - D₂) = divergence K n D₁ - divergence K n D₂ :=
  map_sub (divergence K n) D₁ D₂

/-- Lemma 1(2) (`lm:l1`): product rule $\mathrm{div}(f D) = f \mathrm{div}(D) + D(f)$. -/
theorem divergence_smul (f : MvPolynomial (Fin n) K) (D : Wn K n) :
    divergence K n (f • D) = f * divergence K n D + D f := by
  rw [divergence_apply, divergence_apply, derivation_apply_eq_sum_pderiv]
  simp only [smul_apply, smul_eq_mul, pderiv_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Lemma 1(3) (`lm:l1`): commutator rule
$\mathrm{div}([D_1, D_2]) = D_1(\mathrm{div}\, D_2) - D_2(\mathrm{div}\, D_1)$. -/
theorem divergence_lie (D₁ D₂ : Wn K n) :
    divergence K n ⁅D₁, D₂⁆ = D₁ (divergence K n D₂) - D₂ (divergence K n D₁) := by
  rw [divergence_apply, divergence_apply, divergence_apply]
  have hterm : ∀ (A B : Wn K n),
      ∑ j : Fin n, pderiv j (A (B (X j))) =
        (∑ j : Fin n, ∑ i : Fin n, pderiv j (A (X i)) * pderiv i (B (X j))) +
        A (∑ j : Fin n, pderiv j (B (X j))) := by
    intro A B
    have h1 : ∀ j : Fin n,
        pderiv j (A (B (X j))) =
          ∑ i : Fin n, (pderiv j (A (X i)) * pderiv i (B (X j)) +
            A (X i) * pderiv i (pderiv j (B (X j)))) := by
      intro j
      rw [derivation_apply_eq_sum_pderiv A (B (X j)), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pderiv_mul, pderiv_comm j i]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    rw [derivation_apply_eq_sum_pderiv A (∑ j : Fin n, pderiv j (B (X j)))]
    simp_rw [map_sum, Finset.mul_sum]
    exact Finset.sum_comm
  have hlie : ∀ j : Fin n,
      pderiv j (⁅D₁, D₂⁆ (X j)) = pderiv j (D₁ (D₂ (X j))) - pderiv j (D₂ (D₁ (X j))) := by
    intro j
    rw [Derivation.commutator_apply, map_sub]
  simp_rw [hlie, Finset.sum_sub_distrib, hterm D₁ D₂, hterm D₂ D₁]
  have hcross :
      (∑ j : Fin n, ∑ i : Fin n, pderiv j (D₁ (X i)) * pderiv i (D₂ (X j))) =
      (∑ j : Fin n, ∑ i : Fin n, pderiv j (D₂ (X i)) * pderiv i (D₁ (X j))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hcross]
  ring

/-- Commutator identity $[f D_1, D_2] = f [D_1, D_2] - D_2(f) D_1$. -/
theorem smul_lie_derivation (f : MvPolynomial (Fin n) K) (D₁ D₂ : Wn K n) :
    ⁅f • D₁, D₂⁆ = f • ⁅D₁, D₂⁆ - D₂ f • D₁ := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [Derivation.commutator_apply, sub_apply, smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

/-- Commutator identity $[D_1, f D_2] = D_1(f) D_2 + f [D_1, D_2]$. -/
theorem lie_smul_derivation (D₁ : Wn K n) (f : MvPolynomial (Fin n) K) (D₂ : Wn K n) :
    ⁅D₁, f • D₂⁆ = D₁ f • D₂ + f • ⁅D₁, D₂⁆ := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [Derivation.commutator_apply, add_apply, smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

/-- Lemma 2(1) (`lm:l2`): Euler's identity $E_n(f) = m f$ for homogeneous $f$ of degree $m$. -/
theorem euler_apply_of_isHomogeneous {f : MvPolynomial (Fin n) K} {m : ℕ}
    (hf : f.IsHomogeneous m) : euler K n f = (m : K) • f := by
  rw [euler_apply, hf.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul K]

/-- Lemma 2(3) (`lm:l2`): $\mathrm{div}(f E_n) = (m + n) f$ for homogeneous $f$ of degree $m$. -/
theorem divergence_smul_euler {f : MvPolynomial (Fin n) K} {m : ℕ}
    (hf : f.IsHomogeneous m) : divergence K n (f • euler K n) = ((m + n : ℕ) : K) • f := by
  rw [divergence_smul, divergence_euler, euler_apply_of_isHomogeneous hf]
  rw [mul_comm, C_mul', Nat.cast_add, add_smul, add_comm]

end DivIdentities

/-- The homogeneous component $W_n^{[j]}$ of degree $j \in \mathbb{Z}$ in the standard grading
of $W_n(K)$: for $j \ge -1$, derivations whose coefficients $D(x_i)$ are homogeneous of degree
$j + 1$; for $j < -1$, the zero submodule. -/
noncomputable def homComp (K : Type*) [CommRing K] (n : ℕ) (j : ℤ) : Submodule K (Wn K n) :=
  if _ : -1 ≤ j then
    { carrier := {D : Wn K n | ∀ i : Fin n, (D (X i)).IsHomogeneous (j + 1).toNat}
      add_mem' := fun {D₁ D₂} h₁ h₂ i ↦ by
        simpa using (h₁ i).add (h₂ i)
      zero_mem' := fun i ↦ by
        simpa using isHomogeneous_zero (Fin n) K (j + 1).toNat
      smul_mem' := fun c {D} h i ↦ by
        have hc : (C c : MvPolynomial (Fin n) K).IsHomogeneous 0 := isHomogeneous_C (Fin n) c
        simpa [C_mul'] using hc.mul (h i) }
  else
    ⊥

section Grading

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Membership criterion for $W_n^{[j]}$ when $j \ge -1$. -/
theorem mem_homComp_iff {j : ℤ} (hj : -1 ≤ j) {D : Wn K n} :
    D ∈ homComp K n j ↔ ∀ i : Fin n, (D (X i)).IsHomogeneous (j + 1).toNat := by
  simp [homComp, hj]

/-- Membership criterion for $W_n^{[m]}$ with $m : \mathbb{N}$. -/
theorem mem_homComp_nat_iff {m : ℕ} {D : Wn K n} :
    D ∈ homComp K n (m : ℤ) ↔ ∀ i : Fin n, (D (X i)).IsHomogeneous (m + 1) := by
  rw [mem_homComp_iff (by omega)]
  have h : ((m : ℤ) + 1).toNat = m + 1 := by omega
  rw [h]

/-- Membership criterion for $W_n^{[-1]}$. -/
theorem mem_homComp_neg_one_iff {D : Wn K n} :
    D ∈ homComp K n (-1) ↔ ∀ i : Fin n, (D (X i)).IsHomogeneous 0 := by
  rw [mem_homComp_iff (le_refl _)]
  simp

/-- For $j < -1$, the homogeneous component $W_n^{[j]}$ is zero. -/
theorem homComp_of_lt_neg_one {j : ℤ} (hj : j < -1) : homComp K n j = ⊥ := by
  simp [homComp, not_le.mpr hj]

/-- The Euler derivation lies in $W_n^{[0]}$. -/
theorem euler_mem_homComp_zero : euler K n ∈ homComp K n 0 := by
  rw [mem_homComp_iff (by omega)]
  intro i
  simpa using isHomogeneous_X K i

/-- Each partial derivative $\frac{\partial}{\partial x_i}$ lies in $W_n^{[-1]}$. -/
theorem pderiv_mem_homComp_neg_one (i : Fin n) :
    pderiv (R := K) i ∈ homComp K n (-1) := by
  classical
  rw [mem_homComp_neg_one_iff]
  intro j
  rw [pderiv_X]
  by_cases h : j = i
  · subst h
    simpa [Pi.single_eq_same] using isHomogeneous_one (Fin n) K
  · simpa [Pi.single_eq_of_ne h] using isHomogeneous_zero (Fin n) K 0

/-- A homogeneous multiple $f \frac{\partial}{\partial x_i}$ with $\deg f = m$ lies in
$W_n^{[m-1]}$. -/
theorem smul_pderiv_mem_homComp {f : MvPolynomial (Fin n) K} {m : ℕ}
    (hf : f.IsHomogeneous m) (i : Fin n) :
    f • pderiv (R := K) i ∈ homComp K n ((m : ℤ) - 1) := by
  classical
  rw [mem_homComp_iff (by omega)]
  have hm : (((m : ℤ) - 1) + 1).toNat = m := by omega
  rw [hm]
  intro j
  rw [smul_apply, smul_eq_mul, pderiv_X]
  by_cases h : j = i
  · subst h
    simpa [Pi.single_eq_same] using hf
  · simpa [Pi.single_eq_of_ne h] using isHomogeneous_zero (Fin n) K m

/-- A homogeneous multiple $f E_n$ with $\deg f = m$ lies in $W_n^{[m]}$. -/
theorem smul_euler_mem_homComp {f : MvPolynomial (Fin n) K} {m : ℕ}
    (hf : f.IsHomogeneous m) : f • euler K n ∈ homComp K n (m : ℤ) := by
  rw [mem_homComp_nat_iff]
  intro i
  rw [smul_apply, smul_eq_mul, euler_X]
  exact hf.mul (isHomogeneous_X K i)

/-- A homogeneous derivation of degree $j \ge -1$ shifts polynomial degree by $j$. -/
theorem apply_isHomogeneous_of_mem_homComp {D : Wn K n} {j : ℤ} (hj : -1 ≤ j)
    (hD : D ∈ homComp K n j) {f : MvPolynomial (Fin n) K} {d : ℕ} (hf : f.IsHomogeneous d) :
    (D f).IsHomogeneous ((d : ℤ) + j).toNat := by
  rw [mem_homComp_iff hj] at hD
  by_cases hd : d = 0
  · subst hd
    have hfC : f = C (f.coeff 0) := isHomogeneous_zero_eq_C hf
    have : D f = 0 := by
      rw [hfC, MvPolynomial.derivation_C]
    rw [this]
    exact isHomogeneous_zero (Fin n) K _
  · rw [derivation_apply_eq_sum_pderiv]
    refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    have hmul := (hD i).mul (hf.pderiv (i := i))
    have hdeg : (j + 1).toNat + (d - 1) = ((d : ℤ) + j).toNat := by omega
    rwa [hdeg] at hmul

/-- The bracket of homogeneous derivations of degrees $i$ and $j$ has degree $i + j$. -/
theorem lie_mem_homComp {D₁ D₂ : Wn K n} {i j : ℤ}
    (h₁ : D₁ ∈ homComp K n i) (h₂ : D₂ ∈ homComp K n j) :
    ⁅D₁, D₂⁆ ∈ homComp K n (i + j) := by
  by_cases hi : -1 ≤ i
  · by_cases hj : -1 ≤ j
    · by_cases hij : -1 ≤ i + j
      · rw [mem_homComp_iff hij]
        intro k
        rw [Derivation.commutator_apply]
        have h12 : (D₁ (D₂ (X k))).IsHomogeneous (((j + 1).toNat : ℤ) + i).toNat :=
          apply_isHomogeneous_of_mem_homComp hi h₁ ((mem_homComp_iff hj).mp h₂ k)
        have h21 : (D₂ (D₁ (X k))).IsHomogeneous (((i + 1).toNat : ℤ) + j).toNat :=
          apply_isHomogeneous_of_mem_homComp hj h₂ ((mem_homComp_iff hi).mp h₁ k)
        have hd1 : (((j + 1).toNat : ℤ) + i).toNat = (i + j + 1).toNat := by omega
        have hd2 : (((i + 1).toNat : ℤ) + j).toNat = (i + j + 1).toNat := by omega
        rw [hd1] at h12
        rw [hd2] at h21
        exact h12.sub h21
      · have hi' : i = -1 := by omega
        have hj' : j = -1 := by omega
        subst hi' hj'
        rw [homComp_of_lt_neg_one (by omega), Submodule.mem_bot]
        apply MvPolynomial.derivation_ext
        intro k
        rw [Derivation.commutator_apply, zero_apply]
        have hD₂ : D₂ (X k) = C ((D₂ (X k)).coeff 0) :=
          isHomogeneous_zero_eq_C (mem_homComp_neg_one_iff.mp h₂ k)
        have hD₁ : D₁ (X k) = C ((D₁ (X k)).coeff 0) :=
          isHomogeneous_zero_eq_C (mem_homComp_neg_one_iff.mp h₁ k)
        rw [hD₂, hD₁, MvPolynomial.derivation_C, MvPolynomial.derivation_C, sub_self]
    · rw [homComp_of_lt_neg_one (not_le.mp hj), Submodule.mem_bot] at h₂
      subst h₂
      simp
  · rw [homComp_of_lt_neg_one (not_le.mp hi), Submodule.mem_bot] at h₁
    subst h₁
    simp

/-- Lemma 2(2) (`lm:l2`): $[E_n, D] = j D$ for every homogeneous derivation $D \in W_n^{[j]}$. -/
theorem lie_euler_of_mem_homComp {j : ℤ} {D : Wn K n} (hD : D ∈ homComp K n j) :
    ⁅euler K n, D⁆ = (j : K) • D := by
  by_cases hj : -1 ≤ j
  · apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply, euler_X, smul_apply]
    have hDi : (D (X i)).IsHomogeneous (j + 1).toNat := (mem_homComp_iff hj).mp hD i
    rw [euler_apply_of_isHomogeneous hDi]
    have hcast : (((j + 1).toNat : ℕ) : K) = (j : K) + 1 := by
      have hz : ((j + 1).toNat : ℤ) = j + 1 := Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast, hz, Int.cast_add, Int.cast_one]
    rw [hcast, add_smul, one_smul, add_sub_cancel_right]
  · rw [homComp_of_lt_neg_one (not_le.mp hj), Submodule.mem_bot] at hD
    subst hD
    simp

/-- Particular case of Lemma 2(2) (`lm:l2`): $[E_n, D] = 0$ for all $D \in W_n^{[0]}$. -/
theorem lie_euler_eq_zero_of_mem_homComp_zero {D : Wn K n} (hD : D ∈ homComp K n 0) :
    ⁅euler K n, D⁆ = 0 := by
  simpa using lie_euler_of_mem_homComp hD

/-- For $D \in W_n^{[m]}$ with $m : \mathbb{N}$, $\mathrm{div}(D)$ is homogeneous of degree $m$. -/
theorem divergence_isHomogeneous_of_mem_homComp {D : Wn K n} {m : ℕ}
    (hD : D ∈ homComp K n (m : ℤ)) : (divergence K n D).IsHomogeneous m := by
  rw [divergence_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  simpa using ((mem_homComp_nat_iff.mp hD) i).pderiv

/-- Every derivation in $W_n^{[-1]}$ has zero divergence. -/
theorem divergence_eq_zero_of_mem_homComp_neg_one {D : Wn K n}
    (hD : D ∈ homComp K n (-1)) : divergence K n D = 0 := by
  rw [divergence_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hC : D (X i) = C ((D (X i)).coeff 0) :=
    isHomogeneous_zero_eq_C (mem_homComp_neg_one_iff.mp hD i)
  rw [hC, pderiv_C]

end Grading

/-- The homogeneous component of degree $m - 1$ of a derivation $D \in W_n(K)$, where
$m : \mathbb{N}$ indexes coefficient degree $m$ (so $m = 0$ corresponds to $W_n^{[-1]}$). -/
noncomputable def homPart (K : Type*) [CommRing K] (n : ℕ) (m : ℕ) : Wn K n →ₗ[K] Wn K n where
  toFun D := MvPolynomial.mkDerivation K (fun i : Fin n ↦ (D (X i)).homogeneousComponent m)
  map_add' D₁ D₂ := by
    apply MvPolynomial.derivation_ext
    intro i
    simp
  map_smul' c D := by
    apply MvPolynomial.derivation_ext
    intro i
    simp

section HomPartProps

variable {K : Type*} [CommRing K] {n : ℕ}

@[simp]
theorem homPart_apply_X (m : ℕ) (D : Wn K n) (i : Fin n) :
    homPart K n m D (X i) = (D (X i)).homogeneousComponent m := by
  simp [homPart]

/-- The $m$-th homogeneous part of any derivation lies in $W_n^{[m-1]}$. -/
theorem homPart_mem_homComp (m : ℕ) (D : Wn K n) :
    homPart K n m D ∈ homComp K n ((m : ℤ) - 1) := by
  rw [mem_homComp_iff (by omega)]
  have hm : (((m : ℤ) - 1) + 1).toNat = m := by omega
  rw [hm]
  intro i
  rw [homPart_apply_X]
  exact homogeneousComponent_isHomogeneous m (D (X i))

/-- On $W_n^{[m-1]}$, `homPart K n k` is the identity for $k = m$ and $0$ for $k \ne m$. -/
theorem homPart_eq_of_mem_homComp {k m : ℕ} {D : Wn K n}
    (hD : D ∈ homComp K n ((m : ℤ) - 1)) :
    homPart K n k D = if k = m then D else 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  have hDi : (D (X i)).IsHomogeneous m := by
    have h := (mem_homComp_iff (by omega)).mp hD i
    have hm : (((m : ℤ) - 1) + 1).toNat = m := by omega
    rwa [hm] at h
  by_cases hkm : k = m
  · subst hkm
    simp [homogeneousComponent_of_mem hDi]
  · simp only [hkm, ↓reduceIte, zero_apply, homPart_apply_X]
    ext s
    rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hs
    · by_contra hne
      have hdeg : s.degree = m := (weight_one_eq_degree s).symm.trans (hDi hne)
      exact hkm (hs.symm.trans hdeg)
    · rfl

/-- Every derivation $D \in W_n(K)$ is a finite sum of its homogeneous parts. -/
theorem exists_sum_homPart (D : Wn K n) :
    ∃ N : ℕ, ∑ m ∈ Finset.range N, homPart K n m D = D := by
  let N := (Finset.univ.sup fun i : Fin n ↦ (D (X i)).totalDegree) + 1
  refine ⟨N, ?_⟩
  apply MvPolynomial.derivation_ext
  intro i
  rw [sum_derivation_apply]
  simp only [homPart_apply_X]
  ext s
  rw [coeff_sum]
  simp_rw [coeff_homogeneousComponent]
  by_cases hmem : s ∈ (D (X i)).support
  · have hdeg : s.degree < N := by
      have h1 : s.degree ≤ (D (X i)).totalDegree := Finset.le_sup hmem
      have h2 : (D (X i)).totalDegree ≤
          Finset.univ.sup (fun j : Fin n ↦ (D (X j)).totalDegree) :=
        Finset.le_sup (f := fun j : Fin n ↦ (D (X j)).totalDegree) (Finset.mem_univ i)
      omega
    rw [Finset.sum_eq_single s.degree]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hdeg) hnot
  · have h0 : (D (X i)).coeff s = 0 := notMem_support_iff.mp hmem
    rw [h0]
    simp

/-- Standard grading decomposition $W_n(K) = \bigoplus_{j \ge -1} W_n^{[j]}$
(equation `eq:e6` in Theorem 1). -/
theorem directSum_isInternal_homComp :
    DirectSum.IsInternal (fun m : ℕ ↦ homComp K n ((m : ℤ) - 1)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro m
    rw [Submodule.disjoint_def]
    intro D hDm hDsum
    have hpart_zero : ∀ k ≠ m, ∀ x ∈ homComp K n ((k : ℤ) - 1), homPart K n m x = 0 := by
      intro k hk x hx
      simp [homPart_eq_of_mem_homComp hx, hk.symm]
    have hmem_ker : (⨆ (k : ℕ) (_ : k ≠ m), homComp K n ((k : ℤ) - 1)) ≤
        LinearMap.ker (homPart K n m) := by
      refine iSup₂_le fun k hk x hx ↦ ?_
      exact hpart_zero k hk x hx
    have h0 : homPart K n m D = 0 := hmem_ker hDsum
    have h1 : homPart K n m D = D := by
      rw [homPart_eq_of_mem_homComp hDm]
      simp
    exact h1.symm.trans h0
  · rw [eq_top_iff]
    intro D _
    obtain ⟨N, hN⟩ := exists_sum_homPart D
    rw [← hN]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    exact Submodule.mem_iSup_of_mem m (homPart_mem_homComp m D)

end HomPartProps

/-- Linear equivalence $W_n^{[m-1]} \simeq (K[x_1, \dots, x_n]_m)^n$. -/
noncomputable def homCompEquiv (K : Type*) [CommRing K] (n : ℕ) (m : ℕ) :
    homComp K n ((m : ℤ) - 1) ≃ₗ[K] (Fin n → homogeneousSubmodule (Fin n) K m) where
  toFun D i := ⟨D.1 (X i), by
    have h := (mem_homComp_iff (by omega)).mp D.2 i
    have hm : (((m : ℤ) - 1) + 1).toNat = m := by omega
    rwa [hm] at h⟩
  map_add' D₁ D₂ := by ext i; rfl
  map_smul' c D := by ext i; rfl
  invFun f := ⟨MvPolynomial.mkDerivation K (fun i ↦ (f i).1), by
    rw [mem_homComp_iff (by omega)]
    have hm : (((m : ℤ) - 1) + 1).toNat = m := by omega
    rw [hm]
    intro i
    rw [mkDerivation_X]
    exact (f i).2⟩
  left_inv D := by
    ext1
    apply MvPolynomial.derivation_ext
    intro i
    simp
  right_inv f := by
    ext i
    simp

/-- Each homogeneous component $W_n^{[j]}$ is finite-dimensional over a field $K$. -/
instance instModuleFiniteHomComp (K : Type*) [Field K] (n : ℕ) (j : ℤ) :
    Module.Finite K (homComp K n j) := by
  by_cases hj : -1 ≤ j
  · let m : ℕ := (j + 1).toNat
    have hmj : (m : ℤ) - 1 = j := by omega
    rw [← hmj]
    have : Module.Finite K (homogeneousSubmodule (Fin n) K m) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) K m)
    exact Module.Finite.equiv (homCompEquiv K n m).symm
  · rw [homComp_of_lt_neg_one (not_le.mp hj)]
    infer_instance

/-- The Lie subalgebra $W_n^{[0]} \subseteq W_n(K)$ of linear homogeneous derivations. -/
noncomputable def W0Subalgebra (K : Type*) [CommRing K] (n : ℕ) : LieSubalgebra K (Wn K n) :=
  { homComp K n 0 with
    lie_mem' := fun {D₁ D₂} h₁ h₂ ↦ by
      simpa using lie_mem_homComp h₁ h₂ }

@[simp]
theorem mem_W0Subalgebra_iff {K : Type*} [CommRing K] {n : ℕ} {D : Wn K n} :
    D ∈ W0Subalgebra K n ↔ D ∈ homComp K n 0 := Iff.rfl

/-- The canonical Lie algebra isomorphism $\mathfrak{gl}_n(K) \xrightarrow{\sim} W_n^{[0]}$
mapping $(a_{ij})$ to $\sum_{i,j} a_{ij} x_i \frac{\partial}{\partial x_j}$. -/
noncomputable def glEquivW0 (K : Type*) [CommRing K] (n : ℕ) :
    Matrix (Fin n) (Fin n) K ≃ₗ⁅K⁆ W0Subalgebra K n where
  toFun A := ⟨MvPolynomial.mkDerivation K (fun k ↦ ∑ i : Fin n, C (A i k) * X i), by
    rw [mem_W0Subalgebra_iff, mem_homComp_iff (by omega)]
    intro k
    simp only [mkDerivation_X]
    refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    simpa using (isHomogeneous_C (Fin n) (A i k)).mul (isHomogeneous_X K i)⟩
  map_add' A B := by
    ext1
    apply MvPolynomial.derivation_ext
    intro k
    simp [Finset.sum_add_distrib, add_mul]
  map_smul' c A := by
    ext1
    apply MvPolynomial.derivation_ext
    intro k
    simp [Finset.smul_sum, C_mul']
  map_lie' {A B} := by
    ext1
    apply MvPolynomial.derivation_ext
    intro k
    have hmul : ∀ (M N : Matrix (Fin n) (Fin n) K),
        (MvPolynomial.mkDerivation K fun p ↦ ∑ i : Fin n, C (M i p) * X i)
          (∑ j : Fin n, C (N j k) * X j) =
        ∑ i : Fin n, C (∑ j : Fin n, M i j * N j k) * X i := by
      intro M N
      simp only [map_sum, Derivation.leibniz, MvPolynomial.derivation_C, smul_eq_mul,
        mul_zero, add_zero, mkDerivation_X, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    change (MvPolynomial.mkDerivation K fun p ↦ ∑ i : Fin n, C (⁅A, B⁆ i p) * X i) (X k) =
      (MvPolynomial.mkDerivation K fun p ↦ ∑ i : Fin n, C (A i p) * X i)
        ((MvPolynomial.mkDerivation K fun p ↦ ∑ i : Fin n, C (B i p) * X i) (X k)) -
      (MvPolynomial.mkDerivation K fun p ↦ ∑ i : Fin n, C (B i p) * X i)
        ((MvPolynomial.mkDerivation K fun p ↦ ∑ i : Fin n, C (A i p) * X i) (X k))
    rw [mkDerivation_X, mkDerivation_X, mkDerivation_X, hmul A B, hmul B A]
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, map_sub, sub_mul,
      Finset.sum_sub_distrib]
  invFun D := Matrix.of fun i k ↦ (D.1 (X k)).coeff (Finsupp.single i 1)
  left_inv A := by
    ext i k
    simp only [Matrix.of_apply, mkDerivation_X, coeff_sum, coeff_C_mul, coeff_X]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Finsupp.single_eq_single_iff, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  right_inv D := by
    ext1
    apply MvPolynomial.derivation_ext
    intro k
    simp only [mkDerivation_X, Matrix.of_apply]
    have hk : (D.1 (X k)).IsHomogeneous 1 := by
      simpa using (mem_homComp_iff (by omega)).mp D.2 k
    ext s
    rw [coeff_sum]
    by_cases hs : s.degree = 1
    · simp only [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
        mul_one] at hs
      have hsupp : ∃ i : Fin n, s = Finsupp.single i 1 := by
        have hne : s.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          simp [hempty] at hs
        obtain ⟨i, hi⟩ := hne
        have hsi : 1 ≤ s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hle : s i ≤ ∑ x ∈ s.support, s x :=
          Finset.single_le_sum (f := fun x ↦ s x) (fun _ _ ↦ Nat.zero_le _) hi
        have hsi1 : s i = 1 := by omega
        refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
        by_cases hji : j = i
        · subst hji
          simp [hsi1]
        · rw [Finsupp.single_eq_of_ne hji]
          by_contra hne0
          have hj : j ∈ s.support := Finsupp.mem_support_iff.mpr hne0
          have hsum2 : s i + s j ≤ ∑ x ∈ s.support, s x := by
            have hsub : ({i, j} : Finset (Fin n)) ⊆ s.support := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ s x) hsub
              (fun _ _ _ ↦ Nat.zero_le _)
            simpa [Finset.sum_pair (Ne.symm hji)] using this
          have hsj : 1 ≤ s j := Nat.pos_of_ne_zero hne0
          omega
      obtain ⟨i, rfl⟩ := hsupp
      rw [Finset.sum_eq_single i]
      · simp [coeff_C_mul, coeff_X]
      · intro j _ hji
        simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · have h0 : (D.1 (X k)).coeff s = 0 := by
        by_contra hne
        exact hs ((weight_one_eq_degree s).symm.trans (hk hne))
      rw [h0]
      apply Finset.sum_eq_zero
      intro i _
      have hne : Finsupp.single i 1 ≠ s := by
        intro heq
        apply hs
        rw [← heq, Finsupp.degree_single]
      simp [coeff_C_mul, coeff_X, hne]

@[simp]
theorem glEquivW0_apply_X {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    (glEquivW0 K n A : Wn K n) (X k) = ∑ i : Fin n, C (A i k) * X i := by
  exact mkDerivation_X K _ k

@[simp]
theorem glEquivW0_one {K : Type*} [CommRing K] {n : ℕ} :
    (glEquivW0 K n 1 : Wn K n) = euler K n := by
  apply MvPolynomial.derivation_ext
  intro k
  simp [Matrix.one_apply]

@[simp]
theorem glEquivW0_single {K : Type*} [CommRing K] {n : ℕ} (a b : Fin n) (c : K) :
    (glEquivW0 K n (Matrix.single a b c) : Wn K n) = (C c * X a) • pderiv b := by
  classical
  apply MvPolynomial.derivation_ext
  intro k
  simp only [glEquivW0_apply_X, smul_apply, smul_eq_mul, pderiv_X, Pi.single_apply,
    Matrix.single_apply]
  by_cases hkb : k = b
  · subst hkb
    simp [apply_ite C, ite_mul]
  · simp [hkb, Ne.symm hkb]

@[simp]
theorem divergence_glEquivW0 {K : Type*} [CommRing K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    divergence K n (glEquivW0 K n A : Wn K n) = C A.trace := by
  classical
  rw [divergence_apply, Matrix.trace]
  simp only [glEquivW0_apply_X, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.diag_apply]

/-- The Lie subalgebra $M_0 \subseteq W_n^{[0]}$ of divergence-free linear derivations. -/
noncomputable def M0Subalgebra (K : Type*) [CommRing K] (n : ℕ) :
    LieSubalgebra K (W0Subalgebra K n) where
  carrier := {D : W0Subalgebra K n | divergence K n D.1 = 0}
  add_mem' {D₁ D₂} h₁ h₂ := by
    change divergence K n (D₁.1 + D₂.1) = 0
    rw [divergence_add, h₁, h₂, add_zero]
  zero_mem' := by
    change divergence K n 0 = 0
    simp
  smul_mem' c {D} h := by
    change divergence K n (c • D.1) = 0
    rw [map_smul, h, smul_zero]
  lie_mem' {D₁ D₂} h₁ h₂ := by
    change divergence K n ⁅D₁.1, D₂.1⁆ = 0
    rw [divergence_lie, h₁, h₂, map_zero, map_zero, sub_self]

@[simp]
theorem mem_M0Subalgebra_iff {K : Type*} [CommRing K] {n : ℕ} {D : W0Subalgebra K n} :
    D ∈ M0Subalgebra K n ↔ divergence K n D.1 = 0 := Iff.rfl

/-- The canonical Lie algebra isomorphism $\mathfrak{sl}_n(K) \xrightarrow{\sim} M_0$. -/
noncomputable def slEquivM0 (K : Type*) [CommRing K] (n : ℕ) :
    LieAlgebra.SpecialLinear.sl (Fin n) K ≃ₗ⁅K⁆ M0Subalgebra K n where
  toFun A := ⟨glEquivW0 K n A.1, by
    rw [mem_M0Subalgebra_iff, divergence_glEquivW0]
    have htr : A.1.trace = 0 := A.2
    rw [htr, map_zero]⟩
  map_add' A B := by
    ext1
    exact map_add (glEquivW0 K n) A.1 B.1
  map_smul' c A := by
    ext1
    exact map_smul (glEquivW0 K n) c A.1
  map_lie' {A B} := by
    ext1
    exact (glEquivW0 K n).map_lie A.1 B.1
  invFun D := ⟨(glEquivW0 K n).symm D.1, by
    have hdiv : divergence K n (glEquivW0 K n ((glEquivW0 K n).symm D.1) : Wn K n) = 0 := by
      rw [LieEquiv.apply_symm_apply]
      exact D.2
    rw [divergence_glEquivW0] at hdiv
    change ((glEquivW0 K n).symm D.1).trace = 0
    exact C_injective (Fin n) K (by simpa using hdiv)⟩
  left_inv A := by ext; simp
  right_inv D := by ext; simp

@[simp]
theorem coe_slEquivM0 {K : Type*} [CommRing K] {n : ℕ}
    (A : LieAlgebra.SpecialLinear.sl (Fin n) K) :
    ((slEquivM0 K n A : M0Subalgebra K n) : W0Subalgebra K n) = glEquivW0 K n A.1 := by rfl

/-- Each homogeneous component $W_n^{[j]}$ as a $W_n^{[0]}$-submodule of $W_n(K)$. -/
noncomputable def homCompLieSubmodule (K : Type*) [CommRing K] (n : ℕ) (j : ℤ) :
    LieSubmodule K (W0Subalgebra K n) (Wn K n) :=
  { homComp K n j with
    lie_mem := fun {x m} hm ↦ by
      simpa using lie_mem_homComp x.2 hm }

@[simp]
theorem mem_homCompLieSubmodule_iff {K : Type*} [CommRing K] {n : ℕ} {j : ℤ} {D : Wn K n} :
    D ∈ homCompLieSubmodule K n j ↔ D ∈ homComp K n j := Iff.rfl

/-- Finite-dimensionality of $W_n^{[j]}$ as a $W_n^{[0]}$-module. -/
instance instModuleFiniteHomCompLieSubmodule (K : Type*) [Field K] (n : ℕ) (j : ℤ) :
    Module.Finite K (homCompLieSubmodule K n j) :=
  instModuleFiniteHomComp K n j

/-- The $W_n^{[0]}$-submodule $M_m \subseteq W_n(K)$ of divergence-free derivations of degree $m$.
-/
noncomputable def divFreeWnSubmodule (K : Type*) [CommRing K] (n : ℕ) (m : ℕ) :
    LieSubmodule K (W0Subalgebra K n) (Wn K n) where
  carrier := {D : Wn K n | D ∈ homComp K n (m : ℤ) ∧ divergence K n D = 0}
  add_mem' {D₁ D₂} h₁ h₂ :=
    ⟨Submodule.add_mem _ h₁.1 h₂.1, by rw [divergence_add, h₁.2, h₂.2, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
  smul_mem' c {D} h := ⟨Submodule.smul_mem _ c h.1, by rw [map_smul, h.2, smul_zero]⟩
  lie_mem {x D} hD := by
    refine ⟨by simpa using lie_mem_homComp x.2 hD.1, ?_⟩
    change divergence K n ⁅x.1, D⁆ = 0
    rw [divergence_lie, hD.2, map_zero, zero_sub]
    have hx : (divergence K n x.1).IsHomogeneous 0 := divergence_isHomogeneous_of_mem_homComp x.2
    have hC : divergence K n x.1 = C ((divergence K n x.1).coeff 0) :=
      isHomogeneous_zero_eq_C hx
    rw [hC, MvPolynomial.derivation_C, neg_zero]

@[simp]
theorem mem_divFreeWnSubmodule_iff {K : Type*} [CommRing K] {n : ℕ} {m : ℕ} {D : Wn K n} :
    D ∈ divFreeWnSubmodule K n m ↔ D ∈ homComp K n (m : ℤ) ∧ divergence K n D = 0 := Iff.rfl

/-- The $W_n^{[0]}$-submodule $N_m \subseteq W_n(K)$ of homogeneous degree-$m$ polynomial multiples
of the Euler derivation $E_n$. -/
noncomputable def eulerMultWnSubmodule (K : Type*) [CommRing K] (n : ℕ) (m : ℕ) :
    LieSubmodule K (W0Subalgebra K n) (Wn K n) where
  carrier := {D : Wn K n | ∃ f : MvPolynomial (Fin n) K, f.IsHomogeneous m ∧ D = f • euler K n}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, (add_smul f g _).symm⟩
  zero_mem' := ⟨0, isHomogeneous_zero (Fin n) K m, (zero_smul _ _).symm⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    refine ⟨C c * f, by simpa using (isHomogeneous_C (Fin n) c).mul hf, ?_⟩
    ext1
    simp [C_mul', smul_assoc]
  lie_mem := by
    rintro x _ ⟨f, hf, rfl⟩
    refine ⟨x.1 f, ?_, ?_⟩
    · have h := apply_isHomogeneous_of_mem_homComp (by omega) x.2 hf
      simpa using h
    · change ⁅x.1, f • euler K n⁆ = x.1 f • euler K n
      rw [lie_smul_derivation, ← lie_skew, lie_euler_eq_zero_of_mem_homComp_zero x.2, neg_zero,
        smul_zero, add_zero]

@[simp]
theorem mem_eulerMultWnSubmodule_iff {K : Type*} [CommRing K] {n : ℕ} {m : ℕ} {D : Wn K n} :
    D ∈ eulerMultWnSubmodule K n m ↔
      ∃ f : MvPolynomial (Fin n) K, f.IsHomogeneous m ∧ D = f • euler K n := Iff.rfl

/-- $M_m \le W_n^{[m]}$ as $W_n^{[0]}$-submodules of $W_n(K)$. -/
theorem divFreeWnSubmodule_le_homComp {K : Type*} [CommRing K] {n : ℕ} (m : ℕ) :
    divFreeWnSubmodule K n m ≤ homCompLieSubmodule K n (m : ℤ) :=
  fun _ h ↦ h.1

/-- $N_m \le W_n^{[m]}$ as $W_n^{[0]}$-submodules of $W_n(K)$. -/
theorem eulerMultWnSubmodule_le_homComp {K : Type*} [CommRing K] {n : ℕ} (m : ℕ) :
    eulerMultWnSubmodule K n m ≤ homCompLieSubmodule K n (m : ℤ) := by
  rintro _ ⟨f, hf, rfl⟩
  exact smul_euler_mem_homComp hf

/-- $M_m$ as a $W_n^{[0]}$-submodule of $W_n^{[m]}$. -/
noncomputable def divFreeSubmodule (K : Type*) [CommRing K] (n : ℕ) (m : ℕ) :
    LieSubmodule K (W0Subalgebra K n) (homCompLieSubmodule K n (m : ℤ)) where
  carrier := {D : homCompLieSubmodule K n (m : ℤ) | divergence K n D.1 = 0}
  add_mem' {D₁ D₂} h₁ h₂ := by
    change divergence K n (D₁.1 + D₂.1) = 0
    rw [divergence_add, h₁, h₂, add_zero]
  zero_mem' := map_zero _
  smul_mem' c {D} h := by
    change divergence K n (c • D.1) = 0
    rw [map_smul, h, smul_zero]
  lie_mem {x D} hD :=
    (divFreeWnSubmodule K n m).lie_mem (x := x) ⟨D.2, hD⟩ |>.2

@[simp]
theorem mem_divFreeSubmodule_iff {K : Type*} [CommRing K] {n : ℕ} {m : ℕ}
    {D : homCompLieSubmodule K n (m : ℤ)} :
    D ∈ divFreeSubmodule K n m ↔ divergence K n D.1 = 0 := Iff.rfl

/-- $N_m$ as a $W_n^{[0]}$-submodule of $W_n^{[m]}$. -/
noncomputable def eulerMultSubmodule (K : Type*) [CommRing K] (n : ℕ) (m : ℕ) :
    LieSubmodule K (W0Subalgebra K n) (homCompLieSubmodule K n (m : ℤ)) where
  carrier := {D : homCompLieSubmodule K n (m : ℤ) | D.1 ∈ eulerMultWnSubmodule K n m}
  add_mem' {_ _} h₁ h₂ := (eulerMultWnSubmodule K n m).add_mem h₁ h₂
  zero_mem' := (eulerMultWnSubmodule K n m).zero_mem
  smul_mem' c {_} h := (eulerMultWnSubmodule K n m).smul_mem c h
  lie_mem {x _} hD := (eulerMultWnSubmodule K n m).lie_mem (x := x) hD

@[simp]
theorem mem_eulerMultSubmodule_iff {K : Type*} [CommRing K] {n : ℕ} {m : ℕ}
    {D : homCompLieSubmodule K n (m : ℤ)} :
    D ∈ eulerMultSubmodule K n m ↔
      ∃ f : MvPolynomial (Fin n) K, f.IsHomogeneous m ∧ D.1 = f • euler K n := Iff.rfl

/-- The $W_n^{[0]}$-module isomorphism between $M_m \le W_n^{[m]}$ and $M_m \le W_n$. -/
def divFreeSubmoduleEquiv (K : Type*) [CommRing K] (n : ℕ) (m : ℕ) :
    divFreeSubmodule K n m ≃ₗ⁅K, W0Subalgebra K n⁆ divFreeWnSubmodule K n m where
  toFun D := ⟨D.1.1, D.1.2, D.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  invFun D := ⟨⟨D.1, D.2.1⟩, D.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The $W_n^{[0]}$-module isomorphism between $N_m \le W_n^{[m]}$ and $N_m \le W_n$. -/
def eulerMultSubmoduleEquiv (K : Type*) [CommRing K] (n : ℕ) (m : ℕ) :
    eulerMultSubmodule K n m ≃ₗ⁅K, W0Subalgebra K n⁆ eulerMultWnSubmodule K n m where
  toFun D := ⟨D.1.1, D.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  invFun D := ⟨⟨D.1, eulerMultWnSubmodule_le_homComp m D.2⟩, D.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The affine Lie subalgebra $L = W_n^{[-1]} \oplus W_n^{[0]} \subseteq W_n(K)$ consisting of
derivations with coefficients of total degree at most $1$. -/
noncomputable def affineSubalgebra (K : Type*) [CommRing K] (n : ℕ) : LieSubalgebra K (Wn K n) :=
  { homComp K n (-1) ⊔ homComp K n 0 with
    lie_mem' := by
      intro x y hx hy
      change x ∈ homComp K n (-1) ⊔ homComp K n 0 at hx
      change y ∈ homComp K n (-1) ⊔ homComp K n 0 at hy
      change ⁅x, y⁆ ∈ homComp K n (-1) ⊔ homComp K n 0
      rw [Submodule.mem_sup] at hx hy ⊢
      rcases hx with ⟨x₁, hx₁, x₀, hx₀, rfl⟩
      rcases hy with ⟨y₁, hy₁, y₀, hy₀, rfl⟩
      refine ⟨⁅x₁, y₀⁆ + ⁅x₀, y₁⁆, ?_, ⁅x₀, y₀⁆, ?_, ?_⟩
      · exact Submodule.add_mem _ (by simpa using lie_mem_homComp hx₁ hy₀)
          (by simpa using lie_mem_homComp hx₀ hy₁)
      · simpa using lie_mem_homComp hx₀ hy₀
      · have h11 : ⁅x₁, y₁⁆ = 0 := by
          have h := lie_mem_homComp hx₁ hy₁
          rw [homComp_of_lt_neg_one (by omega), Submodule.mem_bot] at h
          exact h
        simp [h11, add_assoc, add_left_comm] }

@[simp]
theorem mem_affineSubalgebra_iff {K : Type*} [CommRing K] {n : ℕ} {D : Wn K n} :
    D ∈ affineSubalgebra K n ↔ D ∈ homComp K n (-1) ⊔ homComp K n 0 := Iff.rfl

/-- The Lie subalgebra $W_c \subseteq W_n(K)$ of all derivations with constant divergence. -/
noncomputable def constDivSubalgebra (K : Type*) [CommRing K] (n : ℕ) :
    LieSubalgebra K (Wn K n) where
  carrier := {D : Wn K n | ∃ c : K, divergence K n D = C c}
  add_mem' := by
    rintro D₁ D₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact ⟨c₁ + c₂, by rw [divergence_add, h₁, h₂, map_add]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro a D ⟨c, h⟩
    exact ⟨a * c, by rw [map_smul, h, map_mul, C_mul']⟩
  lie_mem' := by
    rintro D₁ D₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact ⟨0, by rw [divergence_lie, h₁, h₂, MvPolynomial.derivation_C,
      MvPolynomial.derivation_C, sub_self, map_zero]⟩

@[simp]
theorem mem_constDivSubalgebra_iff {K : Type*} [CommRing K] {n : ℕ} {D : Wn K n} :
    D ∈ constDivSubalgebra K n ↔ ∃ c : K, divergence K n D = C c := Iff.rfl

/-- The affine subalgebra $W_n^{[-1]} \oplus W_n^{[0]}$ is contained in $W_c$. -/
theorem affineSubalgebra_le_constDivSubalgebra {K : Type*} [CommRing K] {n : ℕ} :
    affineSubalgebra K n ≤ constDivSubalgebra K n := by
  intro D hD
  rw [mem_affineSubalgebra_iff, Submodule.mem_sup] at hD
  rcases hD with ⟨D₁, hD₁, D₀, hD₀, rfl⟩
  rw [mem_constDivSubalgebra_iff, divergence_add, divergence_eq_zero_of_mem_homComp_neg_one hD₁,
    zero_add]
  have h0 : (divergence K n D₀).IsHomogeneous 0 := divergence_isHomogeneous_of_mem_homComp hD₀
  exact ⟨(divergence K n D₀).coeff 0, isHomogeneous_zero_eq_C h0⟩

/-- Proposition 1(2) (`products`): for any two $W_n^{[0]}$-submodules $S, T \subseteq W_n(K)$,
their Lie bracket span $[S, T]$ is again a $W_n^{[0]}$-submodule of $W_n(K)$. -/
noncomputable def lieBracketSubmodule (K : Type*) [CommRing K] (n : ℕ)
    (S T : LieSubmodule K (W0Subalgebra K n) (Wn K n)) :
    LieSubmodule K (W0Subalgebra K n) (Wn K n) :=
  { Submodule.span K {D : Wn K n | ∃ s ∈ S, ∃ t ∈ T, D = ⁅s, t⁆} with
    lie_mem := by
      intro x m hm
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · rintro _ ⟨s, hs, t, ht, rfl⟩
        change ⁅x.1, ⁅s, t⁆⁆ ∈ Submodule.span K _
        rw [leibniz_lie]
        exact Submodule.add_mem _
          (Submodule.subset_span ⟨⁅x.1, s⁆, S.lie_mem hs, t, ht, rfl⟩)
          (Submodule.subset_span ⟨s, hs, ⁅x.1, t⁆, T.lie_mem ht, rfl⟩)
      · simp
      · intro a b _ _ ha hb
        change ⁅x.1, a + b⁆ ∈ Submodule.span K _
        rw [lie_add]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        change ⁅x.1, c • a⁆ ∈ Submodule.span K _
        rw [lie_smul]
        exact Submodule.smul_mem _ c ha }

section LieBracketProps

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Membership of an elementary bracket $[s, t]$ in $[S, T]$. -/
theorem lie_mem_lieBracketSubmodule {S T : LieSubmodule K (W0Subalgebra K n) (Wn K n)}
    {s t : Wn K n} (hs : s ∈ S) (ht : t ∈ T) :
    ⁅s, t⁆ ∈ lieBracketSubmodule K n S T :=
  Submodule.subset_span ⟨s, hs, t, ht, rfl⟩

/-- Inclusion criterion for $[S, T] \le U$. -/
theorem lieBracketSubmodule_le_iff {S T U : LieSubmodule K (W0Subalgebra K n) (Wn K n)} :
    lieBracketSubmodule K n S T ≤ U ↔ ∀ s ∈ S, ∀ t ∈ T, ⁅s, t⁆ ∈ U := by
  constructor
  · intro h s hs t ht
    exact h (lie_mem_lieBracketSubmodule hs ht)
  · intro h m hm
    refine Submodule.span_induction ?_ (U.zero_mem) (fun _ _ _ _ ↦ U.add_mem)
      (fun c _ _ ↦ U.smul_mem c) hm
    rintro _ ⟨s, hs, t, ht, rfl⟩
    exact h s hs t ht

/-- Antisymmetry $[S, T] = [T, S]$ of the Lie bracket of submodules. -/
theorem lieBracketSubmodule_comm (S T : LieSubmodule K (W0Subalgebra K n) (Wn K n)) :
    lieBracketSubmodule K n S T = lieBracketSubmodule K n T S := by
  apply le_antisymm <;> rw [lieBracketSubmodule_le_iff] <;> intro s hs t ht
  · rw [← lie_skew]
    exact Submodule.neg_mem _ (lie_mem_lieBracketSubmodule ht hs)
  · rw [← lie_skew]
    exact Submodule.neg_mem _ (lie_mem_lieBracketSubmodule ht hs)

/-- Monotonicity of $[S, T]$ in both arguments. -/
theorem lieBracketSubmodule_mono {S₁ S₂ T₁ T₂ : LieSubmodule K (W0Subalgebra K n) (Wn K n)}
    (hS : S₁ ≤ S₂) (hT : T₁ ≤ T₂) :
    lieBracketSubmodule K n S₁ T₁ ≤ lieBracketSubmodule K n S₂ T₂ := by
  rw [lieBracketSubmodule_le_iff]
  intro s hs t ht
  exact lie_mem_lieBracketSubmodule (hS hs) (hT ht)

end LieBracketProps

end

end Papers.arxiv_2505_21709
