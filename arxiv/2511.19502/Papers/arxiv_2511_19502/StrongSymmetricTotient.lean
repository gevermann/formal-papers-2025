module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udvas Acharjee, N. Uday Kiran, "Some
   Generalizations of Totient Function with Elementary Symmetric Sums", arXiv:2511.19502,
   https://arxiv.org/abs/2511.19502. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.GeneralizedMenon
public import PaperLib.NumberTheory.Polynomial.ModularRoots.PolynomialTotient
public import Papers.arxiv_2511_19502.ModTwoFilter
public import Papers.arxiv_2511_19502.QuadricSymmetric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units

/-!
# Strong Elementary Symmetric Totients, Menon's Identity, and Product Formulas

This module formalizes the theory of the strong generalized totient function $\phi_J(n)$ for
systems of elementary symmetric polynomials $\{e_j : j \in J\} \subseteq \mathbb{Z}[X_0, \dots,
X_{k-1}]$ from Section 3 of Udvas Acharjee and N. Uday Kiran, *Some Generalizations of Totient
Function with Elementary Symmetric Sums* (`arXiv:2511.19502`).

## Main declarations

- `Papers.arxiv_2511_19502.esymm_isHomogeneous`, `Papers.arxiv_2511_19502.esymm_ne_zero_of_le`,
  `Papers.arxiv_2511_19502.esymm_injOn_Iic`,
  `Papers.arxiv_2511_19502.eval₂_isHomogeneous_smul`,
  `Papers.arxiv_2511_19502.esymm_eval₂_smul`: homogeneity, nonvanishing for $d \le k$,
  injectivity of $j \mapsto e_j$ on $\{0, \dots, k\}$, and scaling behavior of homogeneous
  polynomials and elementary symmetric polynomials.
- `Papers.arxiv_2511_19502.strongTotient_prime_pow_eq_sum_weakTotient`,
  `Papers.arxiv_2511_19502.weakTotient_prime_pow_eq_sum_strongTotient`: prime-power
  inclusion–exclusion relations between $\phi_J(p^r)$ and $\varphi_J(p^r)$ for nonempty
  $J \subseteq \{0, \dots, k\}$.
- `Papers.arxiv_2511_19502.card_filter_homogeneous_linear_mul_unit`,
  `Papers.arxiv_2511_19502.card_filter_symmSystem_sum_eq_const`,
  `Papers.arxiv_2511_19502.card_filter_symmSystem_sum_mul_totient`,
  `Papers.arxiv_2511_19502.totient_dvd_strongTotient`: unit-scaling invariance for
  restricted linear congruences over homogeneous polynomial systems, constant fiber counts over
  $(\mathbb{Z}/n\mathbb{Z})^\times$, and $\varphi(n) \mid \phi_J(n)$ when $1 \in J$.
- `Papers.arxiv_2511_19502.strongTotient_menon_identity_commRing`,
  `Papers.arxiv_2511_19502.strongTotient_menon_identity`,
  `Papers.arxiv_2511_19502.strongTotient_menon_identity_val`,
  `Papers.arxiv_2511_19502.strongTotient_menon_identity_arith`: generalized Menon's identity
  for $\phi_J(n)$ ($1 \in J$, $n \ge 1$) in commutative-ring, characteristic-zero field,
  canonical-representative, and `ArithmeticFunction` forms.
- `Papers.arxiv_2511_19502.strongTotient_pair_symm`,
  `Papers.arxiv_2511_19502.strongTotient_one_k_eq_mul_prod`,
  `Papers.arxiv_2511_19502.strongTotient_pred_k_eq_mul_prod`: duality
  $\phi_{\{i, k\}}(n) = \phi_{\{k - i, k\}}(n)$ and Tóth's product formulas for
  $\phi_{\{1, k\}}(n)$ and $\phi_{\{k - 1, k\}}(n)$.
- `Papers.arxiv_2511_19502.hFactor`, `Papers.arxiv_2511_19502.hFactor_def`,
  `Papers.arxiv_2511_19502.hFactor_even`, `Papers.arxiv_2511_19502.hFactor_odd`,
  `Papers.arxiv_2511_19502.strongTotient_one_two_odd`,
  `Papers.arxiv_2511_19502.strongTotient_one_two_odd_and_two_pow`: repaired odd-$n$ Euler
  product formula for $\phi_{\{1, 2\}}(n)$ ($k \ge 2$), combined with the $n = 2^l$ closed form
  `Papers.arxiv_2511_19502.strongTotient_one_two_two_pow` publicly re-exported from
  `Papers.arxiv_2511_19502.ModTwoFilter`.
- `Papers.arxiv_2511_19502.sourceHFactor`,
  `Papers.arxiv_2511_19502.erratum_three_counterexample_k7_n15`,
  `Papers.arxiv_2511_19502.erratum_three_counterexample_k13_n3`: compiling counterexamples
  to the unamended odd-$k$ expression for $h_k(p)$ at $(k, n) = (7, 15)$ and $(13, 3)$.

## Source correspondence

Corresponds to Section `\label{sect: phi_F}` of `main.tex`:
- `\label{thm: relation_tot}`: `strongTotient_prime_pow_eq_sum_weakTotient`,
  `weakTotient_prime_pow_eq_sum_strongTotient` (index-set specializations of
  `MvPolynomial.sysStrongTotient_prime_pow_eq_sum_sysWeakTotient` and
  `MvPolynomial.sysWeakTotient_prime_pow_eq_sum_sysStrongTotient`).
- Menon's identity for $\phi_J(n)$ (`1 ∈ J`): `card_filter_symmSystem_sum_mul_totient`,
  `totient_dvd_strongTotient`, `strongTotient_menon_identity_commRing`,
  `strongTotient_menon_identity`, `strongTotient_menon_identity_val`,
  `strongTotient_menon_identity_arith`.
- Symmetry $\phi_{\{i, k\}}(n) = \phi_{\{k - i, k\}}(n)$ and Tóth's $\phi_{\{1, k\}}(n)$
  product formula: `strongTotient_pair_symm`, `strongTotient_one_k_eq_mul_prod`,
  `strongTotient_pred_k_eq_mul_prod`.
- `\label{thm: tot_func2{1,2}}`: `hFactor`, `strongTotient_one_two_odd`,
  `strongTotient_one_two_two_pow` (re-exported from `ModTwoFilter`),
  `strongTotient_one_two_odd_and_two_pow`.

## Formalization Notes

- In `\label{thm: tot_func2{1,2}}`, for odd $k \ge 3$, the source prints
  `(-1)^k (1 - \gcd(k - 1, n))` inside the second Legendre symbol of $h_k(p)$. Replacing
  `(-1)^k` and `\gcd(k - 1, n)` by `(-1)^{(k - 1)/2}` and `\gcd(k - 1, p)` yields the true
  identity `strongTotient_one_two_odd`, matching the odd-prime root count $N_k(\{2\}, p)$. The
  unamended expression fails both at $(k, n) = (7, 15)$ (`erratum_three_counterexample_k7_n15`,
  where $\gcd(6, 15) = 3 \ne 5 = \gcd(6, 5)$) and at $(k, n) = (13, 3)$
  (`erratum_three_counterexample_k13_n3`, where $(-1)^{13} = -1 \ne 1 = (-1)^6$).
- The prime-power inclusion–exclusion formulas (`strongTotient_prime_pow_eq_sum_weakTotient`,
  `weakTotient_prime_pow_eq_sum_strongTotient`) require $J \subseteq \{0, \dots, k\}$ (or
  injectivity of $j \mapsto e_j$ on $J$) so that $|G|$ on index subsets matches the cardinality of
  the corresponding polynomial subsets $\{e_j : j \in G\}$.
- Tóth's product formulas `strongTotient_one_k_eq_mul_prod` and
  `strongTotient_pred_k_eq_mul_prod` require $k \ge 1$ so that $n^k = 0$ at $n = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2511_19502

open Finset PaperLib

/-! ### Homogeneity, Nonvanishing, and Injectivity of `esymm` -/

/-- The $d$-th elementary symmetric polynomial `MvPolynomial.esymm σ R d` is homogeneous of
degree `d`. -/
theorem esymm_isHomogeneous (σ R : Type*) [Fintype σ] [CommSemiring R] (d : ℕ) :
    (MvPolynomial.esymm σ R d).IsHomogeneous d := by
  classical
  rw [MvPolynomial.esymm]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht ↦ ?_
  have hcard : t.card = d := (Finset.mem_powersetCard.mp ht).2
  have hprod := MvPolynomial.IsHomogeneous.prod t
    (fun i ↦ (MvPolynomial.X i : MvPolynomial σ R))
    (fun _ ↦ 1) (fun i _ ↦ MvPolynomial.isHomogeneous_X R i)
  simpa [hcard] using hprod

/-- When $d \le |\sigma|$ and the coefficient ring $R$ is nontrivial, `MvPolynomial.esymm σ R d`
is nonzero. -/
theorem esymm_ne_zero_of_le {σ R : Type*} [Fintype σ] [CommSemiring R] [Nontrivial R] {d : ℕ}
    (hd : d ≤ Fintype.card σ) : MvPolynomial.esymm σ R d ≠ 0 := by
  classical
  intro h0
  have hsupp : (MvPolynomial.esymm σ R d).support = ∅ := by
    rw [h0, MvPolynomial.support_zero]
  rw [MvPolynomial.support_esymm, Finset.image_eq_empty] at hsupp
  obtain ⟨t, _, htcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset σ)) (by simpa using hd)
  have hmem : t ∈ (Finset.univ : Finset σ).powersetCard d :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, htcard⟩
  rw [hsupp] at hmem
  exact Finset.notMem_empty t hmem

/-- The assignment $j \mapsto e_j \in \mathbb{Z}[X_0, \dots, X_{k-1}]$ is injective on
$\{0, \dots, k\}$. -/
theorem esymm_injOn_Iic (k : ℕ) :
    Set.InjOn (MvPolynomial.esymm (Fin k) ℤ) (Set.Iic k) := by
  intro i hi j hj hij
  have hik : i ≤ Fintype.card (Fin k) := by simpa using hi
  have hne : MvPolynomial.esymm (Fin k) ℤ i ≠ 0 := esymm_ne_zero_of_le hik
  have hhom_i : (MvPolynomial.esymm (Fin k) ℤ i).IsHomogeneous i :=
    esymm_isHomogeneous (Fin k) ℤ i
  have hhom_j : (MvPolynomial.esymm (Fin k) ℤ i).IsHomogeneous j := by
    rw [hij]
    exact esymm_isHomogeneous (Fin k) ℤ j
  exact hhom_i.inj_right hhom_j hne

/-- Evaluating a degree-`d` homogeneous polynomial at a scaled vector `fun i ↦ c * x i` multiplies
the value by `c ^ d`. -/
theorem eval₂_isHomogeneous_smul {σ A R : Type*} [CommSemiring A] [CommSemiring R]
    (g : A →+* R) {f : MvPolynomial σ A} {d : ℕ} (hf : f.IsHomogeneous d) (c : R)
    (x : σ → R) :
    f.eval₂ g (fun i ↦ c * x i) = c ^ d * f.eval₂ g x := by
  classical
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : ∑ i ∈ m.support, m i = d := (hf.degree_eq_sum_deg_support hm).symm
  have hprod : (∏ i ∈ m.support, (c * x i) ^ m i) =
      c ^ d * ∏ i ∈ m.support, x i ^ m i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

/-- Evaluating `MvPolynomial.esymm σ A d` at `fun i ↦ c * x i` multiplies the evaluation by
`c ^ d`. -/
theorem esymm_eval₂_smul {σ A R : Type*} [Fintype σ] [CommSemiring A] [CommSemiring R]
    (g : A →+* R) (d : ℕ) (c : R) (x : σ → R) :
    (MvPolynomial.esymm σ A d).eval₂ g (fun i ↦ c * x i) =
      c ^ d * (MvPolynomial.esymm σ A d).eval₂ g x :=
  eval₂_isHomogeneous_smul g (esymm_isHomogeneous σ A d) c x

/-! ### Prime-Power Inclusion–Exclusion Between `strongTotient` and `weakTotient` -/

private lemma sum_powerset_image_eq {α β : Type*} [DecidableEq β]
    {J : Finset α} (e : α → β) (hinj : Set.InjOn e (J : Set α)) (F : Finset β → ℤ) :
    ∑ H ∈ (J.image e).powerset with H.Nonempty, (-1 : ℤ) ^ (H.card + 1) * F H =
      ∑ G ∈ J.powerset with G.Nonempty, (-1 : ℤ) ^ (G.card + 1) * F (G.image e) := by
  classical
  symm
  refine Finset.sum_bij (fun G _ ↦ G.image e) (fun G hG ↦ ?_) (fun G₁ hG₁ G₂ hG₂ heq ↦ ?_)
    (fun H hH ↦ ?_) (fun G hG ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hG ⊢
    exact ⟨Finset.image_subset_image hG.1, hG.2.image e⟩
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hG₁ hG₂
    ext x
    constructor
    · intro hx
      have hex : e x ∈ G₂.image e := heq ▸ Finset.mem_image_of_mem e hx
      rcases Finset.mem_image.mp hex with ⟨y, hy, hyx⟩
      rwa [← hinj (hG₂.1 hy) (hG₁.1 hx) hyx]
    · intro hx
      have hex : e x ∈ G₁.image e := heq.symm ▸ Finset.mem_image_of_mem e hx
      rcases Finset.mem_image.mp hex with ⟨y, hy, hyx⟩
      rwa [← hinj (hG₁.1 hy) (hG₂.1 hx) hyx]
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hH
    refine ⟨J.filter (fun j ↦ e j ∈ H), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      obtain ⟨f, hfH⟩ := hH.2
      rcases Finset.mem_image.mp (hH.1 hfH) with ⟨j, hjJ, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hjJ, hfH⟩⟩
    · ext f
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨j, ⟨_, hjH⟩, rfl⟩
        exact hjH
      · intro hfH
        rcases Finset.mem_image.mp (hH.1 hfH) with ⟨j, hjJ, rfl⟩
        exact ⟨j, ⟨hjJ, hfH⟩, rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hG
    rw [Finset.card_image_of_injOn (hinj.mono hG.1)]

/-- **Prime-power inclusion–exclusion for strong symmetric totients**: for a nonempty subset
$J \subseteq \{0, \dots, k\}$, prime $p$, and $r > 0$,
$\phi_J(p^r) = \sum_{\emptyset \ne G \subseteq J} (-1)^{|G| + 1} \varphi_G(p^r)$. -/
theorem strongTotient_prime_pow_eq_sum_weakTotient {k p r : ℕ} {J : Finset ℕ}
    (hJne : J.Nonempty) (hJk : ∀ j ∈ J, j ≤ k) (hp : p.Prime) (hr : 0 < r) :
    (strongTotient k J (p ^ r) : ℤ) =
      ∑ G ∈ J.powerset with G.Nonempty,
        (-1 : ℤ) ^ (G.card + 1) * (weakTotient k G (p ^ r) : ℤ) := by
  have hsys := MvPolynomial.sysStrongTotient_prime_pow_eq_sum_sysWeakTotient
    (F := symmSystem k J) (hJne.image _) hp hr
  rw [← strongTotient_def] at hsys
  rw [hsys, symmSystem_def]
  have hinj : Set.InjOn (MvPolynomial.esymm (Fin k) ℤ) (J : Set ℕ) :=
    (esymm_injOn_Iic k).mono fun j hj ↦ hJk j hj
  simpa only [weakTotient_def, symmSystem_def] using
    sum_powerset_image_eq (MvPolynomial.esymm (Fin k) ℤ) hinj
      (fun H ↦ (MvPolynomial.sysWeakTotient H (p ^ r) : ℤ))

/-- **Prime-power inclusion–exclusion duality for weak symmetric totients**: for a nonempty subset
$J \subseteq \{0, \dots, k\}$, prime $p$, and $r > 0$,
$\varphi_J(p^r) = \sum_{\emptyset \ne G \subseteq J} (-1)^{|G| + 1} \phi_G(p^r)$. -/
theorem weakTotient_prime_pow_eq_sum_strongTotient {k p r : ℕ} {J : Finset ℕ}
    (hJne : J.Nonempty) (hJk : ∀ j ∈ J, j ≤ k) (hp : p.Prime) (hr : 0 < r) :
    (weakTotient k J (p ^ r) : ℤ) =
      ∑ G ∈ J.powerset with G.Nonempty,
        (-1 : ℤ) ^ (G.card + 1) * (strongTotient k G (p ^ r) : ℤ) := by
  have hsys := MvPolynomial.sysWeakTotient_prime_pow_eq_sum_sysStrongTotient
    (F := symmSystem k J) (hJne.image _) hp hr
  rw [← weakTotient_def] at hsys
  rw [hsys, symmSystem_def]
  have hinj : Set.InjOn (MvPolynomial.esymm (Fin k) ℤ) (J : Set ℕ) :=
    (esymm_injOn_Iic k).mono fun j hj ↦ hJk j hj
  simpa only [strongTotient_def, symmSystem_def] using
    sum_powerset_image_eq (MvPolynomial.esymm (Fin k) ℤ) hinj
      (fun H ↦ (MvPolynomial.sysStrongTotient H (p ^ r) : ℤ))

/-! ### Unit-Scaling Invariance and Fiber Counting on Homogeneous Systems -/

private lemma coprime_unit_pow_mul_iff {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) (d : ℕ) (z : ZMod n) :
    Nat.Coprime (((u : ZMod n) ^ d) * z).val n ↔ Nat.Coprime z.val n := by
  rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]
  rw [← Units.val_pow_eq_pow_val]
  constructor
  · intro h
    have h' := ((u ^ d)⁻¹).isUnit.mul h
    rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h'
  · intro h
    exact (u ^ d).isUnit.mul h

/-- Scaling by a unit $u \in (\mathbb{Z}/n\mathbb{Z})^\times$ bijects solutions of a homogeneous
polynomial-coprime linear congruence $\sum a_i x_i = b$ onto solutions of $\sum a_i y_i = u b$. -/
theorem card_filter_homogeneous_linear_mul_unit {k n : ℕ} [NeZero n]
    {F : Finset (MvPolynomial (Fin k) ℤ)} (hF : ∀ f ∈ F, ∃ d, f.IsHomogeneous d)
    (a : Fin k → ZMod n) (b : ZMod n) (u : (ZMod n)ˣ) :
    ((Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
        (∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n)) x).val n) ∧
          ∑ i, a i * x i = b).card =
      ((Finset.univ : Finset (Fin k → ZMod n)).filter fun y ↦
        (∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n)) y).val n) ∧
          ∑ i, a i * y i = (u : ZMod n) * b).card := by
  have hlin (c : ZMod n) (x : Fin k → ZMod n) :
      ∑ i, a i * (c * x i) = c * ∑ i, a i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hhom_cop (v : (ZMod n)ˣ) (x : Fin k → ZMod n) :
      (∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n))
        (fun i ↦ (v : ZMod n) * x i)).val n) ↔
      (∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n)) x).val n) := by
    refine forall₂_congr fun f hf ↦ ?_
    obtain ⟨d, hfd⟩ := hF f hf
    rw [eval₂_isHomogeneous_smul (Int.castRingHom (ZMod n)) hfd (v : ZMod n) x]
    exact coprime_unit_pow_mul_iff v d _
  refine Finset.card_bij (fun x _ i ↦ (u : ZMod n) * x i) (fun x hx ↦ ?_)
    (fun x₁ _ x₂ _ h ↦ ?_) (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨(hhom_cop u x).mpr hx.1, by rw [hlin, hx.2]⟩
  · ext i
    have hi := congrFun h i
    have hi' := congrArg (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) hi
    rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
      one_mul] at hi'
    exact hi'
  · refine ⟨fun i ↦ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * y i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨(hhom_cop u⁻¹ y).mpr hy.1, ?_⟩
      rw [hlin, hy.2, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · ext i
      change (u : ZMod n) * (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * y i) = y i
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- For every elementary symmetric system indexed by `J`, the number of `strongTotient` tuples with
coordinate sum `∑ i, x i = b` is constant across all units `b : (ZMod n)ˣ`. -/
theorem card_filter_symmSystem_sum_eq_const {k n : ℕ} [NeZero n] (J : Finset ℕ)
    (b c : (ZMod n)ˣ) :
    ((Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
        (∀ j ∈ J, Nat.Coprime
          ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n) ∧
          ∑ i, x i = (b : ZMod n)).card =
      ((Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
        (∀ j ∈ J, Nat.Coprime
          ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n) ∧
          ∑ i, x i = (c : ZMod n)).card := by
  have hF : ∀ f ∈ symmSystem k J, ∃ d, f.IsHomogeneous d := by
    intro f hf
    rcases Finset.mem_image.mp (by simpa [symmSystem_def] using hf) with ⟨d, _, rfl⟩
    exact ⟨d, esymm_isHomogeneous (Fin k) ℤ d⟩
  have hbij := card_filter_homogeneous_linear_mul_unit hF (fun _ ↦ 1) (c : ZMod n) (b * c⁻¹)
  have hmul : ((b * c⁻¹ : (ZMod n)ˣ) : ZMod n) * (c : ZMod n) = (b : ZMod n) := by
    rw [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [hmul] at hbij
  simpa only [one_mul, symmSystem_def, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] using hbij.symm

private lemma isUnit_sum_of_mem_symmSystem {k n : ℕ} [NeZero n] {J : Finset ℕ}
    (hJ1 : 1 ∈ J) {x : Fin k → ZMod n}
    (hx : ∀ j ∈ J, Nat.Coprime
      ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n) :
    IsUnit (∑ i, x i) := by
  have hx1 := hx 1 hJ1
  rw [MvPolynomial.esymm_one, MvPolynomial.eval₂_sum] at hx1
  simp only [MvPolynomial.eval₂_X] at hx1
  rw [← ZMod.natCast_zmod_val (∑ i, x i), ZMod.isUnit_iff_coprime]
  exact hx1

private lemma symmSystem_eq_biUnion_fiber {k n : ℕ} [NeZero n] {J : Finset ℕ} (hJ1 : 1 ∈ J) :
    ((Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦ ∀ j ∈ J, Nat.Coprime
      ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n) =
      Finset.univ.biUnion fun u : (ZMod n)ˣ ↦
        ((Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
          (∀ j ∈ J, Nat.Coprime
            ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n) ∧
          ∑ i, x i = (u : ZMod n)) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
  exact ⟨fun hx ↦ ⟨(isUnit_sum_of_mem_symmSystem hJ1 hx).unit, hx, rfl⟩,
    fun ⟨_, hx, _⟩ ↦ hx⟩

private lemma symmSystem_fiber_pairwiseDisjoint (k n : ℕ) [NeZero n] (J : Finset ℕ) :
    Set.PairwiseDisjoint (Finset.univ : Finset (ZMod n)ˣ) fun u : (ZMod n)ˣ ↦
      ((Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
        (∀ j ∈ J, Nat.Coprime
          ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n) ∧
        ∑ i, x i = (u : ZMod n)) := by
  intro u₁ _ u₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have heq : (u₁ : ZMod n) = (u₂ : ZMod n) :=
    (Finset.mem_filter.mp hx1).2.2.symm.trans (Finset.mem_filter.mp hx2).2.2
  exact hne (Units.ext heq)

/-- When `1 ∈ J` and `[NeZero n]`, each unit fiber of `strongTotient k J n` along `∑ i, x i = c`
has cardinality `strongTotient k J n / n.totient`. -/
theorem card_filter_symmSystem_sum_mul_totient {k n : ℕ} [NeZero n] {J : Finset ℕ}
    (hJ1 : 1 ∈ J) (c : (ZMod n)ˣ) :
    ((Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
        (∀ j ∈ J, Nat.Coprime
          ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n) ∧
          ∑ i, x i = (c : ZMod n)).card * n.totient = strongTotient k J n := by
  classical
  let fib (u : (ZMod n)ˣ) : Finset (Fin k → ZMod n) :=
    (Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
      (∀ j ∈ J, Nat.Coprime
        ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n) ∧
        ∑ i, x i = (u : ZMod n)
  calc
    (fib c).card * n.totient
      = (fib c).card * (Finset.univ : Finset (ZMod n)ˣ).card := by
          rw [Finset.card_univ, ZMod.card_units_eq_totient]
    _ = ∑ u : (ZMod n)ˣ, (fib u).card := by
          rw [Finset.sum_congr rfl fun u _ ↦ card_filter_symmSystem_sum_eq_const J u c,
            Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Finset.univ.biUnion fib).card := by
          rw [Finset.card_biUnion fun u₁ _ u₂ _ hne ↦
            symmSystem_fiber_pairwiseDisjoint k n J (Finset.mem_univ u₁) (Finset.mem_univ u₂) hne]
    _ = strongTotient k J n := by
          rw [← symmSystem_eq_biUnion_fiber hJ1, ← strongTotient_eq_card_zmod]

/-- Whenever `1 ∈ J`, Euler's totient `n.totient` divides `strongTotient k J n`. -/
theorem totient_dvd_strongTotient {k n : ℕ} {J : Finset ℕ} (hJ1 : 1 ∈ J) :
    n.totient ∣ strongTotient k J n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnz : NeZero n := ⟨hn⟩
    have h := card_filter_symmSystem_sum_mul_totient (k := k) hJ1 (1 : (ZMod n)ˣ)
    exact ⟨_, h.symm.trans (mul_comm _ _)⟩

/-! ### Generalized Menon's Identity for `strongTotient` -/

/-- **Menon's identity for strong symmetric totients (`CommRing` form)**: for `[NeZero n]`,
`1 ∈ J`, and any function `f : ℕ → R` into a commutative ring `R`,
$\sum_{x \in S} f(\gcd(\sum x_i - 1, n)) =
  \sum_{d \mid n} (\phi_J(n) / \varphi(d)) (\mu * f)(d)$. -/
theorem strongTotient_menon_identity_commRing {R : Type*} [CommRing R] {k n : ℕ} [NeZero n]
    {J : Finset ℕ} (hJ1 : 1 ∈ J) (f : ℕ → R) :
    ∑ x ∈ (Finset.univ : Finset (Fin k → ZMod n)).filter (fun x ↦
        ∀ j ∈ J, Nat.Coprime
          ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n),
        f (Nat.gcd ((∑ i, x i) - 1).val n) =
      ∑ d ∈ n.divisors, ((strongTotient k J n / d.totient : ℕ) : R) *
        ∑ y ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius y.1 : R) * f y.2 := by
  classical
  let S : Finset (Fin k → ZMod n) :=
    Finset.univ.filter fun x ↦ ∀ j ∈ J, Nat.Coprime
      ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n
  let fib (a : (ZMod n)ˣ) : Finset (Fin k → ZMod n) :=
    (Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
      (∀ j ∈ J, Nat.Coprime
        ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n) ∧
        ∑ i, x i = (a : ZMod n)
  let q : ℕ := (fib 1).card
  have hq_mul : q * n.totient = strongTotient k J n :=
    card_filter_symmSystem_sum_mul_totient (k := k) (n := n) hJ1 (1 : (ZMod n)ˣ)
  have hsum_split :
      ∑ x ∈ S, f (Nat.gcd ((∑ i, x i) - 1).val n) =
        (q : R) * ∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n) - 1).val n) := by
    calc
      ∑ x ∈ S, f (Nat.gcd ((∑ i, x i) - 1).val n)
        = ∑ a : (ZMod n)ˣ, ∑ x ∈ fib a, f (Nat.gcd ((∑ i, x i) - 1).val n) := by
            conv_lhs => rw [show S = Finset.univ.biUnion fib from symmSystem_eq_biUnion_fiber hJ1]
            exact Finset.sum_biUnion fun u₁ _ u₂ _ hne ↦
              symmSystem_fiber_pairwiseDisjoint k n J
                (Finset.mem_univ u₁) (Finset.mem_univ u₂) hne
      _ = ∑ a : (ZMod n)ˣ, ∑ _x ∈ fib a, f (Nat.gcd ((a : ZMod n) - 1).val n) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
            rw [(Finset.mem_filter.mp hx).2.2]
      _ = ∑ a : (ZMod n)ˣ, (q : R) * f (Nat.gcd ((a : ZMod n) - 1).val n) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul, card_filter_symmSystem_sum_eq_const J a 1]
      _ = (q : R) * ∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n) - 1).val n) := by
            rw [Finset.mul_sum]
  rw [show ((Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
      ∀ j ∈ J, Nat.Coprime
        ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n) = S from rfl]
  rw [hsum_split, Nat.sum_comp_gcd_zmod_unit_sub_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdtot_pos : 0 < d.totient := Nat.totient_pos.mpr hd_pos
  have hdtot_dvd : d.totient ∣ n.totient := Nat.totient_dvd_of_dvd hdn
  have hq_div : q * (n.totient / d.totient) = strongTotient k J n / d.totient := by
    apply Nat.eq_div_of_mul_eq_left hdtot_pos.ne'
    calc
      q * (n.totient / d.totient) * d.totient
        = q * ((n.totient / d.totient) * d.totient) := mul_assoc _ _ _
      _ = q * n.totient := by rw [Nat.div_mul_cancel hdtot_dvd]
      _ = strongTotient k J n := hq_mul
  rw [← mul_assoc, ← Nat.cast_mul, hq_div]

/-- **Menon's identity for strong symmetric totients (characteristic-zero field form)**: for
`[Field R]`, `[CharZero R]`, `[NeZero n]`, `1 ∈ J`, and `f : ℕ → R`,
$\sum_{x \in S} f(\gcd(\sum x_i - 1, n)) =
  \phi_J(n) \sum_{d \mid n} \frac{(\mu * f)(d)}{\varphi(d)}$. -/
theorem strongTotient_menon_identity {R : Type*} [Field R] [CharZero R] {k n : ℕ} [NeZero n]
    {J : Finset ℕ} (hJ1 : 1 ∈ J) (f : ℕ → R) :
    ∑ x ∈ (Finset.univ : Finset (Fin k → ZMod n)).filter (fun x ↦
        ∀ j ∈ J, Nat.Coprime
          ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n),
        f (Nat.gcd ((∑ i, x i) - 1).val n) =
      (strongTotient k J n : R) * ∑ d ∈ n.divisors,
        (∑ y ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius y.1 : R) * f y.2) /
          (d.totient : R) := by
  rw [strongTotient_menon_identity_commRing hJ1 f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have htot_ne : (d.totient : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
  have hdvd : d.totient ∣ strongTotient k J n :=
    (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)).trans (totient_dvd_strongTotient hJ1)
  rw [Nat.cast_div hdvd htot_ne, div_mul_eq_mul_div, mul_div_assoc']

/-- **Menon's identity for strong symmetric totients (canonical-representative form)**: evaluates
the summand at `Nat.gcd ((∑ i, x i).val - 1) n`. -/
theorem strongTotient_menon_identity_val {R : Type*} [Field R] [CharZero R] {k n : ℕ} [NeZero n]
    {J : Finset ℕ} (hJ1 : 1 ∈ J) (f : ℕ → R) :
    ∑ x ∈ (Finset.univ : Finset (Fin k → ZMod n)).filter (fun x ↦
        ∀ j ∈ J, Nat.Coprime
          ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n),
        f (Nat.gcd ((∑ i, x i).val - 1) n) =
      (strongTotient k J n : R) * ∑ d ∈ n.divisors,
        (∑ y ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius y.1 : R) * f y.2) /
          (d.totient : R) := by
  rw [← strongTotient_menon_identity (k := k) hJ1 f]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨u, hu⟩ := isUnit_sum_of_mem_symmSystem hJ1 (Finset.mem_filter.mp hx).2
  rw [← hu]
  by_cases hn1 : n = 1
  · subst hn1
    simp
  · have hu_ne : (u : ZMod n) ≠ 0 := by
      intro h0
      have h10 : ((1 : ℕ) : ZMod n) = 0 := by
        calc
          ((1 : ℕ) : ZMod n) = ((u * u⁻¹ : (ZMod n)ˣ) : ZMod n) := by
            rw [mul_inv_cancel, Units.val_one, Nat.cast_one]
          _ = (u : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := Units.val_mul u u⁻¹
          _ = 0 := by rw [h0, zero_mul]
      exact hn1 (Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 n).mp h10))
    have hu_pos : 0 < (u : ZMod n).val := by
      refine Nat.pos_of_ne_zero fun hv ↦ hu_ne ?_
      rw [← ZMod.natCast_zmod_val (u : ZMod n), hv, Nat.cast_zero]
    have hu_lt : (u : ZMod n).val < n := ZMod.val_lt (u : ZMod n)
    have hval : ((u : ZMod n) - 1).val = (u : ZMod n).val - 1 := by
      calc
        ((u : ZMod n) - 1).val
          = (((u : ZMod n).val : ZMod n) - ((1 : ℕ) : ZMod n)).val := by
              rw [ZMod.natCast_zmod_val, Nat.cast_one]
        _ = (((u : ZMod n).val - 1 : ℕ) : ZMod n).val := by
              rw [Nat.cast_sub hu_pos]
        _ = (u : ZMod n).val - 1 := ZMod.val_natCast_of_lt (by omega)
    rw [hval]

/-- **Menon's identity for strong symmetric totients (`ArithmeticFunction` form)**: for
`f : ArithmeticFunction R`, writes the right-hand side via Dirichlet convolution
`ArithmeticFunction.moebius * f`. -/
theorem strongTotient_menon_identity_arith {R : Type*} [Field R] [CharZero R] {k n : ℕ}
    [NeZero n] {J : Finset ℕ} (hJ1 : 1 ∈ J) (f : ArithmeticFunction R) :
    ∑ x ∈ (Finset.univ : Finset (Fin k → ZMod n)).filter (fun x ↦
        ∀ j ∈ J, Nat.Coprime
          ((MvPolynomial.esymm (Fin k) ℤ j).eval₂ (Int.castRingHom (ZMod n)) x).val n),
        f (Nat.gcd ((∑ i, x i) - 1).val n) =
      (strongTotient k J n : R) * ∑ d ∈ n.divisors,
        ((ArithmeticFunction.moebius : ArithmeticFunction R) * f) d / (d.totient : R) := by
  simpa [ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply] using
    strongTotient_menon_identity (k := k) hJ1 (f : ℕ → R)

/-! ### Symmetry $\phi_{\{i, k\}}(n) = \phi_{\{k - i, k\}}(n)$ and Tóth's Product Formula -/

private lemma esymm_top_eval₂ {R : Type*} [CommRing R] (k : ℕ) (x : Fin k → R) :
    (MvPolynomial.esymm (Fin k) ℤ k).eval₂ (Int.castRingHom R) x = ∏ r : Fin k, x r := by
  classical
  have hpow : (Finset.univ : Finset (Fin k)).powersetCard k = {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hs ↦ Finset.eq_univ_of_card s (by simpa using hs),
      fun hs ↦ by rw [hs, Finset.card_univ, Fintype.card_fin]⟩
  rw [MvPolynomial.esymm, hpow, Finset.sum_singleton, MvPolynomial.eval₂_prod]
  simp

private lemma esymm_compl_units {R : Type*} [CommRing R] {k i : ℕ} (hik : i ≤ k)
    (u : Fin k → Rˣ) :
    (MvPolynomial.esymm (Fin k) ℤ (k - i)).eval₂ (Int.castRingHom R)
        (fun r ↦ (((u r)⁻¹ : Rˣ) : R)) =
      (∏ r : Fin k, (((u r)⁻¹ : Rˣ) : R)) *
        (MvPolynomial.esymm (Fin k) ℤ i).eval₂ (Int.castRingHom R) (fun r ↦ (u r : R)) := by
  classical
  rw [MvPolynomial.esymm, MvPolynomial.esymm, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum,
    Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun t _ ↦ tᶜ) (fun t ht ↦ ?_)
    (fun _ _ _ _ h ↦ by simpa using congrArg compl h) (fun s hs ↦ ?_) (fun t _ ↦ ?_)
  · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht ⊢
    rw [Finset.card_compl, Fintype.card_fin, ht]
  · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    refine ⟨sᶜ, ?_, compl_compl s⟩
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_compl,
      Fintype.card_fin, hs]
    omega
  · simp only [MvPolynomial.eval₂_prod, MvPolynomial.eval₂_X]
    have hsplit : (∏ r : Fin k, (((u r)⁻¹ : Rˣ) : R)) =
        (∏ r ∈ tᶜ, (((u r)⁻¹ : Rˣ) : R)) * ∏ r ∈ t, (((u r)⁻¹ : Rˣ) : R) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ t)]
      rfl
    rw [hsplit, mul_assoc, ← Finset.prod_mul_distrib]
    have hone : (∏ r ∈ t, (((u r)⁻¹ : Rˣ) : R) * (u r : R)) = 1 := by
      refine Finset.prod_eq_one fun r _ ↦ ?_
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hone, mul_one]

private lemma strongTotient_pair_top_eq_card_units (k i n : ℕ) [NeZero n] :
    strongTotient k {i, k} n =
      ((Finset.univ : Finset (Fin k → (ZMod n)ˣ)).filter fun u ↦
        IsUnit ((MvPolynomial.esymm (Fin k) ℤ i).eval₂ (Int.castRingHom (ZMod n))
          (fun r ↦ (u r : ZMod n)))).card := by
  rw [strongTotient_eq_card_zmod]
  refine Finset.card_bij
    (fun x hx r ↦ IsUnit.unit (by
      have hxk : Nat.Coprime
          ((MvPolynomial.esymm (Fin k) ℤ k).eval₂ (Int.castRingHom (ZMod n)) x).val n :=
        (Finset.mem_filter.mp hx).2 k (Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
      rw [esymm_top_eval₂, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, IsUnit.prod_iff]
        at hxk
      exact hxk r (Finset.mem_univ r)))
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun u hu ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hxi := hx i (Finset.mem_insert_self i _)
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val] at hxi
    convert hxi using 2
    ext r
    simp
  · ext r
    have hr := congrArg (fun v : Fin k → (ZMod n)ˣ ↦ (v r : ZMod n)) h
    simpa using hr
  · refine ⟨fun r ↦ (u r : ZMod n), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, true_and] at hu ⊢
      refine ⟨?_, ?_⟩
      · rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      · rw [esymm_top_eval₂, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, IsUnit.prod_iff]
        exact fun r _ ↦ (u r).isUnit
    · ext r
      simp

/-- **Index-reflection symmetry**: for $i \le k$ and any modulus $n$,
$\phi_{\{i, k\}}(n) = \phi_{\{k - i, k\}}(n)$. -/
theorem strongTotient_pair_symm (k i n : ℕ) (hik : i ≤ k) :
    strongTotient k {i, k} n = strongTotient k {k - i, k} n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnz : NeZero n := ⟨hn⟩
    rw [strongTotient_pair_top_eq_card_units, strongTotient_pair_top_eq_card_units]
    refine Finset.card_bij (fun u _ r ↦ (u r)⁻¹) (fun u hu ↦ ?_)
      (fun u₁ _ u₂ _ h ↦ ?_) (fun v hv ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [esymm_compl_units hik u]
      have hprod : IsUnit (∏ r : Fin k, (((u r)⁻¹ : (ZMod n)ˣ) : ZMod n)) :=
        IsUnit.prod_iff.mpr fun r _ ↦ (u r)⁻¹.isUnit
      exact hprod.mul hu
    · ext r
      exact Units.ext_iff.mp (inv_inj.mp (congrFun h r))
    · refine ⟨fun r ↦ (v r)⁻¹, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have hksub : k - (k - i) = i := Nat.sub_sub_self hik
        have hcomp := esymm_compl_units (k := k) (i := k - i) (Nat.sub_le k i) v
        rw [hksub] at hcomp
        rw [hcomp]
        have hprod : IsUnit (∏ r : Fin k, (((v r)⁻¹ : (ZMod n)ˣ) : ZMod n)) :=
          IsUnit.prod_iff.mpr fun r _ ↦ (v r)⁻¹.isUnit
        exact hprod.mul hv
      · ext r
        simp

private noncomputable def unitZeroSumCount (p m : ℕ) [NeZero p] : ℕ :=
  ((Finset.univ : Finset (Fin m → (ZMod p)ˣ)).filter fun u ↦
    ∑ i : Fin m, (u i : ZMod p) = 0).card

private lemma unitZeroSumCount_zero (p : ℕ) [NeZero p] : unitZeroSumCount p 0 = 1 := by
  rw [unitZeroSumCount]
  have hsub : ((Finset.univ : Finset (Fin 0 → (ZMod p)ˣ)).filter fun u ↦
      ∑ i : Fin 0, (u i : ZMod p) = 0) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ ↦ Finset.sum_empty
  rw [hsub, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]

private lemma unitZeroSumCount_add_succ {p : ℕ} [Fact p.Prime] (m : ℕ) :
    unitZeroSumCount p m + unitZeroSumCount p (m + 1) = (p - 1) ^ m := by
  have hrec :
      unitZeroSumCount p (m + 1) =
        ((Finset.univ : Finset (Fin m → (ZMod p)ˣ)).filter fun v ↦
          ∑ i : Fin m, (v i : ZMod p) ≠ 0).card := by
    rw [unitZeroSumCount]
    refine Finset.card_bij (fun u _ i ↦ u i.succ) (fun u hu ↦ ?_)
      (fun u₁ hu₁ u₂ hu₂ h ↦ ?_) (fun v hv ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [Fin.sum_univ_succ] at hu
      have h0 : ∑ i : Fin m, ((u i.succ : (ZMod p)ˣ) : ZMod p) =
          -((u 0 : (ZMod p)ˣ) : ZMod p) :=
        eq_neg_of_add_eq_zero_right hu
      rw [h0, neg_ne_zero]
      exact (u 0).isUnit.ne_zero
    · simp only [Finset.mem_filter] at hu₁ hu₂
      rw [Fin.sum_univ_succ] at hu₁ hu₂
      ext i
      refine Fin.cases ?_ (fun j ↦ congrArg Units.val (congrFun h j)) i
      have h1 : ((u₁ 0 : (ZMod p)ˣ) : ZMod p) =
          -∑ j : Fin m, ((u₁ j.succ : (ZMod p)ˣ) : ZMod p) :=
        eq_neg_of_add_eq_zero_left hu₁.2
      have h2 : ((u₂ 0 : (ZMod p)ˣ) : ZMod p) =
          -∑ j : Fin m, ((u₂ j.succ : (ZMod p)ˣ) : ZMod p) :=
        eq_neg_of_add_eq_zero_left hu₂.2
      rw [h1, h2]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [congrFun h j]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      let u0 : (ZMod p)ˣ := Units.mk0 (-∑ i : Fin m, (v i : ZMod p)) (neg_ne_zero.mpr hv)
      refine ⟨Fin.cons u0 v, ?_, ?_⟩
      · simp only [Finset.mem_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        refine ⟨Finset.mem_univ _, ?_⟩
        change (u0 : ZMod p) + ∑ i : Fin m, (v i : ZMod p) = 0
        simp [u0]
      · ext i
        simp
  rw [hrec, unitZeroSumCount, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fun, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, Fintype.card_fin]

private lemma prime_mul_unitZeroSumCount {p : ℕ} [Fact p.Prime] (m : ℕ) :
    (p : ℤ) * (unitZeroSumCount p m : ℤ) =
      ((p : ℤ) - 1) ^ m + ((p : ℤ) - 1) * (-1 : ℤ) ^ m := by
  induction m with
  | zero =>
    rw [unitZeroSumCount_zero, pow_zero, pow_zero]
    ring
  | succ m ih =>
    have hrec := congrArg (Nat.cast : ℕ → ℤ) (unitZeroSumCount_add_succ (p := p) m)
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one] at hrec
    have hstep : (unitZeroSumCount p (m + 1) : ℤ) =
        ((p : ℤ) - 1) ^ m - (unitZeroSumCount p m : ℤ) := by
      linarith
    rw [hstep, mul_sub, ih, pow_succ, pow_succ]
    ring

private lemma strongTotient_one_k_prime {p k : ℕ} (hp : p.Prime) :
    (p : ℤ) * (strongTotient k {1, k} p : ℤ) =
      ((p : ℤ) - 1) * (((p : ℤ) - 1) ^ k - (-1 : ℤ) ^ k) := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have hnz : NeZero p := ⟨hp.ne_zero⟩
  have hcount :
      strongTotient k {1, k} p =
        ((Finset.univ : Finset (Fin k → (ZMod p)ˣ)).filter fun u ↦
          ∑ i : Fin k, (u i : ZMod p) ≠ 0).card := by
    rw [strongTotient_pair_top_eq_card_units]
    refine congrArg Finset.card (Finset.filter_congr fun u _ ↦ ?_)
    rw [MvPolynomial.esymm_one, MvPolynomial.eval₂_sum]
    simp only [MvPolynomial.eval₂_X]
    exact isUnit_iff_ne_zero
  have hadd : strongTotient k {1, k} p + unitZeroSumCount p k = (p - 1) ^ k := by
    rw [hcount, unitZeroSumCount, add_comm, Finset.card_filter_add_card_filter_not,
      Finset.card_univ, Fintype.card_fun, ZMod.card_units_eq_totient, Nat.totient_prime hp,
      Fintype.card_fin]
  have haddZ := congrArg (Nat.cast : ℕ → ℤ) hadd
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one] at haddZ
  have hsub : (strongTotient k {1, k} p : ℤ) =
      ((p : ℤ) - 1) ^ k - (unitZeroSumCount p k : ℤ) := by
    linarith
  rw [hsub, mul_sub, prime_mul_unitZeroSumCount k]
  ring

/-- **Tóth's product formula for $\phi_{\{1, k\}}(n)$**: for every $k \ge 1$ and $n \in \mathbb{N}$
over any characteristic-zero field $R$,
$\phi_{\{1, k\}}(n) = n^k \prod_{p \mid n} (1 - 1/p)((1 - 1/p)^k - (-1)^k / p^k)$. -/
theorem strongTotient_one_k_eq_mul_prod {R : Type*} [Field R] [CharZero R]
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (strongTotient k {1, k} n : R) =
      (n : R) ^ k * ∏ p ∈ n.primeFactors,
        (1 - 1 / (p : R)) * ((1 - 1 / (p : R)) ^ k - (-1 : R) ^ k / (p : R) ^ k) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zero_pow hk.ne']
  · have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have heuler := MvPolynomial.cast_sysStrongTotient_eq_mul_prod (R := R) (symmSystem k {1, k}) n
    rw [← strongTotient_def, Fintype.card_fin] at heuler
    rw [heuler]
    congr 1
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ne : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hpow := MvPolynomial.sysStrongTotient_prime_pow (symmSystem k {1, k}) hp_prime one_pos
    rw [← strongTotient_def, ← esymmUnionCount_def, Fintype.card_fin, pow_one] at hpow
    simp only [Nat.sub_self, zero_mul, pow_zero, one_mul] at hpow
    have hle : MvPolynomial.sysUnionRootCount (symmSystem k {1, k}) p ≤ p ^ k := by
      simpa [Fintype.card_fin] using MvPolynomial.sysUnionRootCount_le (symmSystem k {1, k}) p
    have hpowR := congrArg (Nat.cast : ℕ → R) hpow
    rw [esymmUnionCount_def, Nat.cast_sub hle, Nat.cast_pow] at hpowR
    have hpkR := congrArg (Int.cast : ℤ → R) (strongTotient_one_k_prime (k := k) hp_prime)
    push_cast at hpkR
    have h1 : 1 - (MvPolynomial.sysUnionRootCount (symmSystem k {1, k}) p : R) / (p : R) ^ k =
        (strongTotient k {1, k} p : R) / (p : R) ^ k := by
      have hpk_ne : (p : R) ^ k ≠ 0 := pow_ne_zero k hp_ne
      rw [hpowR, sub_div, div_self hpk_ne]
    rw [h1]
    have hdiv : (strongTotient k {1, k} p : R) / (p : R) ^ k =
        ((p : R) * (strongTotient k {1, k} p : R)) / (p : R) ^ (k + 1) := by
      rw [pow_succ']
      field_simp
    rw [hdiv, hpkR, one_sub_div hp_ne, div_pow]
    field_simp
    rw [pow_succ']
    ring

/-- **Tóth's product formula for $\phi_{\{k - 1, k\}}(n)$**: for every $k \ge 1$ and
$n \in \mathbb{N}$ over any characteristic-zero field $R$,
$\phi_{\{k - 1, k\}}(n) = n^k \prod_{p \mid n} (1 - 1/p)((1 - 1/p)^k - (-1)^k / p^k)$. -/
theorem strongTotient_pred_k_eq_mul_prod {R : Type*} [Field R] [CharZero R]
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (strongTotient k {k - 1, k} n : R) =
      (n : R) ^ k * ∏ p ∈ n.primeFactors,
        (1 - 1 / (p : R)) * ((1 - 1 / (p : R)) ^ k - (-1 : R) ^ k / (p : R) ^ k) := by
  rw [← strongTotient_pair_symm k 1 n hk]
  exact strongTotient_one_k_eq_mul_prod hk n

/-! ### Euler Product Formula for $\phi_{\{1, 2\}}(n)$ -/

/-- The quadratic-character correction term $h_k(p)$ appearing in the Euler factor of
$\phi_{\{1, 2\}}(n)$ for odd $n$ and $k \ge 2$ (taking value $0$ when $p$ is not prime). -/
noncomputable def hFactor (k p : ℕ) : ℝ :=
  if hp : p.Prime then
    if Even k then
      (p : ℝ) ^ ((k - 2) / 2) *
          (@legendreSym p ⟨hp⟩ ((-1) ^ (k / 2) * (1 - (Nat.gcd k p : ℤ))) : ℝ) -
        (p : ℝ) ^ ((k - 2) / 2) *
          (@legendreSym p ⟨hp⟩ ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1)) : ℝ)
    else
      (p : ℝ) ^ ((k - 3) / 2) *
          (@legendreSym p ⟨hp⟩ ((-1) ^ ((k - 1) / 2) * (k : ℤ)) : ℝ) -
        (p : ℝ) ^ ((k - 1) / 2) *
          (@legendreSym p ⟨hp⟩ ((-1) ^ ((k - 1) / 2) * (1 - (Nat.gcd (k - 1) p : ℤ))) : ℝ)
  else 0

/-- Definitional unfolding of `hFactor`. -/
lemma hFactor_def (k p : ℕ) :
    hFactor k p =
      if hp : p.Prime then
        if Even k then
          (p : ℝ) ^ ((k - 2) / 2) *
              (@legendreSym p ⟨hp⟩ ((-1) ^ (k / 2) * (1 - (Nat.gcd k p : ℤ))) : ℝ) -
            (p : ℝ) ^ ((k - 2) / 2) *
              (@legendreSym p ⟨hp⟩ ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1)) : ℝ)
        else
          (p : ℝ) ^ ((k - 3) / 2) *
              (@legendreSym p ⟨hp⟩ ((-1) ^ ((k - 1) / 2) * (k : ℤ)) : ℝ) -
            (p : ℝ) ^ ((k - 1) / 2) *
              (@legendreSym p ⟨hp⟩ ((-1) ^ ((k - 1) / 2) * (1 - (Nat.gcd (k - 1) p : ℤ))) : ℝ)
      else 0 := rfl

/-- Evaluation of `hFactor` when `p` is prime (`[Fact p.Prime]`) and `k` is even. -/
lemma hFactor_even {k p : ℕ} [Fact p.Prime] (hk : Even k) :
    hFactor k p =
      (p : ℝ) ^ ((k - 2) / 2) *
          (legendreSym p ((-1) ^ (k / 2) * (1 - (Nat.gcd k p : ℤ))) : ℝ) -
        (p : ℝ) ^ ((k - 2) / 2) *
          (legendreSym p ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1)) : ℝ) := by
  rw [hFactor_def, dite_eq_left (Fact.out : p.Prime), ite_eq_left hk]

/-- Evaluation of `hFactor` when `p` is prime (`[Fact p.Prime]`) and `k` is odd. -/
lemma hFactor_odd {k p : ℕ} [Fact p.Prime] (hk : Odd k) :
    hFactor k p =
      (p : ℝ) ^ ((k - 3) / 2) *
          (legendreSym p ((-1) ^ ((k - 1) / 2) * (k : ℤ)) : ℝ) -
        (p : ℝ) ^ ((k - 1) / 2) *
          (legendreSym p ((-1) ^ ((k - 1) / 2) * (1 - (Nat.gcd (k - 1) p : ℤ))) : ℝ) := by
  rw [hFactor_def, dite_eq_left (Fact.out : p.Prime), ite_eq_right (Nat.not_even_iff_odd.mpr hk)]

private lemma esymmZeroCount_singleton_one (k r : ℕ) (hk : 0 < k) [NeZero r] :
    esymmZeroCount k {1} r = r ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [esymmZeroCount_eq_card_zmod, Nat.succ_sub_one]
  trans (Finset.univ : Finset (Fin m → ZMod r)).card
  · refine Finset.card_bij (fun x _ i ↦ x i.succ) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun y _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, forall_eq, true_and,
        MvPolynomial.esymm_one, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_X] at hx₁ hx₂
      rw [Fin.sum_univ_succ] at hx₁ hx₂
      ext i
      refine Fin.cases ?_ (fun j ↦ congrFun h j) i
      rw [eq_neg_of_add_eq_zero_left hx₁, eq_neg_of_add_eq_zero_left hx₂]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ congrFun h j
    · refine ⟨Fin.cons (-∑ i, y i) y, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, forall_eq, true_and]
        rw [MvPolynomial.esymm_one, MvPolynomial.eval₂_sum]
        simp [Fin.sum_univ_succ]
      · ext i
        simp
  · rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma powerset_nonempty_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    (({a, b} : Finset α).powerset.filter Finset.Nonempty) = {{a}, {b}, {a, b}} := by
  classical
  ext G
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hG, hneG⟩
    by_cases ha : a ∈ G <;> by_cases hb : b ∈ G
    · right; right
      ext x
      constructor
      · intro hx; exact hG hx
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha
        · rw [Finset.mem_singleton.mp hx']; exact hb
    · left
      ext x
      constructor
      · intro hx
        rcases Finset.mem_insert.mp (hG hx) with rfl | hx'
        · exact Finset.mem_singleton_self _
        · exact False.elim (hb (Finset.mem_singleton.mp hx' ▸ hx))
      · intro hx; rw [Finset.mem_singleton.mp hx]; exact ha
    · right; left
      ext x
      constructor
      · intro hx
        rcases Finset.mem_insert.mp (hG hx) with rfl | hx'
        · exact False.elim (ha hx)
        · exact hx'
      · intro hx; rw [Finset.mem_singleton.mp hx]; exact hb
    · exfalso
      obtain ⟨x, hx⟩ := hneG
      rcases Finset.mem_insert.mp (hG hx) with rfl | hx'
      · exact ha hx
      · exact hb (Finset.mem_singleton.mp hx' ▸ hx)
  · rintro (rfl | rfl | rfl)
    · exact ⟨by simp, Finset.singleton_nonempty _⟩
    · exact ⟨by simp, Finset.singleton_nonempty _⟩
    · exact ⟨Finset.Subset.rfl, Finset.insert_nonempty _ _⟩

private lemma esymmUnionCount_one_two_eq_int {k r : ℕ} (hk : 2 ≤ k) [NeZero r] :
    (esymmUnionCount k {1, 2} r : ℤ) =
      (esymmZeroCount k {1} r : ℤ) + (esymmZeroCount k {2} r : ℤ) -
        (esymmZeroCount k {1, 2} r : ℤ) := by
  classical
  let e1 : MvPolynomial (Fin k) ℤ := MvPolynomial.esymm (Fin k) ℤ 1
  let e2 : MvPolynomial (Fin k) ℤ := MvPolynomial.esymm (Fin k) ℤ 2
  have h12 : e1 ≠ e2 := by
    intro heq
    have hinj := esymm_injOn_Iic k (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) heq
    omega
  have hsys12 : symmSystem k {1, 2} = {e1, e2} := by
    rw [symmSystem_def, Finset.image_insert, Finset.image_singleton]
  have hsys1 : symmSystem k {1} = {e1} := by
    rw [symmSystem_def, Finset.image_singleton]
  have hsys2 : symmSystem k {2} = {e2} := by
    rw [symmSystem_def, Finset.image_singleton]
  have hnot1 : ({e1} : Finset (MvPolynomial (Fin k) ℤ)) ∉
      ({{e2}, {e1, e2}} : Finset (Finset (MvPolynomial (Fin k) ℤ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact h12 (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self e1))
    · exact h12.symm (Finset.mem_singleton.mp
        (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e2)))
  have hnot2 : ({e2} : Finset (MvPolynomial (Fin k) ℤ)) ≠ {e1, e2} := by
    intro h
    exact h12 (Finset.mem_singleton.mp (h ▸ Finset.mem_insert_self e1 {e2}))
  have hie := MvPolynomial.sysUnionRootCount_eq_sum_sysZeroCount (symmSystem k {1, 2}) (r := r)
  rw [← esymmUnionCount_def, hsys12, powerset_nonempty_pair h12, Finset.sum_insert hnot1,
    Finset.sum_pair hnot2] at hie
  simp only [Finset.card_singleton, Finset.card_pair h12] at hie
  rw [hie, ← hsys12, ← hsys1, ← hsys2, ← esymmZeroCount_def, ← esymmZeroCount_def,
    ← esymmZeroCount_def]
  ring

/-- **Euler product formula for $\phi_{\{1, 2\}}(n)$ (repaired)**: for $k \ge 2$ and every
odd $n \in \mathbb{N}$,
$\phi_{\{1, 2\}}(n) = n^k \prod_{p \mid n}
  (1 - \frac{1}{p} - \frac{p - 1}{p^2} + (p - 1)\frac{h_k(p)}{p^k})$. -/
theorem strongTotient_one_two_odd {k n : ℕ} (hk : 2 ≤ k) (hn : Odd n) :
    (strongTotient k {1, 2} n : ℝ) =
      (n : ℝ) ^ k * ∏ p ∈ n.primeFactors,
        (1 - 1 / (p : ℝ) - ((p : ℝ) - 1) / (p : ℝ) ^ 2 +
          ((p : ℝ) - 1) * hFactor k p / (p : ℝ) ^ k) := by
  have hne : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have heuler := MvPolynomial.cast_sysStrongTotient_eq_mul_prod (R := ℝ) (symmSystem k {1, 2}) n
  rw [← strongTotient_def] at heuler
  simp_rw [← esymmUnionCount_def, Fintype.card_fin] at heuler
  rw [heuler]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hfp : Fact p.Prime := ⟨hp_prime⟩
  have hnz : NeZero p := ⟨hp_prime.ne_zero⟩
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    exact hn.not_two_dvd_nat hp_dvd
  have hp2 : 2 < p := lt_of_le_of_ne hp_prime.two_le hp_ne2.symm
  have hp_neR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hunion : (esymmUnionCount k {1, 2} p : ℤ) =
      (p : ℤ) ^ (k - 1) + (esymmZeroCount k {2} p : ℤ) - (esymmZeroCount k {1, 2} p : ℤ) := by
    rw [esymmUnionCount_one_two_eq_int hk, esymmZeroCount_singleton_one k p (by omega),
      Nat.cast_pow]
  have hn2 := sysZeroCount_esymm_two_odd_prime hp2 (by omega : 1 < k)
  rw [← symmSystem_def, ← esymmZeroCount_def] at hn2
  have hn12 := sysZeroCount_esymm_one_two_odd_prime hp2 (by omega : 1 < k)
  rw [← symmSystem_def, ← esymmZeroCount_def] at hn12
  have hunionR := congrArg (Int.cast : ℤ → ℝ) hunion
  rw [hn2, hn12] at hunionR
  have hk_pow : (p : ℝ) ^ k = (p : ℝ) ^ 2 * (p : ℝ) ^ (k - 2) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hk1_pow : (p : ℝ) ^ (k - 1) = (p : ℝ) * (p : ℝ) ^ (k - 2) := by
    rw [← pow_succ', show (k - 2) + 1 = k - 1 by omega]
  by_cases hke : Even k
  · rw [ite_eq_left hke, ite_eq_left hke] at hunionR
    push_cast at hunionR
    rw [hunionR, hFactor_even hke]
    have hsplit : (1 : ℝ) - ((p : ℝ) ^ (k - 1) + ((p : ℝ) ^ (k - 1) +
        ((p : ℝ) - 1) * (p : ℝ) ^ ((k - 2) / 2) *
          (legendreSym p ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1)) : ℝ)) -
        ((p : ℝ) ^ (k - 2) + ((p : ℝ) - 1) * (p : ℝ) ^ ((k - 2) / 2) *
          (legendreSym p ((-1) ^ (k / 2) * (1 - (Nat.gcd k p : ℤ))) : ℝ))) / (p : ℝ) ^ k =
        1 - (p : ℝ) ^ (k - 1) / (p : ℝ) ^ k - ((p : ℝ) ^ (k - 1) - (p : ℝ) ^ (k - 2)) /
          (p : ℝ) ^ k + ((p : ℝ) - 1) * ((p : ℝ) ^ ((k - 2) / 2) *
            (legendreSym p ((-1) ^ (k / 2) * (1 - (Nat.gcd k p : ℤ))) : ℝ) -
            (p : ℝ) ^ ((k - 2) / 2) *
            (legendreSym p ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1)) : ℝ)) / (p : ℝ) ^ k := by
      ring
    rw [hsplit, hk1_pow, hk_pow]
    field_simp
  · have hko : Odd k := Nat.not_even_iff_odd.mp hke
    rw [ite_eq_right hke, ite_eq_right hke] at hunionR
    push_cast at hunionR
    rw [hunionR, hFactor_odd hko]
    have hsplit : (1 : ℝ) - ((p : ℝ) ^ (k - 1) + ((p : ℝ) ^ (k - 1) +
        ((p : ℝ) - 1) * (p : ℝ) ^ ((k - 1) / 2) *
          (legendreSym p ((-1) ^ ((k - 1) / 2) * (1 - (Nat.gcd (k - 1) p : ℤ))) : ℝ)) -
        ((p : ℝ) ^ (k - 2) + ((p : ℝ) - 1) * (p : ℝ) ^ ((k - 3) / 2) *
          (legendreSym p ((-1) ^ ((k - 1) / 2) * (k : ℤ)) : ℝ))) / (p : ℝ) ^ k =
        1 - (p : ℝ) ^ (k - 1) / (p : ℝ) ^ k - ((p : ℝ) ^ (k - 1) - (p : ℝ) ^ (k - 2)) /
          (p : ℝ) ^ k + ((p : ℝ) - 1) * ((p : ℝ) ^ ((k - 3) / 2) *
            (legendreSym p ((-1) ^ ((k - 1) / 2) * (k : ℤ)) : ℝ) -
            (p : ℝ) ^ ((k - 1) / 2) *
            (legendreSym p ((-1) ^ ((k - 1) / 2) * (1 - (Nat.gcd (k - 1) p : ℤ))) : ℝ)) /
            (p : ℝ) ^ k := by
      ring
    rw [hsplit, hk1_pow, hk_pow]
    field_simp

/-- Combined odd-$n$ Euler product (`strongTotient_one_two_odd`) and $n = 2^l$ closed form
(`strongTotient_one_two_two_pow`) for $\phi_{\{1, 2\}}(n)$. -/
theorem strongTotient_one_two_odd_and_two_pow {k n l : ℕ} (hk : 2 ≤ k) (hn : Odd n)
    (hl : 0 < l) :
    ((strongTotient k {1, 2} n : ℝ) =
      (n : ℝ) ^ k * ∏ p ∈ n.primeFactors,
        (1 - 1 / (p : ℝ) - ((p : ℝ) - 1) / (p : ℝ) ^ 2 +
          ((p : ℝ) - 1) * hFactor k p / (p : ℝ) ^ k)) ∧
    ((strongTotient k {1, 2} (2 ^ l) : ℝ) =
      (2 : ℝ) ^ (l * k) * (1 / 4 - 1 / (2 * (√2) ^ k) * Real.sin (k * Real.pi / 4))) :=
  ⟨strongTotient_one_two_odd hk hn, strongTotient_one_two_two_pow (by omega) hl⟩

/-! ### Compiling Counterexamples for the Unamended Odd-$k$ `hFactor` Expression -/

/-- Verbatim unamended expression for $h_k(p)$ printed in the source paper, using $(-1)^k$ and
$\gcd(k - 1, n)$ in the odd-$k$ second term (taking value $0$ when $p$ is not prime). -/
noncomputable def sourceHFactor (k p n : ℕ) : ℝ :=
  if hp : p.Prime then
    if Even k then
      (p : ℝ) ^ ((k - 2) / 2) *
          (@legendreSym p ⟨hp⟩ ((-1) ^ (k / 2) * (1 - (Nat.gcd k p : ℤ))) : ℝ) -
        (p : ℝ) ^ ((k - 2) / 2) *
          (@legendreSym p ⟨hp⟩ ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1)) : ℝ)
    else
      (p : ℝ) ^ ((k - 3) / 2) *
          (@legendreSym p ⟨hp⟩ ((-1) ^ ((k - 1) / 2) * (k : ℤ)) : ℝ) -
        (p : ℝ) ^ ((k - 1) / 2) *
          (@legendreSym p ⟨hp⟩ ((-1) ^ k * (1 - (Nat.gcd (k - 1) n : ℤ))) : ℝ)
  else 0

/-- Definitional unfolding of `sourceHFactor`. -/
lemma sourceHFactor_def (k p n : ℕ) :
    sourceHFactor k p n =
      if hp : p.Prime then
        if Even k then
          (p : ℝ) ^ ((k - 2) / 2) *
              (@legendreSym p ⟨hp⟩ ((-1) ^ (k / 2) * (1 - (Nat.gcd k p : ℤ))) : ℝ) -
            (p : ℝ) ^ ((k - 2) / 2) *
              (@legendreSym p ⟨hp⟩ ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1)) : ℝ)
        else
          (p : ℝ) ^ ((k - 3) / 2) *
              (@legendreSym p ⟨hp⟩ ((-1) ^ ((k - 1) / 2) * (k : ℤ)) : ℝ) -
            (p : ℝ) ^ ((k - 1) / 2) *
              (@legendreSym p ⟨hp⟩ ((-1) ^ k * (1 - (Nat.gcd (k - 1) n : ℤ))) : ℝ)
      else 0 := rfl

private lemma sourceHFactor_odd {k p n : ℕ} [Fact p.Prime] (hk : Odd k) :
    sourceHFactor k p n =
      (p : ℝ) ^ ((k - 3) / 2) *
          (legendreSym p ((-1) ^ ((k - 1) / 2) * (k : ℤ)) : ℝ) -
        (p : ℝ) ^ ((k - 1) / 2) *
          (legendreSym p ((-1) ^ k * (1 - (Nat.gcd (k - 1) n : ℤ))) : ℝ) := by
  rw [sourceHFactor_def, dite_eq_left (Fact.out : p.Prime),
    ite_eq_right (Nat.not_even_iff_odd.mpr hk)]

private lemma legendreSym_five_two :
    @legendreSym 5 ⟨by decide⟩ 2 = -1 := by
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

private lemma legendreSym_three_two :
    @legendreSym 3 ⟨by decide⟩ 2 = -1 := by
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

private lemma legendreSym_three_neg_two :
    @legendreSym 3 ⟨by decide⟩ (-2) = 1 := by
  rw [legendreSym.mod 3 (-2)]
  have hmod : ((-2 : ℤ) % (3 : ℕ)) = 1 := by decide
  rw [hmod, legendreSym.at_one]

private lemma abs_legendreSym_le_one (p : ℕ) [Fact p.Prime] (a : ℤ) :
    |((legendreSym p a : ℤ) : ℝ)| ≤ 1 := by
  have hle : |legendreSym p a| ≤ 1 := by
    by_cases ha : (a : ZMod p) = 0
    · rw [(legendreSym.eq_zero_iff p a).mpr ha]
      norm_num
    · rcases legendreSym.eq_one_or_neg_one p ha with h | h <;> rw [h] <;> norm_num
  exact_mod_cast hle

/-- **Erratum counterexample at $(k, n) = (7, 15)$**: $k = 7 \ge 2$ is odd and $n = 15$ is odd,
yet replacing $\gcd(6, 5) = 1$ with $\gcd(6, 15) = 3$ alters the $p = 5$ Euler factor so the
unamended product formula disagrees with $\phi_{\{1, 2\}}(15)$. -/
theorem erratum_three_counterexample_k7_n15 :
    (strongTotient 7 {1, 2} 15 : ℝ) ≠
      (15 : ℝ) ^ 7 * ∏ p ∈ (15 : ℕ).primeFactors,
        (1 - 1 / (p : ℝ) - ((p : ℝ) - 1) / (p : ℝ) ^ 2 +
          ((p : ℝ) - 1) * sourceHFactor 7 p 15 / (p : ℝ) ^ 7) := by
  rw [strongTotient_one_two_odd (by decide : 2 ≤ 7) (by decide : Odd 15)]
  have hpf15 : (15 : ℕ).primeFactors = {3, 5} := by
    have h15 : (15 : ℕ) = 3 * 5 := by norm_num
    have h3 : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors (by decide)
    have h5 : (5 : ℕ).primeFactors = {5} := Nat.Prime.primeFactors (by decide)
    rw [h15, Nat.primeFactors_mul (by decide) (by decide), h3, h5]
    rfl
  rw [hpf15]
  have h35 : (3 : ℕ) ∉ ({5} : Finset ℕ) := by decide
  rw [Finset.prod_insert h35, Finset.prod_singleton, Finset.prod_insert h35, Finset.prod_singleton]
  have hf3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hf5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h3eq : sourceHFactor 7 3 15 = hFactor 7 3 := by
    rw [sourceHFactor_odd (by decide : Odd 7), hFactor_odd (by decide : Odd 7)]
    have hgcd3 : Nat.gcd (7 - 1) 3 = 3 := by decide
    have hgcd15 : Nat.gcd (7 - 1) 15 = 3 := by decide
    have hm7 : (-1 : ℤ) ^ 7 = (-1 : ℤ) ^ ((7 - 1) / 2) := by decide
    rw [hgcd3, hgcd15, hm7]
  have h3_ne :
      (1 - 1 / (3 : ℝ) - ((3 : ℝ) - 1) / (3 : ℝ) ^ 2 +
        ((3 : ℝ) - 1) * hFactor 7 3 / (3 : ℝ) ^ 7) ≠ 0 := by
    rw [hFactor_odd (by decide : Odd 7)]
    have h1 := abs_legendreSym_le_one 3 ((-1) ^ ((7 - 1) / 2) * (7 : ℤ))
    have h2 := abs_legendreSym_le_one 3 ((-1) ^ ((7 - 1) / 2) * (1 - (Nat.gcd (7 - 1) 3 : ℤ)))
    rw [abs_le] at h1 h2
    norm_num at h1 h2 ⊢
    nlinarith
  have h5_ne : sourceHFactor 7 5 15 ≠ hFactor 7 5 := by
    rw [sourceHFactor_odd (by decide : Odd 7), hFactor_odd (by decide : Odd 7)]
    have hgcd5 : Nat.gcd (7 - 1) 5 = 1 := by decide
    have hgcd15 : Nat.gcd (7 - 1) 15 = 3 := by decide
    have harg1 : (-1 : ℤ) ^ ((7 - 1) / 2) * (1 - (1 : ℤ)) = 0 := by decide
    have harg2 : (-1 : ℤ) ^ 7 * (1 - (3 : ℤ)) = 2 := by decide
    rw [hgcd5, hgcd15]
    norm_num [harg1, harg2, legendreSym.at_zero, legendreSym_five_two]
  have hf5_ne :
      (1 - 1 / (5 : ℝ) - ((5 : ℝ) - 1) / (5 : ℝ) ^ 2 +
        ((5 : ℝ) - 1) * hFactor 7 5 / (5 : ℝ) ^ 7) ≠
      (1 - 1 / (5 : ℝ) - ((5 : ℝ) - 1) / (5 : ℝ) ^ 2 +
        ((5 : ℝ) - 1) * sourceHFactor 7 5 15 / (5 : ℝ) ^ 7) := by
    intro heq
    apply h5_ne
    linarith
  rw [h3eq]
  intro heq
  apply hf5_ne
  have h15_ne : (15 : ℝ) ^ 7 ≠ 0 := by norm_num
  exact mul_left_cancel₀ h3_ne (mul_left_cancel₀ h15_ne heq)

/-- **Erratum counterexample at $(k, n) = (13, 3)$**: $k = 13 \ge 2$ is odd ($13 \equiv 1 \pmod 4$)
and $n = 3$ is an odd prime, so $\gcd(12, 3) = \gcd(12, 3) = 3$, yet $(-1)^{13} = -1 \ne 1 =
(-1)^{(13 - 1)/2}$ reverses the sign in the second Legendre symbol, causing the unamended
formula to disagree with $\phi_{\{1, 2\}}(3)$. -/
theorem erratum_three_counterexample_k13_n3 :
    (strongTotient 13 {1, 2} 3 : ℝ) ≠
      (3 : ℝ) ^ 13 * ∏ p ∈ (3 : ℕ).primeFactors,
        (1 - 1 / (p : ℝ) - ((p : ℝ) - 1) / (p : ℝ) ^ 2 +
          ((p : ℝ) - 1) * sourceHFactor 13 p 3 / (p : ℝ) ^ 13) := by
  rw [strongTotient_one_two_odd (by decide : 2 ≤ 13) (by decide : Odd 3)]
  have hpf3 : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors (by decide)
  rw [hpf3, Finset.prod_singleton, Finset.prod_singleton]
  have hf3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdiff : sourceHFactor 13 3 3 ≠ hFactor 13 3 := by
    rw [sourceHFactor_odd (by decide : Odd 13), hFactor_odd (by decide : Odd 13)]
    have hgcd : Nat.gcd (13 - 1) 3 = 3 := by decide
    have harg1 : (-1 : ℤ) ^ ((13 - 1) / 2) * (1 - (3 : ℤ)) = -2 := by decide
    have harg2 : (-1 : ℤ) ^ 13 * (1 - (3 : ℤ)) = 2 := by decide
    rw [hgcd]
    norm_num [harg1, harg2, legendreSym_three_neg_two, legendreSym_three_two]
    intro h
    linarith
  intro heq
  apply hdiff
  have h3_ne : (3 : ℝ) ^ 13 ≠ 0 := by norm_num
  have heq' := mul_left_cancel₀ h3_ne heq
  linarith

end Papers.arxiv_2511_19502
