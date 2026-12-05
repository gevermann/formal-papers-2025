module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen-Yu Chi, Ming Hsuan Kang, Yu Hsuan
   Hsieh, "Algebraic Constructions of Universal Cycles on Grassmannians G_q(2,n)",
   arXiv:2510.13717v1, https://arxiv.org/abs/2510.13717v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13717.ProductSystem
public import Papers.arxiv_2510_13717.TraceDual

import Mathlib.FieldTheory.Finite.Basic

/-!
# Algebraic Universal Cycles on Grassmannians and Trace-Dual Criterion

This module develops Section 4 and the Additional Remark on $G_q(2, 5) / G_q(3, 5)$ dual
universality of `arXiv:2510.13717` under standard Lean axioms.

## Main declarations

* `prodUnits`, `betaSeq`, `cyclePlane`: cyclic product sequence $\beta_i$ and $2$-plane cycle
  $W_i = \mathrm{span}_F\{\beta_{i+1}, \beta_i\}$.
* `IsUniversalCycle`, `universalCycle_of_ratioCover`, `universalCycle_of_odd`,
  `exists_universalCycle_of_odd`: main universal cycle theorem for odd $n$ with
  $\gcd(n, q(q^2 - 1)) = 1$.
* `uniformity_cyclePlane`, `permutation_invariance_cyclePlane`, `exists_strictPeriod_rescaling`:
  uniformity over $G_q(1, n)$, permutation invariance, and strict-period scalar normalization.
* `localTriplePlane`, `cycleThreePlane`, `isUniversalCycle_cycleThreePlane_iff`: trace-dual
  universality criterion on $G_q(3, 5)$.

## Source correspondence

* Section 4 ("Constructing the Cycle", Theorem "Universal Cycles for Odd $n$") and Additional
  Remark of `arXiv:2510.13717`.
-/

public section

namespace Papers.arxiv_2510_13717

open scoped MatrixGroups

section CyclicProductSequence

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- Product $\prod_{j = 0}^{r - 1} c_j \in E^\times$ of a representative tuple
$c : \mathrm{Fin}\, r \to E^\times \setminus F^\times$. -/
def prodUnits {r : ℕ} (c : Fin r → NonBaseField F E) : Eˣ :=
  ∏ j : Fin r, nonBaseFieldToUnit F E (c j)

/-- Unfolding characterization of `prodUnits`. -/
theorem prodUnits_def {r : ℕ} (c : Fin r → NonBaseField F E) :
    prodUnits F E c = ∏ j : Fin r, nonBaseFieldToUnit F E (c j) := by rfl

/-- Permuting the factors of `c` preserves `prodUnits`. -/
theorem prodUnits_comp_perm {r : ℕ} (c : Fin r → NonBaseField F E) (σ : Equiv.Perm (Fin r)) :
    prodUnits F E (c ∘ σ) = prodUnits F E c := by
  rw [prodUnits_def, prodUnits_def]
  exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- A non-base element $z \in E \setminus F$ together with $1$ forms an $F$-linearly independent
pair. -/
theorem linearIndependent_nonBase_one (z : NonBaseField F E) :
    LinearIndependent F ![z.1, (1 : E)] :=
  linearIndependent_pair_of_div_notMem F E one_ne_zero (by simpa using z.2)

section BetaSeqPlanes

variable {r : ℕ} (hr : 0 < r) (c : Fin r → NonBaseField F E)

/-- Cyclic product sequence $\beta_0 = 1$, $\beta_{i + 1} = \beta_i c_{i \bmod r}$ in $E^\times$.
-/
def betaSeq : ℕ → Eˣ
  | 0 => 1
  | i + 1 => betaSeq i * nonBaseFieldToUnit F E (c ⟨i % r, Nat.mod_lt i hr⟩)

/-- Base value $\beta_0 = 1$ of `betaSeq`. -/
@[simp]
theorem betaSeq_zero : betaSeq F E hr c 0 = 1 := by rfl

/-- Recurrence relation $\beta_{i + 1} = \beta_i c_{i \bmod r}$ of `betaSeq`. -/
@[simp]
theorem betaSeq_succ (i : ℕ) :
    betaSeq F E hr c (i + 1) =
      betaSeq F E hr c i * nonBaseFieldToUnit F E (c ⟨i % r, Nat.mod_lt i hr⟩) := by rfl

/-- Consecutive ratio $\beta_{i + 1} / \beta_i = c_{i \bmod r}$ in $E$. -/
theorem betaSeq_succ_div (i : ℕ) :
    (betaSeq F E hr c (i + 1) : E) / (betaSeq F E hr c i : E) =
      (c ⟨i % r, Nat.mod_lt i hr⟩).1 := by
  rw [betaSeq_succ, Units.val_mul, coe_nonBaseFieldToUnit,
    mul_div_cancel_left₀ _ (Units.ne_zero _)]

private lemma betaSeq_add (i k : ℕ) :
    betaSeq F E hr c (i + k) =
      (∏ j ∈ Finset.range k, nonBaseFieldToUnit F E (c ⟨(i + j) % r, Nat.mod_lt _ hr⟩)) *
        betaSeq F E hr c i := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, betaSeq_succ, ih, Finset.prod_range_succ, mul_right_comm]

/-- Shift identity $\beta_{i + r} = (\prod_j c_j) \beta_i$. -/
theorem betaSeq_add_r (i : ℕ) :
    betaSeq F E hr c (i + r) = prodUnits F E c * betaSeq F E hr c i := by
  rw [betaSeq_add F E hr c i r, prodUnits_def]
  congr 1
  have : NeZero r := ⟨hr.ne'⟩
  let σ : Equiv.Perm (Fin r) := Equiv.addLeft ⟨i % r, Nat.mod_lt i hr⟩
  rw [← Fin.prod_univ_eq_prod_range
    (fun j ↦ nonBaseFieldToUnit F E (c ⟨(i + j) % r, Nat.mod_lt _ hr⟩))]
  refine Fintype.prod_equiv σ _ _ fun j ↦ ?_
  congr 2; ext; simp [σ, Fin.val_add, Nat.add_mod]

/-- Block-step formula $\beta_{k r + j} = (\prod c)^k \beta_j$. -/
theorem betaSeq_mul_r_add (k j : ℕ) :
    betaSeq F E hr c (k * r + j) = (prodUnits F E c) ^ k * betaSeq F E hr c j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_right_comm, betaSeq_add_r F E hr c, ih, pow_succ', mul_assoc]

/-- Shift identity in $\Gamma = E^\times / F^\times$:
$\gamma(\beta_{i + r}) = \gamma(\prod c) \gamma(\beta_i)$. -/
theorem gammaMk_betaSeq_add_r (i : ℕ) :
    gammaMk F E (betaSeq F E hr c (i + r)) =
      gammaMk F E (prodUnits F E c) * gammaMk F E (betaSeq F E hr c i) := by
  rw [betaSeq_add_r, map_mul]

/-- Every consecutive pair $(\beta_{i + 1}, \beta_i)$ is $F$-linearly independent in $E$. -/
theorem linearIndependent_betaSeq_succ (i : ℕ) :
    LinearIndependent F ![(betaSeq F E hr c (i + 1) : E), (betaSeq F E hr c i : E)] := by
  refine linearIndependent_pair_of_div_notMem F E (Units.ne_zero _) ?_
  rw [betaSeq_succ_div]
  exact (c ⟨i % r, Nat.mod_lt i hr⟩).2

/-- The $2$-subspace $W_i = \mathrm{span}_F\{\beta_{i + 1}, \beta_i\} \in \mathrm{Gr}_F(2, E)$
associated to the cyclic product sequence. -/
noncomputable def cyclePlane (i : ℕ) : Grassmannian F 2 E :=
  spanPairGrassmannian F E (linearIndependent_betaSeq_succ F E hr c i)

/-- Underlying $2$-dimensional submodule of `cyclePlane`. -/
@[simp]
theorem submodule_cyclePlane (i : ℕ) :
    (cyclePlane F E hr c i).submodule =
      Submodule.span F {(betaSeq F E hr c (i + 1) : E), (betaSeq F E hr c i : E)} :=
  submodule_spanPairGrassmannian F E _

/-- Explicit scaling formula $W_i = \beta_i \cdot \mathrm{span}_F\{c_{i \bmod r}, 1\}$. -/
theorem cyclePlane_eq_scale (i : ℕ) :
    cyclePlane F E hr c i =
      scaleGrassmannian F E (betaSeq F E hr c i)
        (spanPairGrassmannian F E
          (linearIndependent_nonBase_one F E (c ⟨i % r, Nat.mod_lt i hr⟩))) := by
  apply Grassmannian.ext
  rw [submodule_cyclePlane, submodule_scaleGrassmannian, submodule_spanPairGrassmannian,
    scaleSubspace_span_pair]
  simp [betaSeq_succ]

/-- Projective ratio of $W_i$ equals the projective ratio class $[c_{i \bmod r}]$. -/
theorem ratioProj_cyclePlane (i : ℕ) :
    ratioProj F E (cyclePlane F E hr c i) = ratioOrbitMk F E (c ⟨i % r, Nat.mod_lt i hr⟩) := by
  rw [cyclePlane_eq_scale, ratioProj_scaleGrassmannian, ratioProj_spanPairGrassmannian]
  simp [pairRatioOrbit_def]

/-- Shift identity $W_{i + r} = \gamma(\prod c) \cdot W_i$ for `cyclePlane`. -/
theorem cyclePlane_add_r (i : ℕ) :
    cyclePlane F E hr c (i + r) =
      gammaScaleGrassmannian F E (gammaMk F E (prodUnits F E c)) (cyclePlane F E hr c i) := by
  apply Grassmannian.ext
  rw [submodule_cyclePlane, gammaScaleGrassmannian_mk, submodule_scaleGrassmannian,
    submodule_cyclePlane, scaleSubspace_span_pair]
  rw [show i + r + 1 = i + 1 + r by omega, betaSeq_add_r, betaSeq_add_r, Units.val_mul,
    Units.val_mul]

/-- When $\gamma(\prod c) = \gamma(\alpha)$, shifting by $r$ scales $W_i$ by $\alpha$. -/
theorem cyclePlane_add_r_of_gammaMk_eq {α : Eˣ}
    (hα : gammaMk F E (prodUnits F E c) = gammaMk F E α) (i : ℕ) :
    cyclePlane F E hr c (i + r) = scaleGrassmannian F E α (cyclePlane F E hr c i) := by
  rw [cyclePlane_add_r, hα, gammaScaleGrassmannian_mk]

/-- Version of `cyclePlane_add_r_of_gammaMk_eq` expressed via `gammaScaleGrassmannian`. -/
theorem cyclePlane_add_r_gammaScale_of_gammaMk_eq {α : Eˣ}
    (hα : gammaMk F E (prodUnits F E c) = gammaMk F E α) (i : ℕ) :
    cyclePlane F E hr c (i + r) =
      gammaScaleGrassmannian F E (gammaMk F E α) (cyclePlane F E hr c i) := by
  rw [cyclePlane_add_r, hα]

/-- Block-step formula $W_{k r + j} = \gamma(\prod c)^k \cdot W_j$. -/
theorem cyclePlane_mul_r_add (k j : ℕ) :
    cyclePlane F E hr c (k * r + j) =
      gammaScaleGrassmannian F E (gammaMk F E (prodUnits F E c) ^ k) (cyclePlane F E hr c j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_right_comm, cyclePlane_add_r, ih, ← gammaScaleGrassmannian_mul,
      ← pow_succ']

/-- Periodicity of `cyclePlane` with period $|\Gamma| r$. -/
theorem cyclePlane_add_period [Finite E] (i : ℕ) :
    cyclePlane F E hr c (i + Nat.card (GammaGroup F E) * r) = cyclePlane F E hr c i := by
  have : Finite (GammaGroup F E) := Finite.of_surjective _ (gammaMk_surjective F E)
  let _ := Fintype.ofFinite (GammaGroup F E)
  rw [Nat.add_comm, cyclePlane_mul_r_add, Nat.card_eq_fintype_card, pow_card_eq_one,
    gammaScaleGrassmannian_one]

end BetaSeqPlanes

end CyclicProductSequence

section UniversalCycles

/-- A sequence $W : \mathbb{N} \to \mathrm{Gr}_F(k, E)$ is a universal cycle of period $N$ if
$W$ is $N$-periodic, $N = |\mathrm{Gr}_F(k, E)|$, and $i \mapsto W_i$ is a bijection from
$\mathrm{Fin}\, N$ onto $\mathrm{Gr}_F(k, E)$. -/
def IsUniversalCycle (F E : Type*) [Field F] [Field E] [Algebra F E] {k : ℕ} (N : ℕ)
    (W : ℕ → Grassmannian F k E) : Prop :=
  (∀ i : ℕ, W (i + N) = W i) ∧ N = Nat.card (Grassmannian F k E) ∧
    Function.Bijective (fun i : Fin N ↦ W i.1)

/-- Characterization of `IsUniversalCycle`. -/
@[simp]
theorem isUniversalCycle_iff (F E : Type*) [Field F] [Field E] [Algebra F E] {k : ℕ} (N : ℕ)
    (W : ℕ → Grassmannian F k E) :
    IsUniversalCycle F E N W ↔
      (∀ i : ℕ, W (i + N) = W i) ∧ N = Nat.card (Grassmannian F k E) ∧
        Function.Bijective (fun i : Fin N ↦ W i.1) :=
  Iff.rfl

/-- Every $k$-subspace appears at a unique index modulo $N$ in a universal cycle. -/
theorem IsUniversalCycle.existsUnique {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k N : ℕ} {W : ℕ → Grassmannian F k E} (hW : IsUniversalCycle F E N W)
    (U : Grassmannian F k E) :
    ∃! i : Fin N, W i.1 = U :=
  hW.2.2.existsUnique U

/-- Multi-period invariance $W_{i + m N} = W_i$ for a universal cycle of period $N$. -/
theorem IsUniversalCycle.periodic_mul {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k N : ℕ} {W : ℕ → Grassmannian F k E} (hW : IsUniversalCycle F E N W) (m i : ℕ) :
    W (i + m * N) = W i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, hW.1, ih]

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

private lemma pow_bijective_of_zpowers_eq_top {Γ : Type*} [Group Γ] [Finite Γ] {γ : Γ}
    (hgen : Subgroup.zpowers γ = ⊤) :
    Function.Bijective (fun k : Fin (Nat.card Γ) ↦ γ ^ k.1) := by
  let _ := Fintype.ofFinite Γ
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [Nat.card_eq_fintype_card]⟩
  have hord : orderOf γ = Nat.card Γ := by
    rw [← Nat.card_zpowers, hgen]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have hle_eq : ∀ a b : Fin (Nat.card Γ),
      a.1 ≤ b.1 → γ ^ a.1 = γ ^ b.1 → a = b := fun a b hle hab ↦
    Fin.ext (by
      have hpow1 : γ ^ (b.1 - a.1) = 1 :=
        mul_left_cancel (a := γ ^ a.1) (by rw [← pow_add, Nat.add_sub_of_le hle, hab, mul_one])
      have hdvd : orderOf γ ∣ b.1 - a.1 := orderOf_dvd_of_pow_eq_one hpow1
      rw [hord] at hdvd
      have := Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le _ _) b.2)
      omega)
  intro k₁ k₂ hk
  rcases le_total k₁.1 k₂.1 with hle | hle
  · exact hle_eq k₁ k₂ hle hk
  · exact (hle_eq k₂ k₁ hle hk.symm).symm

private lemma inj_of_mod_eq_of_gammaScale [Finite E] {r N : ℕ}
    (hodd : Odd (Module.finrank F E)) (hN : N = Nat.card (GammaGroup F E) * r)
    {γ : GammaGroup F E} (hgen : Subgroup.zpowers γ = ⊤) (W : Grassmannian F 2 E)
    {i₁ i₂ : Fin N} (hrem : i₁.1 % r = i₂.1 % r)
    (hW : gammaScaleGrassmannian F E (γ ^ (i₁.1 / r)) W =
      gammaScaleGrassmannian F E (γ ^ (i₂.1 / r)) W) :
    i₁ = i₂ := by
  have : Module.Finite F E := .of_finite
  have : Finite (GammaGroup F E) := Finite.of_surjective _ (gammaMk_surjective F E)
  have h1 : i₁.1 = (i₁.1 / r) * r + i₁.1 % r := (Nat.div_add_mod' i₁.1 r).symm
  have h2 : i₂.1 = (i₂.1 / r) * r + i₁.1 % r := by
    simpa [hrem] using (Nat.div_add_mod' i₂.1 r).symm
  have hk1 : i₁.1 / r < Nat.card (GammaGroup F E) :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hN]; exact i₁.2)
  have hk2 : i₂.1 / r < Nat.card (GammaGroup F E) :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hN]; exact i₂.2)
  have hfix : gammaScaleGrassmannian F E ((γ ^ (i₂.1 / r))⁻¹ * γ ^ (i₁.1 / r)) W = W := by
    rw [gammaScaleGrassmannian_mul, hW, ← gammaScaleGrassmannian_mul, inv_mul_cancel,
      gammaScaleGrassmannian_one]
  have hpow : γ ^ (i₁.1 / r) = γ ^ (i₂.1 / r) :=
    (eq_of_inv_mul_eq_one ((gammaScaleGrassmannian_eq_self_iff F E hodd).mp hfix)).symm
  have hk : i₁.1 / r = i₂.1 / r := congr_arg Fin.val
    ((pow_bijective_of_zpowers_eq_top hgen).injective
      (a₁ := ⟨i₁.1 / r, hk1⟩) (a₂ := ⟨i₂.1 / r, hk2⟩) hpow)
  exact Fin.ext (by rw [h1, h2, hk])

/-- Product formula $|\mathrm{Gr}_F(2, E)| = |\Gamma| \cdot |\mathcal{C}|$ when $[E : F]$ is odd.
-/
theorem card_grassmannian_two_eq_card_gammaGroup_mul_ratioOrbit [Finite E]
    (hodd : Odd (Module.finrank F E)) :
    Nat.card (Grassmannian F 2 E) = Nat.card (GammaGroup F E) * Nat.card (RatioOrbit F E) := by
  have : Module.Finite F E := .of_finite
  have : Finite (RatioOrbit F E) := Finite.of_surjective _ (ratioOrbitMk_surjective F E)
  have := Fintype.ofFinite (RatioOrbit F E)
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (ratioProj F E)).symm, Nat.card_sigma]
  simp_rw [card_ratioProj_fiber_of_odd_finrank F E hodd, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]

/-- Sufficient criterion for `cyclePlane` to form a universal cycle on $\mathrm{Gr}_F(2, E)$:
$[E : F]$ is odd, $c$ maps $\mathrm{Fin}\, r$ bijectively onto $\mathcal{C}$, and
$\gamma(\prod c)$ generates $\Gamma$. -/
theorem universalCycle_of_ratioCover [Finite E] {r : ℕ} (hr : 0 < r)
    (c : Fin r → NonBaseField F E) (hodd : Odd (Module.finrank F E))
    (r_eq : r = Nat.card (RatioOrbit F E))
    (hcov : Function.Bijective (fun i : Fin r ↦ ratioOrbitMk F E (c i)))
    (hgen : Subgroup.zpowers (gammaMk F E (prodUnits F E c)) = ⊤) :
    IsUniversalCycle F E (Nat.card (Grassmannian F 2 E)) (cyclePlane F E hr c) := by
  have : Module.Finite F E := .of_finite
  have : Finite (Grassmannian F 2 E) :=
    Finite.of_equiv _ (grassmannianEquivSubtypeFinrank F E 2).symm
  have := Fintype.ofFinite (Grassmannian F 2 E)
  have hN : Nat.card (Grassmannian F 2 E) = Nat.card (GammaGroup F E) * r := by
    rw [card_grassmannian_two_eq_card_gammaGroup_mul_ratioOrbit F E hodd, r_eq]
  refine ⟨fun i ↦ by rw [hN]; exact cyclePlane_add_period F E hr c i, rfl, ?_⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [Nat.card_eq_fintype_card]⟩
  intro i₁ i₂ hi
  dsimp only at hi
  have hproj := congr_arg (ratioProj F E) hi
  rw [ratioProj_cyclePlane, ratioProj_cyclePlane] at hproj
  have hrem : i₁.1 % r = i₂.1 % r := congr_arg Fin.val (hcov.injective hproj)
  have h1 : i₁.1 = (i₁.1 / r) * r + i₁.1 % r := (Nat.div_add_mod' i₁.1 r).symm
  have h2 : i₂.1 = (i₂.1 / r) * r + i₁.1 % r := by
    simpa [hrem] using (Nat.div_add_mod' i₂.1 r).symm
  rw [h1, h2, cyclePlane_mul_r_add, cyclePlane_mul_r_add] at hi
  exact inj_of_mod_eq_of_gammaScale F E hodd hN hgen (cyclePlane F E hr c (i₁.1 % r)) hrem hi

/-- Main Theorem (Universal Cycles for Odd $n$): if $1 < n = [E : F]$ and
$\gcd(n, q(q^2 - 1)) = 1$, then for any unit $\alpha \in E^\times$ whose class generates
$\Gamma = E^\times / F^\times$, the Section 3 representative system `section3Representatives`
yields a universal cycle on $\mathrm{Gr}_F(2, E)$ with $W_{i + r} = \alpha \cdot W_i$. -/
theorem universalCycle_of_odd [Finite F] [Finite E]
    (hn : 1 < Module.finrank F E)
    (hcop : Nat.Coprime (Module.finrank F E) (Nat.card F * (Nat.card F ^ 2 - 1)))
    {α : Eˣ} (hgen : Subgroup.zpowers (gammaMk F E α) = ⊤) :
    let c := section3Representatives F E (isNonCollapsing_of_coprime F E hcop)
      (gammaMk_ne_one_of_zpowers_eq_top F E hn hgen)
    let hr : 0 < Nat.card (RatioOrbit F E) := pos_card_ratioOrbit_of_one_lt_finrank F E hn
    (∀ i : ℕ, cyclePlane F E hr c (i + Nat.card (RatioOrbit F E)) =
      scaleGrassmannian F E α (cyclePlane F E hr c i)) ∧
    IsUniversalCycle F E (Nat.card (Grassmannian F 2 E)) (cyclePlane F E hr c) := by
  intro c hr
  have hodd : Odd (Module.finrank F E) := odd_finrank_of_coprime F E hcop
  have hnc : IsNonCollapsing F E := isNonCollapsing_of_coprime F E hcop
  have hα : gammaMk F E α ≠ 1 := gammaMk_ne_one_of_zpowers_eq_top F E hn hgen
  have hcov : Function.Bijective (fun i ↦ ratioOrbitMk F E (c i)) :=
    ratioOrbitMk_section3Representatives_bijective F E hnc hα
  have hprod : gammaMk F E (prodUnits F E c) = gammaMk F E α := by
    rw [prodUnits_def]
    exact gammaMk_prod_section3Representatives F E hnc hα
  exact ⟨fun i ↦ cyclePlane_add_r_of_gammaMk_eq F E hr c hprod i,
    universalCycle_of_ratioCover F E hr c hodd rfl hcov (by rw [hprod, hgen])⟩

/-- Existence of a universal cycle on $\mathrm{Gr}_F(2, E)$ when $1 < [E : F]$ and
$\gcd(n, q(q^2 - 1)) = 1$. -/
theorem exists_universalCycle_of_odd [Finite F] [Finite E]
    (hn : 1 < Module.finrank F E)
    (hcop : Nat.Coprime (Module.finrank F E) (Nat.card F * (Nat.card F ^ 2 - 1))) :
    ∃ (α : Eˣ) (W : ℕ → Grassmannian F 2 E),
      Subgroup.zpowers (gammaMk F E α) = ⊤ ∧
      (∀ i : ℕ, W (i + Nat.card (RatioOrbit F E)) = scaleGrassmannian F E α (W i)) ∧
      IsUniversalCycle F E (Nat.card (Grassmannian F 2 E)) W := by
  obtain ⟨α, hgen⟩ := exists_generator_gammaGroup F E
  obtain ⟨hshift, huniv⟩ := universalCycle_of_odd F E hn hcop hgen
  exact ⟨α, _, hgen, hshift, huniv⟩

/-- Uniformity: when $\gamma(\prod c)$ generates $\Gamma$, every line
$L \in \mathrm{Gr}_F(1, E)$ appears as $\mathrm{span}_F\{\beta_i\}$ at exactly $r$ indices in
$\mathrm{Fin}\,(|\Gamma| r)$. -/
theorem uniformity_cyclePlane [Finite E] {r : ℕ} (hr : 0 < r)
    (c : Fin r → NonBaseField F E)
    (hgen : Subgroup.zpowers (gammaMk F E (prodUnits F E c)) = ⊤)
    (L : Grassmannian F 1 E) :
    Nat.card {i : Fin (Nat.card (GammaGroup F E) * r) //
      gammaEquivGrassmannianOne F E (gammaMk F E (betaSeq F E hr c i.1)) = L} = r := by
  have : Finite (GammaGroup F E) := Finite.of_surjective _ (gammaMk_surjective F E)
  let G := Nat.card (GammaGroup F E); let γ := gammaMk F E (prodUnits F E c)
  let gL := (gammaEquivGrassmannianOne F E).symm L
  let ePow : Fin G ≃ GammaGroup F E :=
    Equiv.ofBijective (fun k : Fin G ↦ γ ^ k.1) (pow_bijective_of_zpowers_eq_top hgen)
  let bj : Fin r → GammaGroup F E := fun j ↦ gammaMk F E (betaSeq F E hr c j.1)
  have heqv : {i : Fin (G * r) //
      gammaEquivGrassmannianOne F E (gammaMk F E (betaSeq F E hr c i.1)) = L} ≃ Fin r :=
    { toFun := fun ⟨i, _⟩ ↦ ⟨i.1 % r, Nat.mod_lt i.1 hr⟩
      invFun := fun j ↦
        let k := ePow.symm (gL * (bj j)⁻¹)
        ⟨⟨k.1 * r + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 _)
          (by rw [show k.1 * r + r = (k.1 + 1) * r by ring]
              exact Nat.mul_le_mul_right r k.2)⟩, by
          dsimp only; rw [betaSeq_mul_r_add, map_mul, map_pow]
          have hk : γ ^ k.1 = gL * (bj j)⁻¹ := ePow.apply_symm_apply _
          change gammaEquivGrassmannianOne F E (γ ^ k.1 * bj j) = L
          rw [hk, mul_assoc, inv_mul_cancel, mul_one,
            (gammaEquivGrassmannianOne F E).apply_symm_apply L]⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext <| Fin.ext (by
        let j : Fin r := ⟨i.1 % r, Nat.mod_lt i.1 hr⟩
        let k₀ : Fin G := ⟨i.1 / r, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.2 (mul_comm G r))⟩
        have hdecomp : i.1 = k₀.1 * r + j.1 := (Nat.div_add_mod' i.1 r).symm
        have hi' : γ ^ k₀.1 * bj j = gL := (gammaEquivGrassmannianOne F E).injective (by
          rw [(gammaEquivGrassmannianOne F E).apply_symm_apply L]
          dsimp only [γ, bj, k₀, j]; rw [← map_pow, ← map_mul, ← betaSeq_mul_r_add, ← hdecomp]
          exact hi)
        have hk : ePow.symm (gL * (bj j)⁻¹) = k₀ := ePow.injective (by
          rw [ePow.apply_symm_apply]; change gL * (bj j)⁻¹ = γ ^ k₀.1
          rw [← hi', mul_assoc, mul_inv_cancel, mul_one])
        dsimp only; rw [hk, ← hdecomp])
      right_inv := fun j ↦ Fin.ext (by
        dsimp only
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.2]) }
  rw [Nat.card_congr heqv, Nat.card_fin]

/-- Permutation invariance: permuting the representative tuple `c` by any `σ : Equiv.Perm (Fin r)`
preserves `gammaMk F E (prodUnits F E c)` and the universal cycle property on
$\mathrm{Gr}_F(2, E)$. -/
theorem permutation_invariance_cyclePlane [Finite E] {r : ℕ} (hr : 0 < r)
    (c : Fin r → NonBaseField F E) (hodd : Odd (Module.finrank F E))
    (r_eq : r = Nat.card (RatioOrbit F E))
    (hcov : Function.Bijective (fun i : Fin r ↦ ratioOrbitMk F E (c i)))
    (hgen : Subgroup.zpowers (gammaMk F E (prodUnits F E c)) = ⊤)
    (σ : Equiv.Perm (Fin r)) :
    IsUniversalCycle F E (Nat.card (Grassmannian F 2 E)) (cyclePlane F E hr (c ∘ σ)) ∧
      gammaMk F E (prodUnits F E (c ∘ σ)) = gammaMk F E (prodUnits F E c) := by
  have hprod : prodUnits F E (c ∘ σ) = prodUnits F E c := prodUnits_comp_perm F E c σ
  refine ⟨universalCycle_of_ratioCover F E hr (c ∘ σ) hodd r_eq (hcov.comp σ.bijective)
    (by rw [hprod]; exact hgen), congrArg (gammaMk F E) hprod⟩

/-- Scale an element of $E \setminus F$ by a base-field unit $u \in F^\times$. -/
def smulNonBase (u : Fˣ) (z : NonBaseField F E) : NonBaseField F E :=
  ⟨(u : F) • z.1, by
    rintro ⟨b, hb⟩; refine z.2 ⟨u⁻¹ * b, ?_⟩
    rw [Algebra.smul_def] at hb
    have hu : algebraMap F E (u : F) ≠ 0 := by simp
    rw [Units.val_inv_eq_inv_val, map_mul, map_inv₀, inv_mul_eq_iff_eq_mul₀ hu, hb]⟩

/-- Underlying element in $E$ of `smulNonBase`. -/
@[simp]
theorem coe_smulNonBase (u : Fˣ) (z : NonBaseField F E) :
    (smulNonBase F E u z : E) = (u : F) • z.1 := by rfl

/-- Unit coercion of `smulNonBase`. -/
@[simp]
theorem nonBaseFieldToUnit_smulNonBase (u : Fˣ) (z : NonBaseField F E) :
    nonBaseFieldToUnit F E (smulNonBase F E u z) =
      baseUnitsHom F E u * nonBaseFieldToUnit F E z :=
  Units.ext (by simp [Algebra.smul_def])

/-- Scaling by $u \in F^\times$ preserves the projective ratio class in $\mathcal{C}$. -/
@[simp]
theorem ratioOrbitMk_smulNonBase (u : Fˣ) (z : NonBaseField F E) :
    ratioOrbitMk F E (smulNonBase F E u z) = ratioOrbitMk F E z := by
  let M : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![(u : F), 0], ![0, 1]]
  let A : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero M
    (by rw [Matrix.det_fin_two]; simp [M, u.ne_zero])
  rw [eq_comm, ratioOrbitMk_eq_iff]
  refine ⟨Matrix.ProjGenLinGroup.mk A, ?_⟩
  ext
  have hA : A 0 0 = (u : F) ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  simp [pglMobius_mk, mobiusEval_def, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, Algebra.smul_def]

private lemma prodUnits_update_smulNonBase {r : ℕ} (hr : 0 < r) (c : Fin r → NonBaseField F E)
    (u : Fˣ) :
    prodUnits F E (Function.update c ⟨0, hr⟩ (smulNonBase F E u (c ⟨0, hr⟩))) =
      baseUnitsHom F E u * prodUnits F E c := by
  rw [prodUnits_def, prodUnits_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hr⟩ : Fin r)),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ nonBaseFieldToUnit F E (c j))
      (Finset.mem_univ (⟨0, hr⟩ : Fin r))]
  have hrest :
      (∏ j ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r),
        nonBaseFieldToUnit F E
          (Function.update c ⟨0, hr⟩ (smulNonBase F E u (c ⟨0, hr⟩)) j)) =
        ∏ j ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r), nonBaseFieldToUnit F E (c j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, nonBaseFieldToUnit_smulNonBase, hrest, mul_assoc]

private lemma coprime_card_gammaGroup_sub_one [Finite F] [Finite E]
    (hcop_q : Nat.Coprime (Module.finrank F E) (Nat.card F - 1)) :
    Nat.Coprime (Nat.card (GammaGroup F E)) (Nat.card F - 1) := by
  have : Module.Finite F E := .of_finite
  set q := Nat.card F; set n := Module.finrank F E; set G := Nat.card (GammaGroup F E)
  have hq : 1 ≤ q := Finite.card_pos
  have hdvd : q - 1 ∣ q ^ n - 1 := by simpa using Nat.sub_dvd_pow_sub_pow q 1 n
  have hmul : (G : ℤ) * ((q : ℤ) - 1) = (q : ℤ) ^ n - 1 := by
    have h1 : (q - 1) * G = q ^ n - 1 := by
      rw [show G = (q ^ n - 1) / (q - 1) from card_gammaGroup F E]
      exact Nat.mul_div_cancel' hdvd
    have hqn : 1 ≤ q ^ n := Nat.one_le_pow n q Finite.card_pos
    zify [hq, hqn] at h1; linarith
  have hG : (G : ℤ) = ∑ i ∈ Finset.range n, (q : ℤ) ^ i :=
    mul_right_cancel₀ (by have := Finite.one_lt_card (α := F); omega)
      (hmul.trans (geom_sum_mul (q : ℤ) n).symm)
  have hdvd_diff : (q : ℤ) - 1 ∣ (G : ℤ) - n := by
    rw [hG, show (∑ i ∈ Finset.range n, (q : ℤ) ^ i) - n =
        ∑ i ∈ Finset.range n, ((q : ℤ) ^ i - 1) by simp [Finset.sum_sub_distrib]]
    exact Finset.dvd_sum fun i _ ↦ by simpa using sub_dvd_pow_sub_pow (q : ℤ) 1 i
  refine Nat.coprime_of_dvd' fun p _ hpG hpq ↦ ?_
  have hpn : p ∣ n := Int.natCast_dvd_natCast.mp (by
    have hpq' : (p : ℤ) ∣ (q : ℤ) - 1 := by
      simpa [Nat.cast_sub hq] using Int.natCast_dvd_natCast.mpr hpq
    simpa using dvd_sub (Int.natCast_dvd_natCast.mpr hpG) (hpq'.trans hdvd_diff))
  exact hcop_q.gcd_eq_one ▸ Nat.dvd_gcd hpn hpq

/-- Scalar normalization: when $\gcd([E : F], q - 1) = 1$, rescaling $c_0$ by an appropriate
scalar $u \in F^\times$ preserves all projective ratios and $\gamma(\prod c)$ while enforcing
$(\prod c')^{|\Gamma|} = 1$, making $\beta'_i$ strictly $(|\Gamma| r)$-periodic. -/
theorem exists_strictPeriod_rescaling [Finite F] [Finite E]
    (hcop_q : Nat.Coprime (Module.finrank F E) (Nat.card F - 1))
    {r : ℕ} (hr : 0 < r) (c : Fin r → NonBaseField F E) :
    ∃ u : Fˣ,
      let c' := Function.update c ⟨0, hr⟩ (smulNonBase F E u (c ⟨0, hr⟩))
      (∀ j : Fin r, ratioOrbitMk F E (c' j) = ratioOrbitMk F E (c j)) ∧
      gammaMk F E (prodUnits F E c') = gammaMk F E (prodUnits F E c) ∧
      (prodUnits F E c') ^ Nat.card (GammaGroup F E) = 1 ∧
      (∀ i : ℕ, betaSeq F E hr c' (i + Nat.card (GammaGroup F E) * r) =
        betaSeq F E hr c' i) := by
  let G := Nat.card (GammaGroup F E)
  have : Finite (GammaGroup F E) := Finite.of_surjective _ (gammaMk_surjective F E)
  let _ := Fintype.ofFinite (GammaGroup F E); let _ := Fintype.ofFinite Fˣ
  have h1 : gammaMk F E ((prodUnits F E c) ^ G) = gammaMk F E 1 := by
    rw [map_pow, show G = Fintype.card (GammaGroup F E) from Nat.card_eq_fintype_card,
      pow_card_eq_one, map_one]
  obtain ⟨a, ha⟩ := (gammaMk_eq_iff F E).mp h1
  rw [one_mul] at ha
  let m := Nat.card Fˣ
  have hcopG : Nat.Coprime G m := by
    rw [show m = Nat.card Fˣ from rfl, Nat.card_units]
    exact coprime_card_gammaGroup_sub_one F E hcop_q
  have hbez : (1 : ℤ) = G * Nat.gcdA G m + m * Nat.gcdB G m := by
    have h := Nat.gcd_eq_gcd_ab G m; rwa [hcopG.gcd_eq_one, Nat.cast_one] at h
  let u : Fˣ := a⁻¹ ^ Nat.gcdA G m
  have huG : u ^ G = a⁻¹ := by
    have hm : (a⁻¹) ^ m = 1 := by
      rw [show m = Fintype.card Fˣ from Nat.card_eq_fintype_card, pow_card_eq_one]
    calc u ^ G = (a⁻¹) ^ ((G : ℤ) * Nat.gcdA G m) := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm]
      _ = (a⁻¹) ^ ((1 : ℤ) - m * Nat.gcdB G m) := by congr 1; linarith
      _ = a⁻¹ * ((a⁻¹) ^ m) ^ (-Nat.gcdB G m) := by
          rw [sub_eq_add_neg, zpow_add, zpow_one, ← mul_neg, zpow_mul, zpow_natCast]
      _ = a⁻¹ := by rw [hm, one_zpow, mul_one]
  have hprod' := prodUnits_update_smulNonBase F E hr c u
  have hpow1 : prodUnits F E
      (Function.update c ⟨0, hr⟩ (smulNonBase F E u (c ⟨0, hr⟩))) ^ G = 1 := by
    rw [hprod', mul_pow, ← map_pow, huG, ha, ← map_mul, inv_mul_cancel, map_one]
  refine ⟨u, fun j ↦ ?_, ?_, hpow1, fun i ↦ ?_⟩
  · by_cases hj : j = ⟨0, hr⟩ <;> simp [hj]
  · rw [hprod', map_mul, show gammaMk F E (baseUnitsHom F E u) = 1 from
      (gammaMk_eq_one_iff F E).mpr ⟨u.1, by simp⟩, one_mul]
  · rw [Nat.add_comm, betaSeq_mul_r_add, hpow1, one_mul]

end UniversalCycles

section TraceDualCriterion

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- Cyclic successor index `(j + 1) mod r` on `Fin r`. -/
def nextIdx {r : ℕ} (hr : 0 < r) (j : Fin r) : Fin r :=
  ⟨(j.1 + 1) % r, Nat.mod_lt _ hr⟩

/-- Unfolding characterization of `nextIdx`. -/
theorem nextIdx_def {r : ℕ} (hr : 0 < r) (j : Fin r) :
    nextIdx hr j = ⟨(j.1 + 1) % r, Nat.mod_lt _ hr⟩ := by rfl

/-- Underlying natural number of `nextIdx`. -/
@[simp]
theorem val_nextIdx {r : ℕ} (hr : 0 < r) (j : Fin r) :
    (nextIdx hr j).1 = (j.1 + 1) % r := by rfl

private lemma nextIdx_mod {r : ℕ} (hr : 0 < r) (i : ℕ) :
    nextIdx hr ⟨i % r, Nat.mod_lt i hr⟩ = ⟨(i + 1) % r, Nat.mod_lt _ hr⟩ := by
  ext; simp [Nat.mod_add_mod]

/-- Three consecutive terms $(\beta_i, \beta_{i + 1}, \beta_{i + 2})$ are $F$-linearly independent
for all $i \in \mathbb{N}$ if and only if $(1, c_j, c_j c_{j + 1})$ is $F$-linearly independent
for every $j \in \mathrm{Fin}\, r$. -/
theorem triple_linearIndependent_iff {r : ℕ} (hr : 0 < r) (c : Fin r → NonBaseField F E) :
    (∀ i : ℕ, LinearIndependent F
      ![(betaSeq F E hr c i : E), (betaSeq F E hr c (i + 1) : E),
        (betaSeq F E hr c (i + 2) : E)]) ↔
      (∀ j : Fin r, LinearIndependent F
        ![(1 : E), (c j).1, (c j).1 * (c (nextIdx hr j)).1]) := by
  have hscale : ∀ i : ℕ,
      (![(betaSeq F E hr c i : E), (betaSeq F E hr c (i + 1) : E),
        (betaSeq F E hr c (i + 2) : E)]) =
      mulLinearEquiv F E (betaSeq F E hr c i) ∘
        ![(1 : E), (c ⟨i % r, Nat.mod_lt i hr⟩).1,
          (c ⟨i % r, Nat.mod_lt i hr⟩).1 *
            (c (nextIdx hr ⟨i % r, Nat.mod_lt i hr⟩)).1] := by
    intro i; ext m; fin_cases m <;> simp [betaSeq_succ, nextIdx_mod, mul_assoc]
  constructor
  · intro h j
    have hli := h j.1
    rw [hscale j.1, show (⟨j.1 % r, Nat.mod_lt j.1 hr⟩ : Fin r) = j from
      Fin.ext (Nat.mod_eq_of_lt j.2)] at hli
    have hli' := hli.map' (mulLinearEquiv F E (betaSeq F E hr c j.1)).symm.toLinearMap
      (LinearEquiv.ker _)
    have hcomp : (mulLinearEquiv F E (betaSeq F E hr c j.1)).symm.toLinearMap ∘
        (mulLinearEquiv F E (betaSeq F E hr c j.1) ∘
          ![(1 : E), (c j).1, (c j).1 * (c (nextIdx hr j)).1]) =
        ![(1 : E), (c j).1, (c j).1 * (c (nextIdx hr j)).1] := by
      ext m
      exact (mulLinearEquiv F E (betaSeq F E hr c j.1)).symm_apply_apply _
    exact hcomp ▸ hli'
  · intro h i
    rw [hscale i]
    exact (h ⟨i % r, Nat.mod_lt i hr⟩).map' (mulLinearEquiv F E (betaSeq F E hr c i)).toLinearMap
      (LinearEquiv.ker _)

/-- Dimension of the $F$-span of an $F$-linearly independent triple in $E$. -/
theorem finrank_span_triple_of_linearIndependent {u v w : E}
    (hli : LinearIndependent F ![u, v, w]) :
    Module.finrank F (Submodule.span F {u, v, w}) = 3 := by
  have hrange : Set.range ![u, v, w] = {u, v, w} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

section TriplePlanes

variable {r : ℕ} (hr : 0 < r) (c : Fin r → NonBaseField F E)
  (htriple : ∀ j : Fin r,
    LinearIndependent F ![(1 : E), (c j).1, (c j).1 * (c (nextIdx hr j)).1])

/-- Normalized $3$-plane $\mathrm{span}_F\{1, c_j, c_j c_{j + 1}\} \in \mathrm{Gr}_F(3, E)$ at
index $j \in \mathrm{Fin}\, r$. -/
noncomputable def localTriplePlane (j : Fin r) : Grassmannian F 3 E :=
  have := FiniteDimensional.of_finrank_eq_succ
    (finrank_span_triple_of_linearIndependent F E (htriple j))
  mkGrassmannian F E _ (finrank_span_triple_of_linearIndependent F E (htriple j))

/-- Underlying $3$-dimensional submodule of `localTriplePlane`. -/
@[simp]
theorem submodule_localTriplePlane (j : Fin r) :
    (localTriplePlane F E hr c htriple j).submodule =
      Submodule.span F {(1 : E), (c j).1, (c j).1 * (c (nextIdx hr j)).1} :=
  have := FiniteDimensional.of_finrank_eq_succ
    (finrank_span_triple_of_linearIndependent F E (htriple j))
  submodule_mkGrassmannian F E _ _

/-- The $3$-subspace $\mathrm{span}_F\{\beta_i, \beta_{i + 1}, \beta_{i + 2}\} \in
\mathrm{Gr}_F(3, E)$ generated by three consecutive terms of `betaSeq`. -/
noncomputable def cycleThreePlane (i : ℕ) : Grassmannian F 3 E :=
  have hli := (triple_linearIndependent_iff F E hr c).mpr htriple i
  have := FiniteDimensional.of_finrank_eq_succ (finrank_span_triple_of_linearIndependent F E hli)
  mkGrassmannian F E _ (finrank_span_triple_of_linearIndependent F E hli)

/-- Underlying $3$-dimensional submodule of `cycleThreePlane`. -/
@[simp]
theorem submodule_cycleThreePlane (i : ℕ) :
    (cycleThreePlane F E hr c htriple i).submodule =
      Submodule.span F {(betaSeq F E hr c i : E), (betaSeq F E hr c (i + 1) : E),
        (betaSeq F E hr c (i + 2) : E)} :=
  have hli := (triple_linearIndependent_iff F E hr c).mpr htriple i
  have := FiniteDimensional.of_finrank_eq_succ (finrank_span_triple_of_linearIndependent F E hli)
  submodule_mkGrassmannian F E _ _

/-- Explicit scaling formula linking `cycleThreePlane` to `localTriplePlane`. -/
theorem cycleThreePlane_eq_scale (i : ℕ) :
    cycleThreePlane F E hr c htriple i =
      scaleGrassmannian F E (betaSeq F E hr c i)
        (localTriplePlane F E hr c htriple ⟨i % r, Nat.mod_lt i hr⟩) := by
  apply Grassmannian.ext
  rw [submodule_cycleThreePlane, submodule_scaleGrassmannian, submodule_localTriplePlane,
    scaleSubspace_def, Submodule.map_span]
  simp [betaSeq_succ, nextIdx_mod, mul_assoc]

/-- Block-step scaling formula for `cycleThreePlane`. -/
theorem cycleThreePlane_mul_r_add (k j : ℕ) :
    cycleThreePlane F E hr c htriple (k * r + j) =
      gammaScaleGrassmannian F E (gammaMk F E (prodUnits F E c) ^ k)
        (cycleThreePlane F E hr c htriple j) := by
  rw [cycleThreePlane_eq_scale, cycleThreePlane_eq_scale, betaSeq_mul_r_add]
  have hmod : (k * r + j) % r = j % r := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  simp_rw [hmod]
  rw [← map_pow, gammaScaleGrassmannian_mk, ← scaleGrassmannian_mul]

/-- Periodicity of `cycleThreePlane` with period $|\Gamma| r$. -/
theorem cycleThreePlane_add_period [Finite E] (i : ℕ) :
    cycleThreePlane F E hr c htriple (i + Nat.card (GammaGroup F E) * r) =
      cycleThreePlane F E hr c htriple i := by
  have : Finite (GammaGroup F E) := Finite.of_surjective _ (gammaMk_surjective F E)
  let _ := Fintype.ofFinite (GammaGroup F E)
  rw [Nat.add_comm, cycleThreePlane_mul_r_add, Nat.card_eq_fintype_card, pow_card_eq_one,
    gammaScaleGrassmannian_one]

end TriplePlanes

/-- Trace-Dual Universality Criterion for $n = 5$: when $[E : F] = 5$, $r = |\mathcal{C}|$, and
$\gamma(\prod c)$ generates $\Gamma$, the $3$-plane sequence `cycleThreePlane` is a universal
cycle on $\mathrm{Gr}_F(3, E)$ if and only if the trace-dual $2$-planes of `localTriplePlane`
have distinct projective ratios in $\mathcal{C}$. -/
theorem isUniversalCycle_cycleThreePlane_iff [Finite E]
    (hn5 : Module.finrank F E = 5) {r : ℕ} (hr : 0 < r) (c : Fin r → NonBaseField F E)
    (r_eq : r = Nat.card (RatioOrbit F E))
    (hgen : Subgroup.zpowers (gammaMk F E (prodUnits F E c)) = ⊤)
    (htriple : ∀ j : Fin r,
      LinearIndependent F ![(1 : E), (c j).1, (c j).1 * (c (nextIdx hr j)).1]) :
    IsUniversalCycle F E (Nat.card (Grassmannian F 3 E)) (cycleThreePlane F E hr c htriple) ↔
      Function.Injective (fun j : Fin r ↦
        ratioProj F E (traceDualThreeToTwo F E hn5 (localTriplePlane F E hr c htriple j))) := by
  have : Module.Finite F E := .of_finite
  have hodd : Odd (Module.finrank F E) := ⟨2, by omega⟩
  let T := traceDualThreeToTwo F E hn5
  have hN : Nat.card (Grassmannian F 3 E) = Nat.card (GammaGroup F E) * r := by
    rw [Nat.card_congr T, card_grassmannian_two_eq_card_gammaGroup_mul_ratioOrbit F E hodd, r_eq]
  have : Finite (Grassmannian F 3 E) :=
    Finite.of_equiv _ (grassmannianEquivSubtypeFinrank F E 3).symm
  have := Fintype.ofFinite (Grassmannian F 3 E)
  have : Finite (GammaGroup F E) := Finite.of_surjective _ (gammaMk_surjective F E)
  let γ := gammaMk F E (prodUnits F E c)
  have hT_cyc : ∀ i : ℕ, T (cycleThreePlane F E hr c htriple i) =
      gammaScaleGrassmannian F E (gammaMk F E (betaSeq F E hr c i))⁻¹
        (T (localTriplePlane F E hr c htriple ⟨i % r, Nat.mod_lt i hr⟩)) := fun i ↦ by
    rw [cycleThreePlane_eq_scale, ← gammaScaleGrassmannian_mk,
      traceDualThreeToTwo_gammaScaleGrassmannian]
  have hT_mul : ∀ k j : ℕ, T (cycleThreePlane F E hr c htriple (k * r + j)) =
      gammaScaleGrassmannian F E (γ⁻¹ ^ k) (T (cycleThreePlane F E hr c htriple j)) :=
    fun k j ↦ by
      rw [cycleThreePlane_mul_r_add, traceDualThreeToTwo_gammaScaleGrassmannian, inv_pow]
  constructor
  · intro huniv j₁ j₂ hj
    obtain ⟨g, hg⟩ := (ratioProj_eq_iff_exists_scale F E _ _).mp hj
    let h₀ := (gammaMk F E (betaSeq F E hr c j₂.1))⁻¹ * g * gammaMk F E (betaSeq F E hr c j₁.1)
    have hshift : gammaScaleGrassmannian F E h₀ (T (cycleThreePlane F E hr c htriple j₁.1)) =
        T (cycleThreePlane F E hr c htriple j₂.1) := by
      have hj₁ : (⟨j₁.1 % r, Nat.mod_lt j₁.1 hr⟩ : Fin r) = j₁ := Fin.ext (Nat.mod_eq_of_lt j₁.2)
      have hj₂ : (⟨j₂.1 % r, Nat.mod_lt j₂.1 hr⟩ : Fin r) = j₂ := Fin.ext (Nat.mod_eq_of_lt j₂.2)
      have h1 : gammaScaleGrassmannian F E (gammaMk F E (betaSeq F E hr c j₁.1))
          (T (cycleThreePlane F E hr c htriple j₁.1)) =
          T (localTriplePlane F E hr c htriple j₁) := by
        rw [hT_cyc, hj₁, ← gammaScaleGrassmannian_mul, mul_inv_cancel, gammaScaleGrassmannian_one]
      simp only [h₀, gammaScaleGrassmannian_mul]; rw [h1, hg, hT_cyc, hj₂]
    obtain ⟨k, hk⟩ := (pow_bijective_of_zpowers_eq_top hgen).2 h₀⁻¹
    have hk' : γ ^ k.1 = h₀⁻¹ := hk
    have hi₁ : k.1 * r + j₁.1 < Nat.card (Grassmannian F 3 E) := by
      rw [hN]; exact lt_of_lt_of_le (Nat.add_lt_add_left j₁.2 _)
        (by rw [show k.1 * r + r = (k.1 + 1) * r by ring]; exact Nat.mul_le_mul_right r k.2)
    have hi₂ : j₂.1 < Nat.card (Grassmannian F 3 E) :=
      hN ▸ lt_of_lt_of_le j₂.2 (Nat.le_mul_of_pos_left r Nat.card_pos)
    have hceq : cycleThreePlane F E hr c htriple (k.1 * r + j₁.1) =
        cycleThreePlane F E hr c htriple j₂.1 :=
      T.injective (by rw [hT_mul, inv_pow, hk', inv_inv, hshift])
    have hmod := congr_arg (·.1 % r)
      (huniv.2.2.injective (a₁ := ⟨k.1 * r + j₁.1, hi₁⟩) (a₂ := ⟨j₂.1, hi₂⟩) hceq)
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j₁.2,
      Nat.mod_eq_of_lt j₂.2] at hmod
    exact Fin.ext hmod
  · intro hinj
    refine ⟨fun i ↦ by rw [hN]; exact cycleThreePlane_add_period F E hr c htriple i, rfl,
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [Nat.card_eq_fintype_card]⟩⟩
    intro i₁ i₂ hi
    have hTi : T (cycleThreePlane F E hr c htriple i₁.1) =
        T (cycleThreePlane F E hr c htriple i₂.1) := congr_arg T hi
    have hproj : ratioProj F E (T (localTriplePlane F E hr c htriple
          ⟨i₁.1 % r, Nat.mod_lt i₁.1 hr⟩)) =
        ratioProj F E (T (localTriplePlane F E hr c htriple
          ⟨i₂.1 % r, Nat.mod_lt i₂.1 hr⟩)) := by
      simpa only [hT_cyc, ratioProj_gammaScaleGrassmannian] using congr_arg (ratioProj F E) hTi
    have hrem : i₁.1 % r = i₂.1 % r := congr_arg Fin.val (hinj hproj)
    have h1 : i₁.1 = (i₁.1 / r) * r + i₁.1 % r := (Nat.div_add_mod' i₁.1 r).symm
    have h2 : i₂.1 = (i₂.1 / r) * r + i₁.1 % r := by
      simpa [hrem] using (Nat.div_add_mod' i₂.1 r).symm
    rw [h1, h2, hT_mul, hT_mul] at hTi
    exact inj_of_mod_eq_of_gammaScale F E hodd hN (by simpa [Subgroup.zpowers_inv] using hgen)
      (T (cycleThreePlane F E hr c htriple (i₁.1 % r))) hrem hTi

end TraceDualCriterion

end Papers.arxiv_2510_13717
