module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Papers.arxiv_2511_05176.LocalFactors

/-!
# Local Factor Products and List-Membership Factor Routing

This module formalizes the four canonical local factor products `P_{A(α,β)}`, `P_{B(α,β)}`,
`P_{C(α,β)}`, and `P_{D(α,β)}` of a bivariate polynomial `P ∈ F[X][Y]` at an evaluation pair
`(α, β) ∈ F × F`, their associate-product and `Y`-degree decompositions, their specialization to
`Y`-monic polynomials and `primPart`, and the routing of linear factors `Y - f(X)` into `P_A` or
`P_B` according to whether `f(α) = β` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.localPartA`, `Papers.arxiv_2511_05176.localPartB`,
  `Papers.arxiv_2511_05176.localPartC`, `Papers.arxiv_2511_05176.localPartD`:
  products of the normalized irreducible factors of `P` in `IsClassA`, `IsClassB`, `IsClassC`, and
  `IsClassD` at `(α, β)`.
* `Papers.arxiv_2511_05176.associated_mul_localParts`,
  `Papers.arxiv_2511_05176.natDegree_eq_sum_localParts`:
  associate decomposition `Associated P (P_A * P_B * P_C * P_D)` and `Y`-degree additivity for
  primitive `P` (and more generally whenever `P(α, Y) ≠ 0`).
* `Papers.arxiv_2511_05176.localPartD_eq_one_of_monic`,
  `Papers.arxiv_2511_05176.associated_mul_localParts_of_monic`:
  triviality `P_D = 1` and three-part decomposition for `Y`-monic polynomials.
* `Papers.arxiv_2511_05176.localPartA_primPart`, `Papers.arxiv_2511_05176.localPartB_primPart`,
  `Papers.arxiv_2511_05176.localPartC_primPart`,
  `Papers.arxiv_2511_05176.localPartD_primPart_dvd`:
  compatibility of local factor products with removing pure-`X` content via `primPart`.
* `Papers.arxiv_2511_05176.Y_sub_C_dvd_localPartA`,
  `Papers.arxiv_2511_05176.Y_sub_C_dvd_localPartB`,
  `Papers.arxiv_2511_05176.eval_eq_of_Y_sub_C_dvd_of_associated_localPartA`:
  routing of linear divisors `Y - C f` into `localPartA` when `f(α) = β` and into `localPartB`
  when `f(α) ≠ β`.

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  - Section 2.2, `\label{obs:intro-list-membership}`: `localPartD_eq_one_of_monic`,
    `associated_mul_localParts_of_monic`, `Y_sub_C_dvd_localPartA`, `Y_sub_C_dvd_localPartB`,
    `eval_eq_of_Y_sub_C_dvd_of_associated_localPartA`.
  - Section 5.1, `\label{obs:list-membership-category}`: `localPartA`, `localPartB`, `localPartC`,
    `localPartD`, `associated_mul_localParts`, `natDegree_eq_sum_localParts`,
    `Y_sub_C_dvd_localPartA`, `Y_sub_C_dvd_localPartB`.
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate UniqueFactorizationMonoid
open scoped Polynomial Polynomial.Bivariate

section LocalParts

variable {F : Type*} [Field F]

/-- Product `P_{A(α,β)}` of the normalized irreducible factors of `P` in `IsClassA α β`. -/
noncomputable def localPartA (P : F[X][Y]) (α β : F) : F[X][Y] :=
  (@Multiset.filter _ (IsClassA α β) (Classical.decPred _) (normalizedFactors P)).prod

theorem localPartA_def :
    localPartA (F := F) = fun P α β ↦
      (@Multiset.filter _ (IsClassA α β) (Classical.decPred _) (normalizedFactors P)).prod := by
  ext P α β; rfl

theorem localPartA_apply (P : F[X][Y]) (α β : F) :
    localPartA P α β =
      (@Multiset.filter _ (IsClassA α β) (Classical.decPred _) (normalizedFactors P)).prod := by
  rfl

/-- Product `P_{B(α,β)}` of the normalized irreducible factors of `P` in `IsClassB α β`. -/
noncomputable def localPartB (P : F[X][Y]) (α β : F) : F[X][Y] :=
  (@Multiset.filter _ (IsClassB α β) (Classical.decPred _) (normalizedFactors P)).prod

theorem localPartB_def :
    localPartB (F := F) = fun P α β ↦
      (@Multiset.filter _ (IsClassB α β) (Classical.decPred _) (normalizedFactors P)).prod := by
  ext P α β; rfl

theorem localPartB_apply (P : F[X][Y]) (α β : F) :
    localPartB P α β =
      (@Multiset.filter _ (IsClassB α β) (Classical.decPred _) (normalizedFactors P)).prod := by
  rfl

/-- Product `P_{C(α,β)}` of the normalized irreducible factors of `P` in `IsClassC α β`. -/
noncomputable def localPartC (P : F[X][Y]) (α β : F) : F[X][Y] :=
  (@Multiset.filter _ (IsClassC α β) (Classical.decPred _) (normalizedFactors P)).prod

theorem localPartC_def :
    localPartC (F := F) = fun P α β ↦
      (@Multiset.filter _ (IsClassC α β) (Classical.decPred _) (normalizedFactors P)).prod := by
  ext P α β; rfl

theorem localPartC_apply (P : F[X][Y]) (α β : F) :
    localPartC P α β =
      (@Multiset.filter _ (IsClassC α β) (Classical.decPred _) (normalizedFactors P)).prod := by
  rfl

/-- Product `P_{D(α,β)}` of the normalized irreducible factors of `P` in `IsClassD α β`. -/
noncomputable def localPartD (P : F[X][Y]) (α β : F) : F[X][Y] :=
  (@Multiset.filter _ (IsClassD α β) (Classical.decPred _) (normalizedFactors P)).prod

theorem localPartD_def :
    localPartD (F := F) = fun P α β ↦
      (@Multiset.filter _ (IsClassD α β) (Classical.decPred _) (normalizedFactors P)).prod := by
  ext P α β; rfl

theorem localPartD_apply (P : F[X][Y]) (α β : F) :
    localPartD P α β =
      (@Multiset.filter _ (IsClassD α β) (Classical.decPred _) (normalizedFactors P)).prod := by
  rfl

@[simp] theorem localPartA_zero (α β : F) : localPartA (0 : F[X][Y]) α β = 1 := by
  simp [localPartA_apply]
@[simp] theorem localPartB_zero (α β : F) : localPartB (0 : F[X][Y]) α β = 1 := by
  simp [localPartB_apply]
@[simp] theorem localPartC_zero (α β : F) : localPartC (0 : F[X][Y]) α β = 1 := by
  simp [localPartC_apply]
@[simp] theorem localPartD_zero (α β : F) : localPartD (0 : F[X][Y]) α β = 1 := by
  simp [localPartD_apply]
@[simp] theorem localPartA_one (α β : F) : localPartA (1 : F[X][Y]) α β = 1 := by
  simp [localPartA_apply]
@[simp] theorem localPartB_one (α β : F) : localPartB (1 : F[X][Y]) α β = 1 := by
  simp [localPartB_apply]
@[simp] theorem localPartC_one (α β : F) : localPartC (1 : F[X][Y]) α β = 1 := by
  simp [localPartC_apply]
@[simp] theorem localPartD_one (α β : F) : localPartD (1 : F[X][Y]) α β = 1 := by
  simp [localPartD_apply]

private lemma filter_nf_ne_zero (P : F[X][Y]) (p : F[X][Y] → Prop) [DecidablePred p] :
    ((normalizedFactors P).filter p).prod ≠ 0 :=
  Multiset.prod_ne_zero fun h0 ↦
    zero_notMem_normalizedFactors P (Multiset.mem_of_mem_filter h0)

private lemma filter_nf_dvd (P : F[X][Y]) (p : F[X][Y] → Prop) [DecidablePred p] :
    ((normalizedFactors P).filter p).prod ∣ P := by
  by_cases hP : P = 0
  · simp [hP]
  · exact (Multiset.prod_dvd_prod_of_le (Multiset.filter_le p _)).trans
      (prod_normalizedFactors hP).dvd

private lemma nf_filter_prod (P : F[X][Y]) (p : F[X][Y] → Prop) [DecidablePred p] :
    normalizedFactors (((normalizedFactors P).filter p).prod) = (normalizedFactors P).filter p := by
  rw [normalizedFactors_prod_eq _ fun q hq ↦
    irreducible_of_normalized_factor q (Multiset.mem_of_mem_filter hq)]
  exact (Multiset.map_congr rfl fun q hq ↦
    normalize_normalized_factor q (Multiset.mem_of_mem_filter hq)).trans (Multiset.map_id' _)

private lemma irreducible_dvd_filter_nf_iff {P q : F[X][Y]} {p : F[X][Y] → Prop} [DecidablePred p]
    (hp : ∀ x y, Associated x y → (p x ↔ p y)) (hP : P ≠ 0) (hq : Irreducible q) :
    q ∣ ((normalizedFactors P).filter p).prod ↔ q ∣ P ∧ p q := by
  have hprod0 := filter_nf_ne_zero P p
  have hnorm_irr : Irreducible (normalize q) := (associated_normalize q).irreducible hq
  have hnorm_idem : normalize (normalize q) = normalize q := normalize_idem q
  have hdvd_left : q ∣ ((normalizedFactors P).filter p).prod ↔
      normalize q ∈ normalizedFactors (((normalizedFactors P).filter p).prod) := by
    rw [(associated_normalize q).dvd_iff_dvd_left, mem_normalizedFactors_iff' hprod0]
    simp [hnorm_irr, hnorm_idem]
  have hdvd_P : q ∣ P ↔ normalize q ∈ normalizedFactors P := by
    rw [(associated_normalize q).dvd_iff_dvd_left, mem_normalizedFactors_iff' hP]
    simp [hnorm_irr, hnorm_idem]
  rw [hdvd_left, nf_filter_prod, Multiset.mem_filter, hdvd_P,
    hp q (normalize q) (associated_normalize q)]

private lemma eq_zero_or_pred_prod {s : Multiset F[X][Y]} {p : F[X][Y] → Prop}
    (hmem : ∀ q ∈ s, p q) (hmul : ∀ x y, p x → p y → p (x * y)) :
    s = 0 ∨ p s.prod := by
  induction s using Multiset.induction with
  | empty => exact Or.inl rfl
  | cons a t ih =>
    right
    have ha : p a := hmem a (Multiset.mem_cons_self a t)
    rcases ih (fun q hq ↦ hmem q (Multiset.mem_cons_of_mem hq)) with rfl | ht
    · simpa using ha
    · rw [Multiset.prod_cons]; exact hmul a t.prod ha ht

private lemma filter_nf_prod_eq_one_iff (P : F[X][Y]) (p : F[X][Y] → Prop) [DecidablePred p] :
    ((normalizedFactors P).filter p).prod = 1 ↔ (normalizedFactors P).filter p = 0 :=
  ⟨fun h1 ↦ by simpa [h1] using (nf_filter_prod P p).symm,
    fun h0 ↦ by rw [h0, Multiset.prod_zero]⟩

/-- Nonvanishing of `localPartA`. -/
theorem localPartA_ne_zero (P : F[X][Y]) (α β : F) : localPartA P α β ≠ 0 := by
  rw [localPartA_apply]; exact @filter_nf_ne_zero _ _ P _ (Classical.decPred _)
/-- Nonvanishing of `localPartB`. -/
theorem localPartB_ne_zero (P : F[X][Y]) (α β : F) : localPartB P α β ≠ 0 := by
  rw [localPartB_apply]; exact @filter_nf_ne_zero _ _ P _ (Classical.decPred _)
/-- Nonvanishing of `localPartC`. -/
theorem localPartC_ne_zero (P : F[X][Y]) (α β : F) : localPartC P α β ≠ 0 := by
  rw [localPartC_apply]; exact @filter_nf_ne_zero _ _ P _ (Classical.decPred _)
/-- Nonvanishing of `localPartD`. -/
theorem localPartD_ne_zero (P : F[X][Y]) (α β : F) : localPartD P α β ≠ 0 := by
  rw [localPartD_apply]; exact @filter_nf_ne_zero _ _ P _ (Classical.decPred _)

/-- `localPartA P α β` divides `P`. -/
theorem localPartA_dvd (P : F[X][Y]) (α β : F) : localPartA P α β ∣ P := by
  rw [localPartA_apply]; exact @filter_nf_dvd _ _ P _ (Classical.decPred _)
/-- `localPartB P α β` divides `P`. -/
theorem localPartB_dvd (P : F[X][Y]) (α β : F) : localPartB P α β ∣ P := by
  rw [localPartB_apply]; exact @filter_nf_dvd _ _ P _ (Classical.decPred _)
/-- `localPartC P α β` divides `P`. -/
theorem localPartC_dvd (P : F[X][Y]) (α β : F) : localPartC P α β ∣ P := by
  rw [localPartC_apply]; exact @filter_nf_dvd _ _ P _ (Classical.decPred _)
/-- `localPartD P α β` divides `P`. -/
theorem localPartD_dvd (P : F[X][Y]) (α β : F) : localPartD P α β ∣ P := by
  rw [localPartD_apply]; exact @filter_nf_dvd _ _ P _ (Classical.decPred _)

/-- Primitivity of `localPartA` for primitive `P`. -/
theorem isPrimitive_localPartA {P : F[X][Y]} (hP : P.IsPrimitive) (α β : F) :
    (localPartA P α β).IsPrimitive := isPrimitive_of_dvd hP (localPartA_dvd P α β)
/-- Primitivity of `localPartB` for primitive `P`. -/
theorem isPrimitive_localPartB {P : F[X][Y]} (hP : P.IsPrimitive) (α β : F) :
    (localPartB P α β).IsPrimitive := isPrimitive_of_dvd hP (localPartB_dvd P α β)
/-- Primitivity of `localPartC` for primitive `P`. -/
theorem isPrimitive_localPartC {P : F[X][Y]} (hP : P.IsPrimitive) (α β : F) :
    (localPartC P α β).IsPrimitive := isPrimitive_of_dvd hP (localPartC_dvd P α β)
/-- Primitivity of `localPartD` for primitive `P`. -/
theorem isPrimitive_localPartD {P : F[X][Y]} (hP : P.IsPrimitive) (α β : F) :
    (localPartD P α β).IsPrimitive := isPrimitive_of_dvd hP (localPartD_dvd P α β)

/-- Associate invariance of `localPartA`. -/
theorem localPartA_eq_of_associated {P Q : F[X][Y]} (h : Associated P Q) (α β : F) :
    localPartA P α β = localPartA Q α β := by
  rw [localPartA_apply, localPartA_apply, h.normalizedFactors_eq]
/-- Associate invariance of `localPartB`. -/
theorem localPartB_eq_of_associated {P Q : F[X][Y]} (h : Associated P Q) (α β : F) :
    localPartB P α β = localPartB Q α β := by
  rw [localPartB_apply, localPartB_apply, h.normalizedFactors_eq]
/-- Associate invariance of `localPartC`. -/
theorem localPartC_eq_of_associated {P Q : F[X][Y]} (h : Associated P Q) (α β : F) :
    localPartC P α β = localPartC Q α β := by
  rw [localPartC_apply, localPartC_apply, h.normalizedFactors_eq]
/-- Associate invariance of `localPartD`. -/
theorem localPartD_eq_of_associated {P Q : F[X][Y]} (h : Associated P Q) (α β : F) :
    localPartD P α β = localPartD Q α β := by
  rw [localPartD_apply, localPartD_apply, h.normalizedFactors_eq]

/-- Exact multiplicativity of `localPartA` on nonzero products. -/
theorem localPartA_mul {P Q : F[X][Y]} (hP : P ≠ 0) (hQ : Q ≠ 0) (α β : F) :
    localPartA (P * Q) α β = localPartA P α β * localPartA Q α β := by
  simp only [localPartA_apply, normalizedFactors_mul hP hQ, Multiset.filter_add, Multiset.prod_add]
/-- Exact multiplicativity of `localPartB` on nonzero products. -/
theorem localPartB_mul {P Q : F[X][Y]} (hP : P ≠ 0) (hQ : Q ≠ 0) (α β : F) :
    localPartB (P * Q) α β = localPartB P α β * localPartB Q α β := by
  simp only [localPartB_apply, normalizedFactors_mul hP hQ, Multiset.filter_add, Multiset.prod_add]
/-- Exact multiplicativity of `localPartC` on nonzero products. -/
theorem localPartC_mul {P Q : F[X][Y]} (hP : P ≠ 0) (hQ : Q ≠ 0) (α β : F) :
    localPartC (P * Q) α β = localPartC P α β * localPartC Q α β := by
  simp only [localPartC_apply, normalizedFactors_mul hP hQ, Multiset.filter_add, Multiset.prod_add]
/-- Exact multiplicativity of `localPartD` on nonzero products. -/
theorem localPartD_mul {P Q : F[X][Y]} (hP : P ≠ 0) (hQ : Q ≠ 0) (α β : F) :
    localPartD (P * Q) α β = localPartD P α β * localPartD Q α β := by
  simp only [localPartD_apply, normalizedFactors_mul hP hQ, Multiset.filter_add, Multiset.prod_add]

/-- Irreducible divisor characterization for `localPartA`. -/
theorem irreducible_dvd_localPartA_iff {P q : F[X][Y]} (hP : P ≠ 0) (hq : Irreducible q)
    (α β : F) : q ∣ localPartA P α β ↔ q ∣ P ∧ IsClassA α β q := by
  rw [localPartA_apply]
  exact @irreducible_dvd_filter_nf_iff _ _ P q _ (Classical.decPred _)
    (fun _ _ h ↦ isClassA_iff_of_associated h) hP hq
/-- Irreducible divisor characterization for `localPartB`. -/
theorem irreducible_dvd_localPartB_iff {P q : F[X][Y]} (hP : P ≠ 0) (hq : Irreducible q)
    (α β : F) : q ∣ localPartB P α β ↔ q ∣ P ∧ IsClassB α β q := by
  rw [localPartB_apply]
  exact @irreducible_dvd_filter_nf_iff _ _ P q _ (Classical.decPred _)
    (fun _ _ h ↦ isClassB_iff_of_associated h) hP hq
/-- Irreducible divisor characterization for `localPartC`. -/
theorem irreducible_dvd_localPartC_iff {P q : F[X][Y]} (hP : P ≠ 0) (hq : Irreducible q)
    (α β : F) : q ∣ localPartC P α β ↔ q ∣ P ∧ IsClassC α β q := by
  rw [localPartC_apply]
  exact @irreducible_dvd_filter_nf_iff _ _ P q _ (Classical.decPred _)
    (fun _ _ h ↦ isClassC_iff_of_associated h) hP hq
/-- Irreducible divisor characterization for `localPartD`. -/
theorem irreducible_dvd_localPartD_iff {P q : F[X][Y]} (hP : P ≠ 0) (hq : Irreducible q)
    (α β : F) : q ∣ localPartD P α β ↔ q ∣ P ∧ IsClassD α β q := by
  rw [localPartD_apply]
  exact @irreducible_dvd_filter_nf_iff _ _ P q _ (Classical.decPred _)
    (fun _ _ h ↦ isClassD_iff_of_associated h) hP hq

/-- Either `localPartA P α β = 1` or `localPartA P α β` satisfies `IsClassA α β`. -/
theorem localPartA_eq_one_or_isClassA (P : F[X][Y]) (α β : F) :
    localPartA P α β = 1 ∨ IsClassA α β (localPartA P α β) := by
  rw [localPartA_apply, @filter_nf_prod_eq_one_iff _ _ P _ (Classical.decPred _)]
  exact eq_zero_or_pred_prod
    (fun _ hq ↦ (@Multiset.mem_filter _ _ (Classical.decPred _) _ _).mp hq |>.2)
    (fun _ _ ↦ IsClassA.mul)

/-- Either `localPartB P α β = 1` or `localPartB P α β` satisfies `IsClassB α β`. -/
theorem localPartB_eq_one_or_isClassB (P : F[X][Y]) (α β : F) :
    localPartB P α β = 1 ∨ IsClassB α β (localPartB P α β) := by
  rw [localPartB_apply, @filter_nf_prod_eq_one_iff _ _ P _ (Classical.decPred _)]
  exact eq_zero_or_pred_prod
    (fun _ hq ↦ (@Multiset.mem_filter _ _ (Classical.decPred _) _ _).mp hq |>.2)
    (fun _ _ ↦ IsClassB.mul)

/-- Either `localPartC P α β = 1` or `localPartC P α β` satisfies `IsClassC α β`. -/
theorem localPartC_eq_one_or_isClassC (P : F[X][Y]) (α β : F) :
    localPartC P α β = 1 ∨ IsClassC α β (localPartC P α β) := by
  rw [localPartC_apply, @filter_nf_prod_eq_one_iff _ _ P _ (Classical.decPred _)]
  exact eq_zero_or_pred_prod
    (fun _ hq ↦ (@Multiset.mem_filter _ _ (Classical.decPred _) _ _).mp hq |>.2)
    (fun _ _ ↦ IsClassC.mul)

/-- `localPartD P α β` always satisfies `IsClassD α β`. -/
theorem isClassD_localPartD (P : F[X][Y]) (α β : F) : IsClassD α β (localPartD P α β) := by
  rw [localPartD_apply]
  rcases eq_zero_or_pred_prod
      (s := @Multiset.filter _ (IsClassD α β) (Classical.decPred _) (normalizedFactors P))
      (fun _ hq ↦ (@Multiset.mem_filter _ _ (Classical.decPred _) _ _).mp hq |>.2)
      (fun _ _ ↦ IsClassD.mul) with h0 | hD
  · rw [h0, Multiset.prod_zero]; exact isClassD_one α β
  · exact hD

/-- All four local factor products `P_A, P_B, P_C, P_D` have nonzero specialization at `X = α`. -/
theorem evalBivarXRingHom_localParts_ne_zero (P : F[X][Y]) (α β : F) :
    evalBivarXRingHom α (localPartA P α β) ≠ 0 ∧
      evalBivarXRingHom α (localPartB P α β) ≠ 0 ∧
      evalBivarXRingHom α (localPartC P α β) ≠ 0 ∧
      evalBivarXRingHom α (localPartD P α β) ≠ 0 := by
  refine ⟨?_, ?_, ?_, (isClassD_localPartD P α β).evalBivarXRingHom_ne_zero⟩
  · rcases localPartA_eq_one_or_isClassA P α β with h1 | hA
    · simp [h1]
    · exact hA.evalBivarXRingHom_ne_zero
  · rcases localPartB_eq_one_or_isClassB P α β with h1 | hB
    · simp [h1]
    · exact hB.evalBivarXRingHom_ne_zero
  · rcases localPartC_eq_one_or_isClassC P α β with h1 | hC
    · simp [h1]
    · exact hC.evalBivarXRingHom_ne_zero

/-- `localPartA P α β` specializes at `X = α` to `C γ * (X - C β)^m` with `γ ≠ 0`. -/
theorem exists_evalBivarXRingHom_localPartA (P : F[X][Y]) (α β : F) :
    ∃ γ : F, γ ≠ 0 ∧
      evalBivarXRingHom α (localPartA P α β) =
        C γ * (X - C β) ^ (evalBivarXRingHom α (localPartA P α β)).natDegree := by
  rcases localPartA_eq_one_or_isClassA P α β with h1 | hA
  · exact ⟨1, one_ne_zero, by simp [h1]⟩
  · rcases isClassA_iff.mp hA with ⟨_, γ, m, hγ, _, hfact⟩
    have hm : (evalBivarXRingHom α (localPartA P α β)).natDegree = m := by
      rw [hfact, natDegree_C_mul hγ, natDegree_pow, natDegree_X_sub_C, mul_one]
    exact ⟨γ, hγ, hm ▸ hfact⟩

/-- `localPartB P α β` never vanishes at `(α, β)`. -/
theorem evalEval_localPartB_ne_zero (P : F[X][Y]) (α β : F) :
    (localPartB P α β).evalEval α β ≠ 0 := by
  rcases localPartB_eq_one_or_isClassB P α β with h1 | hB
  · simp [h1]
  · exact (isClassB_iff.mp hB).1

/-- `localPartD P α β` never vanishes at `(α, β)` and has `Y`-specialization degree `0` at `α`. -/
theorem evalEval_localPartD_ne_zero_and_natDegree_eq_zero (P : F[X][Y]) (α β : F) :
    (localPartD P α β).evalEval α β ≠ 0 ∧
      (evalBivarXRingHom α (localPartD P α β)).natDegree = 0 :=
  isClassD_iff.mp (isClassD_localPartD P α β)

private lemma multiset_eq_sum_four_filters {α : Type*} (s : Multiset α)
    (p₁ p₂ p₃ p₄ : α → Prop) [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃]
    [DecidablePred p₄] (hcover : ∀ x ∈ s, p₁ x ∨ p₂ x ∨ p₃ x ∨ p₄ x)
    (h12 : ∀ x ∈ s, p₁ x → ¬ p₂ x) (h13 : ∀ x ∈ s, p₁ x → ¬ p₃ x)
    (h14 : ∀ x ∈ s, p₁ x → ¬ p₄ x) (h23 : ∀ x ∈ s, p₂ x → ¬ p₃ x)
    (h24 : ∀ x ∈ s, p₂ x → ¬ p₄ x) (h34 : ∀ x ∈ s, p₃ x → ¬ p₄ x) :
    s = s.filter p₁ + s.filter p₂ + s.filter p₃ + s.filter p₄ := by
  classical
  ext x; simp only [Multiset.count_add, Multiset.count_filter]
  by_cases hx : x ∈ s
  · rcases hcover x hx with h1 | h2 | h3 | h4
    · have := h12 x hx h1; have := h13 x hx h1; have := h14 x hx h1; simp [*]
    · have : ¬ p₁ x := fun h ↦ h12 x hx h h2
      have := h23 x hx h2; have := h24 x hx h2; simp [*]
    · have : ¬ p₁ x := fun h ↦ h13 x hx h h3; have : ¬ p₂ x := fun h ↦ h23 x hx h h3
      have := h34 x hx h3; simp [*]
    · have : ¬ p₁ x := fun h ↦ h14 x hx h h4; have : ¬ p₂ x := fun h ↦ h24 x hx h h4
      have : ¬ p₃ x := fun h ↦ h34 x hx h h4; simp [*]
  · simp [Multiset.count_eq_zero.mpr hx]

/-- Whenever `P(α, Y) ≠ 0`, `P` is associated to `P_A * P_B * P_C * P_D`. -/
theorem associated_mul_localParts_of_evalBivarXRingHom_ne_zero {P : F[X][Y]} {α : F}
    (hP : evalBivarXRingHom α P ≠ 0) (β : F) :
    Associated P (localPartA P α β * localPartB P α β * localPartC P α β * localPartD P α β) := by
  classical
  have hP0 : P ≠ 0 := fun h0 ↦ hP (by simp [h0])
  have hpart : normalizedFactors P =
      (@Multiset.filter _ (IsClassA α β) (Classical.decPred _) (normalizedFactors P)) +
      (@Multiset.filter _ (IsClassB α β) (Classical.decPred _) (normalizedFactors P)) +
      (@Multiset.filter _ (IsClassC α β) (Classical.decPred _) (normalizedFactors P)) +
      (@Multiset.filter _ (IsClassD α β) (Classical.decPred _) (normalizedFactors P)) := by
    convert multiset_eq_sum_four_filters (normalizedFactors P)
      (IsClassA α β) (IsClassB α β) (IsClassC α β) (IsClassD α β)
      (fun q hq ↦ isClass_or_iff_evalBivarXRingHom_ne_zero.mpr
        (ne_zero_of_dvd_ne_zero hP
          (map_dvd (evalBivarXRingHom α) (dvd_of_mem_normalizedFactors hq))))
      (fun _ _ h ↦ h.not_isClassB) (fun _ _ h ↦ h.not_isClassC) (fun _ _ h ↦ h.not_isClassD)
      (fun _ _ h ↦ h.not_isClassC) (fun _ _ h ↦ h.not_isClassD) (fun _ _ h ↦ h.not_isClassD)
  have hprod : (normalizedFactors P).prod =
      localPartA P α β * localPartB P α β * localPartC P α β * localPartD P α β := by
    conv_lhs => rw [hpart]
    simp only [Multiset.prod_add, localPartA_apply, localPartB_apply, localPartC_apply,
      localPartD_apply]
  rw [← hprod]
  exact (prod_normalizedFactors hP0).symm

/-- Every primitive polynomial `P : F[X][Y]` is associated to `P_A * P_B * P_C * P_D`. -/
theorem associated_mul_localParts {P : F[X][Y]} (hP : P.IsPrimitive) (α β : F) :
    Associated P (localPartA P α β * localPartB P α β * localPartC P α β * localPartD P α β) :=
  associated_mul_localParts_of_evalBivarXRingHom_ne_zero
    (evalBivarXRingHom_ne_zero_of_isPrimitive hP α) β

/-- Outer `Y`-degree additivity across the four local parts whenever `P(α, Y) ≠ 0`. -/
theorem natDegree_eq_sum_localParts_of_evalBivarXRingHom_ne_zero {P : F[X][Y]} {α : F}
    (hP : evalBivarXRingHom α P ≠ 0) (β : F) :
    P.natDegree =
      (localPartA P α β).natDegree + (localPartB P α β).natDegree +
        (localPartC P α β).natDegree + (localPartD P α β).natDegree := by
  have hassoc := associated_mul_localParts_of_evalBivarXRingHom_ne_zero hP β
  have hA := localPartA_ne_zero P α β; have hB := localPartB_ne_zero P α β
  have hC := localPartC_ne_zero P α β; have hD := localPartD_ne_zero P α β
  rw [natDegree_eq_of_associated hassoc,
    natDegree_mul (mul_ne_zero (mul_ne_zero hA hB) hC) hD,
    natDegree_mul (mul_ne_zero hA hB) hC, natDegree_mul hA hB]

/-- Outer `Y`-degree additivity across the four local parts for primitive `P : F[X][Y]`. -/
theorem natDegree_eq_sum_localParts {P : F[X][Y]} (hP : P.IsPrimitive) (α β : F) :
    P.natDegree =
      (localPartA P α β).natDegree + (localPartB P α β).natDegree +
        (localPartC P α β).natDegree + (localPartD P α β).natDegree :=
  natDegree_eq_sum_localParts_of_evalBivarXRingHom_ne_zero
    (evalBivarXRingHom_ne_zero_of_isPrimitive hP α) β

/-- If `P : F[X][Y]` is monic in `Y`, then `localPartD P α β = 1`. -/
theorem localPartD_eq_one_of_monic {P : F[X][Y]} (hP : P.Monic) (α β : F) :
    localPartD P α β = 1 := by
  rw [localPartD_apply, @filter_nf_prod_eq_one_iff _ _ P _ (Classical.decPred _),
    @Multiset.filter_eq_nil _ _ (Classical.decPred _)]
  intro q hq
  have hq_irr : Irreducible q := irreducible_of_normalized_factor q hq
  have hq_dvd : q ∣ P := dvd_of_mem_normalizedFactors hq
  have hq_deg : 1 ≤ q.natDegree :=
    natDegree_pos_of_isPrimitive_of_irreducible (isPrimitive_of_dvd hP.isPrimitive hq_dvd) hq_irr
  rcases hq_dvd with ⟨r, hr⟩
  have hlead : IsUnit q.leadingCoeff := .of_mul_eq_one r.leadingCoeff
    (by rw [← leadingCoeff_mul, ← hr, hP.leadingCoeff])
  obtain ⟨c, hc, hqc⟩ := Polynomial.isUnit_iff.mp hlead
  obtain ⟨u, rfl⟩ := hc
  have hne : (evalRingHom α) q.leadingCoeff ≠ 0 := by rw [← hqc]; simp
  rw [isClassD_iff, evalBivarXRingHom_apply, natDegree_map_of_leadingCoeff_ne_zero _ hne]; omega

/-- Every `Y`-monic bivariate polynomial `P : F[X][Y]` is associated to `P_A * P_B * P_C`. -/
theorem associated_mul_localParts_of_monic {P : F[X][Y]} (hP : P.Monic) (α β : F) :
    Associated P (localPartA P α β * localPartB P α β * localPartC P α β) := by
  simpa [localPartD_eq_one_of_monic hP α β] using associated_mul_localParts hP.isPrimitive α β

private lemma natDegree_evalBivarXRingHom_eq_zero_of_mem_C {r : F[X]} {q : F[X][Y]}
    (hq : q ∈ normalizedFactors (C r)) (α : F) :
    (evalBivarXRingHom α q).natDegree = 0 := by
  by_cases hr : r = 0
  · simp [hr] at hq
  · have hdeg0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero
      ((natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hq) (C_ne_zero.mpr hr)).trans
        (natDegree_C r).le)
    exact Nat.eq_zero_of_le_zero (natDegree_map_le.trans hdeg0.le)

@[simp] theorem localPartA_C (r : F[X]) (α β : F) : localPartA (C r) α β = 1 := by
  rw [localPartA_apply, @filter_nf_prod_eq_one_iff _ _ _ _ (Classical.decPred _),
    @Multiset.filter_eq_nil _ _ (Classical.decPred _)]
  intro q hq hA
  have h0 := natDegree_evalBivarXRingHom_eq_zero_of_mem_C hq α
  have h1 := (isClassA_iff.mp hA).1; omega

@[simp] theorem localPartB_C (r : F[X]) (α β : F) : localPartB (C r) α β = 1 := by
  rw [localPartB_apply, @filter_nf_prod_eq_one_iff _ _ _ _ (Classical.decPred _),
    @Multiset.filter_eq_nil _ _ (Classical.decPred _)]
  intro q hq hB
  have h0 := natDegree_evalBivarXRingHom_eq_zero_of_mem_C hq α
  have h1 := (isClassB_iff.mp hB).2; omega

@[simp] theorem localPartC_C (r : F[X]) (α β : F) : localPartC (C r) α β = 1 := by
  rw [localPartC_apply, @filter_nf_prod_eq_one_iff _ _ _ _ (Classical.decPred _),
    @Multiset.filter_eq_nil _ _ (Classical.decPred _)]
  intro q hq hC
  have h0 := natDegree_evalBivarXRingHom_eq_zero_of_mem_C hq α
  have h2 := hC.two_le_natDegree_evalBivarXRingHom; omega

/-- Removing pure-`X` content via `primPart` preserves `localPartA` for nonzero `P`. -/
theorem localPartA_primPart {P : F[X][Y]} (hP : P ≠ 0) (α β : F) :
    localPartA P.primPart α β = localPartA P α β := by
  have hc : (C P.content : F[X][Y]) ≠ 0 := C_ne_zero.mpr (content_eq_zero_iff.not.mpr hP)
  conv_rhs => rw [P.eq_C_content_mul_primPart]
  rw [localPartA_mul hc P.primPart_ne_zero, localPartA_C, one_mul]

/-- Removing pure-`X` content via `primPart` preserves `localPartB` for nonzero `P`. -/
theorem localPartB_primPart {P : F[X][Y]} (hP : P ≠ 0) (α β : F) :
    localPartB P.primPart α β = localPartB P α β := by
  have hc : (C P.content : F[X][Y]) ≠ 0 := C_ne_zero.mpr (content_eq_zero_iff.not.mpr hP)
  conv_rhs => rw [P.eq_C_content_mul_primPart]
  rw [localPartB_mul hc P.primPart_ne_zero, localPartB_C, one_mul]

/-- Removing pure-`X` content via `primPart` preserves `localPartC` for nonzero `P`. -/
theorem localPartC_primPart {P : F[X][Y]} (hP : P ≠ 0) (α β : F) :
    localPartC P.primPart α β = localPartC P α β := by
  have hc : (C P.content : F[X][Y]) ≠ 0 := C_ne_zero.mpr (content_eq_zero_iff.not.mpr hP)
  conv_rhs => rw [P.eq_C_content_mul_primPart]
  rw [localPartC_mul hc P.primPart_ne_zero, localPartC_C, one_mul]

/-- `localPartD P.primPart α β` divides `localPartD P α β` for nonzero `P`. -/
theorem localPartD_primPart_dvd {P : F[X][Y]} (hP : P ≠ 0) (α β : F) :
    localPartD P.primPart α β ∣ localPartD P α β := by
  have hc : (C P.content : F[X][Y]) ≠ 0 := C_ne_zero.mpr (content_eq_zero_iff.not.mpr hP)
  conv_rhs => rw [P.eq_C_content_mul_primPart]
  rw [localPartD_mul hc P.primPart_ne_zero]; exact dvd_mul_left _ _

/-- If `(Y - C f) ∣ P` (`P ≠ 0`) and `f(α) = β`, then `(Y - C f)` divides `localPartA P α β`. -/
theorem Y_sub_C_dvd_localPartA {P : F[X][Y]} (hP : P ≠ 0) {f : F[X]} (hdvd : (Y - C f) ∣ P)
    {α β : F} (heval : f.eval α = β) : (Y - C f) ∣ localPartA P α β :=
  (irreducible_dvd_localPartA_iff hP (irreducible_X_sub_C f) α β).mpr
    ⟨hdvd, isClassA_Y_sub_C_iff.mpr heval⟩

/-- If `(Y - C f) ∣ P` (`P ≠ 0`) and `f(α) ≠ β`, then `(Y - C f)` divides `localPartB P α β`. -/
theorem Y_sub_C_dvd_localPartB {P : F[X][Y]} (hP : P ≠ 0) {f : F[X]} (hdvd : (Y - C f) ∣ P)
    {α β : F} (hne : f.eval α ≠ β) : (Y - C f) ∣ localPartB P α β :=
  (irreducible_dvd_localPartB_iff hP (irreducible_X_sub_C f) α β).mpr
    ⟨hdvd, isClassB_Y_sub_C_iff.mpr hne⟩

/-- If `(Y - C f) ∣ P` and `P` is associated to `localPartA P α β`, then `f(α) = β`. -/
theorem eval_eq_of_Y_sub_C_dvd_of_associated_localPartA {P : F[X][Y]} {f : F[X]}
    (hdvd : (Y - C f) ∣ P) {α β : F} (hA : Associated P (localPartA P α β)) :
    f.eval α = β := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact localPartA_ne_zero 0 α β ((associated_zero_iff_eq_zero _).mp hA.symm)
  exact isClassA_Y_sub_C_iff.mp
    ((irreducible_dvd_localPartA_iff hP0 (irreducible_X_sub_C f) α β).mp (hdvd.trans hA.dvd)).2

end LocalParts

end Papers.arxiv_2511_05176
