module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruslan Nauryzbaev, Ivan Shestakov, Ualbai
   Umirbaev, "Chein Automorphisms of Free Metabelian Anticommutative Algebras",
   arXiv:2512.11688, https://arxiv.org/abs/2512.11688v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11688.Filtration
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Absolute Wildness of Chein Automorphisms in Rank $n \ge 3$

Formalization of Theorem 1 in Section 7 of Ruslan Nauryzbaev, Ivan Shestakov,
and Ualbai Umirbaev, *"Chein Automorphisms of Free Metabelian Anticommutative Algebras"*
(`arXiv:2512.11688v1`).

## Main declarations

- **Theorem 1**:
  `theorem1_tau_absolutely_wild`, proving unconditionally over an arbitrary field $K$ (including
  characteristics $2$ and $3$) that $\tau = (x_1 + (x_3 x_2)x_1, x_2, \dots, x_n)$ is an
  absolutely wild automorphism of the free metabelian anticommutative algebra $A$ for all $n \ge 3$,
  and its corollary `theorem1_tau_notMem_tameSubgroup` ($\tau \notin \mathrm{TAut}(A)$, hence
  $\mathrm{TAut}(A) \subsetneq \mathrm{ATAut}(A)$).

## Axioms

All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open PaperLib
open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2512_11688

/-! ### Proof of Theorem 1: $\tau$ is Absolutely Wild for $n \ge 3$ -/

section Theorem1Proof

private def IsFreeElementaryAut {K : Type*} {n : ℕ} [Field K]
    (Ψ : FreeAnticommRank K n ≃ₙₐ[K] FreeAnticommRank K n) : Prop :=
  ∃ (i : Fin n) (α : Kˣ) (f : FreeAnticommRank K n),
    f ∈ NonUnitalAlgebra.adjoin K (freeGen K '' {j : Fin n | j ≠ i}) ∧
      ∀ j : Fin n, Ψ (freeGen K j) = if j = i then α.1 • freeGen K i + f else freeGen K j

private def IsFreeTameAut {K : Type*} {n : ℕ} [Field K]
    (Ψ : FreeAnticommRank K n ≃ₙₐ[K] FreeAnticommRank K n) : Prop :=
  ∀ P : (FreeAnticommRank K n ≃ₙₐ[K] FreeAnticommRank K n) → Prop,
    P (NonUnitalAlgEquiv.refl K (FreeAnticommRank K n)) →
    (∀ {η}, IsFreeElementaryAut η → P η) →
    (∀ {Φ₁ Φ₂}, P Φ₁ → P Φ₂ → P (Φ₂.trans Φ₁)) →
    (∀ {Φ}, P Φ → P Φ.symm) →
    P Ψ

private lemma isFreeTameAut_refl (K : Type*) (n : ℕ) [Field K] :
    IsFreeTameAut (NonUnitalAlgEquiv.refl K (FreeAnticommRank K n)) :=
  fun _ hrefl _ _ _ ↦ hrefl

private lemma isFreeTameAut_elem {K : Type*} {n : ℕ} [Field K]
    {η : FreeAnticommRank K n ≃ₙₐ[K] FreeAnticommRank K n}
    (hη : IsFreeElementaryAut η) : IsFreeTameAut η :=
  fun _ _ helem _ _ ↦ helem hη

private lemma isFreeTameAut_trans {K : Type*} {n : ℕ} [Field K]
    {Φ₁ Φ₂ : FreeAnticommRank K n ≃ₙₐ[K] FreeAnticommRank K n}
    (h₁ : IsFreeTameAut Φ₁) (h₂ : IsFreeTameAut Φ₂) :
    IsFreeTameAut (Φ₂.trans Φ₁) :=
  fun P hrefl helem htrans hsymm ↦
    htrans (h₁ P hrefl helem htrans hsymm) (h₂ P hrefl helem htrans hsymm)

private lemma isFreeTameAut_symm {K : Type*} {n : ℕ} [Field K]
    {Φ : FreeAnticommRank K n ≃ₙₐ[K] FreeAnticommRank K n}
    (hΦ : IsFreeTameAut Φ) : IsFreeTameAut Φ.symm :=
  fun P hrefl helem htrans hsymm ↦
    hsymm (hΦ P hrefl helem htrans hsymm)

private lemma exists_lift_adjoin_subgen {K : Type*} {n : ℕ} [Field K] (i : Fin n)
    {f : MetabelianAnticommAlg K n}
    (hf : f ∈ NonUnitalAlgebra.adjoin K (gen K '' {j : Fin n | j ≠ i})) :
    ∃ F ∈ NonUnitalAlgebra.adjoin K (freeGen K '' {j : Fin n | j ≠ i}),
      FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K F = f := by
  refine NonUnitalAlgebra.adjoin_induction
    (mem := ?_) (zero := ⟨0, zero_mem _, map_zero _⟩)
    (add := fun _ _ _ _ ⟨F₁, hF₁, h₁⟩ ⟨F₂, hF₂, h₂⟩ ↦
      ⟨F₁ + F₂, add_mem hF₁ hF₂, by rw [map_add, h₁, h₂]⟩)
    (smul := fun r _ _ ⟨F, hF, h₁⟩ ↦ ⟨r • F, SMulMemClass.smul_mem r hF, by rw [map_smul, h₁]⟩)
    (mul := fun _ _ _ _ ⟨F₁, hF₁, h₁⟩ ⟨F₂, hF₂, h₂⟩ ↦
      ⟨F₁ * F₂, mul_mem hF₁ hF₂, by rw [map_mul, h₁, h₂]⟩) hf
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨freeGen K j, NonUnitalAlgebra.subset_adjoin K ⟨j, hj, rfl⟩, rfl⟩

private lemma freeEnd_fix_adjoin_subgen {K : Type*} {n : ℕ} [Field K] (i : Fin n)
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n)
    (hfix : ∀ j : Fin n, j ≠ i → φ (freeGen K j) = freeGen K j)
    {F : FreeAnticommRank K n}
    (hF : F ∈ NonUnitalAlgebra.adjoin K (freeGen K '' {j : Fin n | j ≠ i})) : φ F = F := by
  refine NonUnitalAlgebra.adjoin_induction
    (mem := ?_) (zero := map_zero φ)
    (add := fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy])
    (smul := fun r _ _ hx ↦ by rw [map_smul, hx])
    (mul := fun _ _ _ _ hx hy ↦ by rw [map_mul, hx, hy]) hF
  rintro _ ⟨j, hj, rfl⟩
  exact hfix j hj

private noncomputable def freeElementaryToHom {K : Type*} {n : ℕ} [Field K]
    (i : Fin n) (α : Kˣ) (F : FreeAnticommRank K n) :
    FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n :=
  FreeAnticommAlgebra.lift K (FreeAnticommAlgebra.isAnticommutativeMul K (Fin n))
    (fun j ↦ if j = i then α.1 • freeGen K i + F else freeGen K j)

private lemma freeElementaryToHom_freeGen {K : Type*} {n : ℕ} [Field K]
    (i : Fin n) (α : Kˣ) (F : FreeAnticommRank K n) (j : Fin n) :
    freeElementaryToHom i α F (freeGen K j) =
      if j = i then α.1 • freeGen K i + F else freeGen K j :=
  FreeAnticommAlgebra.lift_of_apply K (FreeAnticommAlgebra.isAnticommutativeMul K (Fin n)) _ j

private noncomputable def freeElementaryAut {K : Type*} {n : ℕ} [Field K]
    (i : Fin n) (α : Kˣ) (F : FreeAnticommRank K n)
    (hF : F ∈ NonUnitalAlgebra.adjoin K (freeGen K '' {j : Fin n | j ≠ i})) :
    FreeAnticommRank K n ≃ₙₐ[K] FreeAnticommRank K n :=
  let toHom := freeElementaryToHom i α F
  let invHom := freeElementaryToHom i α⁻¹ (-(α⁻¹.1 • F))
  have htoF : toHom F = F := freeEnd_fix_adjoin_subgen i toHom
    (fun j hj ↦ by rw [freeElementaryToHom_freeGen, ite_eq_right_iff.mpr fun h ↦ absurd h hj]) hF
  have hinvF : invHom F = F := freeEnd_fix_adjoin_subgen i invHom
    (fun j hj ↦ by rw [freeElementaryToHom_freeGen, ite_eq_right_iff.mpr fun h ↦ absurd h hj]) hF
  { toHom with
    invFun := invHom
    left_inv := fun x ↦ by
      have hleft : invHom.comp toHom = NonUnitalAlgHom.id K (FreeAnticommRank K n) := by
        refine FreeAnticommAlgebra.hom_ext fun j ↦ ?_
        change invHom (toHom (freeGen K j)) = freeGen K j
        by_cases hj : j = i
        · subst hj; dsimp only [toHom, invHom]
          simp only [freeElementaryToHom_freeGen, ↓reduceIte, map_add, map_smul,
            ← sub_eq_add_neg, smul_sub, smul_smul, Units.mul_inv, one_smul]
          rw [show freeElementaryToHom j α⁻¹ (-(α⁻¹.1 • F)) F = F from hinvF, sub_add_cancel]
        · dsimp only [toHom, invHom]
          rw [freeElementaryToHom_freeGen, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
            freeElementaryToHom_freeGen, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      exact DFunLike.congr_fun hleft x
    right_inv := fun x ↦ by
      have hright : toHom.comp invHom = NonUnitalAlgHom.id K (FreeAnticommRank K n) := by
        refine FreeAnticommAlgebra.hom_ext fun j ↦ ?_
        change toHom (invHom (freeGen K j)) = freeGen K j
        by_cases hj : j = i
        · subst hj; dsimp only [invHom, toHom]
          simp only [freeElementaryToHom_freeGen, ↓reduceIte, ← sub_eq_add_neg, map_sub,
            map_smul, smul_add, smul_smul, Units.inv_mul, one_smul]
          rw [show freeElementaryToHom j α F F = F from htoF, add_sub_cancel_right]
        · dsimp only [toHom, invHom]
          rw [freeElementaryToHom_freeGen, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
            freeElementaryToHom_freeGen, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      exact DFunLike.congr_fun hright x }

private lemma exists_freeTame_lift_tame {K : Type*} {n : ℕ} [Field K]
    {ψ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n}
    (hψ : ψ ∈ tameSubgroup K n) :
    ∃ Ψ : FreeAnticommRank K n ≃ₙₐ[K] FreeAnticommRank K n,
      IsFreeTameAut Ψ ∧ FreeAnticommAlgebra.descendMetabelianAut Ψ = ψ := by
  refine Subgroup.closure_induction
    (p := fun g _ ↦ ∃ Ψ : FreeAnticommRank K n ≃ₙₐ[K] FreeAnticommRank K n,
      IsFreeTameAut Ψ ∧ FreeAnticommAlgebra.descendMetabelianAut Ψ = g)
    ?_ ?_ ?_ ?_ hψ
  · rintro φ ⟨i, α, f, hf, hφ⟩
    obtain ⟨F, hF, hF_mk⟩ := exists_lift_adjoin_subgen i hf
    let Ψ := freeElementaryAut i α F hF
    have hΨ_gen : ∀ j : Fin n,
        Ψ (freeGen K j) = if j = i then α.1 • freeGen K i + F else freeGen K j :=
      fun j ↦ freeElementaryToHom_freeGen i α F j
    refine ⟨Ψ, isFreeTameAut_elem ⟨i, α, F, hF, hΨ_gen⟩, ?_⟩
    have hcomp :
        (FreeAnticommAlgebra.descendMetabelianAut Ψ).toNonUnitalAlgHom = φ.toNonUnitalAlgHom := by
      refine FreeMetabelianAnticommAlgebra.hom_ext fun j ↦ ?_
      change FreeAnticommAlgebra.descendMetabelianAut Ψ (gen K j) = φ (gen K j)
      rw [hφ j, gen_def, FreeAnticommAlgebra.descendMetabelianAut_of, ← freeGen_def, hΨ_gen j]
      split_ifs
      · rw [map_add, map_smul, hF_mk]; rfl
      · rfl
    exact NonUnitalAlgEquiv.ext fun x ↦ DFunLike.congr_fun hcomp x
  · exact ⟨_, isFreeTameAut_refl K n, FreeAnticommAlgebra.descendMetabelianAut_refl⟩
  · rintro _ _ _ _ ⟨Φ, hΦ, rfl⟩ ⟨Ψ, hΨ, rfl⟩
    exact ⟨Ψ.trans Φ, isFreeTameAut_trans hΦ hΨ, FreeAnticommAlgebra.descendMetabelianAut_trans Ψ Φ⟩
  · rintro _ _ ⟨Ψ, hΨ, rfl⟩
    exact ⟨Ψ.symm, isFreeTameAut_symm hΨ, (FreeAnticommAlgebra.descendMetabelianAut_symm Ψ).symm⟩

/-! #### Commutative weight-truncated enveloping quotient $R = K[\mathcal{R}] / I_{\ge 3}$ -/

private abbrev RegWord (n : ℕ) : Type _ := {w : FreeMagma (Fin n) // FreeMagma.IsRegular w}

private def monomWeight {n : ℕ} (m : RegWord n →₀ ℕ) : ℕ := m.sum fun u k ↦ k * u.1.length

private def hasMinWeight {K : Type*} {n : ℕ} [Field K] (d : ℕ)
    (p : MvPolynomial (RegWord n) K) : Prop :=
  ∀ m : RegWord n →₀ ℕ, monomWeight m < d → p.coeff m = 0

private lemma hasMinWeight_of_le {K : Type*} {n d₁ d₂ : ℕ} [Field K] (hd : d₁ ≤ d₂)
    {p : MvPolynomial (RegWord n) K} (hp : hasMinWeight d₂ p) : hasMinWeight d₁ p :=
  fun m hm ↦ hp m (lt_of_lt_of_le hm hd)

private lemma hasMinWeight_add {K : Type*} {n d : ℕ} [Field K]
    {p q : MvPolynomial (RegWord n) K} (hp : hasMinWeight d p) (hq : hasMinWeight d q) :
    hasMinWeight d (p + q) := fun m hm ↦ by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp m hm, hq m hm, add_zero]

private lemma hasMinWeight_sub {K : Type*} {n d : ℕ} [Field K]
    {p q : MvPolynomial (RegWord n) K} (hp : hasMinWeight d p) (hq : hasMinWeight d q) :
    hasMinWeight d (p - q) := fun m hm ↦ by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hp m hm, hq m hm, sub_zero]

private lemma hasMinWeight_smul {K : Type*} {n d : ℕ} [Field K] (c : K)
    {p : MvPolynomial (RegWord n) K} (hp : hasMinWeight d p) : hasMinWeight d (c • p) :=
  fun m hm ↦ by rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hp m hm, smul_zero]

private lemma hasMinWeight_mul {K : Type*} {n d₁ d₂ : ℕ} [Field K]
    {p q : MvPolynomial (RegWord n) K} (hp : hasMinWeight d₁ p) (hq : hasMinWeight d₂ q) :
    hasMinWeight (d₁ + d₂) (p * q) := by
  intro m hm; rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hw_sum : monomWeight ab.1 + monomWeight ab.2 = monomWeight m := by
    unfold monomWeight
    rw [← Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finset.mem_antidiagonal.mp hab]
  by_cases h1 : monomWeight ab.1 < d₁
  · rw [hp ab.1 h1, zero_mul]
  · rw [hq ab.2 (by omega), mul_zero]

private lemma hasMinWeight_X {K : Type*} {n : ℕ} [Field K] (u : RegWord n) :
    hasMinWeight u.1.length (MvPolynomial.X u : MvPolynomial (RegWord n) K) := by
  intro m hm; rw [MvPolynomial.coeff_X]
  split_ifs with h
  · subst h; simp only [monomWeight, Finsupp.sum_single_index, zero_mul, one_mul] at hm; omega
  · rfl

private def weightGeThreeIdeal (K : Type*) (n : ℕ) [Field K] :
    Ideal (MvPolynomial (RegWord n) K) where
  carrier := {p | hasMinWeight 3 p}
  add_mem' := hasMinWeight_add
  zero_mem' _ _ := by simp
  smul_mem' p {q} hq := by
    change hasMinWeight 3 (p * q); rw [← zero_add 3]
    exact hasMinWeight_mul (fun _ hm ↦ by omega) hq

private noncomputable def toMvPoly (K : Type*) (n : ℕ) [Field K] :
    FreeAnticommAlgebra.UniversalEnv K (Fin n) →ₐ[K] MvPolynomial (RegWord n) K :=
  FreeAlgebra.lift K MvPolynomial.X

private noncomputable def toTruncComm (K : Type*) (n : ℕ) [Field K] :
    FreeAnticommAlgebra.UniversalEnv K (Fin n) →ₐ[K]
      (MvPolynomial (RegWord n) K ⧸ weightGeThreeIdeal K n) :=
  (Ideal.Quotient.mkₐ K (weightGeThreeIdeal K n)).comp (toMvPoly K n)

private lemma freeMagma_degree_eq_length {X : Type*} (w : FreeMagma X) : w.degree = w.length := by
  induction w with
  | ih1 _ => rfl
  | ih2 u v ihu ihv => simp [FreeMagma.degree_mul, FreeMagma.length, ihu, ihv]

private lemma hasMinWeight_toMvPoly_rightMulOp_of_proj_eq_zero {K : Type*} {n m : ℕ} [Field K]
    {b : FreeAnticommRank K n}
    (hb : ∀ d < m, FreeAnticommAlgebra.homogeneousProj K (Fin n) d b = 0) :
    hasMinWeight m (toMvPoly K n (FreeAnticommAlgebra.rightMulOp K (Fin n) b)) := by
  let reprB := (FreeAnticommAlgebra.regularBasis K (Fin n)).repr b
  have hrm : FreeAnticommAlgebra.rightMulOp K (Fin n) b =
      ∑ u ∈ reprB.support, reprB u • FreeAlgebra.ι K u := by
    rw [FreeAnticommAlgebra.rightMulOp_def, Module.Basis.constr_apply, Finsupp.sum]
  rw [hrm, map_sum (toMvPoly K n)]
  refine Finset.sum_induction _ (fun p ↦ hasMinWeight m p)
    (fun _ _ hp hq ↦ hasMinWeight_add hp hq) (fun _ _ ↦ by simp) fun u hu ↦ ?_
  have hu_ne : reprB u ≠ 0 := Finsupp.mem_support_iff.mp hu
  have hm_le : m ≤ u.1.length := by
    by_contra hlt; push Not at hlt
    have hb_sum : b = ∑ v ∈ reprB.support, reprB v • FreeAnticommAlgebra.word K v.1 := by
      have hsr := ((FreeAnticommAlgebra.regularBasis K (Fin n)).linearCombination_repr b).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsr
      simpa only [FreeAnticommAlgebra.regularBasis_apply] using hsr
    have hp := congrArg
      (fun x ↦ (FreeAnticommAlgebra.equivRegularWordAlg K (Fin n)
        (FreeAnticommAlgebra.homogeneousProj K (Fin n) u.1.length x)) u) hb_sum
    rw [hb u.1.length hlt, map_zero] at hp
    have hmap_sum :
        ∀ s : Finset (RegWord n),
          (FreeAnticommAlgebra.equivRegularWordAlg K (Fin n)
            (FreeAnticommAlgebra.homogeneousProj K (Fin n) u.1.length
              (∑ v ∈ s, reprB v • FreeAnticommAlgebra.word K v.1))) u =
          ∑ v ∈ s,
            (FreeAnticommAlgebra.equivRegularWordAlg K (Fin n)
              (FreeAnticommAlgebra.homogeneousProj K (Fin n) u.1.length
                (reprB v • FreeAnticommAlgebra.word K v.1))) u := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, map_add, map_add, Finsupp.add_apply, ih, Finset.sum_insert ha]
    rw [hmap_sum, Finset.sum_eq_single u] at hp
    · rw [map_smul, ← freeMagma_degree_eq_length u.1,
        FreeAnticommAlgebra.homogeneousProj_word_self, map_smul,
        FreeAnticommAlgebra.equivRegularWordAlg_word, Finsupp.smul_single,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at hp
      exact hu_ne hp.symm
    · intro v _ hvu
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hlen : v.1.length = u.1.length
      · have hdeg : u.1.length = v.1.degree := by rw [freeMagma_degree_eq_length]; exact hlen.symm
        rw [hdeg, FreeAnticommAlgebra.homogeneousProj_word_self,
          FreeAnticommAlgebra.equivRegularWordAlg_word,
          Finsupp.single_eq_of_ne (Ne.symm hvu), mul_zero]
      · rw [FreeAnticommAlgebra.homogeneousProj_word_ne
          (by rw [freeMagma_degree_eq_length]; exact Ne.symm hlen),
          map_zero, Finsupp.zero_apply, mul_zero]
    · intro hnot; exact absurd hu hnot
  rw [map_smul, toMvPoly, FreeAlgebra.lift_ι_apply]
  exact hasMinWeight_smul (reprB u) (hasMinWeight_of_le hm_le (hasMinWeight_X u))

private lemma foxDeriv_word_hasMinWeight {K : Type*} {n : ℕ} [Field K]
    (w : FreeMagma (Fin n)) (i : Fin n) :
    hasMinWeight (w.length - 1)
      (toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n)
        (FreeAnticommAlgebra.word K w) i)) := by
  induction w with
  | ih1 _ => simp only [FreeMagma.length, Nat.sub_self]; exact fun _ hm ↦ by omega
  | ih2 u v ihu ihv =>
    rw [FreeAnticommAlgebra.word_mul, FreeAnticommAlgebra.foxDeriv_mul, map_sub, map_mul, map_mul]
    have hu_pos := u.length_pos; have hv_pos := v.length_pos
    have hlen1 : (u.length - 1) + v.length = (u * v).length - 1 := by
      simp only [FreeMagma.length]; omega
    have hlen2 : (v.length - 1) + u.length = (u * v).length - 1 := by
      simp only [FreeMagma.length]; omega
    have hr := fun z : FreeMagma (Fin n) ↦
      hasMinWeight_toMvPoly_rightMulOp_of_proj_eq_zero (K := K) (b := FreeAnticommAlgebra.word K z)
        fun d hd ↦ FreeAnticommAlgebra.homogeneousProj_word_ne
          (by rw [freeMagma_degree_eq_length]; exact Nat.ne_of_lt hd)
    exact hasMinWeight_sub
      (hlen1 ▸ hasMinWeight_mul ihu (hr v)) (hlen2 ▸ hasMinWeight_mul ihv (hr u))

private lemma foxDeriv_homogeneousProj_hasMinWeight {K : Type*} {n d : ℕ} [Field K]
    (b : FreeAnticommRank K n) (i : Fin n) :
    hasMinWeight (d - 1)
      (toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n)
        (FreeAnticommAlgebra.homogeneousProj K (Fin n) d b) i)) := by
  obtain ⟨p, rfl⟩ := FreeAnticommAlgebra.mk_surjective K b
  rw [FreeAnticommAlgebra.homogeneousProj_mk]
  refine @MonoidAlgebra.induction_linear K (FreeMagma (Fin n)) _
    (fun q ↦ hasMinWeight (d - 1)
      (toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n)
        (FreeAnticommAlgebra.mk K
          (FreeNonUnitalNonAssocAlgebra.homogeneousProj K (Fin n) d q)) i)))
    p (by simp only [map_zero, FreeAnticommAlgebra.foxDeriv_zero]; exact fun _ _ ↦ by simp)
    (fun _ _ hq₁ hq₂ ↦ by
      rw [map_add, map_add, FreeAnticommAlgebra.foxDeriv_add, map_add]
      exact hasMinWeight_add hq₁ hq₂)
    fun w c ↦ ?_
  rw [FreeNonUnitalNonAssocAlgebra.homogeneousProj_single]
  split_ifs with hdeg
  · have hsc :
        FreeAnticommAlgebra.mk K (MonoidAlgebra.single w c) =
          c • FreeAnticommAlgebra.word K w := by
      rw [FreeAnticommAlgebra.word_def, ← map_smul]; congr 1; simp
    rw [hsc, FreeAnticommAlgebra.foxDeriv_smul, map_smul]
    have hlen : d - 1 = w.length - 1 := by rw [← hdeg, freeMagma_degree_eq_length]
    exact hasMinWeight_smul c (hlen ▸ foxDeriv_word_hasMinWeight w i)
  · simp only [map_zero, FreeAnticommAlgebra.foxDeriv_zero]; exact fun _ _ ↦ by simp

private lemma foxDeriv_mem_powIdeal_hasMinWeight {K : Type*} {n m : ℕ} [Field K] (hm : 1 ≤ m)
    {b : FreeAnticommRank K n}
    (hb : b ∈ NonAssocAlg.powIdeal K (FreeAnticommRank K n) m) (i : Fin n) :
    hasMinWeight (m - 1) (toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n) b i)) := by
  obtain ⟨N, hN⟩ := FreeAnticommAlgebra.exists_sum_homogeneousProj b
  have hsum :
      toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n) b i) =
        ∑ d ∈ Finset.range N,
          toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n)
            (FreeAnticommAlgebra.homogeneousProj K (Fin n) d b) i) := by
    conv_lhs => rw [hN]
    induction Finset.range N using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, FreeAnticommAlgebra.foxDeriv_add, map_add, ih,
        Finset.sum_insert ha]
  rw [hsum]
  refine Finset.sum_induction _ (fun p ↦ hasMinWeight (m - 1) p)
    (fun _ _ hp hq ↦ hasMinWeight_add hp hq) (fun _ _ ↦ by simp) fun d _ ↦ ?_
  by_cases hdm : d < m
  · have h0 := (FreeAnticommAlgebra.mem_powIdeal_iff_homogeneousProj_eq_zero hm b).mp hb d hdm
    rw [h0, FreeAnticommAlgebra.foxDeriv_zero, map_zero]; exact fun _ _ ↦ by simp
  · exact hasMinWeight_of_le (by omega) (foxDeriv_homogeneousProj_hasMinWeight b i)

private lemma freeEnd_word_proj_eq_zero {K : Type*} {n : ℕ} [Field K]
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n) (w : FreeMagma (Fin n)) :
    ∀ d < w.length,
      FreeAnticommAlgebra.homogeneousProj K (Fin n) d (φ (FreeAnticommAlgebra.word K w)) = 0 := by
  induction w with
  | ih1 j =>
    intro d hd; have hd0 : d = 0 := by simp [FreeMagma.length] at hd; omega
    subst hd0; rw [FreeAnticommAlgebra.homogeneousProj_zero, LinearMap.zero_apply]
  | ih2 u v ihu ihv =>
    intro d hd
    rw [FreeAnticommAlgebra.word_mul, map_mul, FreeAnticommAlgebra.homogeneousProj_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simp only [FreeMagma.length] at hd
    by_cases hiu : i < u.length
    · rw [ihu i hiu, zero_mul]
    · rw [ihv (d - i) (by omega), mul_zero]

private noncomputable def indMvEnd {K : Type*} {n : ℕ} [Field K]
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n) :
    MvPolynomial (RegWord n) K →ₐ[K] MvPolynomial (RegWord n) K :=
  MvPolynomial.aeval fun u ↦
    toMvPoly K n (FreeAnticommAlgebra.inducedEnvEnd φ (FreeAlgebra.ι K u))

private lemma indMvEnd_comp_toMvPoly {K : Type*} {n : ℕ} [Field K]
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n)
    (x : FreeAnticommAlgebra.UniversalEnv K (Fin n)) :
    indMvEnd φ (toMvPoly K n x) = toMvPoly K n (FreeAnticommAlgebra.inducedEnvEnd φ x) := by
  have hcomp :
      (indMvEnd φ).comp (toMvPoly K n) =
        (toMvPoly K n).comp (FreeAnticommAlgebra.inducedEnvEnd φ) := by
    apply FreeAlgebra.hom_ext; funext u
    change indMvEnd φ (toMvPoly K n (FreeAlgebra.ι K u)) =
      toMvPoly K n (FreeAnticommAlgebra.inducedEnvEnd φ (FreeAlgebra.ι K u))
    simp [toMvPoly, indMvEnd]
  exact DFunLike.congr_fun hcomp x

private lemma indMvEnd_monomial_hasMinWeight {K : Type*} {n : ℕ} [Field K]
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n)
    (m : RegWord n →₀ ℕ) (c : K) :
    hasMinWeight (monomWeight m) (indMvEnd φ (MvPolynomial.monomial m c)) := by
  induction m using Finsupp.induction with
  | zero => exact fun _ hm ↦ by simp [monomWeight] at hm
  | single_add u k m' _ _ ih =>
    have hmw : monomWeight (Finsupp.single u k + m') = k * u.1.length + monomWeight m' := by
      unfold monomWeight
      rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finsupp.sum_single_index (zero_mul _)]
    rw [hmw, add_comm (Finsupp.single u k) m', MvPolynomial.monomial_add_single, map_mul, map_pow,
      add_comm (k * u.1.length)]
    have hX : hasMinWeight u.1.length (indMvEnd φ (MvPolynomial.X u)) := by
      simp only [indMvEnd, MvPolynomial.aeval_X, FreeAnticommAlgebra.inducedEnvEnd_ι]
      exact hasMinWeight_toMvPoly_rightMulOp_of_proj_eq_zero (freeEnd_word_proj_eq_zero φ u.1)
    have hpow : ∀ r : ℕ, hasMinWeight (r * u.1.length) ((indMvEnd φ (MvPolynomial.X u)) ^ r) := by
      intro r; induction r with
      | zero => exact fun _ hm ↦ by simp at hm
      | succ r ihr =>
        rw [pow_succ, show (r + 1) * u.1.length = r * u.1.length + u.1.length by ring]
        exact hasMinWeight_mul ihr hX
    exact hasMinWeight_mul ih (hpow k)

private lemma indMvEnd_maps_weightGeThreeIdeal {K : Type*} {n : ℕ} [Field K]
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n) :
    weightGeThreeIdeal K n ≤ Ideal.comap (indMvEnd φ) (weightGeThreeIdeal K n) := by
  intro p hp; change hasMinWeight 3 (indMvEnd φ p)
  rw [MvPolynomial.as_sum p, map_sum]
  refine Finset.sum_induction _ (fun q ↦ hasMinWeight 3 q)
    (fun _ _ hq₁ hq₂ ↦ hasMinWeight_add hq₁ hq₂) (fun _ _ ↦ by simp) fun m hm ↦ ?_
  have hm_ne : p.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hmw : 3 ≤ monomWeight m := by by_contra hlt; push Not at hlt; exact hm_ne (hp m hlt)
  exact hasMinWeight_of_le hmw (indMvEnd_monomial_hasMinWeight φ m (p.coeff m))

private noncomputable def indTruncEnd {K : Type*} {n : ℕ} [Field K]
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n) :
    (MvPolynomial (RegWord n) K ⧸ weightGeThreeIdeal K n) →ₐ[K]
      (MvPolynomial (RegWord n) K ⧸ weightGeThreeIdeal K n) :=
  Ideal.Quotient.liftₐ (weightGeThreeIdeal K n)
    ((Ideal.Quotient.mkₐ K (weightGeThreeIdeal K n)).comp (indMvEnd φ))
    fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (indMvEnd_maps_weightGeThreeIdeal φ hp)

private lemma indTruncEnd_comp_toTruncComm {K : Type*} {n : ℕ} [Field K]
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n)
    (x : FreeAnticommAlgebra.UniversalEnv K (Fin n)) :
    indTruncEnd φ (toTruncComm K n x) =
      toTruncComm K n (FreeAnticommAlgebra.inducedEnvEnd φ x) := by
  change Ideal.Quotient.mk (weightGeThreeIdeal K n) (indMvEnd φ (toMvPoly K n x)) =
    Ideal.Quotient.mk (weightGeThreeIdeal K n)
      (toMvPoly K n (FreeAnticommAlgebra.inducedEnvEnd φ x))
  rw [indMvEnd_comp_toMvPoly]

private lemma foxDeriv_eq_zero_of_mem_adjoin_subgen {K : Type*} {n : ℕ} [Field K] (i₀ : Fin n)
    {f : FreeAnticommRank K n}
    (hf : f ∈ NonUnitalAlgebra.adjoin K (freeGen K '' {j : Fin n | j ≠ i₀})) :
    FreeAnticommAlgebra.foxDeriv K (Fin n) f i₀ = 0 := by
  refine NonUnitalAlgebra.adjoin_induction
    (mem := ?_) (zero := FreeAnticommAlgebra.foxDeriv_zero i₀)
    (add := fun _ _ _ _ hx hy ↦ by rw [FreeAnticommAlgebra.foxDeriv_add, hx, hy, add_zero])
    (smul := fun r _ _ hx ↦ by rw [FreeAnticommAlgebra.foxDeriv_smul, hx, smul_zero])
    (mul := fun _ _ _ _ hx hy ↦ by
      rw [FreeAnticommAlgebra.foxDeriv_mul, hx, hy, zero_mul, zero_mul, sub_self]) hf
  rintro _ ⟨j, hj, rfl⟩
  exact FreeAnticommAlgebra.foxDeriv_of_ne hj.symm

private lemma det_endJacobian_freeElementaryAut {K : Type*} {n : ℕ} [Field K]
    {η : FreeAnticommRank K n ≃ₙₐ[K] FreeAnticommRank K n} (hη : IsFreeElementaryAut η) :
    ∃ c : Kˣ,
      Matrix.det ((FreeAnticommAlgebra.endJacobian η.toNonUnitalAlgHom).map
        (toTruncComm K n)) = algebraMap K _ c.1 := by
  obtain ⟨i₀, α, f, hf, hη_gen⟩ := hη
  refine ⟨α, ?_⟩
  set M : Matrix (Fin n) (Fin n) (MvPolynomial (RegWord n) K ⧸ weightGeThreeIdeal K n) :=
    (FreeAnticommAlgebra.endJacobian η.toNonUnitalAlgHom).map (toTruncComm K n)
  have hcol : ∀ j : Fin n, j ≠ i₀ → ∀ i : Fin n, M i j = if i = j then 1 else 0 := by
    intro j hj i
    simp only [M, Matrix.map_apply, FreeAnticommAlgebra.endJacobian_apply]
    change toTruncComm K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (η (freeGen K j)) i) = _
    rw [hη_gen j, ite_eq_right_iff.mpr fun h ↦ absurd h hj, freeGen_def,
      FreeAnticommAlgebra.foxDeriv_of]
    split_ifs <;> simp
  have hdiag : M i₀ i₀ = algebraMap K _ α.1 := by
    simp only [M, Matrix.map_apply, FreeAnticommAlgebra.endJacobian_apply]
    change toTruncComm K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (η (freeGen K i₀)) i₀) = _
    rw [hη_gen i₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, FreeAnticommAlgebra.foxDeriv_add,
      foxDeriv_eq_zero_of_mem_adjoin_subgen i₀ hf, add_zero, FreeAnticommAlgebra.foxDeriv_smul,
      freeGen_def, FreeAnticommAlgebra.foxDeriv_of_self, ← Algebra.algebraMap_eq_smul_one]
    exact AlgHom.commutes (toTruncComm K n) α.1
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hdiag]
    have herase : (∏ j ∈ Finset.univ.erase i₀, M j j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [hcol j (Finset.ne_of_mem_erase hj) j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [herase, mul_one]
  · intro σ _ hσ
    obtain ⟨j, hj⟩ := DFunLike.ne_iff.mp hσ
    have hσj : σ j ≠ j := hj
    by_cases hji₀ : j = i₀
    · subst hji₀
      have hσσj : σ (σ j) ≠ σ j := fun h ↦ hσj (σ.injective h)
      have hprod0 : (∏ k : Fin n, M (σ k) k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (σ j))
          (by rw [hcol (σ j) hσj (σ (σ j)), ite_eq_right_iff.mpr fun h ↦ absurd h hσσj])
      rw [hprod0, smul_zero]
    · have hprod0 : (∏ k : Fin n, M (σ k) k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j)
          (by rw [hcol j hji₀ (σ j), ite_eq_right_iff.mpr fun h ↦ absurd h hσj])
      rw [hprod0, smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma det_endJacobian_refl {K : Type*} (n : ℕ) [Field K] :
    Matrix.det ((FreeAnticommAlgebra.endJacobian
      (NonUnitalAlgEquiv.refl K (FreeAnticommRank K n)).toNonUnitalAlgHom).map
      (toTruncComm K n)) = 1 := by
  have hid : (NonUnitalAlgEquiv.refl K (FreeAnticommRank K n)).toNonUnitalAlgHom =
      NonUnitalAlgHom.id K (FreeAnticommRank K n) := rfl
  rw [hid, FreeAnticommAlgebra.endJacobian_id]
  have hmap1 :
      ((1 : Matrix (Fin n) (Fin n) (FreeAnticommAlgebra.UniversalEnv K (Fin n))).map
        (toTruncComm K n)) = 1 := by
    ext i j; simp [Matrix.one_apply, apply_ite (toTruncComm K n)]
  rw [hmap1, Matrix.det_one]

private lemma det_endJacobian_trans {K : Type*} {n : ℕ} [Field K]
    (Φ₁ Φ₂ : FreeAnticommRank K n ≃ₙₐ[K] FreeAnticommRank K n) :
    Matrix.det ((FreeAnticommAlgebra.endJacobian (Φ₂.trans Φ₁).toNonUnitalAlgHom).map
      (toTruncComm K n)) =
    Matrix.det ((FreeAnticommAlgebra.endJacobian Φ₁.toNonUnitalAlgHom).map
      (toTruncComm K n)) *
    indTruncEnd Φ₁.toNonUnitalAlgHom
      (Matrix.det ((FreeAnticommAlgebra.endJacobian Φ₂.toNonUnitalAlgHom).map
        (toTruncComm K n))) := by
  have hcomp :
      (Φ₂.trans Φ₁).toNonUnitalAlgHom = Φ₁.toNonUnitalAlgHom.comp Φ₂.toNonUnitalAlgHom := rfl
  have hmap_mul :
      ((FreeAnticommAlgebra.endJacobian Φ₁.toNonUnitalAlgHom *
        (FreeAnticommAlgebra.endJacobian Φ₂.toNonUnitalAlgHom).map
          (FreeAnticommAlgebra.inducedEnvEnd Φ₁.toNonUnitalAlgHom)).map
        (toTruncComm K n)) =
      (FreeAnticommAlgebra.endJacobian Φ₁.toNonUnitalAlgHom).map (toTruncComm K n) *
        ((FreeAnticommAlgebra.endJacobian Φ₂.toNonUnitalAlgHom).map
          (FreeAnticommAlgebra.inducedEnvEnd Φ₁.toNonUnitalAlgHom)).map (toTruncComm K n) := by
    ext i j; simp [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [hcomp, FreeAnticommAlgebra.endJacobian_comp, hmap_mul, Matrix.det_mul]
  congr 1
  have hmap_eq :
      ((FreeAnticommAlgebra.endJacobian Φ₂.toNonUnitalAlgHom).map
        (FreeAnticommAlgebra.inducedEnvEnd Φ₁.toNonUnitalAlgHom)).map (toTruncComm K n) =
      (indTruncEnd Φ₁.toNonUnitalAlgHom).toRingHom.mapMatrix
        ((FreeAnticommAlgebra.endJacobian Φ₂.toNonUnitalAlgHom).map (toTruncComm K n)) := by
    ext i j
    simp only [Matrix.map_apply, RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact (indTruncEnd_comp_toTruncComm Φ₁.toNonUnitalAlgHom _).symm
  rw [hmap_eq]
  exact (RingHom.map_det (indTruncEnd Φ₁.toNonUnitalAlgHom).toRingHom
    ((FreeAnticommAlgebra.endJacobian Φ₂.toNonUnitalAlgHom).map (toTruncComm K n))).symm

private lemma det_endJacobian_freeTame {K : Type*} {n : ℕ} [Field K]
    {Ψ : FreeAnticommRank K n ≃ₙₐ[K] FreeAnticommRank K n}
    (hΨ : IsFreeTameAut Ψ) :
    ∃ c : Kˣ,
      Matrix.det ((FreeAnticommAlgebra.endJacobian Ψ.toNonUnitalAlgHom).map
        (toTruncComm K n)) = algebraMap K _ c.1 := by
  refine hΨ (fun Φ ↦ ∃ c : Kˣ,
      Matrix.det ((FreeAnticommAlgebra.endJacobian Φ.toNonUnitalAlgHom).map
        (toTruncComm K n)) = algebraMap K _ c.1)
    ?_ ?_ ?_ ?_
  · exact ⟨1, by rw [det_endJacobian_refl, Units.val_one, map_one]⟩
  · intro η hη
    exact det_endJacobian_freeElementaryAut hη
  · rintro Φ₁ Φ₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    exact ⟨c₁ * c₂, by
      rw [det_endJacobian_trans, hc₁, hc₂, AlgHom.commutes, Units.val_mul, map_mul]⟩
  · rintro Φ ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    let D_Φ := Matrix.det
      ((FreeAnticommAlgebra.endJacobian Φ.toNonUnitalAlgHom).map (toTruncComm K n))
    let D_s := Matrix.det
      ((FreeAnticommAlgebra.endJacobian Φ.symm.toNonUnitalAlgHom).map (toTruncComm K n))
    have htrans : Φ.symm.trans Φ = NonUnitalAlgEquiv.refl K (FreeAnticommRank K n) :=
      NonUnitalAlgEquiv.ext fun x ↦ Φ.apply_symm_apply x
    have h1 : D_Φ * indTruncEnd Φ.toNonUnitalAlgHom D_s = 1 := by
      have h0 := congrArg (fun E ↦
        Matrix.det ((FreeAnticommAlgebra.endJacobian E.toNonUnitalAlgHom).map
          (toTruncComm K n))) htrans
      rwa [det_endJacobian_trans Φ Φ.symm, det_endJacobian_refl] at h0
    change D_s = algebraMap K _ c⁻¹.1
    change D_Φ = algebraMap K _ c.1 at hc
    rw [hc] at h1
    have hinv : indTruncEnd Φ.toNonUnitalAlgHom D_s = algebraMap K _ c⁻¹.1 := by
      calc indTruncEnd Φ.toNonUnitalAlgHom D_s
          = algebraMap K _ c⁻¹.1 *
              (algebraMap K _ c.1 * indTruncEnd Φ.toNonUnitalAlgHom D_s) := by
            rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
        _ = algebraMap K _ c⁻¹.1 * 1 := by rw [h1]
        _ = algebraMap K _ c⁻¹.1 := mul_one _
    have hcancel :
        indTruncEnd Φ.symm.toNonUnitalAlgHom (indTruncEnd Φ.toNonUnitalAlgHom D_s) = D_s := by
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective D_s
      rw [← hq]
      change Ideal.Quotient.mk (weightGeThreeIdeal K n)
        (indMvEnd Φ.symm.toNonUnitalAlgHom (indMvEnd Φ.toNonUnitalAlgHom q)) =
        Ideal.Quotient.mk (weightGeThreeIdeal K n) q
      congr 1
      have hcomp_mv :
          (indMvEnd Φ.symm.toNonUnitalAlgHom).comp (indMvEnd Φ.toNonUnitalAlgHom) =
            AlgHom.id K (MvPolynomial (RegWord n) K) := by
        apply MvPolynomial.algHom_ext; intro u
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply]
        have hinner : indMvEnd Φ.toNonUnitalAlgHom (MvPolynomial.X u) =
            toMvPoly K n
              (FreeAnticommAlgebra.inducedEnvEnd Φ.toNonUnitalAlgHom (FreeAlgebra.ι K u)) :=
          MvPolynomial.aeval_X _ u
        have hcomp_env :
            FreeAnticommAlgebra.inducedEnvEnd Φ.symm.toNonUnitalAlgHom
              (FreeAnticommAlgebra.inducedEnvEnd Φ.toNonUnitalAlgHom (FreeAlgebra.ι K u)) =
              FreeAlgebra.ι K u := by
          rw [← AlgHom.comp_apply, ← FreeAnticommAlgebra.inducedEnvEnd_comp]
          have hid : Φ.symm.toNonUnitalAlgHom.comp Φ.toNonUnitalAlgHom =
              NonUnitalAlgHom.id K (FreeAnticommRank K n) :=
            FreeAnticommAlgebra.hom_ext fun j ↦ Φ.symm_apply_apply (FreeAnticommAlgebra.of K j)
          rw [hid, FreeAnticommAlgebra.inducedEnvEnd_id, AlgHom.id_apply]
        rw [hinner, indMvEnd_comp_toMvPoly, hcomp_env, toMvPoly, FreeAlgebra.lift_ι_apply]
      exact DFunLike.congr_fun hcomp_mv q
    rw [← hcancel, hinv, AlgHom.commutes]

private lemma det_one_add_nilpotent_sq_zero {R : Type*} {n : ℕ} [CommRing R]
    (E : Matrix (Fin n) (Fin n) R) (hE : ∀ i j k l : Fin n, E i j * E k l = 0) :
    Matrix.det (1 + E) = 1 + Matrix.trace E := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.trace, Matrix.diag_apply]
    have hprod : ∀ s : Finset (Fin n), (∏ i ∈ s, (1 + E i i)) = 1 + ∑ i ∈ s, E i i := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
        have hcross : E a a * (∑ i ∈ s, E i i) = 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ ↦ hE a a i i
        calc (1 + E a a) * (1 + ∑ i ∈ s, E i i)
            = 1 + E a a + ∑ i ∈ s, E i i + E a a * (∑ i ∈ s, E i i) := by ring
          _ = 1 + (E a a + ∑ i ∈ s, E i i) := by rw [hcross, add_zero]; ring
    exact hprod Finset.univ
  · intro σ _ hσ
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hσ
    have hσi_ne : σ i ≠ i := hi
    have hσσi : σ (σ i) ≠ σ i := fun h ↦ hσi_ne (σ.injective h)
    have h_erase : σ i ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hσi_ne, Finset.mem_univ _⟩
    have hprod0 : (∏ k : Fin n, (1 + E) (σ k) k) = 0 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ h_erase]
      simp only [Matrix.add_apply, Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hσi_ne,
        ite_eq_right_iff.mpr fun h ↦ absurd h hσσi, zero_add]
      rw [← mul_assoc, hE (σ i) i (σ (σ i)) (σ i), zero_mul]
    rw [hprod0, smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma toTruncComm_trace_tangentDeriv_two_eq_zero {K : Type*} {n : ℕ} [Field K]
    {Ψ : FreeAnticommRank K n ≃ₙₐ[K] FreeAnticommRank K n}
    (hΨ_tame : IsFreeTameAut Ψ)
    (hΨ_ie2 : Ψ.toNonUnitalAlgHom ∈ ieSubmonoid K n 2) :
    toTruncComm K n (Matrix.trace (tangentDeriv K 2 Ψ.toNonUnitalAlgHom).jacobian) = 0 := by
  let g : Fin n → FreeAnticommRank K n := fun j ↦ Ψ (freeGen K j) - freeGen K j
  let E : Matrix (Fin n) (Fin n) (MvPolynomial (RegWord n) K ⧸ weightGeThreeIdeal K n) :=
    Matrix.of fun i j ↦ toTruncComm K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (g j) i)
  have hE_min2 : ∀ i j : Fin n,
      hasMinWeight 2 (toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (g j) i)) :=
    fun i j ↦ foxDeriv_mem_powIdeal_hasMinWeight (by omega : 1 ≤ 3) (hΨ_ie2 j) i
  have hE_sq : ∀ i j k l : Fin n, E i j * E k l = 0 := by
    intro i j k l
    change Ideal.Quotient.mk (weightGeThreeIdeal K n)
        (toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (g j) i)) *
      Ideal.Quotient.mk (weightGeThreeIdeal K n)
        (toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (g l) k)) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hasMinWeight_of_le (by omega : 3 ≤ 2 + 2) (hasMinWeight_mul (hE_min2 i j) (hE_min2 k l))
  have hjac_eq :
      (FreeAnticommAlgebra.endJacobian Ψ.toNonUnitalAlgHom).map (toTruncComm K n) = 1 + E := by
    ext i j
    simp only [Matrix.map_apply, FreeAnticommAlgebra.endJacobian_apply, Matrix.add_apply,
      Matrix.one_apply, E, Matrix.of_apply]
    have hψj : Ψ.toNonUnitalAlgHom (FreeAnticommAlgebra.of K j) = freeGen K j + g j := by
      simp [g, freeGen_def]
    rw [hψj, FreeAnticommAlgebra.foxDeriv_add, freeGen_def, FreeAnticommAlgebra.foxDeriv_of,
      map_add]
    split_ifs <;> simp
  obtain ⟨c, hc⟩ := det_endJacobian_freeTame hΨ_tame
  rw [hjac_eq, det_one_add_nilpotent_sq_zero E hE_sq] at hc
  have hmem_ideal :
      (1 + ∑ i : Fin n, toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (g i) i)) -
        MvPolynomial.C c.1 ∈ weightGeThreeIdeal K n := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, map_one, map_sum]
    change (1 + Matrix.trace E) - algebraMap K _ c.1 = 0
    rw [hc, sub_self]
  have hc1 : c.1 = 1 := by
    have h0 := hmem_ideal 0 (by simp [monomWeight])
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, MvPolynomial.coeff_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      MvPolynomial.coeff_C, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, MvPolynomial.coeff_sum] at h0
    have hsum0 :
        (∑ i : Fin n,
          (toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (g i) i)).coeff 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hE_min2 i i 0 (by simp [monomWeight])
    rw [hsum0, add_zero, sub_eq_zero] at h0
    exact h0.symm
  have htrace_g :
      (∑ i : Fin n, toTruncComm K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (g i) i)) = 0 := by
    have hmem2 :
        (∑ i : Fin n, toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (g i) i)) ∈
          weightGeThreeIdeal K n := by
      have hsub_eq :
          (∑ i : Fin n, toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (g i) i)) =
            (1 + ∑ i : Fin n, toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (g i) i)) -
              MvPolynomial.C c.1 := by
        rw [hc1, map_one, add_sub_cancel_left]
      rw [hsub_eq]; exact hmem_ideal
    change ∑ i : Fin n,
      Ideal.Quotient.mk (weightGeThreeIdeal K n)
        (toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (g i) i)) = 0
    rw [← map_sum, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem2
  have hdiff :
      ∀ i : Fin n,
        toTruncComm K n (FreeAnticommAlgebra.foxDeriv K (Fin n) (g i) i) =
          toTruncComm K n
            (FreeAnticommAlgebra.foxDeriv K (Fin n)
              (FreeAnticommAlgebra.homogeneousProj K (Fin n) 3 (g i)) i) := by
    intro i
    rw [← sub_eq_zero, ← map_sub, ← FreeAnticommAlgebra.foxDeriv_sub]
    have hmem4 :
        g i - FreeAnticommAlgebra.homogeneousProj K (Fin n) 3 (g i) ∈
          NonAssocAlg.powIdeal K (FreeAnticommRank K n) 4 := by
      rw [FreeAnticommAlgebra.mem_powIdeal_iff_homogeneousProj_eq_zero (by omega)]
      intro d hd; rw [map_sub]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hd) with hlt | rfl
      · rw [(FreeAnticommAlgebra.mem_powIdeal_iff_homogeneousProj_eq_zero (by omega)
          (g i)).mp (hΨ_ie2 i) d hlt,
          FreeAnticommAlgebra.homogeneousProj_orthog (Nat.ne_of_lt hlt), sub_self]
      · rw [FreeAnticommAlgebra.homogeneousProj_idem, sub_self]
    change Ideal.Quotient.mk (weightGeThreeIdeal K n)
      (toMvPoly K n (FreeAnticommAlgebra.foxDeriv K (Fin n)
        (g i - FreeAnticommAlgebra.homogeneousProj K (Fin n) 3 (g i)) i)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]; change hasMinWeight 3 _
    simpa only [show 4 - 1 = 3 by omega] using
      foxDeriv_mem_powIdeal_hasMinWeight (by omega : 1 ≤ 4) hmem4 i
  simp only [Matrix.trace, Matrix.diag_apply, FreeAnticommAlgebra.AnticommDerivation.jacobian_apply,
    ← freeGen_def, tangentDeriv_freeGen, map_sum]
  rw [← htrace_g]
  exact Finset.sum_congr rfl fun i _ ↦ (hdiff i).symm

private lemma toTruncComm_neg_ι_ne_zero {K : Type*} {n : ℕ} [Field K] (u : RegWord n)
    (hu : u.1.length = 2) :
    toTruncComm K n (-FreeAlgebra.ι K u) ≠ 0 := by
  rw [toTruncComm, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, map_neg, toMvPoly,
    FreeAlgebra.lift_ι_apply, map_neg, ne_eq, neg_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
  intro hmem
  have h0 := hmem (Finsupp.single u 1)
    (by simp only [monomWeight, Finsupp.sum_single_index, zero_mul, one_mul, hu]; omega)
  rw [MvPolynomial.coeff_X, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
  exact one_ne_zero h0

/-- **Theorem 1**: for every rank $n \ge 3$ and over an arbitrary field $K$
(including characteristics $2$ and $3$), the Chein automorphism
$\tau = (x_1 + (x_3 x_2)x_1, x_2, \dots, x_n)$ is an **absolutely wild** automorphism of the free
metabelian anticommutative algebra $A = K_{\mathfrak{M}}\langle x_1, \dots, x_n \rangle$. -/
theorem theorem1_tau_absolutely_wild (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    IsAbsolutelyWild (tauAut K n hn) := by
  intro happrox
  obtain ⟨ψ, hψ_tame, hψ_ia3⟩ := happrox 3
  obtain ⟨Ψ, hΨ_tame, rfl⟩ := exists_freeTame_lift_tame hψ_tame
  have hdiff_met :
      ∀ j : Fin n,
        tauAut K n hn (gen K j) - FreeAnticommAlgebra.descendMetabelianAut Ψ (gen K j) ∈
          NonAssocAlg.powIdeal K (MetabelianAnticommAlg K n) 4 := by
    intro j
    have h1 := metabelianAut_sub_mem_powIdeal_of_gens
      (tauAut K n hn * (FreeAnticommAlgebra.descendMetabelianAut Ψ).symm) hψ_ia3
      (FreeAnticommAlgebra.descendMetabelianAut Ψ (gen K j))
    have heq :
        (tauAut K n hn * (FreeAnticommAlgebra.descendMetabelianAut Ψ).symm)
          (FreeAnticommAlgebra.descendMetabelianAut Ψ (gen K j)) = tauAut K n hn (gen K j) := by
      change tauAut K n hn ((FreeAnticommAlgebra.descendMetabelianAut Ψ).symm
        (FreeAnticommAlgebra.descendMetabelianAut Ψ (gen K j))) = _
      rw [NonUnitalAlgEquiv.symm_apply_apply]
    rwa [heq] at h1
  have hdiff_free :
      ∀ j : Fin n,
        sigmaEnd K n hn (freeGen K j) - Ψ (freeGen K j) ∈
          NonAssocAlg.powIdeal K (FreeAnticommRank K n) 4 := by
    intro j; rw [FreeAnticommAlgebra.mem_powIdeal_iff_homogeneousProj_eq_zero (by omega)]
    intro d hd
    have hmk_mem :
        FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K
          (sigmaEnd K n hn (freeGen K j) - Ψ (freeGen K j)) ∈
            NonAssocAlg.powIdeal K (MetabelianAnticommAlg K n) 4 := by
      have hmk_eq :
          FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K
            (sigmaEnd K n hn (freeGen K j) - Ψ (freeGen K j)) =
          tauAut K n hn (gen K j) - FreeAnticommAlgebra.descendMetabelianAut Ψ (gen K j) := by
        rw [map_sub]; congr 1
      rw [hmk_eq]; exact hdiff_met j
    have hp_met :=
      (FreeMetabelianAnticommAlgebra.mem_powIdeal_iff_homogeneousProj_eq_zero (by omega) _).mp
        hmk_mem d hd
    rw [FreeMetabelianAnticommAlgebra.homogeneousProj_mkFromFreeAnticomm,
      FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm_def,
      NonAssocIdeal.Quotient.mk_eq_zero_iff] at hp_met
    have hp0 := FreeAnticommAlgebra.homogeneousProj_eq_zero_of_mem_metabelianIdeal hp_met
      (by omega : d ≤ 3)
    rwa [FreeAnticommAlgebra.homogeneousProj_idem] at hp0
  have hΨ_ie2 : Ψ.toNonUnitalAlgHom ∈ ieSubmonoid K n 2 := by
    intro j
    have hsub_mem :
        sigmaEnd K n hn (freeGen K j) - Ψ (freeGen K j) ∈
          NonAssocAlg.powIdeal K (FreeAnticommRank K n) 3 :=
      NonAssocAlg.powIdeal_antitone K (FreeAnticommRank K n) (by omega : 3 ≤ 4) (hdiff_free j)
    have heq :
        Ψ.toNonUnitalAlgHom (freeGen K j) - freeGen K j =
          (sigmaEnd K n hn (freeGen K j) - freeGen K j) -
            (sigmaEnd K n hn (freeGen K j) - Ψ (freeGen K j)) := by
      change Ψ (freeGen K j) - freeGen K j = _; abel
    rw [heq]; exact sub_mem (sigmaEnd_mem_ieSubmonoid_two K n hn j) hsub_mem
  have htan_eq : tangentDeriv K 2 Ψ.toNonUnitalAlgHom = tangentDeriv K 2 (sigmaEnd K n hn) := by
    refine FreeAnticommAlgebra.AnticommDerivation.ext_of fun j ↦ ?_
    rw [← freeGen_def, tangentDeriv_freeGen, tangentDeriv_freeGen]
    have hp3_diff :
        FreeAnticommAlgebra.homogeneousProj K (Fin n) 3
          (sigmaEnd K n hn (freeGen K j) - Ψ (freeGen K j)) = 0 :=
      (FreeAnticommAlgebra.mem_powIdeal_iff_homogeneousProj_eq_zero (by omega) _).mp
        (hdiff_free j) 3 (by omega)
    have heq :
        Ψ.toNonUnitalAlgHom (freeGen K j) - freeGen K j =
          (sigmaEnd K n hn (freeGen K j) - freeGen K j) -
            (sigmaEnd K n hn (freeGen K j) - Ψ (freeGen K j)) := by
      change Ψ (freeGen K j) - freeGen K j = _; abel
    rw [heq, map_sub, hp3_diff, sub_zero]
  have htrace0 := toTruncComm_trace_tangentDeriv_two_eq_zero hΨ_tame hΨ_ie2
  rw [htan_eq, tangentDeriv_two_sigmaEnd] at htrace0
  have hsum_sigma :
      Matrix.trace
        (FreeAnticommAlgebra.AnticommDerivation.ofGenMap
          (fun j : Fin n ↦
            if j = ⟨0, by omega⟩ then
              (freeGen K ⟨2, by omega⟩ * freeGen K ⟨1, by omega⟩) * freeGen K ⟨0, by omega⟩
            else 0)).jacobian =
        -FreeAlgebra.ι K
          ⟨FreeMagma.of (⟨2, by omega⟩ : Fin n) * FreeMagma.of (⟨1, by omega⟩ : Fin n),
            isRegular_fin_two_mul_one hn⟩ := by
    simp only [Matrix.trace, Matrix.diag_apply,
      FreeAnticommAlgebra.AnticommDerivation.jacobian_apply,
      FreeAnticommAlgebra.AnticommDerivation.ofGenMap_of]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [foxDeriv_sigma_term K n hn]
    · intro i _ hi; simp [hi]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsum_sigma] at htrace0
  exact toTruncComm_neg_ι_ne_zero
    ⟨FreeMagma.of (⟨2, by omega⟩ : Fin n) * FreeMagma.of (⟨1, by omega⟩ : Fin n),
      isRegular_fin_two_mul_one hn⟩
    (by simp [FreeMagma.length]) htrace0

/-- **Corollary of Theorem 1**: for every rank $n \ge 3$ over an arbitrary field $K$, the Chein
automorphism $\tau$ is not tame ($\tau \notin \mathrm{TAut}(A)$), so
$\mathrm{TAut}(A) \subsetneq \mathrm{ATAut}(A)$. -/
theorem theorem1_tau_notMem_tameSubgroup (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    tauAut K n hn ∉ tameSubgroup K n := fun htame ↦
  theorem1_tau_absolutely_wild K n hn (isApproximatelyTame_of_mem_tameSubgroup htame)

/-- For every rank $n \ge 3$ over an arbitrary field $K$, the Chein automorphism $\tau$ is not an
elementary automorphism. -/
theorem not_isElementaryAut_tauAut (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    ¬ IsElementaryAut (tauAut K n hn) := fun helem ↦
  theorem1_tau_notMem_tameSubgroup K n hn (subset_tameSubgroup helem)

/-- Strict inclusion $\mathrm{TAut}(A) \subsetneq \mathrm{ATAut}(A)$ of the tame automorphism
subgroup inside the almost tame automorphism subgroup for every rank $n \ge 3$ over an arbitrary
field $K$. -/
theorem tameSubgroup_lt_almostTameSubgroup (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    tameSubgroup K n < almostTameSubgroup K n :=
  lt_of_le_of_ne (tameSubgroup_le_almostTameSubgroup K n) fun heq ↦
    theorem1_tau_notMem_tameSubgroup K n hn (heq ▸ tauAut_mem_almostTameSubgroup K n hn)

/-- Non-vacuity witness for rank $n \ge 3$ over an arbitrary field $K$: $\tau$ is a non-elementary
Chein automorphism lying in $\mathrm{ATAut}(A) \setminus \mathrm{TAut}(A)$ that is absolutely
wild. -/
theorem wildness_nonvacuous_witness (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    ∃ φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n,
      IsCheinAut φ ∧ ¬ IsElementaryAut φ ∧ φ ∈ almostTameSubgroup K n ∧
        φ ∉ tameSubgroup K n ∧ IsAbsolutelyWild φ :=
  ⟨tauAut K n hn, isCheinAut_tauAut K n hn, not_isElementaryAut_tauAut K n hn,
    tauAut_mem_almostTameSubgroup K n hn, theorem1_tau_notMem_tameSubgroup K n hn,
    theorem1_tau_absolutely_wild K n hn⟩

end Theorem1Proof

end Papers.arxiv_2512_11688

end
