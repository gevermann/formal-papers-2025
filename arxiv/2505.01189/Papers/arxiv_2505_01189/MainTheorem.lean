module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "Principal Non-singularity of
   Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$ and $\mathbb Z_2^k \times \mathbb Z_q$",
   arXiv:2505.01189, https://arxiv.org/abs/2505.01189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01189.Basic
public import Papers.arxiv_2505_01189.PolynomialMultiplicity
public import Papers.arxiv_2505_01189.CyclotomicIdeals

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Main Criterion for Principal Non-singularity of $F \otimes F_n$

Formalization of Theorem 1 from Weiqi Zhou, *Principal Non-singularity of
Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$ and $\mathbb Z_2^k \times \mathbb Z_q$*
(`arXiv:2505.01189`).

## Main declarations

- `isPrincipallyNonsingular_kronecker_fourierMatrix_subring`: Theorem 1 over
  $\mathbb Z[\zeta_{mn}]$. If $\langle 1 - \zeta_n \rangle$ is prime in $\mathbb Z[\zeta_{mn}]$,
  the quotient $D = \mathbb Z[\zeta_{mn}] / \langle 1 - \zeta_n \rangle$ has characteristic `0` or
  at least `n`, and the image $\tilde{F}$ of $F$ in $D$ is principally non-singular, then
  $F \otimes F_n(\zeta_n)$ is principally non-singular.
- `isPrincipallyNonsingular_kronecker_fourierMatrix`: complex-valued form on
  `(F.map (Subalgebra.val _)) ⊗ₖ complexFourierMatrix n`.
- `isPrincipallyNonsingular_kronecker_fourierMatrix_of_pow`: specialization to matrices `F`
  whose entries are integer powers $\zeta_m^{e_{i,j}}$ of $\zeta_m$.

## Source correspondence

Corresponds to `fpq.tex`, Section 2, Theorem 1.

## Formalization Notes

None.
-/

@[expose] public section

open Ideal Polynomial
open scoped Matrix Kronecker

namespace Papers.arxiv_2505_01189

section Helpers

private lemma exists_mulVec_eq_zero_of_det_eq_zero_domain
    {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} (hdet : M.det = 0) :
    ∃ v : ι → R, v ≠ 0 ∧ M *ᵥ v = 0 := by
  let K := FractionRing R
  let MK : Matrix ι ι K := M.map (algebraMap R K)
  have hdetK : MK.det = 0 := by
    change ((algebraMap R K).mapMatrix M).det = 0
    rw [← RingHom.map_det (algebraMap R K) M, hdet, map_zero]
  have hnot_inj : ¬ Function.Injective (Matrix.toLin' MK) := by
    intro hinj
    have hsurj : Function.Surjective (Matrix.toLin' MK) :=
      LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨cols, hcols⟩ :
        ∃ cols : ι → (ι → K), ∀ j, Matrix.toLin' MK (cols j) = Pi.single j (1 : K) := by
      refine ⟨fun j ↦ Classical.choose (hsurj (Pi.single j (1 : K))), fun j ↦ ?_⟩
      exact Classical.choose_spec (hsurj (Pi.single j (1 : K)))
    let B : Matrix ι ι K := Matrix.of fun i j ↦ cols j i
    have hmul1 : MK * B = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hcol_i : (MK *ᵥ cols j) i = Pi.single (M := fun _ ↦ K) j (1 : K) i := by
        simpa [Matrix.toLin'_apply] using congrFun (hcols j) i
      change ∑ x, MK i x * cols j x = if i = j then 1 else 0
      rw [show (∑ x, MK i x * cols j x) = (MK *ᵥ cols j) i from rfl, hcol_i]
      simp [Pi.single_apply]
    have h1 : (1 : K) = 0 := by
      calc
        (1 : K) = (MK * B).det := by rw [hmul1, Matrix.det_one]
        _ = MK.det * B.det := Matrix.det_mul MK B
        _ = 0 := by rw [hdetK, zero_mul]
    exact one_ne_zero h1
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨vK, hvK_zero, hvK_ne⟩ := hnot_inj
  have hfrac : ∀ i : ι, ∃ a : R, ∃ b : nonZeroDivisors R,
      algebraMap R K a = vK i * algebraMap R K (b : R) := by
    intro i
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (vK i)
    exact ⟨a, b, hab.symm⟩
  choose num den hnum_den using hfrac
  let D_prod : R := ∏ i : ι, (den i : R)
  have hD_ne : D_prod ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonZeroDivisors.ne_zero (den i).2
  let v : ι → R := fun i ↦ num i * ∏ j ∈ Finset.univ.erase i, (den j : R)
  have hv_alg : ∀ i : ι, algebraMap R K (v i) = vK i * algebraMap R K D_prod := by
    intro i
    have hD_split : D_prod = (den i : R) * ∏ j ∈ Finset.univ.erase i, (den j : R) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ (den j : R)) (Finset.mem_univ i)).symm
    dsimp [v]
    rw [map_mul, hnum_den i, hD_split, map_mul]
    ring
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    apply hvK_ne
    ext i
    have h0 : vK i * algebraMap R K D_prod = 0 := by
      rw [← hv_alg i, hv0, Pi.zero_apply, map_zero]
    rcases mul_eq_zero.mp h0 with hi | hD0
    · exact hi
    · exact absurd ((injective_iff_map_eq_zero (algebraMap R K)).mp
        (IsFractionRing.injective R K) D_prod hD0) hD_ne
  · ext i
    apply (IsFractionRing.injective R K)
    rw [Pi.zero_apply, map_zero, Matrix.mulVec, dotProduct, map_sum]
    have hsum : (∑ j : ι, algebraMap R K (M i j * v j)) =
        (∑ j : ι, MK i j * vK j) * algebraMap R K D_prod := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [MK]
      simp only [map_mul, hv_alg j]
      ring
    rw [hsum]
    have hrow0 : (∑ j : ι, MK i j * vK j) = 0 := by
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using congrFun hvK_zero i
    rw [hrow0, zero_mul]

private lemma exists_primitive_kernel_vector
    {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (CyclotomicSubring N)}
    (hdet : M.det = 0) {ϖ : CyclotomicSubring N} (hϖ_unit : ¬ IsUnit ϖ) :
    ∃ w : ι → CyclotomicSubring N,
      M *ᵥ w = 0 ∧ ∃ k : ι, w k ∉ Ideal.span {ϖ} := by
  obtain ⟨z, hz_ne, hz_ker⟩ := exists_mulVec_eq_zero_of_det_eq_zero_domain hdet
  have hex_r : ∃ r : ℕ, ∃ k : ι, z k ∉ Ideal.span {ϖ ^ (r + 1)} := by
    have hk₀ : ∃ k : ι, z k ≠ 0 := Function.ne_iff.mp hz_ne
    obtain ⟨k₀, hk₀_ne⟩ := hk₀
    obtain ⟨r, hr⟩ := exists_notMem_span_pow_of_ne_zero hϖ_unit hk₀_ne
    exact ⟨r, k₀, hr⟩
  classical
  let r₀ := Nat.find hex_r
  have hr₀_spec : ∃ k : ι, z k ∉ Ideal.span {ϖ ^ (r₀ + 1)} := Nat.find_spec hex_r
  rcases hr₀ : r₀ with _ | m
  · rw [hr₀, zero_add, pow_one] at hr₀_spec
    exact ⟨z, hz_ker, hr₀_spec⟩
  · rw [hr₀] at hr₀_spec
    have hm_min : ∀ k : ι, z k ∈ Ideal.span {ϖ ^ (m + 1)} := by
      intro k
      by_contra hnot
      have hlt := Nat.find_min hex_r (show m < r₀ by omega)
      exact hlt ⟨k, hnot⟩
    have hϖ_ne : ϖ ≠ 0 := by
      rintro rfl
      apply hz_ne
      ext k
      have hk := hm_min k
      rw [zero_pow (Nat.succ_ne_zero m), Ideal.span_singleton_zero, Submodule.mem_bot] at hk
      exact congrArg Subtype.val hk
    have hpow_ne : ϖ ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hϖ_ne
    have hdiv : ∀ k : ι, ∃ c : CyclotomicSubring N, z k = ϖ ^ (m + 1) * c := by
      intro k
      exact Ideal.mem_span_singleton.mp (hm_min k)
    choose w hw using hdiv
    refine ⟨w, ?_, ?_⟩
    · ext i
      have hrow : (M *ᵥ z) i = 0 := congrFun hz_ker i
      rw [Matrix.mulVec, dotProduct] at hrow ⊢
      have hfactor : (∑ j : ι, M i j * z j) = ϖ ^ (m + 1) * ∑ j : ι, M i j * w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hw j]
        ring
      rw [hfactor] at hrow
      exact congrArg Subtype.val ((mul_eq_zero.mp hrow).resolve_left hpow_ne)
    · obtain ⟨k, hk_not⟩ := hr₀_spec
      refine ⟨k, fun hmem ↦ hk_not ?_⟩
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
      rw [Ideal.mem_span_singleton]
      refine ⟨c, ?_⟩
      calc
        z k = ϖ ^ (m + 1) * w k := hw k
        _ = ϖ ^ (m + 1) * (ϖ * c) := by rw [hc]
        _ = ϖ ^ (m + 1 + 1) * c := by rw [pow_succ]; ring

private lemma prod_X_sub_C_dvd_of_injOn_isRoot
    {R ι : Type*} [CommRing R] [IsDomain R]
    {s : Finset ι} {g : ι → R}
    (hinj : Set.InjOn g s) {P : R[X]} (hroots : ∀ i ∈ s, P.IsRoot (g i)) :
    (∏ i ∈ s, (X - C (g i))) ∣ P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    rw [Finset.prod_empty]
    exact one_dvd P
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha]
    have hinj' : Set.InjOn g s' := hinj.mono (Finset.subset_insert a s')
    have hroots' : ∀ i ∈ s', P.IsRoot (g i) := fun i hi ↦
      hroots i (Finset.mem_insert_of_mem hi)
    obtain ⟨Q, hQ⟩ := ih hinj' hroots'
    have ha_root : P.IsRoot (g a) := hroots a (Finset.mem_insert_self a s')
    rw [IsRoot, hQ, eval_mul, eval_prod] at ha_root
    have hprod_ne : (∏ i ∈ s', (X - C (g i)).eval (g a)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      intro heq
      exact ha (hinj (Finset.mem_insert_self a s') (Finset.mem_insert_of_mem hi) heq ▸ hi)
    have hQ_root : Q.IsRoot (g a) := (mul_eq_zero.mp ha_root).resolve_left hprod_ne
    obtain ⟨Q', hQ'⟩ := dvd_iff_isRoot.mpr hQ_root
    refine ⟨Q', ?_⟩
    rw [hQ, hQ']
    ring

private lemma X_sub_C_pow_dvd_of_C_mul_dvd
    {D : Type*} [CommRing D] [IsDomain D] {d : D} (hd : d ≠ 0) (a : D) :
    ∀ {s : ℕ} {P : D[X]}, (X - C a) ^ s ∣ C d * P → (X - C a) ^ s ∣ P
  | 0, P, _ => by
    rw [pow_zero]
    exact one_dvd P
  | s + 1, P, hdvd => by
    have h1 : X - C a ∣ C d * P := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero s)) hdvd
    have heval : (C d * P).eval a = 0 := dvd_iff_isRoot.mp h1
    simp only [eval_mul, eval_C] at heval
    have hP_root : P.IsRoot a := (mul_eq_zero.mp heval).resolve_left hd
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr hP_root
    rw [pow_succ'] at hdvd ⊢
    have hmul : C d * ((X - C a) * Q) = (X - C a) * (C d * Q) := by ring
    rw [hmul] at hdvd
    have hdvd_Q : (X - C a) ^ s ∣ C d * Q :=
      (mul_dvd_mul_iff_left (X_sub_C_ne_zero a)).mp hdvd
    exact mul_dvd_mul_left (X - C a) (X_sub_C_pow_dvd_of_C_mul_dvd hd a hdvd_Q)

private lemma coeff_finset_sum {R' ι' : Type*} [Semiring R']
    (s : Finset ι') (p : ι' → R'[X]) (d : ℕ) :
    (∑ k ∈ s, p k).coeff d = ∑ k ∈ s, (p k).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha _ => simp [Finset.sum_insert ha]

private lemma eval_finset_sum {R' ι' : Type*} [Semiring R']
    (s : Finset ι') (p : ι' → R'[X]) (x : R') :
    (∑ k ∈ s, p k).eval x = ∑ k ∈ s, (p k).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => simp [Finset.sum_insert ha, ih]

end Helpers

/-! ### Theorem 1: Principal Non-singularity of $F \otimes F_n$ -/

section MainTheorem

/-- **Theorem 1 (`\label{ThmMain}`, subring formulation)**:
Let $m, n \in \mathbb N$ (`m ≠ 0`, `n ≠ 0`) and let `F : Matrix G G (CyclotomicSubring (m * n))`
be a square matrix over $\mathbb Z[\zeta_{mn}]$. Let `I := Ideal.span {1 - cyclotomicZetaRight m n}`
and `f := Ideal.Quotient.mk I`. Suppose:
1. `I` is prime in $\mathbb Z[\zeta_{mn}]$, and the quotient domain
   `D = CyclotomicSubring (m * n) ⧸ I` has characteristic `0` or at least `n`;
2. `F.map f` is principally non-singular over `D`.

Then `F ⊗ₖ fourierMatrix n (cyclotomicZetaRight m n)` is principally non-singular. -/
theorem isPrincipallyNonsingular_kronecker_fourierMatrix_subring
    {m n : ℕ} [NeZero m] [NeZero n]
    {G : Type*}
    (F : Matrix G G (CyclotomicSubring (m * n)))
    (hI_prime : (Ideal.span {1 - cyclotomicZetaRight m n}).IsPrime)
    (hchar : ringChar (CyclotomicSubring (m * n) ⧸ Ideal.span {1 - cyclotomicZetaRight m n}) = 0 ∨
      n ≤ ringChar (CyclotomicSubring (m * n) ⧸ Ideal.span {1 - cyclotomicZetaRight m n}))
    (hF_nonsing : IsPrincipallyNonsingular
      (F.map (Ideal.Quotient.mk (Ideal.span {1 - cyclotomicZetaRight m n})))) :
    IsPrincipallyNonsingular (F ⊗ₖ fourierMatrix n (cyclotomicZetaRight m n)) := by
  classical
  let R := CyclotomicSubring (m * n)
  let ζn : R := cyclotomicZetaRight m n
  let ϖ : R := 1 - ζn
  let I : Ideal R := Ideal.span {ϖ}
  let D := R ⧸ I
  let f : R →+* D := Ideal.Quotient.mk I
  have : I.IsPrime := hI_prime
  have : IsDomain D := Ideal.Quotient.isDomain I
  have hϖ_unit : ¬ IsUnit ϖ :=
    Ideal.span_singleton_eq_top.not.mp hI_prime.ne_top
  have hf_ζn : f ζn = 1 := by
    have hmem : 1 - ζn ∈ I := Ideal.subset_span (Set.mem_singleton ϖ)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one] at hmem
    exact (sub_eq_zero.mp hmem).symm
  intro K hminor_zero
  let M : Matrix K K R := principalSubmatrix (F ⊗ₖ fourierMatrix n ζn) K
  have hM_det : M.det = 0 := by
    rw [← principalMinor_def]
    exact hminor_zero
  obtain ⟨w, hw_ker, p₀, hp₀_notMem⟩ := exists_primitive_kernel_vector hM_det hϖ_unit
  let wExt : G × Fin n → R := fun p ↦ if hp : p ∈ K then w ⟨p, hp⟩ else 0
  let ℐ : Finset G := K.image Prod.fst
  let slice : G → Finset (Fin n) := fun i ↦ (K.filter (fun p ↦ p.1 = i)).image Prod.snd
  have mem_K_iff : ∀ p : G × Fin n, p ∈ K ↔ p.1 ∈ ℐ ∧ p.2 ∈ slice p.1 := by
    intro ⟨i, ℓ⟩
    constructor
    · intro hp
      refine ⟨Finset.mem_image.mpr ⟨(i, ℓ), hp, rfl⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨(i, ℓ), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
    · rintro ⟨_, hℓ⟩
      rcases Finset.mem_image.mp hℓ with ⟨⟨i', ℓ'⟩, hfilt, rfl⟩
      rcases Finset.mem_filter.mp hfilt with ⟨hp', hi'⟩
      dsimp at hi'
      subst hi'
      exact hp'
  let S : G → R[X] := fun j ↦ ∑ k ∈ slice j, C (wExt (j, k)) * X ^ k.1
  let St : G → D[X] := fun j ↦ (S j).map f
  have hSt_eq : ∀ j : G, St j = ∑ k ∈ slice j, C (f (wExt (j, k))) * X ^ k.1 := by
    intro j
    dsimp [St, S]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  have hSt_coeff : ∀ (j : G) (k : Fin n), (St j).coeff k.1 =
      if k ∈ slice j then f (wExt (j, k)) else 0 := by
    intro j k
    rw [hSt_eq j, coeff_finset_sum]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k ∈ slice j
    · simp only [hk, ite_true]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        have hval : k'.1 ≠ k.1 := fun h ↦ hk' (Fin.ext h)
        simp [Ne.symm hval]
      · intro hnot
        exact absurd hk hnot
    · simp only [hk, ite_false]
      refine Finset.sum_eq_zero fun k' hk' ↦ ?_
      have hval : k'.1 ≠ k.1 := fun h ↦ hk (Fin.ext h ▸ hk')
      simp [Ne.symm hval]
  have hSt_supp_le : ∀ j : G, (St j).support.card ≤ (slice j).card := by
    intro j
    have hsub : (St j).support ⊆ (slice j).image Fin.val := by
      intro d hd
      rw [mem_support_iff, hSt_eq j, coeff_finset_sum] at hd
      by_contra hnot
      apply hd
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : d ≠ k.1 := fun h ↦ hnot (Finset.mem_image.mpr ⟨k, hk, h.symm⟩)
      simp [coeff_C_mul, coeff_X_pow, hne]
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hSt_deg_lt : ∀ j : G, (St j).natDegree < n := by
    intro j
    have hn_pos : 0 < n := NeZero.pos n
    by_cases h0 : St j = 0
    · simp [h0, hn_pos]
    · rw [natDegree_lt_iff_degree_lt h0, hSt_eq j]
      refine lt_of_le_of_lt (degree_sum_le (slice j) _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k _ ↦ ?_
      calc
        (C (f (wExt (j, k))) * X ^ k.1).degree ≤ (X ^ k.1 : D[X]).degree :=
          (degree_mul_le _ _).trans (add_le_of_nonpos_left degree_C_le)
        _ = (k.1 : WithBot ℕ) := degree_X_pow k.1
        _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr k.2
  let T : G → R[X] := fun i ↦ ∑ j ∈ ℐ, C (F i j) * S j
  let Tt : G → D[X] := fun i ↦ (T i).map f
  have hTt_eq : ∀ i : G, Tt i = ∑ j ∈ ℐ, C (f (F i j)) * St j := by
    intro i
    dsimp [Tt, T, St]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Polynomial.map_mul, Polynomial.map_C]
  have hT_root : ∀ i ∈ ℐ, ∀ ℓ ∈ slice i, (T i).IsRoot (ζn ^ ℓ.1) := by
    intro i hi ℓ hℓ
    have hiℓ : (i, ℓ) ∈ K := (mem_K_iff (i, ℓ)).mpr ⟨hi, hℓ⟩
    rw [IsRoot]
    dsimp [T]
    rw [eval_finset_sum]
    have hsum_eq :
        (∑ j ∈ ℐ, (C (F i j) * S j).eval (ζn ^ ℓ.1)) =
          (M *ᵥ w) ⟨(i, ℓ), hiℓ⟩ := by
      rw [Matrix.mulVec, dotProduct]
      have hK_sum : (∑ p : K, M ⟨(i, ℓ), hiℓ⟩ p * w p) =
          ∑ p ∈ K, (F ⊗ₖ fourierMatrix n ζn) (i, ℓ) p * wExt p := by
        rw [← Finset.sum_coe_sort K]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [M, principalSubmatrix_apply, wExt, p.2]
      have hK_sub : K ⊆ ℐ ×ˢ (Finset.univ : Finset (Fin n)) := by
        intro p hp
        exact Finset.mem_product.mpr ⟨((mem_K_iff p).mp hp).1, Finset.mem_univ _⟩
      have hK_expand :
          (∑ p ∈ K, (F ⊗ₖ fourierMatrix n ζn) (i, ℓ) p * wExt p) =
            ∑ p ∈ ℐ ×ˢ (Finset.univ : Finset (Fin n)),
              (F ⊗ₖ fourierMatrix n ζn) (i, ℓ) p * wExt p := by
        refine Finset.sum_subset hK_sub fun p _ hp_not ↦ ?_
        simp [wExt, hp_not]
      rw [hK_sum, hK_expand, Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [S, Finset.mul_sum]
      rw [eval_finset_sum]
      rw [← Finset.sum_subset (Finset.subset_univ (slice j)) (fun k _ hk_not ↦ by
        have hnotK : (j, k) ∉ K := fun hK ↦ hk_not ((mem_K_iff (j, k)).mp hK).2
        simp [wExt, hnotK])]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X, Matrix.kroneckerMap_apply,
        fourierMatrix_apply, ← pow_mul]
      ring
    rw [hsum_eq, hw_ker, Pi.zero_apply]
  have hζn_prim : IsPrimitiveRoot ζn n := isPrimitiveRoot_cyclotomicZetaRight m n
  have hTt_dvd : ∀ i ∈ ℐ, (X - C (1 : D)) ^ (slice i).card ∣ Tt i := by
    intro i hi
    have hinj : Set.InjOn (fun ℓ : Fin n ↦ ζn ^ ℓ.1) (slice i) := by
      intro ℓ₁ _ ℓ₂ _ heq
      have h1 : ℓ₁.1 ∈ (Finset.range n : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr ℓ₁.2)
      have h2 : ℓ₂.1 ∈ (Finset.range n : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr ℓ₂.2)
      exact Fin.ext (hζn_prim.injOn_pow h1 h2 heq)
    obtain ⟨Q, hQ⟩ := prod_X_sub_C_dvd_of_injOn_isRoot hinj (hT_root i hi)
    refine ⟨Q.map f, ?_⟩
    have hmap := congrArg (Polynomial.map f) hQ
    rw [Polynomial.map_mul, Polynomial.map_prod] at hmap
    have hprod_one : (∏ ℓ ∈ slice i, (X - C (ζn ^ ℓ.1)).map f) =
        (X - C (1 : D)) ^ (slice i).card := by
      calc
        (∏ ℓ ∈ slice i, (X - C (ζn ^ ℓ.1)).map f)
          = ∏ ℓ ∈ slice i, (X - C (1 : D)) := by
            refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
            simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_pow, hf_ζn]
        _ = (X - C (1 : D)) ^ (slice i).card := Finset.prod_const _
    rw [← hprod_one]
    exact hmap
  have hSt_zero : ∀ ℐ' : Finset G, ℐ' ⊆ ℐ → (∀ j ∈ ℐ \ ℐ', St j = 0) →
      ∀ j ∈ ℐ', St j = 0 := by
    intro ℐ'
    induction hk : ℐ'.card using Nat.strong_induction_on generalizing ℐ' with
    | ind k ih =>
      intro hsub houtside
      by_cases hemp : ℐ' = ∅
      · intro j hj
        rw [hemp] at hj
        exact absurd hj (Finset.notMem_empty j)
      · have hne : ℐ'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
          Finset.exists_min_image ℐ' (fun j ↦ (slice j).card) hne
        have hSt_j₀ : St j₀ = 0 := by
          by_contra hSt_ne
          let Fsub : Matrix ℐ' ℐ' D := principalSubmatrix (F.map f) ℐ'
          have hdet_ne : Fsub.det ≠ 0 := by
            rw [← principalMinor_def]
            exact hF_nonsing ℐ'
          have hadj := Matrix.adjugate_mul Fsub
          have hTt_restrict : ∀ i : ℐ',
              Tt i.1 = ∑ j : ℐ', C (Fsub i j) * St j.1 := by
            intro i
            rw [hTt_eq i.1, ← Finset.sum_subset hsub (fun j hj hj_not ↦ by
              have hz := houtside j (Finset.mem_sdiff.mpr ⟨hj, hj_not⟩)
              simp [hz]), ← Finset.sum_coe_sort ℐ']
            rfl
          have hcramer : C Fsub.det * St j₀ =
              ∑ i : ℐ', C (Fsub.adjugate ⟨j₀, hj₀_mem⟩ i) * Tt i.1 := by
            simp_rw [hTt_restrict, Finset.mul_sum]
            rw [Finset.sum_comm]
            have hinner : ∀ j : ℐ',
                (∑ i : ℐ', C (Fsub.adjugate ⟨j₀, hj₀_mem⟩ i) * (C (Fsub i j) * St j.1)) =
                  (if j = ⟨j₀, hj₀_mem⟩ then C Fsub.det * St j.1 else 0) := by
              intro j
              have hfac :
                  (∑ i : ℐ', C (Fsub.adjugate ⟨j₀, hj₀_mem⟩ i) * (C (Fsub i j) * St j.1)) =
                    C ((Fsub.adjugate * Fsub) ⟨j₀, hj₀_mem⟩ j) * St j.1 := by
                have hC_sum_j : ∀ s : Finset ℐ',
                    C (∑ i ∈ s, Fsub.adjugate ⟨j₀, hj₀_mem⟩ i * Fsub i j) =
                      ∑ i ∈ s, C (Fsub.adjugate ⟨j₀, hj₀_mem⟩ i * Fsub i j) := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => rw [Finset.sum_empty, C_0, Finset.sum_empty]
                  | @insert a s' ha ih =>
                    rw [Finset.sum_insert ha, C_add, ih, Finset.sum_insert ha]
                rw [Matrix.mul_apply, hC_sum_j, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [C_mul, mul_assoc]
              rw [hfac, hadj, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
              by_cases hj_eq : ⟨j₀, hj₀_mem⟩ = j
              · subst hj_eq
                simp
              · simp [hj_eq, Ne.symm hj_eq]
            simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          have hdvd_rhs : (X - C (1 : D)) ^ (slice j₀).card ∣ C Fsub.det * St j₀ := by
            rw [hcramer]
            refine Finset.dvd_sum fun i _ ↦ ?_
            refine dvd_mul_of_dvd_right ?_ _
            exact dvd_trans (pow_dvd_pow _ (hj₀_min i.1 i.2)) (hTt_dvd i.1 (hsub i.2))
          have hdvd_St : (X - C (1 : D)) ^ (slice j₀).card ∣ St j₀ :=
            X_sub_C_pow_dvd_of_C_mul_dvd hdet_ne 1 hdvd_rhs
          have hlt := lt_support_card_of_X_sub_C_pow_dvd hSt_ne one_ne_zero
            (hchar.imp id fun hlt ↦ lt_of_lt_of_le (hSt_deg_lt j₀) hlt) hdvd_St
          exact not_lt_of_ge (hSt_supp_le j₀) hlt
        intro j hj
        by_cases hjj₀ : j = j₀
        · rw [hjj₀]; exact hSt_j₀
        · have hj_er : j ∈ ℐ'.erase j₀ := Finset.mem_erase.mpr ⟨hjj₀, hj⟩
          have hcard_lt : (ℐ'.erase j₀).card < k := by
            rw [← hk]
            exact Finset.card_erase_lt_of_mem hj₀_mem
          refine ih (ℐ'.erase j₀).card hcard_lt (ℐ'.erase j₀) rfl
            (Finset.Subset.trans (Finset.erase_subset j₀ ℐ') hsub) ?_ j hj_er
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxℐ, hx_not⟩
          by_cases hxj₀ : x = j₀
          · rw [hxj₀]; exact hSt_j₀
          · refine houtside x (Finset.mem_sdiff.mpr ⟨hxℐ, fun hx' ↦ hx_not ?_⟩)
            exact Finset.mem_erase.mpr ⟨hxj₀, hx'⟩
  have hAllSt : ∀ j ∈ ℐ, St j = 0 :=
    hSt_zero ℐ (Finset.Subset.refl ℐ) (by simp)
  apply hp₀_notMem
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨hi₀, hℓ₀⟩ := (mem_K_iff p₀.1).mp p₀.2
  have hcoeff0 : (St p₀.1.1).coeff p₀.1.2.1 = 0 := by
    rw [hAllSt p₀.1.1 hi₀, coeff_zero]
  rw [hSt_coeff] at hcoeff0
  simp only [hℓ₀, ite_true, wExt, p₀.2, dite_true] at hcoeff0
  exact hcoeff0

/-- **Theorem 1 (`\label{ThmMain}`, complex-valued formulation)**:
Under the hypotheses of `isPrincipallyNonsingular_kronecker_fourierMatrix_subring`, the complex
Kronecker product `(F.map (Subalgebra.val _)) ⊗ₖ complexFourierMatrix n` is principally
non-singular. -/
theorem isPrincipallyNonsingular_kronecker_fourierMatrix
    {m n : ℕ} [NeZero m] [NeZero n]
    {G : Type*}
    (F : Matrix G G (CyclotomicSubring (m * n)))
    (hI_prime : (Ideal.span {1 - cyclotomicZetaRight m n}).IsPrime)
    (hchar : ringChar (CyclotomicSubring (m * n) ⧸ Ideal.span {1 - cyclotomicZetaRight m n}) = 0 ∨
      n ≤ ringChar (CyclotomicSubring (m * n) ⧸ Ideal.span {1 - cyclotomicZetaRight m n}))
    (hF_nonsing : IsPrincipallyNonsingular
      (F.map (Ideal.Quotient.mk (Ideal.span {1 - cyclotomicZetaRight m n})))) :
    IsPrincipallyNonsingular
      ((F.map (Subalgebra.val (CyclotomicSubring (m * n)))) ⊗ₖ complexFourierMatrix n) := by
  have hsub := isPrincipallyNonsingular_kronecker_fourierMatrix_subring F hI_prime hchar hF_nonsing
  let valHom : CyclotomicSubring (m * n) →+* ℂ := (CyclotomicSubring (m * n)).val
  have hmat_eq :
      (F.map valHom) ⊗ₖ complexFourierMatrix n =
        (F ⊗ₖ fourierMatrix n (cyclotomicZetaRight m n)).map valHom := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [valHom, complexFourierMatrix_apply, coe_cyclotomicZetaRight]
  intro K
  change principalMinor ((F.map valHom) ⊗ₖ complexFourierMatrix n) K ≠ 0
  rw [hmat_eq, ← map_principalMinor valHom]
  intro h0
  exact hsub K ((injective_iff_map_eq_zero valHom).mp Subtype.val_injective _ h0)

/-- **Theorem 1 (`\label{ThmMain}`, explicit $\zeta_m^{e_{i,j}}$ specialization)**:
If every entry of `F` is an integer power `(cyclotomicZetaLeft m n) ^ (e i j)` of $\zeta_m$,
then `isPrincipallyNonsingular_kronecker_fourierMatrix` yields principal non-singularity of
`(F.map (Subalgebra.val _)) ⊗ₖ complexFourierMatrix n`. -/
theorem isPrincipallyNonsingular_kronecker_fourierMatrix_of_pow
    {m n : ℕ} [NeZero m] [NeZero n]
    {G : Type*}
    (e : G → G → ℤ)
    (hI_prime : (Ideal.span {1 - cyclotomicZetaRight m n}).IsPrime)
    (hchar : ringChar (CyclotomicSubring (m * n) ⧸ Ideal.span {1 - cyclotomicZetaRight m n}) = 0 ∨
      n ≤ ringChar (CyclotomicSubring (m * n) ⧸ Ideal.span {1 - cyclotomicZetaRight m n}))
    (hF_nonsing : IsPrincipallyNonsingular
      ((Matrix.of fun i j ↦
          (((isPrimitiveRoot_cyclotomicZetaLeft m n).isUnit (NeZero.ne m)).unit ^ (e i j) :
            (CyclotomicSubring (m * n))ˣ) :
          Matrix G G (CyclotomicSubring (m * n))).map
        (Ideal.Quotient.mk (Ideal.span {1 - cyclotomicZetaRight m n})))) :
    IsPrincipallyNonsingular
      ((Matrix.of fun i j ↦ (stdRootOfUnity m) ^ (e i j)) ⊗ₖ complexFourierMatrix n) := by
  let u : (CyclotomicSubring (m * n))ˣ :=
    ((isPrimitiveRoot_cyclotomicZetaLeft m n).isUnit (NeZero.ne m)).unit
  let F : Matrix G G (CyclotomicSubring (m * n)) := Matrix.of fun i j ↦ (u ^ (e i j) : _)
  have hmap : F.map (Subalgebra.val (CyclotomicSubring (m * n))) =
      Matrix.of fun i j ↦ (stdRootOfUnity m) ^ (e i j) := by
    ext i j
    have hu_val : ((Units.map (CyclotomicSubring (m * n)).val.toMonoidHom u : ℂˣ) : ℂ) =
        stdRootOfUnity m := by
      simp [u, IsUnit.unit_spec]
    have hzpow :
        (CyclotomicSubring (m * n)).val.toMonoidHom ((u ^ (e i j) : (CyclotomicSubring (m * n))ˣ) :
          CyclotomicSubring (m * n)) =
          ((Units.map (CyclotomicSubring (m * n)).val.toMonoidHom u ^ (e i j) : ℂˣ) : ℂ) := by
      rw [← Units.coe_map, map_zpow]
    simp only [F, Matrix.map_apply, Matrix.of_apply]
    change (CyclotomicSubring (m * n)).val.toMonoidHom ↑(u ^ e i j) = _
    rw [hzpow, Units.val_zpow_eq_zpow_val, hu_val]
  rw [← hmap]
  exact isPrincipallyNonsingular_kronecker_fourierMatrix F hI_prime hchar hF_nonsing

end MainTheorem

end Papers.arxiv_2505_01189
