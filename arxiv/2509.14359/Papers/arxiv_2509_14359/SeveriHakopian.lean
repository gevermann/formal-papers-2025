module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hakop Hakopian, Anush Khachatryan, "On the extension of a class of Hermite multivariate
interpolation problems", arXiv:2509.14359, https://arxiv.org/abs/2509.14359. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_14359.LineTheory
public import Papers.arxiv_2509_14359.Projections

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The Theorems of Severi and Hakopian for Multivariate Hermite Interpolation

This module proves the two foundational multivariate interpolation theorems of Section 1.2 of
Hakopian and Khachatryan (*On the extension of a class of Hermite multivariate interpolation
problems*, `arXiv:2509.14359`):

1. **Severi's theorem (`Theorem \ref{th:n+1}`)**: for $k \ge 1$, a Hermite problem
   $(\mathcal{N}, \mathcal{X})^k$ is $n$-solvable for every point set $\mathcal{X}$ if and only if
   $\sum_{i=1}^s n_i \le n + 1$ (`Papers.arxiv_2509_14359.isNSolvable_iff_sum_le_add_one`).
2. **Hakopian's theorem (`Theorem \ref{th:2n+1}`)**: for $k \ge 2$ and
   $\sum_{i=1}^s n_i \le 2n + 1$, $(\mathcal{N}, \mathcal{X})^k$ is $n$-solvable if and only if
   it satisfies the $l/(n + 1)$-condition
   (`Papers.arxiv_2509_14359.isNSolvable_two_of_satisfiesLineCond_of_sum_le`,
   `Papers.arxiv_2509_14359.isNSolvable_iff_satisfiesLineCond_of_sum_le`).

## Main declarations

* `Papers.arxiv_2509_14359.isNSolvable_iff_sum_le_add_one`: `Theorem \ref{th:n+1}` (Severi).
* `Papers.arxiv_2509_14359.isNSolvable_two_of_satisfiesLineCond_of_sum_le`,
  `Papers.arxiv_2509_14359.isNSolvable_iff_satisfiesLineCond_of_sum_le`: `Theorem \ref{th:2n+1}`
  (Hakopian).

## Source correspondence

* `2n+2_journal.2.tex`:
  * `\label{th:n+1}` — `Papers.arxiv_2509_14359.isNSolvable_iff_sum_le_add_one`
  * `\label{th:2n+1}` — `Papers.arxiv_2509_14359.isNSolvable_two_of_satisfiesLineCond_of_sum_le`,
    `Papers.arxiv_2509_14359.isNSolvable_iff_satisfiesLineCond_of_sum_le`

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_14359

open MvPolynomial

section SeveriAndHakopian

private lemma sum_subtype_filter_le {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] (f : ι → ℕ) :
    (∑ i : {i : ι // p i}, f i.1) ≤ ∑ i : ι, f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p,
    ← Finset.sum_coe_sort (Finset.univ.filter p)]
  have hle_eq : (∑ i : {i : ι // p i}, f i.1) =
      ∑ i : ↥(Finset.univ.filter p), f i.1 :=
    Fintype.sum_equiv
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
  rw [hle_eq]
  omega

private lemma sum_filter_pos_eq {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    (∑ i : {i : ι // 0 < f i}, f i.1) = ∑ i : ι, f i := by
  classical
  have hle := sum_subtype_filter_le (fun i ↦ 0 < f i) f
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ 0 < f i)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ 0 < f i), f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
  rw [h0, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter fun i : ι ↦ 0 < f i)]
  exact Fintype.sum_equiv
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

private lemma affineSubspaceCount_filter_pos_le {k : ℕ} {ι K : Type*} [Fintype ι] [Field K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) (L : AffineSubspace K (Fin k → K)) :
    affineSubspaceCount (fun i : {i : ι // 0 < m i} ↦ m i.1)
      (fun i : {i : ι // 0 < m i} ↦ x i.1) L ≤ affineSubspaceCount m x L := by
  classical
  rw [affineSubspaceCount_def, affineSubspaceCount_def]
  exact sum_subtype_filter_le (fun i ↦ 0 < m i) (fun i ↦ if x i ∈ L then m i else 0)

private lemma exists_generic_proj_one {k : ℕ} (hk : 1 ≤ k) {ι K : Type*} [Finite ι]
    [Field K] [CharZero K] (x : ι → (Fin k → K)) (hx : Function.Injective x) :
    ∃ π : (Fin k → K) →ₗ[K] (Fin 1 → K),
      Function.Surjective π ∧ Function.Injective (π ∘ x) := by
  classical
  have := Fintype.ofFinite ι
  let bad : Finset (ι × ι) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let P : MvPolynomial (Fin k) K :=
    X ⟨0, hk⟩ * ∏ p ∈ bad, ∑ j : Fin k, C (x p.1 j - x p.2 j) * X j
  have hP : P ≠ 0 := by
    refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_)
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hdiff : x p.1 ≠ x p.2 := fun h ↦ hne (hx h)
    have hex : ∃ j : Fin k, x p.1 j - x p.2 j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdiff (funext fun j ↦ sub_eq_zero.mp (hall j))
    obtain ⟨j, hj⟩ := hex
    intro h0
    have hcf := congrArg (lcoeff K (Finsupp.single j 1)) h0
    simp only [map_sum, map_zero] at hcf
    have hval : (∑ r : Fin k, lcoeff K (Finsupp.single j 1) (C (x p.1 r - x p.2 r) * X r)) =
        x p.1 j - x p.2 j := by
      rw [Finset.sum_eq_single j]
      · change (C (x p.1 j - x p.2 j) * X j).coeff (Finsupp.single j 1) = x p.1 j - x p.2 j
        rw [← smul_eq_C_mul]
        simp
      · intro r _ hrj
        change (C (x p.1 r - x p.2 r) * X r).coeff (Finsupp.single j 1) = 0
        rw [← smul_eq_C_mul, coeff_smul, coeff_X]
        have hns : Finsupp.single r 1 ≠ Finsupp.single j 1 := fun h ↦
          hrj ((Finsupp.single_left_inj one_ne_zero).mp h)
        simp [hns]
      · intro h; exact absurd (Finset.mem_univ j) h
    exact hj (hval ▸ hcf)
  have hfun : ¬ ∀ w : Fin k → K, eval w P = 0 := fun h ↦ hP (MvPolynomial.funext h)
  push Not at hfun
  obtain ⟨w, hw⟩ := hfun
  rw [map_mul, eval_X, map_prod, mul_ne_zero_iff] at hw
  have hw0 : w ⟨0, hk⟩ ≠ 0 := hw.1
  let π : (Fin k → K) →ₗ[K] (Fin 1 → K) :=
    { toFun := fun z _ ↦ ∑ j : Fin k, w j * z j
      map_add' := fun a b ↦ by
        ext _; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        ext _; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring }
  refine ⟨π, ?_, ?_⟩
  · intro u
    refine ⟨(u 0 / w ⟨0, hk⟩) • Pi.single ⟨0, hk⟩ (1 : K), ?_⟩
    ext i; fin_cases i
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact mul_div_cancel₀ (u 0) hw0
  · intro i₁ i₂ h
    by_contra hne
    have hmem : (i₁, i₂) ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hne0 : (∑ j : Fin k, (x i₁ j - x i₂ j) * w j) ≠ 0 := by
      have hprod := Finset.prod_ne_zero_iff.mp hw.2 (i₁, i₂) hmem
      simpa [map_sum, map_mul] using hprod
    apply hne0
    have h0 := congrFun h 0
    simp only [Function.comp_apply, π, LinearMap.coe_mk, AddHom.coe_mk] at h0
    calc
      ∑ j : Fin k, (x i₁ j - x i₂ j) * w j
          = ∑ j : Fin k, w j * x i₁ j - ∑ j : Fin k, w j * x i₂ j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ = 0 := sub_eq_zero.mpr h0

/-- **Theorem 1.19 (Severi, 1921)**: for $k \ge 1$, the Hermite interpolation
problem $(\mathcal{N}, \mathcal{X})^k$ is $n$-solvable for every point set $\mathcal{X}$ if and
only if $\sum_{i=1}^s n_i \le n + 1$. -/
theorem isNSolvable_iff_sum_le_add_one {k n : ℕ} (hk : 1 ≤ k) {ι K : Type*} [Fintype ι]
    [Field K] [CharZero K] (m : ι → ℕ) :
    (∀ x : ι → (Fin k → K), Function.Injective x → IsNSolvable k n m x) ↔
      ∑ i, m i ≤ n + 1 := by
  classical
  constructor
  · intro hall
    let eIdx : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let x : ι → (Fin k → K) := fun i ↦ Pi.single ⟨0, hk⟩ ((eIdx i : ℕ) : K)
    have hx : Function.Injective x := fun i j hij ↦ by
      have h0 := congrFun hij ⟨0, hk⟩
      simp only [x, Pi.single_eq_same] at h0
      exact eIdx.injective (Fin.ext (Nat.cast_injective h0))
    have hsol := hall x hx
    let φ : (Fin 1 → K) →ᵃ[K] (Fin k → K) :=
      { toFun := fun t ↦ t 0 • Pi.single ⟨0, hk⟩ (1 : K)
        linear :=
          { toFun := fun t ↦ t 0 • Pi.single ⟨0, hk⟩ (1 : K)
            map_add' := fun a b ↦ by simp [add_smul]
            map_smul' := fun c a ↦ by simp [smul_smul] }
        map_vadd' := fun p v ↦ by simp [vadd_eq_add, add_smul] }
    have hφ : Function.Injective φ := fun a b hab ↦ by
      have h0 := congrFun hab ⟨0, hk⟩
      simp only [φ, AffineMap.coe_mk, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one] at h0
      ext r; fin_cases r; exact h0
    let y : ι → (Fin 1 → K) := fun i ↦ ![(eIdx i : ℕ)]
    have hcomp : φ ∘ y = x := by
      ext i j
      simp only [Function.comp_apply, φ, AffineMap.coe_mk, y, Matrix.cons_val_zero, x,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> simp
    have hsol1 : IsNSolvable 1 n m y := by
      refine isNSolvable_of_affineInj m y φ hφ ?_
      rwa [hcomp]
    have hcard := schemeCard_le_of_isNSolvable m y hsol1
    have hsum_eq : schemeCard 1 m = ∑ i, m i := by
      rw [schemeCard_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pointParamCount_def]
      rcases m i with _ | d
      · simp
      · simp
    rwa [hsum_eq, Nat.choose_one_right] at hcard
  · intro hsum x hx
    obtain ⟨π, hπ_surj, hπ_inj⟩ := exists_generic_proj_one hk x hx
    have hsol1 : IsNSolvable 1 n m (π ∘ x) := by
      let y := π ∘ x
      let bad_k : Finset K := Finset.univ.image (fun i ↦ y i 0)
      let bad_n : Finset ℕ := bad_k.preimage Nat.cast Nat.cast_injective.injOn
      let c_extra : K := ((bad_n.sup (fun n : ℕ ↦ n) + 1 : ℕ) : K)
      have hc_not : ∀ i, y i 0 ≠ c_extra := fun i hi ↦ by
        have hmem : bad_n.sup (fun n : ℕ ↦ n) + 1 ∈ bad_n :=
          Finset.mem_preimage.mpr (by
            rw [show ((bad_n.sup (fun n : ℕ ↦ n) + 1 : ℕ) : K) = y i 0 from hi.symm]
            exact Finset.mem_image_of_mem (fun i ↦ y i 0) (Finset.mem_univ i))
        have hle : bad_n.sup (fun n : ℕ ↦ n) + 1 ≤ bad_n.sup (fun n : ℕ ↦ n) :=
          Finset.le_sup (f := fun n : ℕ ↦ n) hmem
        omega
      let m_ext : ι ⊕ Unit → ℕ := Sum.elim m (fun _ ↦ (n + 1) - ∑ i, m i)
      let y_ext : ι ⊕ Unit → (Fin 1 → K) := Sum.elim y (fun _ ↦ ![c_extra])
      have hy_ext_inj : Function.Injective y_ext := by
        rintro (i | ⟨⟩) (j | ⟨⟩) hij
        · exact congrArg Sum.inl (hπ_inj hij)
        · exact absurd (congrFun hij 0) (hc_not i)
        · exact absurd (congrFun hij 0).symm (hc_not j)
        · rfl
      have hcard_ext : schemeCard 1 m_ext = (n + 1).choose 1 := by
        rw [schemeCard_sumElim, schemeCard_def, schemeCard_def,
          Fintype.sum_unique (f := fun _ : Unit ↦ pointParamCount 1 (n + 1 - ∑ i, m i))]
        have h1 (d : ℕ) : pointParamCount 1 d = d := by
          rw [pointParamCount_def]
          rcases d with _ | d <;> simp
        simp_rw [h1, Nat.choose_one_right]
        omega
      have hcorr : IsNCorrect 1 n m_ext y_ext := by
        have htfae := (isNCorrect_tfae_of_exact m_ext y_ext hcard_ext).out 1 3
        refine htfae.mpr fun q hq_deg hq_van ↦ ?_
        have hord (u : ι ⊕ Unit) : (m_ext u : ℕ∞) ≤ q.orderAt (fun _ ↦ y_ext u 0) := by
          have hpt : (fun _ : Fin 1 ↦ y_ext u 0) = y_ext u := by
            ext r; fin_cases r; rfl
          rw [hpt]
          exact forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp (hq_van u)
        have hsum_ext : ∑ u : ι ⊕ Unit, m_ext u = n + 1 := by
          rw [Fintype.sum_sum_type,
            Fintype.sum_unique (f := fun u : Unit ↦ m_ext (Sum.inr u))]
          simp only [m_ext, Sum.elim_inl, Sum.elim_inr]
          omega
        exact eq_zero_of_orderAt_finOne_sum_gt (fun u ↦ y_ext u 0)
          (fun u₁ u₂ h ↦ hy_ext_inj (by ext r; fin_cases r; exact h))
          m_ext q hord
          (by rw [hsum_ext]; exact Nat.lt_succ_of_le ((mem_restrictTotalDegree _ _ _).mp hq_deg))
      have hsol_ext : IsNSolvable 1 n m_ext y_ext :=
        ((isNCorrect_tfae_of_exact m_ext y_ext hcard_ext).out 1 2).mp hcorr
      rw [isNSolvable_iff] at hsol_ext ⊢
      intro Λ
      obtain ⟨p, hp_deg, hp⟩ := hsol_ext fun u α hα ↦
        match u with
        | Sum.inl i => Λ i α hα
        | Sum.inr _ => 0
      exact ⟨p, hp_deg, fun i α hα ↦ hp (Sum.inl i) α hα⟩
    exact isNSolvable_of_affineSurj (le_refl 1) m x π.toAffineMap hπ_surj hsol1

private lemma isNSolvable_two_of_satisfiesLineCond_of_sum_le_pos {n : ℕ} {K : Type*}
    [Field K] [CharZero K] :
    ∀ {ι : Type*} [Fintype ι] (m : ι → ℕ) (x : ι → (Fin 2 → K)),
      Function.Injective x → (∀ i, 1 ≤ m i) →
      ∑ i, m i ≤ 2 * n + 1 → SatisfiesLineCond 2 n m x → IsNSolvable 2 n m x := by
  classical
  induction n with
  | zero =>
    intro ι _ m x hx _ hsum _
    exact (isNSolvable_iff_sum_le_add_one (by omega : 1 ≤ 2) m).mpr (by omega) x hx
  | succ n ih =>
    intro ι _ m x hx hpos hsum hline
    rcases le_or_gt (∑ i, m i) (n + 2) with hsev | hgt_sev
    · exact (isNSolvable_iff_sum_le_add_one (by omega : 1 ≤ 2) m).mpr hsev x hx
    · have hs2 : 2 ≤ Fintype.card ι := by
        by_contra hlt1
        have hle1 : Fintype.card ι ≤ 1 := by omega
        rcases eq_or_lt_of_le hle1 with hc1 | hc0
        · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hc1
          have hsum_eq : ∑ i, m i = m i₀ := Fintype.sum_eq_single i₀ fun i h ↦
            absurd (hi₀ i) h
          obtain ⟨α, hα, ha, _⟩ := exists_line_through_two (x i₀) (x i₀)
          have hcnt := (satisfiesLineCond_two_iff (n + 1) m x).mp hline α hα
          rw [curveCount_def] at hcnt
          have hmi_le : m i₀ ≤ ∑ i, if eval (x i) α = 0 then m i else 0 := by
            have := Finset.single_le_sum (f := fun i ↦ if eval (x i) α = 0 then m i else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
            simpa [ha] using this
          omega
        · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
          simp only [Finset.univ_eq_empty, Finset.sum_empty] at hgt_sev
          omega
      have hmi_le : ∀ i, m i ≤ n + 1 := fun i ↦ by
        obtain ⟨j, hj⟩ : ∃ j : ι, j ≠ i := by
          by_contra hall; push Not at hall
          have hsub : Subsingleton ι := ⟨fun a b ↦ by rw [hall a, hall b]⟩
          have hcard1 : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
          omega
        obtain ⟨α, hα, ha, hb⟩ := exists_line_through_two (x i) (x j)
        have hcnt := (satisfiesLineCond_two_iff (n + 1) m x).mp hline α hα
        rw [curveCount_def] at hcnt
        have hadd : m i + m j ≤ ∑ u, if eval (x u) α = 0 then m u else 0 := by
          have hsub := Finset.sum_le_sum_of_subset
            (f := fun u ↦ if eval (x u) α = 0 then m u else 0)
            (show ({i, j} : Finset ι) ⊆ Finset.univ from Finset.subset_univ _)
          rw [Finset.sum_pair hj.symm] at hsub
          simpa [ha, hb] using hsub
        have hpos_j := hpos j
        omega
      have hline' := (satisfiesLineCond_two_iff (n + 1) m x).mp hline
      by_cases hex_eq : ∃ α₀ : MvPolynomial (Fin 2) K,
          α₀.totalDegree = 1 ∧ curveCount m x α₀ = n + 2
      · obtain ⟨α₀, hα₀, hcnt₀⟩ := hex_eq
        let m₀ : ι → ℕ := fun i ↦ m i - curveDelta x α₀ i
        have h2on : 2 ≤ ∑ i, curveDelta x α₀ i := by
          by_contra hlt2
          have hle1 : ∑ i, curveDelta x α₀ i ≤ 1 := by omega
          have hbound : curveCount m x α₀ ≤ (n + 1) * ∑ i, curveDelta x α₀ i := by
            rw [curveCount_eq_sum_mul_curveDelta, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [mul_comm]
            exact Nat.mul_le_mul_right _ (hmi_le i)
          nlinarith
        have hsum0 : ∑ i, m₀ i ≤ 2 * n + 1 := by
          have hsub : ∑ i, m₀ i + ∑ i, curveDelta x α₀ i = ∑ i, m i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have := curveDelta_le_one x α₀ i
            have := hpos i
            dsimp only [m₀]
            omega
          omega
        have hline0 : SatisfiesLineCond 2 n m₀ x := by
          rw [satisfiesLineCond_two_iff]
          intro α hα
          by_contra hgt_line
          have hge_line : n + 2 ≤ curveCount m₀ x α := by omega
          have hcnt_m : curveCount m x α = n + 2 := by
            have hle_m := hline' α hα
            have hmono : curveCount m₀ x α ≤ curveCount m x α := by
              rw [curveCount_def, curveCount_def]
              refine Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp [m₀]
            omega
          have hinter : ∀ i, eval (x i) α₀ = 0 → eval (x i) α = 0 → False := fun i h1 h2 ↦ by
            have hlt : curveCount m₀ x α < curveCount m x α := by
              rw [curveCount_def, curveCount_def]
              refine Finset.sum_lt_sum (fun j _ ↦ by split_ifs <;> simp [m₀]) ?_
              refine ⟨i, Finset.mem_univ i, ?_⟩
              have hδ1 : curveDelta x α₀ i = 1 := curveDelta_eq_one_iff.mpr h1
              have hposi := hpos i
              simp only [h2, ↓reduceIte, m₀, hδ1]
              omega
            omega
          have hsum_disj : curveCount m x α₀ + curveCount m x α ≤ ∑ i, m i := by
            rw [curveCount_def, curveCount_def, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases h1 : eval (x i) α₀ = 0 <;> by_cases h2 : eval (x i) α = 0
            · exact absurd h2 (hinter i h1)
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
          omega
        have hsol0_pos : IsNSolvable 2 n (fun i : {i : ι // 0 < m₀ i} ↦ m₀ i.1)
            (fun i : {i : ι // 0 < m₀ i} ↦ x i.1) := by
          refine ih (fun i : {i : ι // 0 < m₀ i} ↦ m₀ i.1)
            (fun i : {i : ι // 0 < m₀ i} ↦ x i.1) (hx.comp Subtype.val_injective)
            (fun i ↦ i.2) ?_ ?_
          · rw [sum_filter_pos_eq]
            exact hsum0
          · intro L hL
            exact (affineSubspaceCount_filter_pos_le m₀ x L).trans (hline0 L hL)
        have hsol0 : IsNSolvable 2 n m₀ x :=
          (isNSolvable_filter_pos m₀ x).mp hsol0_pos
        have hcard0 := schemeCard_le_of_isNSolvable m₀ x hsol0
        have hcard_m : schemeCard 2 m ≤ (n + 1 + 2).choose 2 := by
          have hadd := schemeCard_sub_curveDelta_add m x α₀
          have htri : (n + 1 + 2).choose 2 = (n + 2).choose 2 + (n + 2) := by
            rw [← tri_eq_choose, ← tri_eq_choose, tri_succ]
          change schemeCard 2 m₀ + curveCount m x α₀ = schemeCard 2 m at hadd
          omega
        exact (isNSolvable_iff_sub_lineDelta m x hx hcard_m α₀ hα₀ hcnt₀).mpr hsol0
      · have hline_lt : SatisfiesLineCond 2 n m x := by
          rw [satisfiesLineCond_two_iff]
          intro α hα
          have hle := hline' α hα
          have hne : curveCount m x α ≠ n + 2 := fun h ↦ hex_eq ⟨α, hα, h⟩
          omega
        obtain ⟨i₁, i₂, hi₁₂⟩ := Fintype.one_lt_card_iff.mp hs2
        obtain ⟨α₀, hα₀, ha₁, ha₂⟩ := exists_line_through_two (x i₁) (x i₂)
        let m₀ : ι → ℕ := fun i ↦ m i - curveDelta x α₀ i
        have h2on : 2 ≤ ∑ i, curveDelta x α₀ i := by
          have hsub := Finset.sum_le_sum_of_subset (f := curveDelta x α₀)
            (show ({i₁, i₂} : Finset ι) ⊆ Finset.univ from Finset.subset_univ _)
          rw [Finset.sum_pair hi₁₂] at hsub
          have h1' : curveDelta x α₀ i₁ = 1 := curveDelta_eq_one_iff.mpr ha₁
          have h2' : curveDelta x α₀ i₂ = 1 := curveDelta_eq_one_iff.mpr ha₂
          omega
        have hsum0 : ∑ i, m₀ i ≤ 2 * n + 1 := by
          have hsub : ∑ i, m₀ i + ∑ i, curveDelta x α₀ i = ∑ i, m i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have := curveDelta_le_one x α₀ i
            have := hpos i
            dsimp only [m₀]
            omega
          omega
        have hline0 : SatisfiesLineCond 2 n m₀ x := fun L hL ↦ by
          have hle : affineSubspaceCount m₀ x L ≤ affineSubspaceCount m x L := by
            rw [affineSubspaceCount_def, affineSubspaceCount_def]
            refine Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp [m₀]
          exact hle.trans (hline_lt L hL)
        have hsol0_pos : IsNSolvable 2 n (fun i : {i : ι // 0 < m₀ i} ↦ m₀ i.1)
            (fun i : {i : ι // 0 < m₀ i} ↦ x i.1) := by
          refine ih (fun i : {i : ι // 0 < m₀ i} ↦ m₀ i.1)
            (fun i : {i : ι // 0 < m₀ i} ↦ x i.1) (hx.comp Subtype.val_injective)
            (fun i ↦ i.2) ?_ ?_
          · rw [sum_filter_pos_eq]
            exact hsum0
          · intro L hL
            exact (affineSubspaceCount_filter_pos_le m₀ x L).trans (hline0 L hL)
        have hsol0 : IsNSolvable 2 n m₀ x := (isNSolvable_filter_pos m₀ x).mp hsol0_pos
        have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hα₀; omega
        obtain ⟨S₀, hS₀_inj, hS₀_avoid, hS₀_corr⟩ :=
          (exists_exact_extension_avoiding (by norm_num : 1 ≤ 2) m₀ x hx hα₀_ne).mp hsol0
        let r₀ := (n + 2).choose 2 - schemeCard 2 m₀
        let r₁ := (n + 2) - curveCount m x α₀
        let F : Finset (Fin 2 → K) :=
          (Finset.univ.image x) ∪ (Finset.univ.image S₀)
        obtain ⟨S₁, hS₁_inj, hS₁_on, hS₁_avoid⟩ :=
          exists_inj_eval_zero_avoiding_of_line α₀ hα₀ F r₁
        let m_ext := Sum.elim m (fun _ : Fin r₀ ⊕ Fin r₁ ↦ 1)
        let x_ext := Sum.elim x (Sum.elim S₀ S₁)
        have hcard0_le : schemeCard 2 m₀ ≤ (n + 2).choose 2 :=
          schemeCard_le_of_isNSolvable m₀ x hsol0
        have hcnt_le : curveCount m x α₀ ≤ n + 2 := hline' α₀ hα₀
        have hcard_add : schemeCard 2 m₀ + curveCount m x α₀ = schemeCard 2 m :=
          schemeCard_sub_curveDelta_add m x α₀
        have hexact : schemeCard 2 m_ext = (n + 1 + 2).choose 2 := by
          have htri : (n + 1 + 2).choose 2 = (n + 2).choose 2 + (n + 2) := by
            rw [← tri_eq_choose, ← tri_eq_choose, tri_succ]
          rw [schemeCard_sumElim]
          have hsr : schemeCard 2 (fun _ : Fin r₀ ⊕ Fin r₁ ↦ 1) = r₀ + r₁ := by
            simp [schemeCard_def]
          rw [hsr]
          omega
        have hcorr : IsNCorrect 2 (n + 1) m_ext x_ext := by
          have htfae := (isNCorrect_tfae_of_exact m_ext x_ext hexact).out 1 3
          refine htfae.mpr fun p hp_deg hp_van ↦ ?_
          let ι_on := {u : ι ⊕ (Fin r₀ ⊕ Fin r₁) // eval (x_ext u) α₀ = 0}
          have hx_ext_inj : Function.Injective x_ext := by
            rintro (i | (j₀ | j₁)) (i' | (j₀' | j₁')) h
            · exact congrArg Sum.inl (hx h)
            · have := hS₀_inj (by simpa [x_ext] using h : Sum.elim x S₀ (Sum.inl i) =
                Sum.elim x S₀ (Sum.inr j₀'))
              cases this
            · exact absurd (by simpa [x_ext] using h.symm : S₁ j₁' = x i) fun heq ↦
                hS₁_avoid j₁' (Finset.mem_union_left _
                  (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
            · have := hS₀_inj (by simpa [x_ext] using h : Sum.elim x S₀ (Sum.inr j₀) =
                Sum.elim x S₀ (Sum.inl i'))
              cases this
            · have := hS₀_inj (by simpa [x_ext] using h : Sum.elim x S₀ (Sum.inr j₀) =
                Sum.elim x S₀ (Sum.inr j₀'))
              exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inr.inj this)
            · exact absurd (by simpa [x_ext] using h.symm : S₁ j₁' = S₀ j₀) fun heq ↦
                hS₁_avoid j₁' (Finset.mem_union_right _
                  (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j₀)))
            · exact absurd (by simpa [x_ext] using h : S₁ j₁ = x i') fun heq ↦
                hS₁_avoid j₁ (Finset.mem_union_left _
                  (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i')))
            · exact absurd (by simpa [x_ext] using h : S₁ j₁ = S₀ j₀') fun heq ↦
                hS₁_avoid j₁ (Finset.mem_union_right _
                  (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j₀')))
            · exact congrArg (Sum.inr ∘ Sum.inr) (hS₁_inj h)
          have hsum_on : ∑ u : ι_on, m_ext u.1 = n + 2 := by
            have hpart : ∑ u : ι_on, m_ext u.1 =
                ∑ u : ι ⊕ (Fin r₀ ⊕ Fin r₁), if eval (x_ext u) α₀ = 0 then m_ext u else 0 := by
              rw [← Finset.sum_filter (p := fun u ↦ eval (x_ext u) α₀ = 0),
                ← Finset.sum_coe_sort (Finset.univ.filter fun u ↦ eval (x_ext u) α₀ = 0)]
              exact Fintype.sum_equiv
                { toFun := fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
                  invFun := fun ⟨u, hu⟩ ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
            rw [hpart, Fintype.sum_sum_type, Fintype.sum_sum_type]
            have h0_S₀ : ∑ j : Fin r₀,
                (if eval (x_ext (Sum.inr (Sum.inl j))) α₀ = 0 then
                  m_ext (Sum.inr (Sum.inl j)) else 0) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by simp [x_ext, hS₀_avoid j]
            have h1_S₁ : ∑ j : Fin r₁,
                (if eval (x_ext (Sum.inr (Sum.inr j))) α₀ = 0 then
                  m_ext (Sum.inr (Sum.inr j)) else 0) = r₁ := by
              simp [x_ext, m_ext, hS₁_on]
            rw [h0_S₀, h1_S₁, zero_add]
            change curveCount m x α₀ + r₁ = n + 2
            omega
          obtain ⟨q, hq_deg, hmul, hq_on⟩ :=
            vanish_eq_mul_of_collinear_sum_eq (fun u : ι_on ↦ m_ext u.1)
              (fun u : ι_on ↦ x_ext u.1) (hx_ext_inj.comp Subtype.val_injective) α₀ hα₀
              hsum_on (fun u ↦ u.2) hp_deg (fun u γ hγ ↦ hp_van u.1 γ hγ)
          rw [Nat.add_sub_cancel] at hq_deg
          have hq_van : ∀ u (γ : Fin 2 →₀ ℕ),
              γ.degree < Sum.elim m₀ (fun _ : Fin r₀ ↦ 1) u →
                eval (Sum.elim x S₀ u) (multiPDeriv γ q) = 0 := by
            rintro (i | j) γ hγ
            · simp only [Sum.elim_inl] at hγ ⊢
              by_cases hev : eval (x i) α₀ = 0
              · have hδ : curveDelta x α₀ i = 1 := curveDelta_eq_one_iff.mpr hev
                exact hq_on ⟨Sum.inl i, hev⟩ γ (by simpa [m₀, hδ, m_ext] using hγ)
              · have hδ : curveDelta x α₀ i = 0 := curveDelta_eq_zero_iff.mpr hev
                have hm₀_eq : m₀ i = m i := by simp [m₀, hδ]
                refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ γ hγ
                have hp_ord : (m i : ℕ∞) ≤ p.orderAt (x i) :=
                  forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp
                    (fun β hβ ↦ hp_van (Sum.inl i) β hβ)
                rw [hmul, orderAt_mul, orderAt_eq_zero_iff.mpr hev, zero_add] at hp_ord
                simpa [hm₀_eq] using hp_ord
            · simp only [Sum.elim_inr] at hγ ⊢
              have hγ0 : γ = 0 := Finsupp.ext fun r ↦
                Nat.eq_zero_of_le_zero ((Finsupp.le_degree r γ).trans (by omega))
              subst hγ0
              have hpj := hp_van (Sum.inr (Sum.inl j)) 0 (by simp [m_ext])
              simp only [multiPDeriv_zero, x_ext, Sum.elim_inr, Sum.elim_inl, hmul, eval_mul] at hpj
              simpa using (mul_eq_zero.mp hpj).resolve_left (hS₀_avoid j)
          have hexact0 : schemeCard 2 (Sum.elim m₀ (fun _ : Fin r₀ ↦ 1)) = (n + 2).choose 2 := by
            rw [schemeCard_sumElim]
            have hsr : schemeCard 2 (fun _ : Fin r₀ ↦ 1) = r₀ := by simp [schemeCard_def]
            rw [hsr]
            omega
          have htfae0 := (isNCorrect_tfae_of_exact (Sum.elim m₀ (fun _ : Fin r₀ ↦ 1))
            (Sum.elim x S₀) hexact0).out 1 3
          have hq0 : q = 0 := htfae0.mp hS₀_corr q hq_deg hq_van
          rw [hmul, hq0, mul_zero]
        have hsol_ext : IsNSolvable 2 (n + 1) m_ext x_ext :=
          ((isNCorrect_tfae_of_exact m_ext x_ext hexact).out 1 2).mp hcorr
        rw [isNSolvable_iff] at hsol_ext ⊢
        intro Λ
        obtain ⟨p, hp_deg, hp⟩ := hsol_ext fun u α hα ↦
          match u with
          | Sum.inl i => Λ i α hα
          | Sum.inr _ => 0
        exact ⟨p, hp_deg, fun i α hα ↦ hp (Sum.inl i) α hα⟩

/-- Bivariate sufficient direction of **Theorem 1.18**: if
$\sum_{i=1}^s n_i \le 2n + 1$ and $(\mathcal{N}, \mathcal{X})^2$ satisfies the $l/(n+1)$-condition,
then $(\mathcal{N}, \mathcal{X})^2$ is $n$-solvable. -/
theorem isNSolvable_two_of_satisfiesLineCond_of_sum_le {n : ℕ} {ι K : Type*} [Fintype ι]
    [Field K] [CharZero K] (m : ι → ℕ) (x : ι → (Fin 2 → K)) (hx : Function.Injective x)
    (hsum : ∑ i, m i ≤ 2 * n + 1) (hline : SatisfiesLineCond 2 n m x) :
    IsNSolvable 2 n m x := by
  refine (isNSolvable_filter_pos m x).mp ?_
  refine isNSolvable_two_of_satisfiesLineCond_of_sum_le_pos
    (fun i : {i : ι // 0 < m i} ↦ m i.1) (fun i : {i : ι // 0 < m i} ↦ x i.1)
    (hx.comp Subtype.val_injective) (fun i ↦ i.2) ?_ ?_
  · exact (sum_subtype_filter_le (fun i ↦ 0 < m i) m).trans hsum
  · intro L hL
    exact (affineSubspaceCount_filter_pos_le m x L).trans (hline L hL)

/-- **Theorem 1.18 (Hakopian, 2000)**: for $k \ge 2$ and
$\sum_{i=1}^s n_i \le 2n + 1$, the problem $(\mathcal{N}, \mathcal{X})^k$ is $n$-solvable if and
only if no line passes through more than $n + 1$ points of $(\mathcal{N}, \mathcal{X})^k$. -/
theorem isNSolvable_iff_satisfiesLineCond_of_sum_le {k n : ℕ} (hk : 2 ≤ k) {ι K : Type*}
    [Fintype ι] [Field K] [CharZero K] (m : ι → ℕ) (x : ι → (Fin k → K))
    (hx : Function.Injective x) (hsum : ∑ i, m i ≤ 2 * n + 1) :
    IsNSolvable k n m x ↔ SatisfiesLineCond k n m x := by
  refine ⟨fun hsol ↦ satisfiesLineCond_of_isNSolvable hk m x hx hsol, fun hline ↦ ?_⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
  induction t generalizing k with
  | zero =>
    have hk2 : k = 2 := by omega
    subst hk2
    exact isNSolvable_two_of_satisfiesLineCond_of_sum_le m x hx hsum hline
  | succ t ih =>
    have hkd : k = (2 + t) + 1 := by omega
    subst hkd
    let d := 2 + t
    obtain ⟨w, hw_inj, hw_col⟩ := exists_generic_proj_collinear (by omega : 2 ≤ d) x hx
    have hline_d : SatisfiesLineCond d n m (projDir w ∘ x) :=
      satisfiesLineCond_projDir m x w hw_col hline
    have hsol_d : IsNSolvable d n m (projDir w ∘ x) :=
      ih (by omega) (projDir w ∘ x) hw_inj hline_d rfl
    exact isNSolvable_of_affineSurj (by omega : 1 ≤ d) m x (projDir w).toAffineMap
      (projDir_surjective w) hsol_d

end SeveriAndHakopian

end Papers.arxiv_2509_14359
