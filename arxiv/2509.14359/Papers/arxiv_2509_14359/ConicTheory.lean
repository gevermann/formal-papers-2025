module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hakop Hakopian, Anush Khachatryan, "On the extension of a class of Hermite multivariate
interpolation problems", arXiv:2509.14359, https://arxiv.org/abs/2509.14359. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_14359.SeveriHakopian

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots

/-!
# Regularity for $2n + 1$ Schemes and Irreducible Conic Factorization

This module formalizes the conic-factorization and scheme-regularity results at the end of
Section 1.2 of Hakopian and Khachatryan (*On the extension of a class of Hermite multivariate
interpolation problems*, `arXiv:2509.14359`):

1. **Corollary 1.20**: for a bivariate scheme
   $\mathcal{N} = \{n_1, \ldots, n_s; n\}^2$ with non-increasing multiplicities and
   $\sum_{i=1}^s n_i \le 2n + 1$, $\mathcal{N}$ is regular if and only if $n_1 + n_2 \le n + 1$
   (`Papers.arxiv_2509_14359.isRegular_iff_add_le_of_sum_le_two_mul_add_one`).
2. **Proposition 1.21**: if $\mathcal{N}$ has non-increasing multiplicities
   with $n_1 + n_2 \le n + 1$, $\sum_{i=1}^s n_i = 2n + 1$, and $\mathcal{X} \subset \beta^0$ lies
   on an irreducible conic $\beta^0$, then any $p \in \Pi_n^2$ vanishing on
   $(\mathcal{N}, \mathcal{X})$ factors as $p = \beta^0 q$ with $q \in \Pi_{n-2}^2$ vanishing on
   $(\mathcal{N} - 2, \mathcal{X})$
   (`Papers.arxiv_2509_14359.vanish_eq_mul_of_irreducible_conic`), and for $n \ge 2$ the cases
   $s \le 3$ are impossible
   (`Papers.arxiv_2509_14359.four_le_of_antitone_sum_eq_two_mul_add_one`).
3. **Remark 1.22**: specialization to $s = 4$, giving the unique multiplicity
   profiles $\mathcal{N}_{2r-1} = \{r, r, r, r - 1; 2r - 1\}$ and
   $\mathcal{N}_{2r} = \{r + 1, r, r, r; 2r\}$, exactness, and $n$-correctness whenever no three
   nodes are collinear (in particular, when the nodes lie on an irreducible conic).

## Main declarations

* `Papers.arxiv_2509_14359.isRegular_iff_add_le_of_sum_le_two_mul_add_one`:
  `Corollary 1.20`.
* `Papers.arxiv_2509_14359.four_le_of_antitone_sum_eq_two_mul_add_one`:
  impossibility of $s \le 3$ for $n \ge 2$ (remark after `Proposition 1.21`).
* `Papers.arxiv_2509_14359.vanish_eq_mul_of_irreducible_conic`:
  `Proposition 1.21`.
* `Papers.arxiv_2509_14359.mult_four_eq_odd_of_sum_eq_two_mul_add_one`:
  odd-degree multiplicity classification in `Remark 1.22`.
* `Papers.arxiv_2509_14359.mult_four_eq_even_of_sum_eq_two_mul_add_one`:
  even-degree multiplicity classification in `Remark 1.22`.
* `Papers.arxiv_2509_14359.schemeCard_four_eq_of_sum_eq_two_mul_add_one`:
  exactness of the $s = 4$ scheme in `Remark 1.22`.
* `Papers.arxiv_2509_14359.isNCorrect_four_of_no_three_collinear`:
  $n$-correctness for $s = 4$ with no three collinear nodes in `Remark 1.22`.
* `Papers.arxiv_2509_14359.isNCorrect_four_of_irreducible_conic`:
  $n$-correctness for $s = 4$ on an irreducible conic in `Remark 1.22`.
* `Papers.arxiv_2509_14359.witness_prop_conic_five`:
  positive non-vacuity witness for `Proposition 1.21` with $s = 5, n = 3$.
* `Papers.arxiv_2509_14359.witness_rem_conic_four`:
  positive non-vacuity witness for `Remark 1.22` with $s = 4, n = 2$.

## Source correspondence

* `2n+2_journal.2.tex`:
  * `\label{cor:2n+1}` (Corollary 1.20) —
    `Papers.arxiv_2509_14359.isRegular_iff_add_le_of_sum_le_two_mul_add_one`
  * `\label{prop:conic}` (Proposition 1.21) —
    `Papers.arxiv_2509_14359.vanish_eq_mul_of_irreducible_conic`
  * Line 430 (remark after `\label{prop:conic}`) —
    `Papers.arxiv_2509_14359.four_le_of_antitone_sum_eq_two_mul_add_one`
  * `\label{rem:conic}` (Remark 1.22) —
    `Papers.arxiv_2509_14359.mult_four_eq_odd_of_sum_eq_two_mul_add_one`,
    `Papers.arxiv_2509_14359.mult_four_eq_even_of_sum_eq_two_mul_add_one`,
    `Papers.arxiv_2509_14359.schemeCard_four_eq_of_sum_eq_two_mul_add_one`,
    `Papers.arxiv_2509_14359.isNCorrect_four_of_no_three_collinear`,
    `Papers.arxiv_2509_14359.isNCorrect_four_of_irreducible_conic`

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_14359

open MvPolynomial

section ConicResults

private lemma bivariate_linear_decomp' {K : Type*} [Field K] (α : MvPolynomial (Fin 2) K)
    (hα : α.totalDegree = 1) :
    α = C (α.coeff (Finsupp.single 0 1)) * X 0 +
        C (α.coeff (Finsupp.single 1 1)) * X 1 + C (α.coeff 0) ∧
      (α.coeff (Finsupp.single 0 1) ≠ 0 ∨ α.coeff (Finsupp.single 1 1) ≠ 0) := by
  let a₀ : K := α.coeff (Finsupp.single 0 1)
  let a₁ : K := α.coeff (Finsupp.single 1 1)
  let c : K := α.coeff 0
  have hα_form : α = C a₀ * X 0 + C a₁ * X 1 + C c := by
    ext μ
    have hadd (p q : MvPolynomial (Fin 2) K) : (p + q).coeff μ = p.coeff μ + q.coeff μ :=
      map_add (lcoeff K μ) p q
    rw [hadd, hadd, coeff_C, ← smul_eq_C_mul, ← smul_eq_C_mul, coeff_smul, coeff_smul, coeff_X,
      coeff_X, smul_eq_mul, smul_eq_mul]
    by_cases hμ0 : μ = 0
    · subst hμ0; simp [c]
    · by_cases hμs0 : μ = Finsupp.single 0 1
      · subst hμs0
        have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        simp [a₀, hne0, hne1]
      · by_cases hμs1 : μ = Finsupp.single 1 1
        · subst hμs1
          have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
            (Finsupp.single_ne_zero.mpr one_ne_zero).symm
          have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
            have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
          simp [a₁, hne0, hne1]
        · have hnot : μ ∉ α.support := by
            intro hmem
            have hd := (le_totalDegree hmem).trans_eq hα
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd
            rcases hm0 : μ 0 with _ | _ | k0
            · rcases hm1 : μ 1 with _ | _ | k1
              · exact hμ0 (by ext i; fin_cases i <;> simp [hm0, hm1])
              · exact hμs1 (by ext i; fin_cases i <;> simp [hm0, hm1])
              · omega
            · rcases hm1 : μ 1 with _ | k1
              · exact hμs0 (by ext i; fin_cases i <;> simp [hm0, hm1])
              · omega
            · omega
          rw [notMem_support_iff.mp hnot]
          simp [Ne.symm hμ0, Ne.symm hμs0, Ne.symm hμs1]
  have hne : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hα_form
    have hC : α = C c := by simpa using hα_form
    rw [hC, totalDegree_C] at hα
    exact zero_ne_one hα
  exact ⟨hα_form, hne⟩

private lemma exists_affineEquiv_line_x1 {K : Type*} [Field K] [CharZero K]
    (α₀ : MvPolynomial (Fin 2) K) (hα₀ : α₀.totalDegree = 1) :
    ∃ e : (Fin 2 → K) ≃ᵃ[K] (Fin 2 → K), affinePullback e α₀ = X 1 := by
  classical
  let a₀ : K := α₀.coeff (Finsupp.single 0 1)
  let a₁ : K := α₀.coeff (Finsupp.single 1 1)
  let c : K := α₀.coeff 0
  obtain ⟨hform, hne⟩ := bivariate_linear_decomp' α₀ hα₀
  change α₀ = C a₀ * X 0 + C a₁ * X 1 + C c at hform
  change a₀ ≠ 0 ∨ a₁ ≠ 0 at hne
  let p₀ : Fin 2 → K := if a₀ ≠ 0 then ![-c / a₀, 0] else ![0, -c / a₁]
  let v : Fin 2 → K := ![-a₁, a₀]
  let w : Fin 2 → K := if a₀ ≠ 0 then ![a₀⁻¹, 0] else ![0, a₁⁻¹]
  have hev_p₀ : eval p₀ α₀ = 0 := by
    rw [hform]
    simp only [map_add, map_mul, eval_C, eval_X]
    dsimp only [p₀]
    split_ifs with ha₀
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      rw [mul_div_cancel₀ _ ha₀]
      ring
    · have ha₁ : a₁ ≠ 0 := hne.resolve_left ha₀
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
      rw [mul_div_cancel₀ _ ha₁]
      ring
  have hlin_v : a₀ * v 0 + a₁ * v 1 = 0 := by simp [v]; ring
  have hlin_w : a₀ * w 0 + a₁ * w 1 = 1 := by
    dsimp only [w]
    split_ifs with ha₀
    · simp [mul_inv_cancel₀ ha₀]
    · have ha₁ : a₁ ≠ 0 := hne.resolve_left ha₀
      simp [mul_inv_cancel₀ ha₁]
  let e_lin_fun : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun u ↦ u 0 • v + u 1 • w
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul, smul_add] }
  have hinj : Function.Injective e_lin_fun := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hev1 : a₀ * (e_lin_fun u) 0 + a₁ * (e_lin_fun u) 1 = 0 := by
      rw [hu]; simp
    have hu1 : u 1 = 0 := by
      calc
        u 1 = u 0 * (a₀ * v 0 + a₁ * v 1) + u 1 * (a₀ * w 0 + a₁ * w 1) := by
          rw [hlin_v, hlin_w]; ring
        _ = a₀ * (e_lin_fun u) 0 + a₁ * (e_lin_fun u) 1 := by
          simp only [e_lin_fun, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]; ring
        _ = 0 := hev1
    have hu0_vec : u 0 • v = 0 := by simpa [e_lin_fun, hu1] using hu
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      rcases hne with ha₀ | ha₁
      · exact ha₀ (by simpa [v] using congrFun hv0 1)
      · exact ha₁ (neg_eq_zero.mp (by simpa [v] using congrFun hv0 0))
    have hu0 : u 0 = 0 := (smul_eq_zero.mp hu0_vec).resolve_right hv_ne
    ext i; fin_cases i <;> assumption
  let e_lin : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
    LinearEquiv.ofBijective e_lin_fun ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin 2 → K) ≃ᵃ[K] (Fin 2 → K) :=
    e_lin.toAffineEquiv.trans (AffineEquiv.vaddConst K p₀)
  refine ⟨e, MvPolynomial.funext fun u ↦ ?_⟩
  have he_eq : e u = p₀ + e_lin_fun u := by
    ext i
    have he_lin : e_lin u = e_lin_fun u := rfl
    change (e_lin u +ᵥ p₀) i = (p₀ + e_lin_fun u) i
    rw [he_lin, vadd_eq_add, add_comm]
  rw [eval_affinePullback, he_eq, hform]
  simp only [map_add, map_mul, eval_C, eval_X, Pi.add_apply]
  have hev_p₀' : a₀ * p₀ 0 + a₁ * p₀ 1 + c = 0 := by
    have := hev_p₀; rw [hform] at this; simpa [map_add, map_mul] using this
  have hlin_u : a₀ * (e_lin_fun u) 0 + a₁ * (e_lin_fun u) 1 = u 1 := by
    calc
      a₀ * (e_lin_fun u) 0 + a₁ * (e_lin_fun u) 1
          = u 0 * (a₀ * v 0 + a₁ * v 1) + u 1 * (a₀ * w 0 + a₁ * w 1) := by
            simp only [e_lin_fun, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]; ring
      _ = u 1 := by rw [hlin_v, hlin_w]; ring
  calc
    a₀ * (p₀ 0 + (e_lin_fun u) 0) + a₁ * (p₀ 1 + (e_lin_fun u) 1) + c
        = (a₀ * p₀ 0 + a₁ * p₀ 1 + c) + (a₀ * (e_lin_fun u) 0 + a₁ * (e_lin_fun u) 1) := by ring
    _ = u 1 := by rw [hev_p₀', hlin_u, zero_add]

/-- **Bézout intersection bound for a line and an irreducible conic**: any line `α` meets the zero
set of an irreducible conic `β₀` in at most `2` distinct points. -/
private lemma card_common_zeros_le_two_of_irreducible_conic {ι K : Type*} [Fintype ι] [Field K]
    [CharZero K] [DecidableEq K] (x : ι → (Fin 2 → K)) (hx : Function.Injective x)
    (α β₀ : MvPolynomial (Fin 2) K) (hα : α.totalDegree = 1)
    (hβ₀ : β₀.totalDegree = 2) (hirr : Irreducible β₀) :
    (Finset.univ.filter fun i : ι ↦ eval (x i) α = 0 ∧ eval (x i) β₀ = 0).card ≤ 2 := by
  classical
  obtain ⟨e, he⟩ := exists_affineEquiv_line_x1 α hα
  let βtilde : MvPolynomial (Fin 2) K := affinePullback e β₀
  have hirr_tilde : Irreducible βtilde :=
    (MulEquiv.irreducible_iff (affinePullback e).toMulEquiv).mpr hirr
  have hdeg_tilde : βtilde.totalDegree = 2 := by simpa [βtilde] using hβ₀
  let g : MvPolynomial (Fin 1) K := coordSubst (1 : Fin 2) 0 βtilde
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hdvd : (X (1 : Fin 2) - C (0 : K)) ∣ βtilde :=
      (coordSubst_eq_zero_iff_X_sub_C_dvd (1 : Fin 2) 0 βtilde).mp hg0
    rw [C_0, sub_zero] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    rcases hirr_tilde.isUnit_or_isUnit hq with huX | huq
    · obtain ⟨u, hu⟩ := huX
      have h1 : u.val * u.inv = 1 := u.val_inv
      rw [hu] at h1
      have hd := congrArg totalDegree h1
      have hinv_ne : u.inv ≠ 0 := Units.ne_zero u⁻¹
      rw [totalDegree_mul_of_isDomain (by simp) hinv_ne, totalDegree_X, totalDegree_one] at hd
      omega
    · obtain ⟨u, hu⟩ := huq
      have h1 : u.val * u.inv = 1 := u.val_inv
      rw [hu] at h1
      have hd := congrArg totalDegree h1
      have hq_ne : q ≠ 0 := by rw [← hu]; exact Units.ne_zero u
      have hinv_ne : u.inv ≠ 0 := Units.ne_zero u⁻¹
      rw [totalDegree_mul_of_isDomain hq_ne hinv_ne, totalDegree_one] at hd
      have hq0 : q.totalDegree = 0 := by omega
      rw [hq, totalDegree_mul_of_isDomain (by simp) hq_ne, totalDegree_X, hq0] at hdeg_tilde
      omega
  have hg_deg : g.totalDegree ≤ 2 := by
    have hmem : βtilde ∈ restrictTotalDegree (Fin 2) K 2 :=
      (mem_restrictTotalDegree _ _ _).mpr hdeg_tilde.le
    have hg_mem : g ∈ restrictTotalDegree (Fin 1) K 2 := by
      dsimp only [g]
      rw [coordSubst_def]
      refine aeval_mem_restrictTotalDegree (fun r ↦ ?_) hmem
      refine Fin.succAboveCases (1 : Fin 2) ?_ (fun _ ↦ ?_) r
      · simp
      · simp [totalDegree_X]
    exact (mem_restrictTotalDegree _ _ _).mp hg_mem
  let ι₀ := {i : ι // eval (x i) α = 0 ∧ eval (x i) β₀ = 0}
  let u : ι₀ → (Fin 2 → K) := fun i ↦ e.symm (x i.1)
  have hu_inj : Function.Injective u :=
    e.symm.injective.comp (hx.comp Subtype.val_injective)
  have hu1 (i : ι₀) : u i 1 = 0 := by
    have h1 := eval_affinePullback e (e.symm (x i.1)) α
    rw [he, eval_X, e.apply_symm_apply, i.2.1] at h1
    exact h1
  have hu0_inj : Function.Injective (fun i : ι₀ ↦ u i 0) := fun i j hij ↦ by
    apply hu_inj
    ext r; fin_cases r
    · exact hij
    · exact (hu1 i).trans (hu1 j).symm
  by_contra hgt
  have hge3 : 3 ≤ Fintype.card ι₀ := by
    rw [Fintype.card_subtype]
    omega
  have hg_ord (i : ι₀) : ((1 : ℕ) : ℕ∞) ≤ g.orderAt (fun _ ↦ u i 0) := by
    rw [Nat.cast_one, Order.one_le_iff_pos, orderAt_pos_iff]
    dsimp only [g]
    rw [eval_coordSubst]
    have hpt : Fin.insertNth (1 : Fin 2) (0 : K) (fun _ : Fin 1 ↦ u i 0) = u i := by
      ext r
      refine Fin.succAboveCases (1 : Fin 2) ?_ (fun v ↦ ?_) r
      · simp [hu1 i]
      · fin_cases v
        rfl
    rw [hpt]
    dsimp only [u, βtilde]
    rw [eval_affinePullback, e.apply_symm_apply, i.2.2]
  have hsum_gt : g.totalDegree < ∑ _ : ι₀, (1 : ℕ) := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    omega
  exact hg_ne (eq_zero_of_orderAt_finOne_sum_gt (fun i : ι₀ ↦ u i 0) hu0_inj
    (fun _ ↦ 1) g hg_ord hsum_gt)

private lemma satisfiesLineCond_two_of_card_le_two {s n : ℕ} {K : Type*} [Field K]
    [DecidableEq K] (m : Fin s → ℕ) (hm : Antitone m)
    (hm12 : schemeMult m 0 + schemeMult m 1 ≤ n + 1) (x : Fin s → (Fin 2 → K))
    (hcard : ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 →
      (Finset.univ.filter fun i : Fin s ↦ eval (x i) α = 0).card ≤ 2) :
    SatisfiesLineCond 2 n m x := by
  rw [satisfiesLineCond_two_iff]
  intro α hα
  let S := Finset.univ.filter fun i : Fin s ↦ eval (x i) α = 0
  have hS_card : S.card ≤ 2 := hcard α hα
  have hcnt_eq : curveCount m x α = ∑ i ∈ S, m i := by
    rw [curveCount_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  rw [hcnt_eq]
  rcases hSc : S.card with _ | _ | _ | k
  · obtain hS := Finset.card_eq_zero.mp hSc; rw [hS]; simp
  · obtain ⟨i₀, hS⟩ := Finset.card_eq_one.mp hSc
    rw [hS, Finset.sum_singleton]
    have hs0 : 0 < s := Fin.pos i₀
    have hle0 : m i₀ ≤ m ⟨0, hs0⟩ := hm (Nat.zero_le i₀.1)
    rw [schemeMult_lt _ hs0] at hm12
    omega
  · obtain ⟨i₁, i₂, hne12, hS⟩ := Finset.card_eq_two.mp hSc
    rw [hS, Finset.sum_pair hne12]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne12) with hlt | hgt
    · have hs0 : 0 < s := by omega
      have hs1 : 1 < s := by omega
      have h1 : m i₁ ≤ m ⟨0, hs0⟩ := hm (Nat.zero_le i₁.1)
      have h2 : m i₂ ≤ m ⟨1, hs1⟩ := hm (Fin.mk_le_mk.mpr (by omega))
      rw [schemeMult_lt _ hs0, schemeMult_lt _ hs1] at hm12
      omega
    · have hs0 : 0 < s := by omega
      have hs1 : 1 < s := by omega
      have h1 : m i₂ ≤ m ⟨0, hs0⟩ := hm (Nat.zero_le i₂.1)
      have h2 : m i₁ ≤ m ⟨1, hs1⟩ := hm (Fin.mk_le_mk.mpr (by omega))
      rw [schemeMult_lt _ hs0, schemeMult_lt _ hs1] at hm12
      omega
  · omega

/-- **Corollary 1.20**: suppose a bivariate scheme
$\mathcal{N} = \{n_1, \ldots, n_s; n\}^2$ with non-increasing multiplicities satisfies
$\sum_{i=1}^s n_i \le 2n + 1$. Then $\mathcal{N}$ is regular if and only if
$n_1 + n_2 \le n + 1$. -/
theorem isRegular_iff_add_le_of_sum_le_two_mul_add_one {s n : ℕ} {K : Type*} [Field K]
    [CharZero K] (m : Fin s → ℕ) (hm : Antitone m) (hsum : ∑ i, m i ≤ 2 * n + 1) :
    IsRegular K n m ↔ schemeMult m 0 + schemeMult m 1 ≤ n + 1 := by
  classical
  refine ⟨fun hreg ↦ (regular_scheme_bounds m hreg).1, fun hm12 ↦ ?_⟩
  let x : Fin s → (Fin 2 → K) := fun i ↦ ![(i.1 : K), ((i.1 : K)) ^ 2]
  have hx : Function.Injective x := fun i j hij ↦ by
    have h0 := congrFun hij 0
    simp only [x, Matrix.cons_val_zero] at h0
    exact Fin.ext (Nat.cast_injective h0)
  have hno3 : ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 →
      (Finset.univ.filter fun i : Fin s ↦ eval (x i) α = 0).card ≤ 2 := by
    intro α hα
    obtain ⟨hform, hne⟩ := bivariate_linear_decomp' α hα
    let a₀ : K := α.coeff (Finsupp.single 0 1)
    let a₁ : K := α.coeff (Finsupp.single 1 1)
    let c : K := α.coeff 0
    change α = C a₀ * X 0 + C a₁ * X 1 + C c at hform
    change a₀ ≠ 0 ∨ a₁ ≠ 0 at hne
    let P : Polynomial K :=
      Polynomial.C a₁ * Polynomial.X ^ 2 + Polynomial.C a₀ * Polynomial.X + Polynomial.C c
    have hP_ne : P ≠ 0 := by
      intro hP0
      have hc0 : P.coeff 0 = 0 := by rw [hP0, Polynomial.coeff_zero]
      have hc1 : P.coeff 1 = 0 := by rw [hP0, Polynomial.coeff_zero]
      have hc2 : P.coeff 2 = 0 := by rw [hP0, Polynomial.coeff_zero]
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc0 hc1 hc2
      norm_num at hc0 hc1 hc2
      rcases hne with h0 | h1
      · exact h0 hc1
      · exact h1 hc2
    have hP_deg : P.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    let S := Finset.univ.filter fun i : Fin s ↦ eval (x i) α = 0
    have hsub : S.image (fun i : Fin s ↦ (i.1 : K)) ⊆ P.roots.toFinset := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      have hev := (Finset.mem_filter.mp hi).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      rw [hform] at hev
      simp only [map_add, map_mul, eval_C, eval_X, x, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hev
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      calc
        a₁ * (i.1 : K) ^ 2 + a₀ * (i.1 : K) + c = a₀ * (i.1 : K) + a₁ * (i.1 : K) ^ 2 + c := by
          ring
        _ = 0 := hev
    have hinj_on : Set.InjOn (fun i : Fin s ↦ (i.1 : K)) (S : Set (Fin s)) := fun i _ j _ h ↦
      Fin.ext (Nat.cast_injective h)
    calc
      S.card = (S.image (fun i : Fin s ↦ (i.1 : K))).card :=
        (Finset.card_image_of_injOn hinj_on).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 2 := hP_deg
  have hline : SatisfiesLineCond 2 n m x :=
    satisfiesLineCond_two_of_card_le_two m hm hm12 x hno3
  have hsol : IsNSolvable 2 n m x :=
    isNSolvable_two_of_satisfiesLineCond_of_sum_le m x hx hsum hline
  exact ⟨x, hx, (isNIndependent_iff_isNSolvable m x).mpr hsol⟩

private lemma four_le_card_pos_of_antitone_sum_eq_two_mul_add_one {s n : ℕ} (hn : 2 ≤ n)
    (m : Fin s → ℕ) (hm : Antitone m) (hm12 : schemeMult m 0 + schemeMult m 1 ≤ n + 1)
    (hsum : ∑ i, m i = 2 * n + 1) :
    4 ≤ (Finset.univ.filter fun i : Fin s ↦ 0 < m i).card := by
  by_contra hlt4
  have hle3 : (Finset.univ.filter fun i : Fin s ↦ 0 < m i).card ≤ 3 := by omega
  have hm_zero : ∀ i : Fin s, 3 ≤ i.1 → m i = 0 := by
    intro i hi3
    by_contra hpos
    have hs4 : 4 ≤ s := by have := i.2; omega
    have hsub : Finset.univ.filter (fun j : Fin s ↦ j.1 ≤ 3) ⊆
        Finset.univ.filter (fun j : Fin s ↦ 0 < m j) := by
      intro j hj
      have hj3 : j.1 ≤ 3 := (Finset.mem_filter.mp hj).2
      have hge : m i ≤ m j := hm (Fin.mk_le_mk.mpr (by omega))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    have hcard4 : (Finset.univ.filter fun j : Fin s ↦ j.1 ≤ 3).card = 4 := by
      have hbij : (Finset.univ.filter fun j : Fin s ↦ j.1 ≤ 3).card = (Finset.range 4).card := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro r hr; have hr4 := Finset.mem_range.mp hr
          exact ⟨⟨r, Nat.lt_of_lt_of_le hr4 hs4⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hr4⟩, rfl⟩
      simpa using hbij
    have := Finset.card_le_card hsub
    omega
  have hs3 : 3 ≤ s := by
    by_contra hlt
    have hsum2 : ∑ i : Fin s, m i ≤ schemeMult m 0 + schemeMult m 1 := by
      rcases s with _ | _ | _ | k
      · simp
      · rw [Fin.sum_univ_one, schemeMult_lt _ (by omega : 0 < 1)]
        exact Nat.le_add_right _ _
      · rw [Fin.sum_univ_two, schemeMult_lt _ (by omega : 0 < 2),
          schemeMult_lt _ (by omega : 1 < 2)]
        rfl
      · omega
    omega
  have hsum3 : ∑ i : Fin s, m i = m ⟨0, by omega⟩ + m ⟨1, by omega⟩ + m ⟨2, by omega⟩ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s ↦ i.1 < 3)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ ¬ i.1 < 3), m i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hm_zero i (by have := (Finset.mem_filter.mp hi).2; omega)
    rw [hzero, add_zero]
    have hcard3 : (Finset.univ.filter fun i : Fin s ↦ i.1 < 3).card = 3 := by
      have hbij : (Finset.univ.filter fun i : Fin s ↦ i.1 < 3).card = (Finset.range 3).card := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro r hr; have hr3 := Finset.mem_range.mp hr
          exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr3⟩, rfl⟩
      simpa using hbij
    have heq : Finset.univ.filter (fun i : Fin s ↦ i.1 < 3) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> simp
      · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
          Finset.card_singleton, hcard3]
    rw [heq, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  have hm2_le : m ⟨2, by omega⟩ ≤ m ⟨1, by omega⟩ := hm (Fin.mk_le_mk.mpr (by omega))
  have hm1_le : m ⟨1, by omega⟩ ≤ m ⟨0, by omega⟩ := hm (Fin.mk_le_mk.mpr (by omega))
  rw [schemeMult_lt _ (by omega : 0 < s), schemeMult_lt _ (by omega : 1 < s)] at hm12
  omega

/-- **Remark after Proposition 1.21 (`2n+2_journal.2.tex:430`)**: for $n \ge 2$, a non-increasing
multiplicity sequence with $n_1 + n_2 \le n + 1$ and $\sum_{i=1}^s n_i = 2n + 1$ cannot have
$s \le 3$; hence $s \ge 4$. -/
theorem four_le_of_antitone_sum_eq_two_mul_add_one {s n : ℕ} (hn : 2 ≤ n) (m : Fin s → ℕ)
    (hm : Antitone m) (hm12 : schemeMult m 0 + schemeMult m 1 ≤ n + 1)
    (hsum : ∑ i, m i = 2 * n + 1) : 4 ≤ s :=
  (four_le_card_pos_of_antitone_sum_eq_two_mul_add_one hn m hm hm12 hsum).trans
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin s))

/-- **Proposition 1.21**: let $\mathcal{N} = \{n_1, \ldots, n_s; n\}$ be a
bivariate scheme with non-increasing multiplicities such that $n_1 + n_2 \le n + 1$ and
$n_1 + \cdots + n_s = 2n + 1$. If $\mathcal{X} \subset \beta^0$ lies on an irreducible conic
$\beta^0$, then every $p \in \Pi_n^2$ vanishing on $(\mathcal{N}, \mathcal{X})$ factors as
$p = \beta^0 q$ where $q \in \Pi_{n-2}^2$ vanishes on $(\mathcal{N} - 2, \mathcal{X})$. -/
theorem vanish_eq_mul_of_irreducible_conic {s n : ℕ} {K : Type*} [Field K]
    [CharZero K] (m : Fin s → ℕ) (hm : Antitone m)
    (hm12 : schemeMult m 0 + schemeMult m 1 ≤ n + 1) (hsum : ∑ i, m i = 2 * n + 1)
    (x : Fin s → (Fin 2 → K)) (hx : Function.Injective x)
    (β₀ : MvPolynomial (Fin 2) K) (hβ₀ : β₀.totalDegree = 2) (hirr : Irreducible β₀)
    (hon : ∀ i, eval (x i) β₀ = 0) {p : MvPolynomial (Fin 2) K}
    (hp_deg : p ∈ restrictTotalDegree (Fin 2) K n)
    (hp_van : ∀ i (α : Fin 2 →₀ ℕ), α.degree < m i → eval (x i) (multiPDeriv α p) = 0) :
    ∃ q ∈ restrictTotalDegree (Fin 2) K (n - 2), p = β₀ * q ∧
      ∀ i (α : Fin 2 →₀ ℕ), α.degree < m i - 1 → eval (x i) (multiPDeriv α q) = 0 := by
  classical
  by_cases hn : 2 ≤ n
  · have hβ₀_ne : β₀ ≠ 0 := hirr.ne_zero
    let m₀ : Fin s → ℕ := fun i ↦ m i - 1
    have hfour_pos : 4 ≤ (Finset.univ.filter fun i : Fin s ↦ 0 < m i).card :=
      four_le_card_pos_of_antitone_sum_eq_two_mul_add_one hn m hm hm12 hsum
    have hs4 : 4 ≤ s := four_le_of_antitone_sum_eq_two_mul_add_one hn m hm hm12 hsum
    have hm1_pos : 1 ≤ m ⟨1, by omega⟩ := by
      by_contra h0
      have hsub : (Finset.univ.filter fun j : Fin s ↦ 0 < m j) ⊆ {⟨0, by omega⟩} := by
        intro j hj
        have hj_pos := (Finset.mem_filter.mp hj).2
        have hj0 : j.1 = 0 := by
          by_contra hne0
          have hle_j : (⟨1, by omega⟩ : Fin s) ≤ j := Fin.mk_le_mk.mpr (by omega)
          have hmj0 := hm hle_j
          omega
        exact Finset.mem_singleton.mpr (Fin.ext hj0)
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hcard_le
      omega
    have hm0_pos : 1 ≤ m ⟨0, by omega⟩ := hm1_pos.trans (hm (Fin.mk_le_mk.mpr (by omega)))
    have hsum0 : ∑ i, m₀ i ≤ 2 * (n - 2) + 1 := by
      have hsub : ∑ i, m₀ i + (Finset.univ.filter fun i : Fin s ↦ 0 < m i).card = ∑ i, m i := by
        rw [Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [m₀]
        split_ifs <;> omega
      omega
    have hline_card : ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 →
        (Finset.univ.filter fun i : Fin s ↦ eval (x i) α = 0).card ≤ 2 := by
      intro α hα
      have hcard := card_common_zeros_le_two_of_irreducible_conic x hx α β₀ hα hβ₀ hirr
      have hsub : (Finset.univ.filter fun i : Fin s ↦ eval (x i) α = 0) ⊆
          Finset.univ.filter fun i : Fin s ↦ eval (x i) α = 0 ∧ eval (x i) β₀ = 0 := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, hon i⟩
      exact (Finset.card_le_card hsub).trans hcard
    have hline_n : SatisfiesLineCond 2 n m x :=
      satisfiesLineCond_two_of_card_le_two m hm hm12 x hline_card
    have hm0_anti : Antitone m₀ := fun _ _ hij ↦ Nat.sub_le_sub_right (hm hij) 1
    have hm0_12 : schemeMult m₀ 0 + schemeMult m₀ 1 ≤ (n - 2) + 1 := by
      rw [schemeMult_lt _ (by omega : 0 < s), schemeMult_lt _ (by omega : 1 < s)] at hm12 ⊢
      dsimp only [m₀]
      omega
    have hline_n2 : SatisfiesLineCond 2 (n - 2) m₀ x :=
      satisfiesLineCond_two_of_card_le_two m₀ hm0_anti hm0_12 x hline_card
    have hsol_n : IsNSolvable 2 n m x :=
      isNSolvable_two_of_satisfiesLineCond_of_sum_le m x hx hsum.le hline_n
    have hsol_n2 : IsNSolvable 2 (n - 2) m₀ x :=
      isNSolvable_two_of_satisfiesLineCond_of_sum_le m₀ x hx hsum0 hline_n2
    let V := LinearMap.ker (hermiteEvalMap 2 n m x)
    let W₀ := LinearMap.ker (hermiteEvalMap 2 (n - 2) m₀ x)
    have hdim_V : Module.finrank K V = (n + 2).choose 2 - schemeCard 2 m :=
      finrank_ker_hermiteEvalMap m x hsol_n
    have hdim_W₀ : Module.finrank K W₀ = (n - 2 + 2).choose 2 - schemeCard 2 m₀ :=
      finrank_ker_hermiteEvalMap m₀ x hsol_n2
    have hdelta_eq : curveDelta x β₀ = fun _ ↦ 1 :=
      funext fun i ↦ curveDelta_eq_one_iff.mpr (hon i)
    have hcnt_eq : curveCount m x β₀ = 2 * n + 1 := by
      rw [curveCount_def]
      have hsum' : (∑ i : Fin s, if eval (x i) β₀ = 0 then m i else 0) = ∑ i : Fin s, m i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [hon i]
      rw [hsum', hsum]
    have hcard_rel : schemeCard 2 m₀ + (2 * n + 1) = schemeCard 2 m := by
      have h1 := schemeCard_sub_curveDelta_add m x β₀
      rw [hdelta_eq, hcnt_eq] at h1
      exact h1
    have hchoose_rel : (n - 2 + 2).choose 2 + (2 * n + 1) = (n + 2).choose 2 := by
      have hn_sub : n - 2 + 2 = n := by omega
      rw [hn_sub]
      have h1 : (n + 2).choose 2 = tri (n + 1) := (tri_eq_choose n).symm
      have h2 : n.choose 2 = tri (n - 1) := by
        have := (tri_eq_choose (n - 2)).symm
        rwa [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at this
      have htri_n1 : tri (n + 1) = tri n + (n + 1) := tri_succ n
      have htri_n : tri n = tri (n - 1) + n := by
        simpa [show n - 1 + 1 = n by omega] using tri_succ (n - 1)
      rw [h1, h2, htri_n1, htri_n]
      omega
    have hdim_eq : Module.finrank K W₀ = Module.finrank K V := by
      rw [hdim_W₀, hdim_V, ← hchoose_rel, ← hcard_rel]
      exact (Nat.add_sub_add_right _ _ _).symm
    have hmul_mem (q : W₀) :
        (⟨β₀ * q.1.1, by
          rw [mem_restrictTotalDegree]
          have hq_deg := (mem_restrictTotalDegree _ _ _).mp q.1.2
          exact (totalDegree_mul β₀ q.1.1).trans (by rw [hβ₀]; omega)⟩ :
          restrictTotalDegree (Fin 2) K n) ∈ V := by
      rw [LinearMap.mem_ker]
      ext ⟨i, α, hα⟩
      rw [hermiteEvalMap_apply, Pi.zero_apply]
      refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ α hα
      have hβ_ord : (1 : ℕ∞) ≤ β₀.orderAt (x i) :=
        Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr (hon i))
      have hq_ord : (m₀ i : ℕ∞) ≤ q.1.1.orderAt (x i) :=
        forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp fun γ hγ ↦ by
          have := congr_fun (LinearMap.mem_ker.mp q.2) ⟨i, γ, hγ⟩
          simpa [hermiteEvalMap_apply] using this
      have hm_le : (m i : ℕ∞) ≤ 1 + m₀ i := by
        have : m i ≤ 1 + (m i - 1) := by omega
        exact_mod_cast this
      calc
        (m i : ℕ∞) ≤ 1 + m₀ i := hm_le
        _ ≤ β₀.orderAt (x i) + q.1.1.orderAt (x i) := add_le_add hβ_ord hq_ord
        _ = (β₀ * q.1.1).orderAt (x i) := (orderAt_mul β₀ q.1.1 (x i)).symm
    let Φ : W₀ →ₗ[K] V :=
      { toFun := fun q ↦ ⟨⟨β₀ * q.1.1, _⟩, hmul_mem q⟩
        map_add' := fun q₁ q₂ ↦ Subtype.ext (Subtype.ext (mul_add β₀ q₁.1.1 q₂.1.1))
        map_smul' := fun c q ↦ Subtype.ext (Subtype.ext (by simp [smul_eq_C_mul]; ring)) }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      have hmul0 : β₀ * q.1.1 = 0 := congrArg (fun z : V ↦ z.1.1) hq
      exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp hmul0).resolve_left hβ₀_ne))
    have hfin_rng : Module.finrank K (LinearMap.range Φ) = Module.finrank K V := by
      rw [← hdim_eq]
      exact (LinearEquiv.ofInjective Φ hΦ_inj).symm.finrank_eq
    have hrng_top : LinearMap.range Φ = ⊤ := Submodule.eq_top_of_finrank_eq hfin_rng
    have hp_in_V : (⟨p, hp_deg⟩ : restrictTotalDegree (Fin 2) K n) ∈ V := by
      rw [LinearMap.mem_ker]
      ext ⟨i, α, hα⟩
      exact hp_van i α hα
    have hp_mem_rng : (⟨⟨p, hp_deg⟩, hp_in_V⟩ : V) ∈ LinearMap.range Φ := by
      rw [hrng_top]; exact Submodule.mem_top
    obtain ⟨q, hq_eq⟩ := hp_mem_rng
    refine ⟨q.1.1, q.1.2, (congrArg (fun z : V ↦ z.1.1) hq_eq).symm, fun i α hα ↦ ?_⟩
    have := congr_fun (LinearMap.mem_ker.mp q.2) ⟨i, α, hα⟩
    simpa [hermiteEvalMap_apply] using this
  · have hp0 : p = 0 := by
      have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl
      · have hex : ∃ i : Fin s, 0 < m i := by
          by_contra hnone
          push Not at hnone
          have h0 : ∑ i : Fin s, m i = 0 :=
            Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hnone i)
          omega
        obtain ⟨i₀, hi₀⟩ := hex
        have hpC : p = C (p.coeff 0) :=
          totalDegree_eq_zero_iff_eq_C.mp
            (Nat.eq_zero_of_le_zero ((mem_restrictTotalDegree _ _ _).mp hp_deg))
        have hv := hp_van i₀ 0 (by simpa using hi₀)
        simp only [multiPDeriv_zero] at hv
        conv_lhs at hv => rw [hpC]
        rw [eval_C] at hv
        rw [hpC, hv, map_zero]
      · let S := Finset.univ.filter fun i : Fin s ↦ 0 < m i
        have hS_sum : ∑ i ∈ S, m i = 3 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s ↦ 0 < m i)] at hsum
          have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ ¬ 0 < m i), m i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
          dsimp only [S]
          omega
        have hS_ge3 : 3 ≤ S.card := by
          by_contra hlt3
          rcases hSc : S.card with _ | _ | _ | k
          · have hS := Finset.card_eq_zero.mp hSc
            rw [hS, Finset.sum_empty] at hS_sum
            omega
          · obtain ⟨i₀, hS⟩ := Finset.card_eq_one.mp hSc
            rw [hS, Finset.sum_singleton] at hS_sum
            have hs0 : 0 < s := Fin.pos i₀
            have hle0 : m i₀ ≤ m ⟨0, hs0⟩ := hm (Nat.zero_le i₀.1)
            rw [schemeMult_lt _ hs0] at hm12
            omega
          · obtain ⟨i₁, i₂, hne12, hS⟩ := Finset.card_eq_two.mp hSc
            rw [hS, Finset.sum_pair hne12] at hS_sum
            rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne12) with hlt | hgt
            · have hs0 : 0 < s := by omega
              have hs1 : 1 < s := by omega
              have h1 : m i₁ ≤ m ⟨0, hs0⟩ := hm (Nat.zero_le i₁.1)
              have h2 : m i₂ ≤ m ⟨1, hs1⟩ := hm (Fin.mk_le_mk.mpr (by omega))
              rw [schemeMult_lt _ hs0, schemeMult_lt _ hs1] at hm12
              omega
            · have hs0 : 0 < s := by omega
              have hs1 : 1 < s := by omega
              have h1 : m i₂ ≤ m ⟨0, hs0⟩ := hm (Nat.zero_le i₂.1)
              have h2 : m i₁ ≤ m ⟨1, hs1⟩ := hm (Fin.mk_le_mk.mpr (by omega))
              rw [schemeMult_lt _ hs0, schemeMult_lt _ hs1] at hm12
              omega
          · omega
        have hp_le1 : p.totalDegree ≤ 1 := (mem_restrictTotalDegree _ _ _).mp hp_deg
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp_le1 with hp_deg0 | hp_deg1
        · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have hm_pos : 0 < m i₀ := (Finset.mem_filter.mp hi₀).2
          have hpC : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hp_deg0
          have hv := hp_van i₀ 0 (by simpa using hm_pos)
          simp only [multiPDeriv_zero] at hv
          conv_lhs at hv => rw [hpC]
          rw [eval_C] at hv
          rw [hpC, hv, map_zero]
        · exfalso
          have hsub : S ⊆ Finset.univ.filter fun i : Fin s ↦
              eval (x i) p = 0 ∧ eval (x i) β₀ = 0 := by
            intro i hi
            have hm_pos : 0 < m i := (Finset.mem_filter.mp hi).2
            have hv := hp_van i 0 (by simpa using hm_pos)
            simp only [multiPDeriv_zero] at hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hon i⟩
          have hle2 :=
            (Finset.card_le_card hsub).trans
              (card_common_zeros_le_two_of_irreducible_conic x hx p β₀ hp_deg1 hβ₀ hirr)
          omega
    refine ⟨0, Submodule.zero_mem _, by simp [hp0], fun i α _ ↦ by simp⟩

/-- **Remark 1.22 (`\label{rem:conic}`, odd degree)**: when $s = 4$ and $n = 2r - 1$ ($r \ge 1$),
a non-increasing multiplicity sequence with $n_1 + n_2 \le n + 1$ and $\sum_{i=1}^4 n_i = 2n + 1$
is uniquely $(r, r, r, r - 1)$. -/
theorem mult_four_eq_odd_of_sum_eq_two_mul_add_one {r : ℕ} (hr : 1 ≤ r) (m : Fin 4 → ℕ)
    (hm : Antitone m) (hm12 : schemeMult m 0 + schemeMult m 1 ≤ (2 * r - 1) + 1)
    (hsum : ∑ i, m i = 2 * (2 * r - 1) + 1) : m = ![r, r, r, r - 1] := by
  have hm01 : m 0 + m 1 ≤ (2 * r - 1) + 1 := by
    rw [schemeMult_lt m (by decide : 0 < 4), schemeMult_lt m (by decide : 1 < 4)] at hm12
    exact hm12
  rw [Fin.sum_univ_four] at hsum
  have hm1_le : m 1 ≤ m 0 := hm (by decide : (0 : Fin 4) ≤ 1)
  have hm2_le : m 2 ≤ m 1 := hm (by decide : (1 : Fin 4) ≤ 2)
  have hm3_le : m 3 ≤ m 2 := hm (by decide : (2 : Fin 4) ≤ 3)
  ext i
  fin_cases i <;> simp <;> omega

/-- **Remark 1.22 (`\label{rem:conic}`, even degree)**: when $s = 4$ and $n = 2r$, a
non-increasing multiplicity sequence with $n_1 + n_2 \le n + 1$ and $\sum_{i=1}^4 n_i = 2n + 1$
is uniquely $(r + 1, r, r, r)$. -/
theorem mult_four_eq_even_of_sum_eq_two_mul_add_one {r : ℕ} (m : Fin 4 → ℕ)
    (hm : Antitone m) (hm12 : schemeMult m 0 + schemeMult m 1 ≤ 2 * r + 1)
    (hsum : ∑ i, m i = 2 * (2 * r) + 1) : m = ![r + 1, r, r, r] := by
  have hm01 : m 0 + m 1 ≤ 2 * r + 1 := by
    rw [schemeMult_lt m (by decide : 0 < 4), schemeMult_lt m (by decide : 1 < 4)] at hm12
    exact hm12
  rw [Fin.sum_univ_four] at hsum
  have hm1_le : m 1 ≤ m 0 := hm (by decide : (0 : Fin 4) ≤ 1)
  have hm2_le : m 2 ≤ m 1 := hm (by decide : (1 : Fin 4) ≤ 2)
  have hm3_le : m 3 ≤ m 2 := hm (by decide : (2 : Fin 4) ≤ 3)
  ext i
  fin_cases i <;> simp <;> omega

/-- **Remark 1.22 (`\label{rem:conic}`, exactness)**: every $4$-node bivariate scheme with
non-increasing multiplicities satisfying $n_1 + n_2 \le n + 1$ and $\sum_{i=1}^4 n_i = 2n + 1$ is
exact, i.e., its condition count equals $\binom{n + 2}{2}$. -/
theorem schemeCard_four_eq_of_sum_eq_two_mul_add_one {n : ℕ} (m : Fin 4 → ℕ)
    (hm : Antitone m) (hm12 : schemeMult m 0 + schemeMult m 1 ≤ n + 1)
    (hsum : ∑ i, m i = 2 * n + 1) : schemeCard 2 m = (n + 2).choose 2 := by
  have htri (a : ℕ) : 2 * tri a = a * (a + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hm_eq : m = ![r + 1, r, r, r] :=
      mult_four_eq_even_of_sum_eq_two_mul_add_one m hm (by omega) (by omega)
    subst hm_eq
    simp only [schemeCard_def, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, pointParamCount_two,
      ← tri_eq_choose]
    have h1 := htri (r + 1)
    have h2 := htri r
    have h3 := htri (r + r + 1)
    nlinarith
  · have hm_eq : m = ![r + 1, r + 1, r + 1, r] := by
      have h := mult_four_eq_odd_of_sum_eq_two_mul_add_one (r := r + 1) (by omega) m hm
        (by omega) (by omega)
      simpa using h
    subst hm_eq
    simp only [schemeCard_def, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, pointParamCount_two,
      ← tri_eq_choose]
    have h1 := htri (r + 1)
    have h2 := htri r
    have h3 := htri (2 * r + 1 + 1)
    nlinarith

/-- **Remark 1.22 (`\label{rem:conic}`, no-three-collinear form)**: in the $s = 4$ case with
$n_1 + n_2 \le n + 1$ and $\sum_{i=1}^4 n_i = 2n + 1$, the Hermite interpolation problem
$(\mathcal{N}, \mathcal{X})$ is $n$-correct whenever no three of the four nodes are collinear. -/
theorem isNCorrect_four_of_no_three_collinear {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (m : Fin 4 → ℕ) (hm : Antitone m)
    (hm12 : schemeMult m 0 + schemeMult m 1 ≤ n + 1) (hsum : ∑ i, m i = 2 * n + 1)
    (x : Fin 4 → (Fin 2 → K)) (hx : Function.Injective x)
    (hno3 : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 →
        ¬ (eval (x i) α = 0 ∧ eval (x j) α = 0 ∧ eval (x l) α = 0)) :
    IsNCorrect 2 n m x := by
  classical
  have hexact : schemeCard 2 m = (n + 2).choose 2 :=
    schemeCard_four_eq_of_sum_eq_two_mul_add_one m hm hm12 hsum
  have hcard : ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 →
      (Finset.univ.filter fun i : Fin 4 ↦ eval (x i) α = 0).card ≤ 2 := by
    intro α hα
    by_contra hgt
    let S := Finset.univ.filter fun i : Fin 4 ↦ eval (x i) α = 0
    change ¬ S.card ≤ 2 at hgt
    have hge3 : 3 ≤ S.card := by omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hrem : ((S.erase i).erase j).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
      have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      have h2 : ((S.erase i).erase j).card = (S.erase i).card - 1 :=
        Finset.card_erase_of_mem hj'
      omega
    obtain ⟨l, hl⟩ := hrem
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    have hl' : l ∈ S.erase i := (Finset.mem_erase.mp hl).2
    have hli : l ≠ i := (Finset.mem_erase.mp hl').1
    have hlS : l ∈ S := (Finset.mem_erase.mp hl').2
    exact hno3 i j l hij hli.symm hlj.symm α hα
      ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hlS).2⟩
  have hline : SatisfiesLineCond 2 n m x :=
    satisfiesLineCond_two_of_card_le_two m hm hm12 x hcard
  have hsol : IsNSolvable 2 n m x :=
    isNSolvable_two_of_satisfiesLineCond_of_sum_le m x hx hsum.le hline
  exact ((isNCorrect_tfae_of_exact m x hexact).out 1 2).mpr hsol

/-- **Remark 1.22**: in the case $s = 4$ of Proposition `\ref{prop:conic}`,
the scheme $\mathcal{N}$ is exact and $(\mathcal{N}, \mathcal{X})$ is $n$-correct whenever
$\mathcal{X} \subset \beta^0$ lies on an irreducible conic $\beta^0$. -/
theorem isNCorrect_four_of_irreducible_conic {n : ℕ} {K : Type*} [Field K]
    [CharZero K] (m : Fin 4 → ℕ) (hm : Antitone m)
    (hm12 : schemeMult m 0 + schemeMult m 1 ≤ n + 1) (hsum : ∑ i, m i = 2 * n + 1)
    (x : Fin 4 → (Fin 2 → K)) (hx : Function.Injective x)
    (β₀ : MvPolynomial (Fin 2) K) (hβ₀ : β₀.totalDegree = 2) (hirr : Irreducible β₀)
    (hon : ∀ i, eval (x i) β₀ = 0) :
    IsNCorrect 2 n m x := by
  classical
  refine isNCorrect_four_of_no_three_collinear m hm hm12 hsum x hx ?_
  intro i j l hij hil hjl α hα ⟨hi, hj, hl⟩
  have hcard := card_common_zeros_le_two_of_irreducible_conic x hx α β₀ hα hβ₀ hirr
  have hsub : ({i, j, l} : Finset (Fin 4)) ⊆
      Finset.univ.filter fun u : Fin 4 ↦ eval (x u) α = 0 ∧ eval (x u) β₀ = 0 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hon u⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hon u⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hon u⟩
  have h3 : ({i, j, l} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hjl]
    · simp [hij, hil]
  have hle := Finset.card_le_card hsub
  omega

private lemma parabola_totalDegree {K : Type*} [Field K] :
    (X (1 : Fin 2) - X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) K).totalDegree = 2 := by
  apply le_antisymm
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; omega
    · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X])
  · have hmem : Finsupp.single (0 : Fin 2) 2 ∈
        (X (1 : Fin 2) - X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) K).support := by
      rw [mem_support_iff, coeff_sub, coeff_X, X_pow_eq_monomial, coeff_monomial]
      have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 2 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
        simp at this
      simp [hne]
    have hle := le_totalDegree hmem
    simpa [Finsupp.sum_single_index] using hle

private lemma parabola_irreducible {K : Type*} [Field K] [CharZero K] :
    Irreducible (X (1 : Fin 2) - X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) K) := by
  set β₀ : MvPolynomial (Fin 2) K := X 1 - X 0 ^ 2
  have hdeg : β₀.totalDegree = 2 := parabola_totalDegree
  have hβ₀_ne : β₀ ≠ 0 := fun h ↦ by rw [h, totalDegree_zero] at hdeg; omega
  have hnot_unit : ¬ IsUnit β₀ := by
    rintro ⟨u, hu⟩
    have h1 : u.val * u.inv = 1 := u.val_inv
    rw [hu] at h1
    have hinv_ne : u.inv ≠ 0 := Units.ne_zero u⁻¹
    have hd := congrArg totalDegree h1
    rw [totalDegree_mul_of_isDomain hβ₀_ne hinv_ne, hdeg, totalDegree_one] at hd
    omega
  refine ⟨hnot_unit, fun p q hpq ↦ ?_⟩
  have hp_ne : p ≠ 0 := fun hp0 ↦ hβ₀_ne (by simp [hpq, hp0])
  have hq_ne : q ≠ 0 := fun hq0 ↦ hβ₀_ne (by simp [hpq, hq0])
  have hsum_deg : p.totalDegree + q.totalDegree = 2 := by
    rw [← totalDegree_mul_of_isDomain hp_ne hq_ne, ← hpq, hdeg]
  by_cases hp0 : p.totalDegree = 0
  · left
    have hpC : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hp0
    have hc_ne : p.coeff 0 ≠ 0 := fun hc0 ↦ hp_ne (by rw [hpC, hc0, map_zero])
    rw [hpC]
    exact (isUnit_iff_ne_zero.mpr hc_ne).map C
  · by_cases hq0 : q.totalDegree = 0
    · right
      have hqC : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hq0
      have hc_ne : q.coeff 0 ≠ 0 := fun hc0 ↦ hq_ne (by rw [hqC, hc0, map_zero])
      rw [hqC]
      exact (isUnit_iff_ne_zero.mpr hc_ne).map C
    · exfalso
      have hp1 : p.totalDegree = 1 := by omega
      have hq1 : q.totalDegree = 1 := by omega
      have hcontra : ∀ (r s : MvPolynomial (Fin 2) K),
          β₀ = r * s → r.totalDegree = 1 → s.totalDegree = 1 →
          r.coeff (Finsupp.single 1 1) = 0 → False := by
        intro r s hrs hr1 hs1 hr_y
        obtain ⟨hr_form, hr_ne⟩ := bivariate_linear_decomp' r hr1
        obtain ⟨hs_form, _⟩ := bivariate_linear_decomp' s hs1
        set a₀ : K := r.coeff (Finsupp.single 0 1)
        set c : K := r.coeff 0
        set b₀ : K := s.coeff (Finsupp.single 0 1)
        set b₁ : K := s.coeff (Finsupp.single 1 1)
        set d : K := s.coeff 0
        have ha₀ : a₀ ≠ 0 := hr_ne.resolve_right (not_not.mpr hr_y)
        have hev (u v : K) : v - u ^ 2 = (a₀ * u + c) * (b₀ * u + b₁ * v + d) := by
          have h := congrArg (eval ![u, v]) hrs
          rw [hr_form, hs_form, hr_y] at h
          simpa [β₀, a₀, c, b₀, b₁, d] using h
        have h00 := hev 0 0
        have h01 := hev 0 1
        have h10 := hev 1 0
        have h11 := hev 1 1
        have hcb₁ : c * b₁ = 1 := by linear_combination h00 - h01
        have hab₁ : a₀ * b₁ = 0 := by linear_combination h10 - h11 - hcb₁
        have hb₁_ne : b₁ ≠ 0 := fun hb₁ ↦ by rw [hb₁, mul_zero] at hcb₁; exact zero_ne_one hcb₁
        exact ha₀ ((mul_eq_zero.mp hab₁).resolve_right hb₁_ne)
      obtain ⟨hp_form, _⟩ := bivariate_linear_decomp' p hp1
      obtain ⟨hq_form, _⟩ := bivariate_linear_decomp' q hq1
      set a₁ : K := p.coeff (Finsupp.single 1 1)
      set c : K := p.coeff 0
      set b₁ : K := q.coeff (Finsupp.single 1 1)
      set d : K := q.coeff 0
      have hev (v : K) : v = (a₁ * v + c) * (b₁ * v + d) := by
        have h := congrArg (eval ![0, v]) hpq
        rw [hp_form, hq_form] at h
        simpa [β₀, a₁, c, b₁, d] using h
      have h0 := hev 0
      have h1 := hev 1
      have h2 := hev 2
      have h2ab : (2 : K) * (a₁ * b₁) = 0 := by linear_combination 2 * h1 - h2 - h0
      have hab : a₁ * b₁ = 0 := (mul_eq_zero.mp h2ab).resolve_left two_ne_zero
      rcases mul_eq_zero.mp hab with ha₁ | hb₁
      · exact hcontra p q hpq hp1 hq1 ha₁
      · exact hcontra q p (hpq.trans (mul_comm p q)) hq1 hp1 hb₁

/-- Positive non-vacuity witness for Proposition 1.21 with $s = 5$, $n = 3$,
multiplicities $(2, 2, 1, 1, 1)$, and five distinct nodes on the irreducible parabola
$\beta^0 = X_1 - X_0^2$. -/
theorem witness_prop_conic_five (K : Type*) [Field K] [CharZero K] :
    ∃ (m : Fin 5 → ℕ) (x : Fin 5 → (Fin 2 → K)) (β₀ : MvPolynomial (Fin 2) K),
      m = ![2, 2, 1, 1, 1] ∧ β₀ = X 1 - X 0 ^ 2 ∧
      Antitone m ∧ schemeMult m 0 + schemeMult m 1 ≤ 3 + 1 ∧
      ∑ i, m i = 2 * 3 + 1 ∧ Function.Injective x ∧ β₀.totalDegree = 2 ∧
      Irreducible β₀ ∧ (∀ i, eval (x i) β₀ = 0) := by
  let m : Fin 5 → ℕ := ![2, 2, 1, 1, 1]
  let x : Fin 5 → (Fin 2 → K) := fun i ↦ ![(i.1 : K), ((i.1 : K)) ^ 2]
  let β₀ : MvPolynomial (Fin 2) K := X 1 - X 0 ^ 2
  refine ⟨m, x, β₀, rfl, rfl, ?_, ?_, ?_, ?_, parabola_totalDegree, parabola_irreducible, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [m]
  · rw [schemeMult_lt m (by decide : 0 < 5), schemeMult_lt m (by decide : 1 < 5)]
    decide
  · decide
  · intro i j hij
    have h0 := congrFun hij 0
    simp only [x, Matrix.cons_val_zero] at h0
    exact Fin.ext (Nat.cast_injective h0)
  · intro i
    simp [β₀, x]

/-- Positive non-vacuity witness for Remark 1.22 with $s = 4$, $n = 2$,
multiplicities $(2, 1, 1, 1)$, and four distinct nodes on the irreducible parabola
$\beta^0 = X_1 - X_0^2$, certifying $2$-correctness. -/
theorem witness_rem_conic_four (K : Type*) [Field K] [CharZero K] :
    ∃ (m : Fin 4 → ℕ) (x : Fin 4 → (Fin 2 → K)) (β₀ : MvPolynomial (Fin 2) K),
      m = ![2, 1, 1, 1] ∧ β₀ = X 1 - X 0 ^ 2 ∧
      Antitone m ∧ schemeMult m 0 + schemeMult m 1 ≤ 2 + 1 ∧
      ∑ i, m i = 2 * 2 + 1 ∧ Function.Injective x ∧ β₀.totalDegree = 2 ∧
      Irreducible β₀ ∧ (∀ i, eval (x i) β₀ = 0) ∧ IsNCorrect 2 2 m x := by
  let m : Fin 4 → ℕ := ![2, 1, 1, 1]
  let x : Fin 4 → (Fin 2 → K) := fun i ↦ ![(i.1 : K), ((i.1 : K)) ^ 2]
  let β₀ : MvPolynomial (Fin 2) K := X 1 - X 0 ^ 2
  have hm : Antitone m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [m]
  have hm12 : schemeMult m 0 + schemeMult m 1 ≤ 2 + 1 := by
    rw [schemeMult_lt m (by decide : 0 < 4), schemeMult_lt m (by decide : 1 < 4)]
    decide
  have hsum : ∑ i, m i = 2 * 2 + 1 := by decide
  have hx : Function.Injective x := fun i j hij ↦ by
    have h0 := congrFun hij 0
    simp only [x, Matrix.cons_val_zero] at h0
    exact Fin.ext (Nat.cast_injective h0)
  have hdeg : β₀.totalDegree = 2 := parabola_totalDegree
  have hirr : Irreducible β₀ := parabola_irreducible
  have hon : ∀ i, eval (x i) β₀ = 0 := fun i ↦ by simp [β₀, x]
  exact ⟨m, x, β₀, rfl, rfl, hm, hm12, hsum, hx, hdeg, hirr, hon,
    isNCorrect_four_of_irreducible_conic m hm hm12 hsum x hx β₀ hdeg hirr hon⟩

end ConicResults

end Papers.arxiv_2509_14359
