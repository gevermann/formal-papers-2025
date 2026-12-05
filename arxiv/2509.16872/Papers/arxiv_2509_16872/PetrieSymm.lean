module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.Combinatorics.Young.Abacus

import PaperLib.Combinatorics.SymmetricFunction.SkewJacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Petrie Symmetric Functions, Truncation Homomorphism, and Grinberg's Schur Expansion

Develops Petrie symmetric functions $G(k, n)$ over any commutative semiring/ring `R`, Grinberg's
truncation homomorphism $\alpha_k$, the stable skew Jacobi–Trudi identity and its Petrie-determinant
evaluation, Grinberg's Schur expansion (`§1.1 L202–207`), plethysm $f \mapsto f \circ p_k$, its
$\omega$-commutation, and the generating-series factorization $G(k; t) = H(t) E_k(-t^k)$.

## Main declarations

- `stablePetrieSymmetric`, `petrieSymmetric`,
  `stablePetrieSymmetric_one`, `stablePetrieSymmetric_two`,
  `stablePetrieSymmetric_of_gt`: Petrie symmetric functions and boundary values.
- `petrieTruncAlgHom`, `of_stableSkewSchur_eq_det_stableHsymmInt`,
  `petrieTruncAlgHom_of_stableSkewSchur`: $\alpha_k$ and skew Jacobi–Trudi.
- `petrieSymmetric_mul_stableSchur`, `seriesPetrie`,
  `seriesPetrie_mul_schur`: Grinberg's Schur expansion ($1 \le k$).
- `not_forall_petrieSymmetric_zero_mul_stableSchur`,
  `petrieSymmetric_zero_mul_one_ne_det`,
  `one_mul_stableSchur_one_ne_petrieDet_zero`,
  `det_petrie_zero_bot_zero_ne_one`: counterexamples at $k = 0$.
- `plethysmPsum`, `omega_plethysmPsum_of_stableEsymm`,
  `omega_plethysmPsum_of_stableHsymm`, `seriesPlethysticE`,
  `seriesPlethysticNegE`,
  `seriesPetrie_eq_seriesH_mul_seriesPlethysticNegE`,
  `seriesNegE_mul_seriesPetrie`,
  `petrieSymmetric_eq_sum_range_stableHsymm_mul_plethysmPsum`: plethysm and series.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`).
- `sec:intro` (`§1.1`): `stablePetrieSymmetric`, `petrieSymmetric`, `stablePetrieSymmetric_two`,
  `stablePetrieSymmetric_of_gt`.
- `sec:Symbols` (`§2.3`): `plethysmPsum`, `seriesPlethysticE`, `seriesPlethysticNegE`,
  `seriesPetrie_eq_seriesH_mul_seriesPlethysticNegE`.
- `sec:intro` (`§1.1 L202–207`), `prop:petk`: `petrieTruncAlgHom`,
  `petrieTruncAlgHom_of_stableSkewSchur`, `petrieSymmetric_mul_stableSchur`,
  `seriesPetrie_mul_schur`.
- `sec:Plethysm` (`§7`), `thm:plethysticPieri`: `omega_plethysmPsum_of_stableEsymm`,
  `omega_plethysmPsum_of_stableHsymm`, `seriesNegE_mul_seriesPetrie`,
  `petrieSymmetric_eq_sum_range_stableHsymm_mul_plethysmPsum`.

## Formalization notes

- `sec:intro` (`§1.1`, `L202--216`): Grinberg's expansion and trailing-zero invariance require
  $1 \le k$. Under $\lambda_i = 0$ ($i > \ell(\lambda)$), $G(0, 0) = 0$ while
  $\det(\mathrm{Pet}_0(\emptyset, \emptyset)) = 1$; even under $G(0, 0) = 1$, $m = 0, \mu = (1)$
  gives $s_{(1)} \ne 0 = \det(\mathrm{Pet}_0((1), (1))) s_{(1)}$
  (`not_forall_petrieSymmetric_zero_mul_stableSchur`). Likewise $\alpha_k$ needs $1 \le k$ so
  $\alpha_k(1) = \alpha_k(h_0) = 1$, and padding $\emptyset/\emptyset$ at $k = 0$ flips $\det$
  from $1$ to $0$ (`det_petrie_zero_bot_zero_ne_one`).
-/

public section

namespace Papers.arxiv_2509_16872

open Finset MvPolynomial TauCeti
open TauCeti.SymmetricFunction (specialization omega hallInner seriesH seriesNegE)
open YoungDiagram (ofPartition)

/-! ### 1. Petrie Symmetric Functions and Interpolation Identities -/

section PetrieDefinition

/-- A partition of `n` has largest part `< k` (for `1 ≤ k`) iff every part is `< k`. -/
theorem rowLen_zero_lt_iff_forall_parts_lt {k n : ℕ} (hk : 1 ≤ k) (lam : n.Partition) :
    (ofPartition lam).rowLen 0 < k ↔ ∀ p ∈ lam.parts, p < k := by
  rw [YoungDiagram.rowLen_ofPartition]
  cases h : lam.parts.sort (· ≥ ·) with
  | nil =>
    rw [List.getD_nil, show lam.parts = 0 from by rw [← Multiset.sort_eq lam.parts (· ≥ ·), h]; rfl]
    exact iff_of_true hk fun _ hp ↦ absurd hp (Multiset.notMem_zero _)
  | cons a t =>
    simp only [List.getD_cons_zero]
    have hpair : (a :: t).Pairwise (· ≥ ·) := h ▸ Multiset.pairwise_sort lam.parts (· ≥ ·)
    have hmem (x : ℕ) : x ∈ a :: t ↔ x ∈ lam.parts := by rw [← h, Multiset.mem_sort]
    refine ⟨fun ha p hp ↦ ?_, fun hall ↦ hall a ((hmem a).mp List.mem_cons_self)⟩
    rcases List.mem_cons.mp ((hmem p).mpr hp) with rfl | hpt
    exacts [ha, lt_of_le_of_lt ((List.pairwise_cons.mp hpair).1 p hpt) ha]

section ExplicitSemiring
variable (R : Type*) [CommSemiring R]

/-- **The homogeneous Petrie symmetric function** $G(k, n) \in \Lambda_R^n$, defined as
$\sum_{\lambda \vdash n,\, \lambda_1 < k} m_\lambda$. -/
noncomputable def stablePetrieSymmetric (k n : ℕ) : stableSymmetricSubmodule R n :=
  ∑ lam ∈ univ.filter (fun lam : n.Partition ↦ (ofPartition lam).rowLen 0 < k), stableMsymm R lam
/-- Definitional expansion of `stablePetrieSymmetric`. -/
theorem stablePetrieSymmetric_def (k n : ℕ) :
    stablePetrieSymmetric R k n =
      ∑ lam ∈ univ.filter (fun lam : n.Partition ↦ (ofPartition lam).rowLen 0 < k),
        stableMsymm R lam := (rfl)
/-- **The graded Petrie symmetric function** $G(k, n) \in \Lambda_R$. -/
noncomputable def petrieSymmetric (k n : ℕ) : SymmetricFunction R :=
  DirectSum.of _ n (stablePetrieSymmetric R k n)
/-- Definitional expansion of `petrieSymmetric`. -/
theorem petrieSymmetric_def (k n : ℕ) :
    petrieSymmetric R k n = DirectSum.of _ n (stablePetrieSymmetric R k n) := (rfl)
@[simp, grind =] theorem stablePetrieSymmetric_zero (n : ℕ) :
    stablePetrieSymmetric R 0 n = 0 := by rw [stablePetrieSymmetric_def]; simp
@[simp, grind =] theorem petrieSymmetric_zero (n : ℕ) :
    petrieSymmetric R 0 n = 0 := by rw [petrieSymmetric_def, stablePetrieSymmetric_zero, map_zero]
@[simp, grind =] theorem stablePetrieSymmetric_zero_right {k : ℕ} (hk : 1 ≤ k) :
    stablePetrieSymmetric R k 0 = stableSymmetricOne R := by
  rw [stablePetrieSymmetric_def, show (univ.filter fun lam : (0 : ℕ).Partition ↦
      (ofPartition lam).rowLen 0 < k) = {default} from by
    ext lam; rw [mem_filter, mem_singleton, rowLen_zero_lt_iff_forall_parts_lt hk]
    exact ⟨fun _ ↦ Subsingleton.elim lam default, fun _ ↦ ⟨mem_univ _, fun _ hp ↦ by
      simp [Nat.Partition.partition_zero_parts] at hp⟩⟩, sum_singleton, stableMsymm_zero]
@[simp, grind =] theorem petrieSymmetric_zero_right {k : ℕ} (hk : 1 ≤ k) :
    petrieSymmetric R k 0 = 1 := by
  rw [petrieSymmetric_def, stablePetrieSymmetric_zero_right R hk,
    SymmetricFunction.of_stableSymmetricOne]

/-- **Boundary value at $k = 1$**: $G(1, 0) = 1$ and $G(1, n) = 0$ for $n > 0$. -/
theorem stablePetrieSymmetric_one (n : ℕ) :
    stablePetrieSymmetric R 1 n = if h : n = 0 then h ▸ stableSymmetricOne R else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hn, stablePetrieSymmetric_def]
    refine sum_eq_zero fun lam hlam ↦ ?_
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero fun (h0 : lam.parts = 0) ↦
      hn <| by have := lam.parts_sum; rw [h0, Multiset.sum_zero] at this; exact this.symm
    have hlt := (rowLen_zero_lt_iff_forall_parts_lt (le_rfl : 1 ≤ 1) lam).mp
      (mem_filter.mp hlam).2 p hp
    have hpos := lam.parts_pos hp; omega
/-- Graded boundary value at $k = 1$: `petrieSymmetric R 1 n = if n = 0 then 1 else 0`. -/
theorem petrieSymmetric_one (n : ℕ) : petrieSymmetric R 1 n = if n = 0 then 1 else 0 := by
  rw [petrieSymmetric_def, stablePetrieSymmetric_one]
  split_ifs with h
  · subst h; exact SymmetricFunction.of_stableSymmetricOne
  · exact map_zero _
end ExplicitSemiring

section Helpers
variable {R : Type*} [CommSemiring R]

private lemma coeff_prod_X_pow {d : ℕ} (γ : Fin d → ℕ) (u : Fin d →₀ ℕ) :
    (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ γ i).coeff u =
      if ∀ i : Fin d, γ i = u i then 1 else 0 := by
  have hmon (s : Finset (Fin d)) : (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ γ i) =
      monomial (∑ i ∈ s, Finsupp.single i (γ i)) (1 : R) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  rw [hmon, coeff_monomial]; refine if_congr ⟨fun h i ↦ ?_, fun h ↦ Finsupp.ext fun i ↦ ?_⟩ rfl rfl
  · simpa [Finset.sum_apply', Finsupp.single_apply] using congrArg (fun f : Fin d →₀ ℕ ↦ f i) h
  · simpa [Finset.sum_apply', Finsupp.single_apply] using h i
private lemma specialization_petrieSymmetric_eq_sum_piAntidiag {k : ℕ} (hk : 1 ≤ k) (d n : ℕ) :
    specialization R d (petrieSymmetric R k n) =
      ∑ γ ∈ (piAntidiag (univ : Finset (Fin d)) n).filter (fun γ ↦ ∀ i, γ i < k),
        ∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ γ i := by
  rw [petrieSymmetric_def, SymmetricFunction.specialization_of, stablePetrieSymmetric_def,
    map_sum, Submodule.coe_sum, sum_congr rfl fun lam _ ↦ coe_stableSymmetricProj_stableMsymm d lam]
  ext u; rw [coeff_sum, coeff_sum]
  by_cases hu : u.degree = n
  · simp_rw [fun lam : n.Partition ↦ (coeff_msymm (σ := Fin d) R lam hu).trans
      (if_congr eq_comm rfl rfl), sum_ite_eq', mem_filter, mem_univ, true_and, coeff_prod_X_pow]
    have hlt : (ofPartition (weightPartition u hu)).rowLen 0 < k ↔ ∀ i : Fin d, u i < k := by
      rw [rowLen_zero_lt_iff_forall_parts_lt hk, weightPartition_parts u hu]
      refine ⟨fun h i ↦ ?_, fun h p hp ↦ by obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hp; exact h i⟩
      by_cases hi : i ∈ u.support
      · exact h (u i) (Multiset.mem_map.mpr ⟨i, hi, rfl⟩)
      · have h0 := Finsupp.notMem_support_iff.mp hi; omega
    by_cases hall : ∀ i : Fin d, u i < k
    · rw [ite_eq_left (hlt.mpr hall)]; symm
      exact (sum_eq_single (⇑u)
        (fun γ _ hne ↦ ite_eq_right fun (heq : ∀ i, γ i = u i) ↦ hne (funext heq))
        fun hnot ↦ absurd (mem_filter.mpr ⟨mem_piAntidiag.mpr
          ⟨by simpa [Finsupp.degree_eq_sum] using hu, fun _ _ ↦ mem_univ _⟩, hall⟩) hnot).trans
        (ite_eq_left fun _ ↦ rfl)
    · rw [ite_eq_right (mt hlt.mp hall)]; symm
      exact sum_eq_zero fun γ hγ ↦ ite_eq_right fun (heq : ∀ i, γ i = u i) ↦
        hall fun i ↦ heq i ▸ (mem_filter.mp hγ).2 i
  · simp only [fun lam ↦ coeff_msymm_eq_zero_of_degree_ne R lam hu, sum_const_zero,
      coeff_prod_X_pow]; symm
    exact sum_eq_zero fun γ hγ ↦ ite_eq_right fun (heq : ∀ i, γ i = u i) ↦ hu <| by
      rw [Finsupp.degree_eq_sum]; simpa [heq] using (mem_piAntidiag.mp (mem_filter.mp hγ).1).1
private lemma mk_specialization_petrieSymmetric {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    PowerSeries.mk (fun n ↦ specialization R d (petrieSymmetric R k n)) =
      ∏ i : Fin d, PowerSeries.mk
        (fun r ↦ if r < k then (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ r else 0) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk, specialization_petrieSymmetric_eq_sum_piAntidiag hk d n,
    PowerSeries.coeff_prod, sum_filter]; symm
  refine sum_bij (fun f _ ↦ (⇑f : Fin d → ℕ))
    (fun f hf ↦ mem_piAntidiag.mpr ⟨(mem_finsuppAntidiag.mp hf).1, fun _ _ ↦ mem_univ _⟩)
    (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
    (fun γ hγ ↦ ⟨Finsupp.equivFunOnFinite.symm γ,
      mem_finsuppAntidiag.mpr ⟨(mem_piAntidiag.mp hγ).1, subset_univ _⟩, rfl⟩) fun f _ ↦ ?_
  simp only [PowerSeries.coeff_mk]
  by_cases h : ∀ i : Fin d, f i < k
  · rw [ite_eq_left h]; exact prod_congr rfl fun i _ ↦ ite_eq_left (h i)
  · rw [ite_eq_right h]; push Not at h; obtain ⟨i₀, hi₀⟩ := h
    exact prod_eq_zero (mem_univ i₀) (ite_eq_right (not_lt.mpr hi₀))
end Helpers

section ExplicitSemiring2
variable (R : Type*) [CommSemiring R]

/-- **Elementary specialization at $k = 2$**: $G(2, n) = e_n$ in $\Lambda_R^n$. -/
theorem stablePetrieSymmetric_two (n : ℕ) : stablePetrieSymmetric R 2 n = stableEsymm R n := by
  refine stableSymmetricProj_injective_of_le (le_rfl : n ≤ n) (Subtype.ext ?_)
  rw [← SymmetricFunction.specialization_of (R := R) n (stablePetrieSymmetric R 2 n),
    ← petrieSymmetric_def, coe_stableSymmetricProj_stableEsymm,
    ← PowerSeries.coeff_mk n (fun m ↦ specialization R n (petrieSymmetric R 2 m)),
    mk_specialization_petrieSymmetric (by decide : 1 ≤ 2), show (∏ i : Fin n, PowerSeries.mk
      (fun r ↦ if r < 2 then (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ r else 0)) =
      ∏ i : Fin n, (1 + PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin n) R) * PowerSeries.X)
      from prod_congr rfl fun i _ ↦ PowerSeries.ext fun r ↦ by
        rcases r with _ | _ | r <;> simp [PowerSeries.coeff_C],
    ← mk_esymm_eq_prod_one_add_X (σ := Fin n) R, PowerSeries.coeff_mk]
/-- Graded elementary specialization at $k = 2$: $G(2, n) = e_n$ in $\Lambda_R$. -/
theorem petrieSymmetric_two (n : ℕ) :
    petrieSymmetric R 2 n = DirectSum.of _ n (stableEsymm R n) := by
  rw [petrieSymmetric_def, stablePetrieSymmetric_two]
/-- **Complete homogeneous specialization for $n < k$**: $G(k, n) = h_n$ in $\Lambda_R^n$. -/
theorem stablePetrieSymmetric_of_gt {k n : ℕ} (hkn : n < k) :
    stablePetrieSymmetric R k n = stableHsymm R n := by
  refine stableSymmetricProj_injective_of_le (le_rfl : n ≤ n) (Subtype.ext ?_)
  rw [← SymmetricFunction.specialization_of (R := R) n (stablePetrieSymmetric R k n),
    ← petrieSymmetric_def, coe_stableSymmetricProj_stableHsymm,
    specialization_petrieSymmetric_eq_sum_piAntidiag (by omega : 1 ≤ k) n n,
    hsymm_eq_sum_piAntidiag, filter_true_of_mem fun γ hγ i ↦ lt_of_le_of_lt
      ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq
        (mem_piAntidiag.mp hγ).1) hkn]
/-- Graded complete homogeneous specialization for $n < k$: $G(k, n) = h_n$ in $\Lambda_R$. -/
theorem petrieSymmetric_of_gt {k n : ℕ} (hkn : n < k) :
    petrieSymmetric R k n = DirectSum.of _ n (stableHsymm R n) := by
  rw [petrieSymmetric_def, stablePetrieSymmetric_of_gt R hkn]
end ExplicitSemiring2
end PetrieDefinition

/-! ### 2. Grinberg's Truncation Homomorphism and Skew Jacobi–Trudi Evaluation -/

section TruncationHom
variable {R : Type*} [CommRing R]

variable (R) in
/-- **Integer-indexed complete homogeneous symmetric function** $h_m \in \Lambda_R$ ($0$ for
$m < 0$). -/
noncomputable def stableHsymmInt (m : ℤ) : SymmetricFunction R :=
  if 0 ≤ m then DirectSum.of _ m.toNat (stableHsymm R m.toNat) else 0
@[simp, grind =] theorem stableHsymmInt_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    stableHsymmInt R m = DirectSum.of _ m.toNat (stableHsymm R m.toNat) := ite_eq_left hm
@[simp, grind =] theorem stableHsymmInt_of_neg {m : ℤ} (hm : m < 0) :
    stableHsymmInt R m = 0 := ite_eq_right (not_le.mpr hm)
@[grind =] theorem stableHsymmInt_natCast (n : ℕ) :
    stableHsymmInt R n = DirectSum.of _ n (stableHsymm R n) := by simp
@[grind =] theorem stableHsymmInt_zero : stableHsymmInt R 0 = 1 := by
  rw [stableHsymmInt_of_nonneg le_rfl, Int.toNat_zero, stableHsymm_zero,
    SymmetricFunction.of_stableSymmetricOne]
private theorem specialization_stableHsymmInt (d : ℕ) (m : ℤ) :
    specialization R d (stableHsymmInt R m) = hsymmInt (Fin d) R m := by
  by_cases hm : 0 ≤ m
  · rw [stableHsymmInt_of_nonneg hm]; simp [hm]
  · rw [stableHsymmInt_of_neg (not_le.mp hm)]; simp [not_le.mp hm]

variable (R) in
/-- **The stable skew Jacobi–Trudi identity in $\Lambda_R$**: for any Young diagrams `inner`,
`outer` and matrix size `r` with `inner.colLen 0 ≤ r` and `outer.colLen 0 ≤ r`,
$s_{\mathrm{outer}/\mathrm{inner}} = \det(h_{\beta_i^{\mathbb{Z}}(\mathrm{outer}) -
\beta_j^{\mathbb{Z}}(\mathrm{inner})})_{0 \le i, j < r}$. -/
theorem of_stableSkewSchur_eq_det_stableHsymmInt (inner outer : YoungDiagram) {r : ℕ}
    (hinner : inner.colLen 0 ≤ r) (houter : outer.colLen 0 ≤ r) :
    (DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer) :
        SymmetricFunction R) =
      (Matrix.of fun i j : Fin r ↦
        stableHsymmInt R (outer.intBetaNumber i - inner.intBetaNumber j)).det := by
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableSkewSchur,
    skewSchurPoly_eq_det_hsymmInt d R inner outer hinner houter, AlgHom.map_det]
  congr 1; ext i j : 1; simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    specialization_stableHsymmInt, YoungDiagram.intBetaNumber_apply]

variable (R) in
/-- **Grinberg's truncation homomorphism** $\alpha_k : \Lambda_R \to R$ induced on the free
complete-homogeneous generators $h_{r+1}$ ($r \in \mathbb{N}$) by $h_i \mapsto [0 \le i < k]$. -/
noncomputable def petrieTruncAlgHom (k : ℕ) : SymmetricFunction R →ₐ[R] R :=
  (aeval (fun r : ℕ ↦ if r + 1 < k then (1 : R) else 0)).comp
    (SymmetricFunction.hsymmAlgEquiv R).symm.toAlgHom
variable (R) in
/-- Definitional expansion of `petrieTruncAlgHom`. -/
theorem petrieTruncAlgHom_def (k : ℕ) :
    petrieTruncAlgHom R k = (aeval (fun r : ℕ ↦ if r + 1 < k then (1 : R) else 0)).comp
      (SymmetricFunction.hsymmAlgEquiv R).symm.toAlgHom := (rfl)
@[simp, grind =] theorem petrieTruncAlgHom_of_stableHsymm {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    petrieTruncAlgHom R k (DirectSum.of _ i (stableHsymm R i)) = if i < k then 1 else 0 := by
  cases i with
  | zero => rw [stableHsymm_zero, SymmetricFunction.of_stableSymmetricOne, map_one,
      ite_eq_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)]
  | succ r => rw [petrieTruncAlgHom_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      SymmetricFunction.hsymmAlgEquiv_symm_of_stableHsymm, aeval_X]
@[simp, grind =] theorem petrieTruncAlgHom_of_stableHsymmPart {k : ℕ} (hk : 1 ≤ k)
    {n : ℕ} (lam : n.Partition) :
    petrieTruncAlgHom R k (DirectSum.of _ n (stableHsymmPart R lam)) =
      if (ofPartition lam).rowLen 0 < k then 1 else 0 := by
  rw [SymmetricFunction.of_stableHsymmPart, map_multiset_prod, Multiset.map_map]
  simp_rw [Function.comp_apply, petrieTruncAlgHom_of_stableHsymm hk]
  by_cases h : (ofPartition lam).rowLen 0 < k
  · rw [ite_eq_left h]; exact Multiset.prod_eq_one fun x hx ↦
      have ⟨p, hp, hpx⟩ := Multiset.mem_map.mp hx
      hpx ▸ ite_eq_left ((rowLen_zero_lt_iff_forall_parts_lt hk lam).mp h p hp)
  · rw [ite_eq_right h]
    obtain ⟨p, hp, hnp⟩ : ∃ p ∈ lam.parts, ¬ p < k := by
      by_contra hall; push Not at hall
      exact h ((rowLen_zero_lt_iff_forall_parts_lt hk lam).mpr hall)
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨p, hp, ite_eq_right hnp⟩)
private lemma petrieTruncAlgHom_stableHsymmInt {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    petrieTruncAlgHom R k (stableHsymmInt R m) = if 0 ≤ m ∧ m < (k : ℤ) then 1 else 0 := by
  by_cases hm : 0 ≤ m
  · rw [stableHsymmInt_of_nonneg hm, petrieTruncAlgHom_of_stableHsymm hk]
    exact if_congr ⟨fun h ↦ ⟨hm, by omega⟩, fun ⟨_, _h⟩ ↦ by omega⟩ rfl rfl
  · rw [stableHsymmInt_of_neg (not_le.mp hm), map_zero, ite_eq_right (fun h ↦ hm h.1)]

/-- **Skew Schur evaluation under $\alpha_k$**: for $1 \le k$ and $r$ bounding both row counts,
$\alpha_k(s_{\mathrm{outer}/\mathrm{inner}}) = \det([0 \le \beta_i^{\mathbb{Z}}(\mathrm{outer}) -
\beta_j^{\mathbb{Z}}(\mathrm{inner}) < k])_{0 \le i, j < r}$. -/
theorem petrieTruncAlgHom_of_stableSkewSchur {k : ℕ} (hk : 1 ≤ k) (inner outer : YoungDiagram)
    {r : ℕ} (hinner : inner.colLen 0 ≤ r) (houter : outer.colLen 0 ≤ r) :
    petrieTruncAlgHom R k
        (DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer)) =
      (Matrix.of fun i j : Fin r ↦
        if 0 ≤ outer.intBetaNumber i - inner.intBetaNumber j ∧
            outer.intBetaNumber i - inner.intBetaNumber j < (k : ℤ)
          then (1 : R) else 0).det := by
  rw [of_stableSkewSchur_eq_det_stableHsymmInt R inner outer hinner houter, AlgHom.map_det]
  congr 1; ext i j : 1; simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    petrieTruncAlgHom_stableHsymmInt hk]

variable (R) in
/-- **Matrix-size invariance of the $k$-Petrie determinant** for $1 \le k$. -/
theorem det_petrie_eq_of_le {k : ℕ} (hk : 1 ≤ k) (inner outer : YoungDiagram) {r₁ r₂ : ℕ}
    (hi₁ : inner.colLen 0 ≤ r₁) (ho₁ : outer.colLen 0 ≤ r₁)
    (hi₂ : inner.colLen 0 ≤ r₂) (ho₂ : outer.colLen 0 ≤ r₂) :
    (Matrix.of fun i j : Fin r₁ ↦
      if 0 ≤ outer.intBetaNumber i - inner.intBetaNumber j ∧
          outer.intBetaNumber i - inner.intBetaNumber j < (k : ℤ)
        then (1 : R) else 0).det =
    (Matrix.of fun i j : Fin r₂ ↦
      if 0 ≤ outer.intBetaNumber i - inner.intBetaNumber j ∧
          outer.intBetaNumber i - inner.intBetaNumber j < (k : ℤ)
        then (1 : R) else 0).det := by
  rw [← petrieTruncAlgHom_of_stableSkewSchur hk inner outer hi₁ ho₁,
    ← petrieTruncAlgHom_of_stableSkewSchur hk inner outer hi₂ ho₂]
end TruncationHom

/-! ### 3. Grinberg's Schur Expansion (`§1.1 L202–207`) and the `k = 0` Boundary -/

section Grinberg
variable {R : Type*} [CommRing R]

/-- Pairing `h_ν` with `G(k, m)` under the Hall inner product gives `[ν₁ < k]`. -/
theorem stableHallInner_stableHsymmPart_stablePetrieSymmetric (k : ℕ) {m : ℕ} (nu : m.Partition) :
    stableHallInner R m (stableHsymmPart R nu) (stablePetrieSymmetric R k m) =
      if (ofPartition nu).rowLen 0 < k then 1 else 0 := by
  rw [stablePetrieSymmetric_def, map_sum]; simp_rw [stableHallInner_stableHsymmPart_stableMsymm,
    eq_comm (a := nu), sum_ite_eq', mem_filter, mem_univ, true_and]

/-- **Hall inner product with $G(k, m)$ equals Grinberg's truncation $\alpha_k$** on $\Lambda_R^m$
for $1 \le k$. -/
theorem stableHallInner_stablePetrieSymmetric {k m : ℕ} (hk : 1 ≤ k)
    (f : stableSymmetricSubmodule R m) :
    stableHallInner R m f (stablePetrieSymmetric R k m) =
      petrieTruncAlgHom R k (DirectSum.of _ m f) := by
  conv_lhs => rw [← (stableHsymmBasis R m).sum_repr f]
  conv_rhs => rw [← (stableHsymmBasis R m).sum_repr f]
  simp only [map_sum, DirectSum.of_smul, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, stableHsymmBasis_apply, stableHallInner_stableHsymmPart_stablePetrieSymmetric,
    petrieTruncAlgHom_of_stableHsymmPart hk]

private lemma hallInner_of_petrieSymmetric {k m d : ℕ} (hk : 1 ≤ k) (hd : d = m)
    (f : stableSymmetricSubmodule R d) :
    hallInner R (DirectSum.of _ d f) (petrieSymmetric R k m) =
      petrieTruncAlgHom R k (DirectSum.of _ d f) := by
  subst hd; rw [petrieSymmetric_def, SymmetricFunction.hallInner_of_same,
    stableHallInner_stablePetrieSymmetric hk]
private lemma ofPartition_cast {a b : ℕ} (hab : a = b) (lam : a.Partition) :
    ofPartition (cast (congrArg Nat.Partition hab) lam) = ofPartition lam := by subst hab; rfl
private lemma of_stableSchur_equivCast {a b : ℕ} (hab : a = b) (lam : a.Partition) :
    (DirectSum.of _ a (stableSchur R lam) : SymmetricFunction R) =
      DirectSum.of _ b (stableSchur R (Equiv.cast (congrArg Nat.Partition hab) lam)) := by
  subst hab; rfl
private lemma of_stableSchur_eq_shape {a : ℕ} (lam : a.Partition) :
    (DirectSum.of _ a (stableSchur R lam) : SymmetricFunction R) =
      DirectSum.of _ (ofPartition lam).card (stableSchur R (shapePartition (ofPartition lam))) :=
  SymmetricFunction.ext_specialization fun d ↦ by simp [schurPoly_eq_rename]
private lemma of_stableSchur_mul_of_stableSchur {a b : ℕ} (mu : a.Partition) (nu : b.Partition) :
    (DirectSum.of _ a (stableSchur R mu) : SymmetricFunction R) *
        DirectSum.of _ b (stableSchur R nu) =
      ∑ kappa : (a + b).Partition,
        (Nat.card (LRTableau (ofPartition mu) (ofPartition kappa) (ofPartition nu)) : R) •
          DirectSum.of _ (a + b) (stableSchur R kappa) := by
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [map_mul, map_sum, SymmetricFunction.specialization_of, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stableSchur, coe_stableSymmetricProj_stableSchur, schurPoly_eq_rename,
    rename_diagramSchurPoly, schurPoly_eq_rename, rename_diagramSchurPoly,
    diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau]
  have hcard : (ofPartition mu).card + (ofPartition nu).card = a + b := by
    rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
  refine Fintype.sum_equiv (Equiv.cast (congrArg Nat.Partition hcard)) _ _ fun kappa ↦ ?_
  rw [Equiv.cast_apply, map_smul, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stableSchur, schurPoly_eq_rename, rename_diagramSchurPoly,
    Nat.cast_smul_eq_nsmul, ofPartition_cast hcard kappa]
private lemma hallInner_stableSchur_mul_eq_zero_of_not_le {m n₀ : ℕ}
    (mu : n₀.Partition) (f : stableSymmetricSubmodule R m) {lam : (m + n₀).Partition}
    (hnot : ¬ ofPartition mu ≤ ofPartition lam) :
    hallInner R (DirectSum.of _ (m + n₀) (stableSchur R lam))
        ((DirectSum.of _ m f : SymmetricFunction R) * DirectSum.of _ n₀ (stableSchur R mu)) =
      0 := by
  have hf : DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) m f = ∑ nu : m.Partition,
      (stableSchurBasis R m).repr f nu • DirectSum.of _ m (stableSchur R nu) := by
    conv_lhs => rw [← (stableSchurBasis R m).sum_repr f]
    rw [map_sum]; exact sum_congr rfl fun nu _ ↦ by rw [stableSchurBasis_apply, DirectSum.of_smul]
  rw [hf, sum_mul, map_sum]; refine sum_eq_zero fun nu _ ↦ ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (DirectSum.of _ m _),
    of_stableSchur_mul_of_stableSchur, map_sum, sum_eq_zero fun kappa _ ↦ ?_, mul_zero]
  rw [of_stableSchur_equivCast (add_comm m n₀) lam, map_smul, smul_eq_mul,
    SymmetricFunction.hallInner_of_same, stableHallInner_stableSchur]
  split_ifs with hEq
  · have hof : ofPartition kappa = ofPartition lam := hEq ▸ ofPartition_cast (add_comm m n₀) lam
    have hcard0 : Nat.card (LRTableau (ofPartition mu) (ofPartition kappa) (ofPartition nu)) = 0 :=
      @Nat.card_of_isEmpty _ ⟨fun T ↦ hnot (hof ▸ T.1.le)⟩
    simp [hcard0]
  · simp

/-- **Grinberg's Schur expansion in fixed degree** (`§1.1 L202–207`, degree-$m$ form): for
$1 \le k$ and $\mu \vdash n_0$,
$$G(k, m) s_\mu = \sum_{\lambda \vdash m + n_0} \det\bigl([0 \le \lambda_i - i - \mu_j +
j < k]_{0 \le i, j < r}\bigr)\, s_\lambda,$$
where $r = \max(\ell(\lambda), \ell(\mu))$. -/
theorem petrieSymmetric_mul_stableSchur {k m n₀ : ℕ} (hk : 1 ≤ k) (mu : n₀.Partition) :
    petrieSymmetric R k m * DirectSum.of _ n₀ (stableSchur R mu) =
      ∑ lam : (m + n₀).Partition,
        (Matrix.of fun i j : Fin (max ((ofPartition lam).colLen 0)
            ((ofPartition mu).colLen 0)) ↦
          if 0 ≤ (ofPartition lam).intBetaNumber i - (ofPartition mu).intBetaNumber j ∧
              (ofPartition lam).intBetaNumber i - (ofPartition mu).intBetaNumber j < (k : ℤ)
            then (1 : R) else 0).det • DirectSum.of _ (m + n₀) (stableSchur R lam) := by
  have hdeg : petrieSymmetric R k m * DirectSum.of _ n₀ (stableSchur R mu) = DirectSum.of _ (m + n₀)
      (stableSymmetricMul R m n₀ (stablePetrieSymmetric R k m) (stableSchur R mu)) := by
    rw [petrieSymmetric_def, DirectSum.of_mul_of]; rfl
  have hsum_eq : (∑ lam : (m + n₀).Partition,
      (Matrix.of fun i j : Fin (max ((ofPartition lam).colLen 0)
          ((ofPartition mu).colLen 0)) ↦
        if 0 ≤ (ofPartition lam).intBetaNumber i - (ofPartition mu).intBetaNumber j ∧
            (ofPartition lam).intBetaNumber i - (ofPartition mu).intBetaNumber j < (k : ℤ)
          then (1 : R) else 0).det • DirectSum.of _ (m + n₀) (stableSchur R lam) :
      SymmetricFunction R) = DirectSum.of _ (m + n₀) (∑ lam : (m + n₀).Partition,
        (Matrix.of fun i j : Fin (max ((ofPartition lam).colLen 0)
            ((ofPartition mu).colLen 0)) ↦
          if 0 ≤ (ofPartition lam).intBetaNumber i - (ofPartition mu).intBetaNumber j ∧
              (ofPartition lam).intBetaNumber i - (ofPartition mu).intBetaNumber j < (k : ℤ)
            then (1 : R) else 0).det • stableSchur R lam) := by
    rw [map_sum]; exact sum_congr rfl fun _ _ ↦ (DirectSum.of_smul _ _ _ _).symm
  rw [hdeg, hsum_eq]
  refine congrArg (DirectSum.of _ (m + n₀)) ((stableSchurBasis R (m + n₀)).repr.injective ?_)
  ext lam
  have hrepr (x y : (m + n₀).Partition) : (stableSchurBasis R (m + n₀)).repr (stableSchur R x) y =
      if x = y then 1 else 0 := by
    rw [← stableSchurBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [map_sum]; simp only [Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
    hrepr, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
    ← stableHallInner_stableSchur_left, ← SymmetricFunction.hallInner_of_same, ← hdeg]
  by_cases hle : ofPartition mu ≤ ofPartition lam
  · have hcard : (ofPartition lam).card - (ofPartition mu).card = m := by
      rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]; omega
    rw [of_stableSchur_eq_shape lam, mul_comm (petrieSymmetric R k m), of_stableSchur_eq_shape mu,
      ← SymmetricFunction.hallInner_of_stableSkewSchur_left hle,
      hallInner_of_petrieSymmetric hk hcard,
      petrieTruncAlgHom_of_stableSkewSchur hk _ _ (le_max_right _ _) (le_max_left _ _)]
  · rw [petrieSymmetric_def, hallInner_stableSchur_mul_eq_zero_of_not_le mu _ hle,
      ← petrieTruncAlgHom_of_stableSkewSchur hk (ofPartition mu) (ofPartition lam)
        (le_max_right _ _) (le_max_left _ _),
      SymmetricFunction.of_stableSkewSchur_eq_zero_of_not_le hle, map_zero]

variable (R) in
/-- **Generating series of Petrie symmetric functions**:
$G(k; t) = \sum_{n \ge 0} G(k, n) t^n \in \Lambda_R\llbracket t \rrbracket$. -/
noncomputable def seriesPetrie (k : ℕ) : PowerSeries (SymmetricFunction R) :=
  PowerSeries.mk fun n ↦ petrieSymmetric R k n
@[simp, grind =] theorem coeff_seriesPetrie (k n : ℕ) :
    PowerSeries.coeff n (seriesPetrie R k) = petrieSymmetric R k n := PowerSeries.coeff_mk n _
@[simp, grind =] theorem constantCoeff_seriesPetrie {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.constantCoeff (seriesPetrie R k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesPetrie,
    petrieSymmetric_zero_right R hk]

/-- **Grinberg's Schur expansion in formal power series** (`§1.1 L202–207`, series form): for
$1 \le k$ and $\mu \vdash n_0$,
$$s_\mu t^{|\mu|} \cdot \sum_{n \ge 0} G(k, n) t^n = \sum_{N \ge 0} \sum_{\lambda \vdash N}
\det(\mathrm{Pet}_k(\lambda, \mu)) s_\lambda t^N.$$ -/
theorem seriesPetrie_mul_schur {k n₀ : ℕ} (hk : 1 ≤ k) (mu : n₀.Partition) :
    PowerSeries.C (DirectSum.of _ n₀ (stableSchur R mu)) * PowerSeries.X ^ n₀ *
        seriesPetrie R k =
      PowerSeries.mk fun N ↦
        ∑ lam : N.Partition,
          (Matrix.of fun i j : Fin (max ((ofPartition lam).colLen 0)
              ((ofPartition mu).colLen 0)) ↦
            if 0 ≤ (ofPartition lam).intBetaNumber i - (ofPartition mu).intBetaNumber j ∧
                (ofPartition lam).intBetaNumber i - (ofPartition mu).intBetaNumber j < (k : ℤ)
              then (1 : R) else 0).det • DirectSum.of _ N (stableSchur R lam) := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, coeff_seriesPetrie, mul_comm, petrieSymmetric_mul_stableSchur hk mu]
  · simp only [mul_zero]; symm; refine sum_eq_zero fun lam _ ↦ ?_
    have hnot : ¬ ofPartition mu ≤ ofPartition lam := fun hle ↦ by
      have hcard := card_le_card (YoungDiagram.cells_subset_iff.mpr hle)
      change (ofPartition mu).card ≤ (ofPartition lam).card at hcard
      rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at hcard; exact hn hcard
    rw [← petrieTruncAlgHom_of_stableSkewSchur (R := R) hk (ofPartition mu) (ofPartition lam)
        (le_max_right _ _) (le_max_left _ _),
      SymmetricFunction.of_stableSkewSchur_eq_zero_of_not_le (R := R) hnot, map_zero, zero_smul]

/-! #### Counterexamples for Grinberg's Schur expansion (`§1.1 L202–207`) at `k = 0` -/

private lemma schur_repr_of_ne_zero [Nontrivial R] {n : ℕ} (lam : n.Partition) :
    (DirectSum.of _ n (stableSchur R lam) : SymmetricFunction R) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : R) ≠ 0) <| by
    have h1 := congrArg (fun x : SymmetricFunction R ↦ (stableSchurBasis R n).repr (x n) lam) h
    simp [DirectSum.of_eq_same, ← stableSchurBasis_apply] at h1
private lemma det_eq_one_of_eq_zero {r : ℕ} (hr : r = 0) (M : Matrix (Fin r) (Fin r) R) :
    M.det = 1 := by subst hr; exact Matrix.det_fin_zero
private lemma det_eq_zero_of_eq_one {r : ℕ} (hr : r = 1) (M : Matrix (Fin r) (Fin r) R)
    (h0 : M ⟨0, hr ▸ Nat.zero_lt_one⟩ ⟨0, hr ▸ Nat.zero_lt_one⟩ = 0) : M.det = 0 := by
  subst hr; rw [Matrix.det_fin_one]; exact h0
private lemma sum_cast_zero_add {n : ℕ} (f : (0 + n).Partition → SymmetricFunction R) :
    ∑ lam : (0 + n).Partition, f lam =
      ∑ lam : n.Partition, f (cast (congrArg Nat.Partition (Nat.zero_add n).symm) lam) :=
  Fintype.sum_equiv (Equiv.cast (congrArg Nat.Partition (Nat.zero_add n))) _ _ fun _ ↦ by
    simp [Equiv.cast_apply]
private lemma colLen_zero_partition_zero (lam : (0 : ℕ).Partition) :
    (ofPartition lam).colLen 0 = 0 := by
  rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.partition_zero_parts, Multiset.card_zero]

section ZeroErrata
variable (R) [Nontrivial R]

/-- At $k = 0$, $G(0, 0) = 0$ fails Grinberg's Schur expansion (`§1.1 L202–207`) at $m = 0$,
$\mu = \emptyset$. -/
theorem petrieSymmetric_zero_mul_one_ne_det :
    petrieSymmetric R 0 0 * DirectSum.of _ 0 (stableSchur R (default : (0 : ℕ).Partition)) ≠
      ∑ lam : (0 + 0).Partition,
        (Matrix.of fun i j : Fin (max ((ofPartition lam).colLen 0)
            ((ofPartition (default : (0 : ℕ).Partition)).colLen 0)) ↦
          if 0 ≤ (ofPartition lam).intBetaNumber i -
                (ofPartition (default : (0 : ℕ).Partition)).intBetaNumber j ∧
              (ofPartition lam).intBetaNumber i -
                (ofPartition (default : (0 : ℕ).Partition)).intBetaNumber j < (0 : ℤ)
            then (1 : R) else 0).det • DirectSum.of _ (0 + 0) (stableSchur R lam) := by
  rw [petrieSymmetric_zero, zero_mul, sum_cast_zero_add, Fintype.sum_unique,
    det_eq_one_of_eq_zero (by rw [ofPartition_cast (Nat.zero_add 0).symm,
      colLen_zero_partition_zero, max_self]), one_smul]
  exact (schur_repr_of_ne_zero (R := R) _).symm

/-- Even under $G(0, 0) = 1$, Grinberg's Schur expansion (`§1.1 L202–207`) fails at $k = 0$,
$m = 0$, and $\mu = (1)$. -/
theorem one_mul_stableSchur_one_ne_petrieDet_zero :
    (1 : SymmetricFunction R) * DirectSum.of _ 1 (stableSchur R (Nat.Partition.indiscrete 1)) ≠
      ∑ lam : (0 + 1).Partition,
        (Matrix.of fun i j : Fin (max ((ofPartition lam).colLen 0)
            ((ofPartition (Nat.Partition.indiscrete 1)).colLen 0)) ↦
          if 0 ≤ (ofPartition lam).intBetaNumber i -
                (ofPartition (Nat.Partition.indiscrete 1)).intBetaNumber j ∧
              (ofPartition lam).intBetaNumber i -
                (ofPartition (Nat.Partition.indiscrete 1)).intBetaNumber j < (0 : ℤ)
            then (1 : R) else 0).det • DirectSum.of _ (0 + 1) (stableSchur R lam) := by
  have hdef : (default : (1 : ℕ).Partition) = Nat.Partition.indiscrete 1 := Subsingleton.elim _ _
  have hcol : (ofPartition (Nat.Partition.indiscrete 1)).colLen 0 = 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.indiscrete_parts one_ne_zero,
      Multiset.card_singleton]
  rw [one_mul, sum_cast_zero_add, Fintype.sum_unique, det_eq_zero_of_eq_one
    (by rw [ofPartition_cast (Nat.zero_add 1).symm, hdef, hcol, max_self]) _
    (by rw [Matrix.of_apply, ite_eq_right (fun h : 0 ≤ _ ∧ _ < (0 : ℤ) ↦ by omega)]), zero_smul]
  exact schur_repr_of_ne_zero (R := R) _

/-- **Universal refutation of Grinberg's Schur expansion (`§1.1 L202–207`) at $k = 0$**: no
element $g \in \Lambda_R$ satisfies the degree-$0$ Petrie-Schur expansion at $k = 0$ simultaneously
for $\mu = \emptyset$ and $\mu = (1)$. -/
theorem not_forall_petrieSymmetric_zero_mul_stableSchur (g : SymmetricFunction R) :
    ¬ (∀ (n₀ : ℕ) (mu : n₀.Partition),
      g * DirectSum.of _ n₀ (stableSchur R mu) =
        ∑ lam : (0 + n₀).Partition,
          (Matrix.of fun i j : Fin (max ((ofPartition lam).colLen 0)
              ((ofPartition mu).colLen 0)) ↦
            if 0 ≤ (ofPartition lam).intBetaNumber i - (ofPartition mu).intBetaNumber j ∧
                (ofPartition lam).intBetaNumber i - (ofPartition mu).intBetaNumber j < (0 : ℤ)
              then (1 : R) else 0).det • DirectSum.of _ (0 + n₀) (stableSchur R lam)) := by
  intro hall; have h0 := hall 0 default
  rw [sum_cast_zero_add, Fintype.sum_unique, det_eq_one_of_eq_zero
    (by rw [ofPartition_cast (Nat.zero_add 0).symm, colLen_zero_partition_zero, max_self]),
    one_smul] at h0
  have hs0 : (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) 0
      (stableSchur R (default : (0 : ℕ).Partition)) : SymmetricFunction R) = 1 := by
    rw [stableSchur_partition_zero, SymmetricFunction.of_stableSymmetricOne]
  have hcast : cast (congrArg Nat.Partition (Nat.zero_add 0).symm)
      (default : (0 : ℕ).Partition) = (default : (0 : ℕ).Partition) :=
    Subsingleton.elim (α := (0 : ℕ).Partition) _ _
  change g * (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) 0)
      (stableSchur R (default : (0 : ℕ).Partition)) =
    (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) 0)
      (stableSchur R (cast (congrArg Nat.Partition (Nat.zero_add 0).symm)
        (default : (0 : ℕ).Partition))) at h0
  rw [hs0, hcast, hs0, mul_one] at h0
  exact one_mul_stableSchur_one_ne_petrieDet_zero R (h0 ▸ hall 1 (Nat.Partition.indiscrete 1))

/-- **Failure of trailing-zero invariance at $k = 0$**: on $\emptyset/\emptyset$, the
$0 \times 0$ $0$-Petrie matrix has determinant $1$ while the $1 \times 1$ matrix has determinant
$0$. -/
theorem det_petrie_zero_bot_zero_ne_one :
    (Matrix.of fun i j : Fin 0 ↦
      if 0 ≤ (⊥ : YoungDiagram).intBetaNumber i - (⊥ : YoungDiagram).intBetaNumber j ∧
          (⊥ : YoungDiagram).intBetaNumber i - (⊥ : YoungDiagram).intBetaNumber j < (0 : ℤ)
        then (1 : R) else 0).det ≠
    (Matrix.of fun i j : Fin 1 ↦
      if 0 ≤ (⊥ : YoungDiagram).intBetaNumber i - (⊥ : YoungDiagram).intBetaNumber j ∧
          (⊥ : YoungDiagram).intBetaNumber i - (⊥ : YoungDiagram).intBetaNumber j < (0 : ℤ)
        then (1 : R) else 0).det := by
  rw [Matrix.det_fin_zero, Matrix.det_fin_one, Matrix.of_apply, ite_eq_right (fun h ↦ by omega)]
  exact one_ne_zero
end ZeroErrata
end Grinberg

/-! ### 4. Plethysm with `p_k`, `ω`-Interaction, and Generating-Series Factorization -/

section PlethysmSemiring
variable (R : Type*) [CommSemiring R]

/-- Homogeneous plethysm with $p_k$ ($1 \le k$) on $\Lambda_R^n \to \Lambda_R^{k n}$, given in
each finite alphabet `Fin d` by $x_i \mapsto x_i^k$. -/
noncomputable def stablePlethysmPsum (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R] stableSymmetricSubmodule R (k * n) where
  toFun f := ⟨fun d ↦ ⟨aeval (fun i : Fin d ↦ (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k)
      (stableSymmetricProj R n d f : MvPolynomial (Fin d) R), by
        obtain ⟨hsym, hhom⟩ := mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n d f).2
        refine mem_symmetricHomogeneousSubmodule.mpr ⟨fun e ↦ ?_,
          hhom.aeval _ fun i ↦ isHomogeneous_X_pow i k⟩
        rw [← AlgHom.comp_apply, show (rename (R := R) e).comp (aeval (fun i : Fin d ↦
            (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k)) = (aeval (fun i : Fin d ↦
            (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k)).comp (rename e) from
          MvPolynomial.algHom_ext fun i ↦ by simp, AlgHom.comp_apply, hsym e]⟩,
    mem_stableSymmetricSubmodule.mpr fun d ↦ by
      dsimp only; rw [← AlgHom.comp_apply, show (aeval (Fin.snoc (MvPolynomial.X : Fin d →
          MvPolynomial (Fin d) R) 0)).comp (aeval (fun i : Fin (d + 1) ↦ (MvPolynomial.X i :
          MvPolynomial (Fin (d + 1)) R) ^ k)) = (aeval (fun j : Fin d ↦ (MvPolynomial.X j :
          MvPolynomial (Fin d) R) ^ k)).comp (aeval (Fin.snoc (MvPolynomial.X : Fin d →
          MvPolynomial (Fin d) R) 0)) from MvPolynomial.algHom_ext fun i ↦ by
            simp only [AlgHom.comp_apply, aeval_X, map_pow]
            obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i <;>
              simp [Fin.snoc_castSucc, Fin.snoc_last, zero_pow (by omega : k ≠ 0)],
        AlgHom.comp_apply, aeval_snoc_zero_stableSymmetricProj]⟩
  map_add' _ _ := stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext <| by
    simp [stableSymmetricProj_mk, map_add]
  map_smul' _ _ := stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext <| by
    simp [stableSymmetricProj_mk, map_smul]
@[simp, grind =] theorem coe_stableSymmetricProj_stablePlethysmPsum (k : ℕ) (hk : 1 ≤ k) (n d : ℕ)
    (f : stableSymmetricSubmodule R n) :
    (stableSymmetricProj R (k * n) d (stablePlethysmPsum R k hk n f) : MvPolynomial (Fin d) R) =
      aeval (fun i : Fin d ↦ (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k)
        (stableSymmetricProj R n d f : MvPolynomial (Fin d) R) := by
  change (stableSymmetricProj R (k * n) d ⟨_, _⟩ : MvPolynomial (Fin d) R) = _
  rw [stableSymmetricProj_mk]
private noncomputable def plethysmPsumComponent (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R] SymmetricFunction R :=
  DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) (k * n) ∘ₗ
    stablePlethysmPsum R k hk n

/-- **Plethysm with $p_k$** ($1 \le k$): the $R$-algebra endomorphism $f \mapsto f \circ p_k$ of
$\Lambda_R$ acting in every finite alphabet by $x_i \mapsto x_i^k$. -/
noncomputable def plethysmPsum (k : ℕ) (hk : 1 ≤ k) :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  DirectSum.toAlgebra R _ (plethysmPsumComponent R k hk)
    (SymmetricFunction.ext_specialization fun d ↦ by
      change specialization R d (DirectSum.of _ (k * 0) (stablePlethysmPsum R k hk 0
          (stableSymmetricOne R))) = specialization R d 1
      rw [SymmetricFunction.specialization_of, coe_stableSymmetricProj_stablePlethysmPsum,
        coe_stableSymmetricProj_stableSymmetricOne, map_one, map_one])
    fun {i j} f g ↦ SymmetricFunction.ext_specialization fun d ↦ by
      change specialization R d (DirectSum.of _ (k * (i + j)) (stablePlethysmPsum R k hk (i + j)
          (stableSymmetricMul R i j f g))) = specialization R d (DirectSum.of _ (k * i)
          (stablePlethysmPsum R k hk i f) * DirectSum.of _ (k * j) (stablePlethysmPsum R k hk j g))
      rw [map_mul, SymmetricFunction.specialization_of, SymmetricFunction.specialization_of,
        SymmetricFunction.specialization_of, coe_stableSymmetricProj_stablePlethysmPsum,
        coe_stableSymmetricProj_stablePlethysmPsum, coe_stableSymmetricProj_stablePlethysmPsum,
        coe_stableSymmetricProj_stableSymmetricMul, map_mul]

variable {R}

/-- Action of `plethysmPsum` on a homogeneous element `DirectSum.of _ n f`. -/
theorem plethysmPsum_of {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (f : stableSymmetricSubmodule R n) :
    plethysmPsum R k hk (DirectSum.of _ n f) =
      DirectSum.of _ (k * n) (stablePlethysmPsum R k hk n f) := by
  rw [plethysmPsum, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of (fun i ↦ (plethysmPsumComponent R k hk i).toAddMonoidHom) _ _ n f
@[simp, grind =] theorem specialization_plethysmPsum {k : ℕ} (hk : 1 ≤ k) (d : ℕ)
    (f : SymmetricFunction R) :
    specialization R d (plethysmPsum R k hk f) =
      aeval (fun i : Fin d ↦ (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k)
        (specialization R d f) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of n g => rw [plethysmPsum_of, SymmetricFunction.specialization_of,
      SymmetricFunction.specialization_of, coe_stableSymmetricProj_stablePlethysmPsum]
  | add x y hx hy => simp [map_add, hx, hy]
@[simp, grind =] theorem plethysmPsum_of_stablePsum {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : m ≠ 0) :
    plethysmPsum R k hk (DirectSum.of _ m (stablePsum R hm)) =
      DirectSum.of _ (k * m) (stablePsum R (Nat.mul_ne_zero (by omega) hm)) := by
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [specialization_plethysmPsum, SymmetricFunction.specialization_of,
    SymmetricFunction.specialization_of, coe_stableSymmetricProj_stablePsum,
    coe_stableSymmetricProj_stablePsum]; simp only [psum, map_sum, map_pow, aeval_X]
  exact sum_congr rfl fun i _ ↦ (pow_mul (MvPolynomial.X i) k m).symm

/-- Scaling every part of a partition $\mu \vdash n$ by $k \ge 1$ yields a partition $k \cdot \mu
\vdash k n$ with the same number of parts. -/
def scalePartition (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (μ : n.Partition) : (k * n).Partition where
  parts := μ.parts.map (k * ·)
  parts_pos {x} hx := by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx; exact Nat.mul_pos hk (μ.parts_pos hp)
  parts_sum := by rw [Multiset.sum_map_mul_left, Multiset.map_id', μ.parts_sum]
@[simp, grind =] theorem scalePartition_parts (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (μ : n.Partition) :
    (scalePartition k hk μ).parts = μ.parts.map (k * ·) := (rfl)
@[grind =] theorem card_parts_scalePartition (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (μ : n.Partition) :
    (scalePartition k hk μ).parts.card = μ.parts.card := by simp
@[simp, grind =] theorem plethysmPsum_of_stablePsumPart {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (μ : n.Partition) :
    plethysmPsum R k hk (DirectSum.of _ n (stablePsumPartBases R μ)) =
      DirectSum.of _ (k * n) (stablePsumPartBases R (scalePartition k hk μ)) := by
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [specialization_plethysmPsum, SymmetricFunction.specialization_of,
    SymmetricFunction.specialization_of, coe_stableSymmetricProj_stablePsumPart_bases,
    coe_stableSymmetricProj_stablePsumPart_bases, psumPart, psumPart, scalePartition_parts,
    map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun m _ ↦ ?_)
  simp only [Function.comp_apply, psum, map_sum, map_pow, aeval_X]
  exact sum_congr rfl fun i _ ↦ (pow_mul (MvPolynomial.X i) k m).symm
end PlethysmSemiring

section PlethysmOmega

private noncomputable def symmMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    SymmetricFunction R →+* SymmetricFunction S :=
  (SymmetricFunction.esymmAlgEquiv S).toRingEquiv.toRingHom.comp
    ((MvPolynomial.map f).comp (SymmetricFunction.esymmAlgEquiv R).symm.toRingEquiv.toRingHom)
private lemma symmMap_of_stableEsymm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) :
    symmMap f (DirectSum.of _ n (stableEsymm R n)) = DirectSum.of _ n (stableEsymm S n) := by
  cases n with
  | zero => rw [stableEsymm_zero, SymmetricFunction.of_stableSymmetricOne, map_one,
      stableEsymm_zero, SymmetricFunction.of_stableSymmetricOne]
  | succ r => simp [symmMap, SymmetricFunction.esymmAlgEquiv_symm_of_stableEsymm,
      SymmetricFunction.esymmAlgEquiv_apply, SymmetricFunction.esymmAlgHom_X]
private lemma specialization_symmMap {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : ℕ) (x : SymmetricFunction R) :
    specialization S d (symmMap f x) = MvPolynomial.map f (specialization R d x) := by
  obtain ⟨p, rfl⟩ := (SymmetricFunction.esymmAlgEquiv R).surjective x
  exact DFunLike.congr_fun (show ((specialization S d).toRingHom.comp (symmMap f)).comp
      (SymmetricFunction.esymmAlgEquiv R).toRingEquiv.toRingHom =
      ((MvPolynomial.map f).comp (specialization R d).toRingHom).comp
      (SymmetricFunction.esymmAlgEquiv R).toRingEquiv.toRingHom from MvPolynomial.ringHom_ext
    (fun _ ↦ by simp [symmMap, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes])
    (fun _ ↦ by simp [symmMap, SymmetricFunction.esymmAlgHom_X, map_esymm])) p
private lemma symmMap_of_stableHsymm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) :
    symmMap f (DirectSum.of _ n (stableHsymm R n)) = DirectSum.of _ n (stableHsymm S n) :=
  SymmetricFunction.ext_specialization fun d ↦ by
    rw [specialization_symmMap, SymmetricFunction.specialization_of,
      SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableHsymm,
      coe_stableSymmetricProj_stableHsymm, map_hsymm]
private lemma symmMap_omega {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : SymmetricFunction R) : symmMap f (omega R x) = omega S (symmMap f x) := by
  obtain ⟨p, rfl⟩ := (SymmetricFunction.esymmAlgEquiv R).surjective x
  exact DFunLike.congr_fun (show ((symmMap f).comp (omega R).toRingEquiv.toRingHom).comp
      (SymmetricFunction.esymmAlgEquiv R).toRingEquiv.toRingHom =
      ((omega S).toRingEquiv.toRingHom.comp (symmMap f)).comp
      (SymmetricFunction.esymmAlgEquiv R).toRingEquiv.toRingHom from MvPolynomial.ringHom_ext
    (fun _ ↦ by simp [symmMap, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]) fun r ↦ by
      change symmMap f (omega R (SymmetricFunction.esymmAlgEquiv R (MvPolynomial.X r))) =
        omega S (symmMap f (SymmetricFunction.esymmAlgEquiv R (MvPolynomial.X r)))
      rw [SymmetricFunction.esymmAlgEquiv_apply, SymmetricFunction.esymmAlgHom_X,
        SymmetricFunction.omega_of_stableEsymm, symmMap_of_stableHsymm, symmMap_of_stableEsymm,
        SymmetricFunction.omega_of_stableEsymm]) p
private lemma symmMap_plethysmPsum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {k : ℕ} (hk : 1 ≤ k) (x : SymmetricFunction R) :
    symmMap f (plethysmPsum R k hk x) = plethysmPsum S k hk (symmMap f x) :=
  SymmetricFunction.ext_specialization fun d ↦ by
    rw [specialization_symmMap, specialization_plethysmPsum, specialization_plethysmPsum,
      specialization_symmMap]
    exact DFunLike.congr_fun (show (MvPolynomial.map f).comp (aeval (fun i : Fin d ↦
        (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k)).toRingHom = (aeval (fun i : Fin d ↦
        (MvPolynomial.X i : MvPolynomial (Fin d) S) ^ k)).toRingHom.comp (MvPolynomial.map f) from
      MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)) _

/-- **Commutation of $\omega$ with plethysm by $p_k$ on $e_n$**:
$\omega(e_n \circ p_k) = (-1)^{n(k - 1)} (h_n \circ p_k)$ over any commutative ring `R` and
`1 ≤ k`. -/
theorem omega_plethysmPsum_of_stableEsymm {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    omega R (plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n))) =
      (-1 : R) ^ (n * (k - 1)) • plethysmPsum R k hk (DirectSum.of _ n (stableHsymm R n)) := by
  have hrat : omega ℚ (plethysmPsum ℚ k hk (DirectSum.of _ n (stableEsymm ℚ n))) =
      ((-1 : ℤ) ^ (n * (k - 1))) • plethysmPsum ℚ k hk (DirectSum.of _ n (stableHsymm ℚ n)) := by
    have hq : omega ℚ (plethysmPsum ℚ k hk (DirectSum.of _ n (stableEsymm ℚ n))) =
        (-1 : ℚ) ^ (n * (k - 1)) •
          plethysmPsum ℚ k hk (omega ℚ (DirectSum.of _ n (stableEsymm ℚ n))) := by
      have hf : (DirectSum.of _ n (stableEsymm ℚ n) : SymmetricFunction ℚ) = ∑ mu : n.Partition,
          (stablePsumBasis ℚ n).repr (stableEsymm ℚ n) mu •
            DirectSum.of _ n (stablePsumPartBases ℚ mu) := by
        conv_lhs => rw [← (stablePsumBasis ℚ n).sum_repr (stableEsymm ℚ n)]
        rw [map_sum]; exact sum_congr rfl fun _ _ ↦ by rw [stablePsumBasis_apply, DirectSum.of_smul]
      rw [hf, map_sum, map_sum, map_sum, map_sum, smul_sum]; refine sum_congr rfl fun mu _ ↦ ?_
      rw [map_smul, map_smul, map_smul, map_smul, plethysmPsum_of_stablePsumPart,
        SymmetricFunction.omega_of_stablePsumPart, SymmetricFunction.omega_of_stablePsumPart,
        card_parts_scalePartition, map_smul, plethysmPsum_of_stablePsumPart,
        smul_smul, smul_smul, smul_smul]; congr 1
      have hle := mu.card_parts_le
      rw [show k * n - mu.parts.card = n * (k - 1) + (n - mu.parts.card) by
        zify [hle, hk, hle.trans (Nat.le_mul_of_pos_left n hk)]; ring, pow_add]; ring
    rw [SymmetricFunction.omega_of_stableEsymm] at hq
    rw [← Int.cast_smul_eq_zsmul ℚ]; simpa using hq
  have hint : omega ℤ (plethysmPsum ℤ k hk (DirectSum.of _ n (stableEsymm ℤ n))) =
      ((-1 : ℤ) ^ (n * (k - 1))) • plethysmPsum ℤ k hk (DirectSum.of _ n (stableHsymm ℤ n)) :=
    ((SymmetricFunction.esymmAlgEquiv ℚ).injective.comp ((map_injective (Int.castRingHom ℚ)
      Int.cast_injective).comp (SymmetricFunction.esymmAlgEquiv ℤ).symm.injective)) <| by
      change symmMap (Int.castRingHom ℚ) _ = symmMap (Int.castRingHom ℚ) _
      rw [symmMap_omega, symmMap_plethysmPsum, symmMap_of_stableEsymm, hrat, map_zsmul,
        symmMap_plethysmPsum, symmMap_of_stableHsymm]
  have hR := congrArg (symmMap (Int.castRingHom R)) hint
  rw [symmMap_omega, symmMap_plethysmPsum, symmMap_of_stableEsymm, map_zsmul,
    symmMap_plethysmPsum, symmMap_of_stableHsymm, ← Int.cast_smul_eq_zsmul R] at hR; simpa using hR

/-- **Commutation of $\omega$ with plethysm by $p_k$ on $h_n$**:
$\omega(h_n \circ p_k) = (-1)^{n(k - 1)} (e_n \circ p_k)$ over any commutative ring `R` and
`1 ≤ k`. -/
theorem omega_plethysmPsum_of_stableHsymm {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    omega R (plethysmPsum R k hk (DirectSum.of _ n (stableHsymm R n))) =
      (-1 : R) ^ (n * (k - 1)) • plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) := by
  have h := congrArg (fun x ↦ (-1 : R) ^ (n * (k - 1)) • omega R x)
    (omega_plethysmPsum_of_stableEsymm (R := R) hk n)
  rw [SymmetricFunction.omega_omega, map_smul, smul_smul, ← pow_add, ← two_mul,
    pow_mul (-1 : R) 2 (n * (k - 1)), neg_one_sq, one_pow, one_smul] at h
  exact h.symm
end PlethysmOmega

section GeneratingSeriesSemiring
variable (R : Type*) [CommSemiring R]

/-- **Generating series $E_k(t)$ of plethystic elementary symmetric functions**:
$\sum_{m \ge 0} (e_m \circ p_k) t^m$. -/
noncomputable def seriesPlethysticE (k : ℕ) (hk : 1 ≤ k) : PowerSeries (SymmetricFunction R) :=
  PowerSeries.mk fun m ↦ plethysmPsum R k hk (DirectSum.of _ m (stableEsymm R m))
@[simp, grind =] theorem coeff_seriesPlethysticE (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    PowerSeries.coeff m (seriesPlethysticE R k hk) =
      plethysmPsum R k hk (DirectSum.of _ m (stableEsymm R m)) := PowerSeries.coeff_mk m _
end GeneratingSeriesSemiring

section GeneratingSeriesRing
variable (R : Type*) [CommRing R]

/-- **Generating series $E_k(-t^k)$**: $\sum_{m \ge 0} (-1)^m (e_m \circ p_k) t^{k m}$ in
$\Lambda_R\llbracket t \rrbracket$. -/
noncomputable def seriesPlethysticNegE (k : ℕ) (hk : 1 ≤ k) : PowerSeries (SymmetricFunction R) :=
  PowerSeries.mk fun n ↦ if k ∣ n then (-1 : R) ^ (n / k) •
    plethysmPsum R k hk (DirectSum.of _ (n / k) (stableEsymm R (n / k))) else 0
@[simp, grind =] theorem coeff_seriesPlethysticNegE (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    PowerSeries.coeff n (seriesPlethysticNegE R k hk) =
      if k ∣ n then (-1 : R) ^ (n / k) •
        plethysmPsum R k hk (DirectSum.of _ (n / k) (stableEsymm R (n / k))) else 0 :=
  PowerSeries.coeff_mk n _
theorem coeff_seriesPlethysticNegE_mul (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    PowerSeries.coeff (k * m) (seriesPlethysticNegE R k hk) =
      (-1 : R) ^ m • plethysmPsum R k hk (DirectSum.of _ m (stableEsymm R m)) := by
  rw [coeff_seriesPlethysticNegE, ite_eq_left (dvd_mul_right k m),
    Nat.mul_div_right m (by omega : 0 < k)]
@[simp, grind =] theorem constantCoeff_seriesPlethysticNegE (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.constantCoeff (seriesPlethysticNegE R k hk) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesPlethysticNegE,
    ite_eq_left (dvd_zero k), Nat.zero_div, pow_zero, one_smul, stableEsymm_zero,
    SymmetricFunction.of_stableSymmetricOne, map_one]

private lemma specialization_seriesPlethysticNegE {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    PowerSeries.map (specialization R d).toRingHom (seriesPlethysticNegE R k hk) =
      ∏ i : Fin d, (1 - PowerSeries.C ((MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k) *
        PowerSeries.X ^ k) := by
  rw [show (∏ i : Fin d, (1 - PowerSeries.C ((MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k) *
      PowerSeries.X ^ k)) = ∏ i : Fin d, (1 + PowerSeries.C (-(MvPolynomial.X i :
      MvPolynomial (Fin d) R) ^ k) * PowerSeries.X ^ k) from
      prod_congr rfl fun _ _ ↦ by simp [sub_eq_add_neg], prod_one_add]
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, coeff_seriesPlethysticNegE, map_sum]
  have hterm (s : Finset (Fin d)) :
      (∏ i ∈ s, (PowerSeries.C (-(MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k) *
          PowerSeries.X ^ k)).coeff n =
        if s.card * k = n then (-1 : R) ^ s.card • aeval
            (fun i : Fin d ↦ (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k)
            (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin d) R)) else 0 := by
    rw [show (∏ i ∈ s, (PowerSeries.C (-(MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k) *
          PowerSeries.X ^ k)) = PowerSeries.C ((-1 : R) ^ s.card • aeval
            (fun i : Fin d ↦ (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k)
            (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin d) R))) *
          PowerSeries.X ^ (s.card * k) from by
        rw [prod_mul_distrib, prod_const, ← pow_mul, mul_comm k s.card,
          ← map_prod PowerSeries.C _ s, show (∏ i ∈ s, (-(MvPolynomial.X i :
            MvPolynomial (Fin d) R) ^ k)) = (-1 : MvPolynomial (Fin d) R) ^ s.card *
            ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k from by
            simp_rw [← neg_one_mul ((MvPolynomial.X _ : MvPolynomial (Fin d) R) ^ k),
              prod_mul_distrib, prod_const],
          Algebra.smul_def, map_pow, map_neg, map_one, map_prod]; simp,
      PowerSeries.coeff_C_mul_X_pow]; exact if_congr eq_comm rfl rfl
  simp_rw [hterm, ← sum_filter]
  by_cases hkn : k ∣ n
  · rw [ite_eq_left hkn, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul,
      specialization_plethysmPsum, SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stableEsymm, esymm, map_sum, smul_sum]
    have hcard_iff (s : Finset (Fin d)) : s.card * k = n ↔ s.card = n / k := by
      obtain ⟨m, rfl⟩ := hkn; rw [Nat.mul_div_right m (by omega : 0 < k), mul_comm k m]
      exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) h, fun h ↦ by rw [h]⟩
    rw [show powersetCard (n / k) (univ : Finset (Fin d)) = (univ : Finset (Fin d)).powerset.filter
      (fun s ↦ s.card * k = n) from by ext s; simp [mem_powersetCard, hcard_iff]]
    exact sum_congr rfl fun s hs ↦ by rw [(hcard_iff s).mp (mem_filter.mp hs).2]
  · rw [ite_eq_right hkn, map_zero]; symm
    exact sum_eq_zero fun s hs ↦
      False.elim (hkn ⟨s.card, (mem_filter.mp hs).2.symm.trans (mul_comm _ _)⟩)

/-- **Generating-series factorization of Petrie symmetric functions** (`§2.3`, `§7`):
$G(k; t) = H(t) \cdot E_k(-t^k)$ in $\Lambda_R\llbracket t \rrbracket$ for $1 \le k$. -/
theorem seriesPetrie_eq_seriesH_mul_seriesPlethysticNegE {k : ℕ} (hk : 1 ≤ k) :
    seriesPetrie R k =
      seriesH (AlgHom.id R (SymmetricFunction R)) * seriesPlethysticNegE R k hk := by
  refine PowerSeries.ext fun n ↦ SymmetricFunction.ext_specialization fun d ↦ ?_
  have hps : PowerSeries.map (specialization R d).toRingHom (seriesPetrie R k) =
      PowerSeries.map (specialization R d).toRingHom
        (seriesH (AlgHom.id R (SymmetricFunction R)) * seriesPlethysticNegE R k hk) := by
    rw [map_mul, specialization_seriesPlethysticNegE R hk d,
      show PowerSeries.map (specialization R d).toRingHom (seriesPetrie R k) = ∏ i : Fin d,
        PowerSeries.mk (fun r ↦ if r < k then (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ r
          else 0) from by rw [← mk_specialization_petrieSymmetric (R := R) hk d]; ext m; simp,
      show PowerSeries.map (specialization R d).toRingHom
          (seriesH (AlgHom.id R (SymmetricFunction R))) =
        ∏ i : Fin d, PowerSeries.mk (fun r ↦ (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ r)
        from by rw [← mk_hsymm_eq_prod_mk_pow (σ := Fin d) R]; ext m; simp, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ (PowerSeries.ext fun r ↦ ?_).symm
    rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_C]
    split_ifs with hr1 hr2
    · exfalso; omega
    · rw [PowerSeries.coeff_mk, ← pow_add, Nat.sub_add_cancel hr1, sub_self]
    · rw [sub_zero]
    · exfalso; omega
  simpa only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coeff_seriesPetrie] using congrArg (PowerSeries.coeff n) hps

/-- **Reciprocal plethystic generating-series identity**: $E(-t) \cdot G(k; t) = E_k(-t^k)$. -/
theorem seriesNegE_mul_seriesPetrie {k : ℕ} (hk : 1 ≤ k) :
    seriesNegE (AlgHom.id R (SymmetricFunction R)) * seriesPetrie R k =
      seriesPlethysticNegE R k hk := by
  rw [seriesPetrie_eq_seriesH_mul_seriesPlethysticNegE R hk, ← mul_assoc,
    SymmetricFunction.seriesNegE_mul_seriesH, one_mul]

/-- **Degree-$n$ plethystic convolution for $G(k, n)$**: for $1 \le k$ and $n \in \mathbb{N}$,
$$G(k, n) = \sum_{m = 0}^{\lfloor n/k \rfloor} (-1)^m h_{n - k m} \cdot (e_m \circ p_k).$$ -/
theorem petrieSymmetric_eq_sum_range_stableHsymm_mul_plethysmPsum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    petrieSymmetric R k n =
      ∑ m ∈ range (n / k + 1), (-1 : R) ^ m •
        (DirectSum.of _ (n - k * m) (stableHsymm R (n - k * m)) *
          plethysmPsum R k hk (DirectSum.of _ m (stableEsymm R m))) := by
  have hcoeff := congrArg (PowerSeries.coeff n)
    (seriesPetrie_eq_seriesH_mul_seriesPlethysticNegE R hk)
  rw [coeff_seriesPetrie, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  rw [hcoeff]; simp_rw [Prod.fst_swap, Prod.snd_swap, SymmetricFunction.coeff_seriesH,
    AlgHom.id_apply, coeff_seriesPlethysticNegE, mul_ite, mul_zero, ← sum_filter]
  refine sum_bij (fun j _ ↦ j / k) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun m hm ↦ ?_) (fun j hj ↦ ?_)
  · rw [mem_filter, mem_range] at hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp hj.1)))
  · obtain ⟨m₁, rfl⟩ := (mem_filter.mp hj₁).2; obtain ⟨m₂, rfl⟩ := (mem_filter.mp hj₂).2
    rw [Nat.mul_div_right m₁ (by omega : 0 < k), Nat.mul_div_right m₂ (by omega : 0 < k)] at heq
    rw [heq]
  · rw [mem_range, Nat.lt_succ_iff] at hm
    refine ⟨k * m, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), dvd_mul_right k m⟩,
      Nat.mul_div_right m (by omega : 0 < k)⟩
    exact (mul_comm k m ▸ Nat.mul_le_mul_right k hm).trans (Nat.div_mul_le_self n k)
  · obtain ⟨m, rfl⟩ := (mem_filter.mp hj).2
    rw [Nat.mul_div_right m (by omega : 0 < k), mul_smul_comm]

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, $G(2, 2) = e_2 \ne h_2 =
G(3, 2)$ in $\Lambda_R^2$. -/
theorem stablePetrieSymmetric_two_two_ne_three_two [Nontrivial R] :
    stablePetrieSymmetric R 2 2 ≠ stablePetrieSymmetric R 3 2 := by
  rw [stablePetrieSymmetric_two, stablePetrieSymmetric_of_gt R (by decide : 2 < 3)]
  exact stableEsymm_two_ne_stableHsymm_two R
end GeneratingSeriesRing
end Papers.arxiv_2509_16872
end
