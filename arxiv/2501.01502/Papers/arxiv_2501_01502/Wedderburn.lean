module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Willenborg,
   "Block components of generalized quaternion group codes",
   arXiv:2501.01502 (v1), https://arxiv.org/abs/2501.01502. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01502.BlockHomA
public import Papers.arxiv_2501_01502.BlockHomB

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Wedderburn Decomposition of $\mathbb{F}_q[Q_{4n}]$ (`arXiv:2501.01502v1`)

This module constructs the explicit Wedderburn $F$-algebra isomorphism
$$\rho : F[Q_{4n}] \xrightarrow{\sim} \left(\bigoplus_{j=1}^{r+s} A_j\right) \oplus
  \left(\bigoplus_{i=1}^{t+k} B_i\right)$$
from Section 1 of Nadja Willenborg, *"Block components of generalized quaternion group codes"*
(`arXiv:2501.01502v1`), proves that $\rho$ maps the central block idempotents $e_j$ and $e'_i$
to the standard unit basis elements (`\eqref{eq:idemj}`, `\eqref{eq:idemi}`), establishes their
idempotence and mutual orthogonality, and provides block-evaluation lemmas for all seven
simple and product component families.

## Main declarations

- `Papers.arxiv_2501_01502.wedderburnTau`, `Papers.arxiv_2501_01502.wedderburnEta`: the
  component $F$-algebra homomorphisms $\tau_j : F[Q_{4n}] \to_a[F] A_j$ and
  $\eta_i : F[Q_{4n}] \to_a[F] B_i$.
- `Papers.arxiv_2501_01502.wedderburnHom`, `Papers.arxiv_2501_01502.finrank_wedderburnAlgebra`,
  `Papers.arxiv_2501_01502.wedderburnEquiv`: the Wedderburn $F$-algebra isomorphism $\rho$.
- `Papers.arxiv_2501_01502.wedderburnEquiv_symm_single_left`,
  `Papers.arxiv_2501_01502.wedderburnEquiv_symm_single_right`: recovery of $e_j$ and $e'_i$ as
  $\rho^{-1}(0, \dots, \mathrm{id}_{A_j}, \dots, 0)$ and
  $\rho^{-1}(0, \dots, \mathrm{id}_{B_i}, \dots, 0)$.

## Source correspondence

- `CBCrypto_the_really_current_filenew.tex`:
  - Section 1 (`\eqref{eq:idemj}`, `\eqref{eq:idemi}`, map $\rho$):
    `Papers.arxiv_2501_01502.wedderburnEquiv`,
    `Papers.arxiv_2501_01502.wedderburnEquiv_symm_single_left`,
    `Papers.arxiv_2501_01502.wedderburnEquiv_symm_single_right`.

## Formalization Notes

- In Section 1 (line 320), for $1 \le i \le \mu(n)$ when $-1$ is not a square in $\mathbb{F}_q$
  (i.e. $q \equiv 3 \pmod 4$), the block $B_i$ is $\mathbb{F}_q[y]/(y^2 + 1)$ rather than
  $\mathbb{F}_q \oplus \mathbb{F}_q$; `Papers.arxiv_2501_01502.wedderburnEta` uses
  `Papers.arxiv_2501_01502.etaQuadHom` in that case.
-/

@[expose] public section

open scoped Polynomial IntermediateField BigOperators

namespace Papers.arxiv_2501_01502

section WedderburnIso

variable {F : Type*} [Field F]

/-- Component $F$-algebra homomorphism $\tau_j : F[Q_{4n}] \to_a[F] A_j$ for $0 \le j < r + s$. -/
noncomputable def wedderburnTau {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) :
    QGroupAlg F n →ₐ[F] BlockAlgA S j :=
  if hj : (j : ℕ) < delta n then
    (blockAlgAEquivProd S j hj).symm.toAlgHom.comp (tauProdHom S j hj)
  else if hj2 : (j : ℕ) < S.r then
    (blockAlgAEquivMat S j hj).symm.toAlgHom.comp (tauMatSelfHom hn h2n S j hj hj2)
  else
    (blockAlgAEquivMat S j hj).symm.toAlgHom.comp (tauMatPairHom hn S j (not_lt.mp hj2))

/-- Component $F$-algebra homomorphism $\eta_i : F[Q_{4n}] \to_a[F] B_i$ for $0 \le i < t + k$. -/
noncomputable def wedderburnEta [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) :
    QGroupAlg F n →ₐ[F] BlockAlgB S i :=
  if hi : (i : ℕ) < mu n then
    @dite _ (IsSquare (-1 : F)) (Classical.propDecidable _)
      (fun hq ↦ (blockAlgBEquivProd S i hi hq).symm.toAlgHom.comp (etaProdHom S i hi hq))
      (fun hq ↦ (blockAlgBEquivQuad S i hi hq).symm.toAlgHom.comp (etaQuadHom S i hi))
  else if hi2 : (i : ℕ) < S.t then
    (blockAlgBEquivMat S i hi).symm.toAlgHom.comp (etaMatSelfHom hn h2n S i hi hi2)
  else
    (blockAlgBEquivMat S i hi).symm.toAlgHom.comp (etaMatPairHom hn S i (not_lt.mp hi2))

/-- The Wedderburn $F$-algebra homomorphism
$\rho : F[Q_{4n}] \to_a[F] \left(\bigoplus_{j=1}^{r+s} A_j\right) \oplus
  \left(\bigoplus_{i=1}^{t+k} B_i\right)$. -/
noncomputable def wedderburnHom [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) :
    QGroupAlg F n →ₐ[F] WedderburnAlgebra S :=
  (AlgHom.pi (wedderburnTau hn h2n S)).prod (AlgHom.pi (wedderburnEta hn h2n S))

@[simp]
theorem wedderburnHom_apply [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (w : QGroupAlg F n) :
    wedderburnHom hn h2n S w =
      (fun j ↦ wedderburnTau hn h2n S j w, fun i ↦ wedderburnEta hn h2n S i w) := rfl

private lemma wedderburnTau_surjective {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) :
    Function.Surjective (wedderburnTau hn h2n S j) := by
  dsimp only [wedderburnTau]
  by_cases hj : (j : ℕ) < delta n
  · rw [dite_eq_left hj]
    exact (blockAlgAEquivProd S j hj).symm.surjective.comp (tauProdHom_surjective h2n S j hj)
  · rw [dite_eq_right hj]
    by_cases hj2 : (j : ℕ) < S.r
    · rw [dite_eq_left hj2]
      exact (blockAlgAEquivMat S j hj).symm.surjective.comp
        (tauMatSelfHom_surjective hn h2n S j hj hj2)
    · rw [dite_eq_right hj2]
      exact (blockAlgAEquivMat S j hj).symm.surjective.comp
        (tauMatPairHom_surjective hn h2n S j (not_lt.mp hj2))

private lemma wedderburnEta_surjective [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) :
    Function.Surjective (wedderburnEta hn h2n S i) := by
  dsimp only [wedderburnEta]
  by_cases hi : (i : ℕ) < mu n
  · rw [dite_eq_left hi]
    by_cases hq : IsSquare (-1 : F)
    · rw [dite_eq_left hq]
      exact (blockAlgBEquivProd S i hi hq).symm.surjective.comp
        (etaProdHom_surjective h2n S i hi hq)
    · rw [dite_eq_right hq]
      exact (blockAlgBEquivQuad S i hi hq).symm.surjective.comp (etaQuadHom_surjective S i hi)
  · rw [dite_eq_right hi]
    by_cases hi2 : (i : ℕ) < S.t
    · rw [dite_eq_left hi2]
      exact (blockAlgBEquivMat S i hi).symm.surjective.comp
        (etaMatSelfHom_surjective hn h2n S i hi hi2)
    · rw [dite_eq_right hi2]
      exact (blockAlgBEquivMat S i hi).symm.surjective.comp
        (etaMatPairHom_surjective hn h2n S i (not_lt.mp hi2))

/-- Evaluation of $\tau_{j'}$ on $e_j$: equals $1$ if $j' = j$ and $0$ otherwise. -/
theorem wedderburnTau_blockIdemA {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j j' : Fin (S.r + S.s)) :
    wedderburnTau hn h2n S j' (blockIdemA S j) = if j' = j then 1 else 0 := by
  classical
  have hfj_mem := f_mem_allFactorsList S j
  by_cases hj : (j : ℕ) < S.r
  · rw [blockIdemA_of_lt_r S j hj, idemF_def]
    dsimp only [wedderburnTau]
    by_cases hj1 : (j' : ℕ) < delta n
    · rw [dite_eq_left hj1, AlgHom.comp_apply, tauProdHom_idem hn h2n S j' hj1 hfj_mem]
      by_cases heq : j' = j
      · rw [ite_eq_left heq, ite_eq_left (congrArg S.f heq.symm), map_one]
      · rw [ite_eq_right heq, ite_eq_right (fun h ↦ heq ((f_eq_iff hn h2n S j j').mp h).symm),
          map_zero]
    · rw [dite_eq_right hj1]
      by_cases hj2 : (j' : ℕ) < S.r
      · rw [dite_eq_left hj2, AlgHom.comp_apply, tauMatSelfHom_idem hn h2n S j' hj1 hj2 hfj_mem]
        by_cases heq : j' = j
        · rw [ite_eq_left heq, ite_eq_left (congrArg S.f heq.symm), map_one]
        · rw [ite_eq_right heq, ite_eq_right (fun h ↦ heq ((f_eq_iff hn h2n S j j').mp h).symm),
            map_zero]
      · have hj'ge : S.r ≤ (j' : ℕ) := not_lt.mp hj2
        have hne1 : S.f j ≠ S.f j' := fun h ↦ by
          have := congrArg Fin.val ((f_eq_iff hn h2n S j j').mp h); omega
        have hne2 : S.f j ≠ reciprocal (S.f j') := f_ne_reciprocal_f_of_lt_r hn h2n S hj hj'ge
        have hne_jj' : j' ≠ j := fun h ↦ by subst h; omega
        rw [dite_eq_right hj2, ite_eq_right hne_jj', AlgHom.comp_apply,
          tauMatPairHom_idem hn h2n S j' hj'ge hfj_mem, ite_eq_right hne1, ite_eq_right hne2]
        have h0 : diagMat (0 : blockFieldF S j') 0 = 0 := by
          ext r c; fin_cases r <;> fin_cases c <;> simp
        rw [h0, map_zero]
  · have hj_ge : S.r ≤ (j : ℕ) := not_lt.mp hj
    have hrfj_mem := reciprocal_f_mem_allFactorsList S j hj_ge
    rw [blockIdemA_of_r_le S j hj_ge, idemF_def, idemFRec_def]
    dsimp only [wedderburnTau]
    by_cases hj1 : (j' : ℕ) < delta n
    · have hne_jj' : j' ≠ j := fun h ↦ by subst h; have := S.delta_le_r; omega
      have hne1 : S.f j ≠ S.f j' := fun h ↦ hne_jj' ((f_eq_iff hn h2n S j j').mp h).symm
      have hne2 : reciprocal (S.f j) ≠ S.f j' :=
        (f_ne_reciprocal_f_of_lt_r hn h2n S (lt_of_lt_of_le hj1 S.delta_le_r) hj_ge).symm
      rw [dite_eq_left hj1, ite_eq_right hne_jj', map_add, AlgHom.comp_apply, AlgHom.comp_apply,
        tauProdHom_idem hn h2n S j' hj1 hfj_mem, tauProdHom_idem hn h2n S j' hj1 hrfj_mem,
        ite_eq_right hne1, ite_eq_right hne2, map_zero, add_zero]
    · rw [dite_eq_right hj1]
      by_cases hj2 : (j' : ℕ) < S.r
      · have hne_jj' : j' ≠ j := fun h ↦ by subst h; omega
        have hne1 : S.f j ≠ S.f j' := fun h ↦ hne_jj' ((f_eq_iff hn h2n S j j').mp h).symm
        have hne2 : reciprocal (S.f j) ≠ S.f j' :=
          (f_ne_reciprocal_f_of_lt_r hn h2n S hj2 hj_ge).symm
        rw [dite_eq_left hj2, ite_eq_right hne_jj', map_add, AlgHom.comp_apply, AlgHom.comp_apply,
          tauMatSelfHom_idem hn h2n S j' hj1 hj2 hfj_mem,
          tauMatSelfHom_idem hn h2n S j' hj1 hj2 hrfj_mem,
          ite_eq_right hne1, ite_eq_right hne2, map_zero, add_zero]
      · have hj'ge : S.r ≤ (j' : ℕ) := not_lt.mp hj2
        rw [dite_eq_right hj2, map_add, AlgHom.comp_apply, AlgHom.comp_apply,
          tauMatPairHom_idem hn h2n S j' hj'ge hfj_mem,
          tauMatPairHom_idem hn h2n S j' hj'ge hrfj_mem]
        by_cases heq : j' = j
        · subst heq
          have hne := f_ne_reciprocal_f_of_r_le hn h2n S j' hj_ge
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_right hne,
            ite_eq_left rfl]
          have h1 : diagMat (1 : blockFieldF S j') 0 + diagMat 0 1 = 1 := by
            ext r c; fin_cases r <;> fin_cases c <;> simp
          rw [← map_add, h1, map_one]
        · have hne1 : S.f j ≠ S.f j' := fun h ↦ heq ((f_eq_iff hn h2n S j j').mp h).symm
          have hne4 : reciprocal (S.f j) ≠ reciprocal (S.f j') := fun h ↦
            hne1 (reciprocal_f_inj hn S h)
          have hne2 : S.f j ≠ reciprocal (S.f j') :=
            f_ne_reciprocal_f_of_r_le_ne hn h2n S hj_ge hj'ge
          have hne3 : reciprocal (S.f j) ≠ S.f j' :=
            (f_ne_reciprocal_f_of_r_le_ne hn h2n S hj'ge hj_ge).symm
          rw [ite_eq_right heq, ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3,
            ite_eq_right hne4]
          have h0 : diagMat (0 : blockFieldF S j') 0 + diagMat 0 0 = 0 := by
            ext r c; fin_cases r <;> fin_cases c <;> simp
          rw [← map_add, h0, map_zero]

/-- Evaluation of $\eta_i$ on $e_j$: always $0$. -/
theorem wedderburnEta_blockIdemA [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) (i : Fin (S.t + S.k)) :
    wedderburnEta hn h2n S i (blockIdemA S j) = 0 := by
  have eval_of_f : ∀ {h : F[X]}, h ∈ allFactorsList S →
      (∀ i' : Fin (S.t + S.k), h ≠ S.g i' ∧ h ≠ reciprocal (S.g i')) →
      wedderburnEta hn h2n S i (cyclicToQAlg F n (genIdem F (2 * n) h)) = 0 := by
    intro h hh hne
    dsimp only [wedderburnEta]
    by_cases hi : (i : ℕ) < mu n
    · rw [dite_eq_left hi]
      by_cases hq : IsSquare (-1 : F)
      · rw [dite_eq_left hq, AlgHom.comp_apply, etaProdHom_idem hn h2n S i hi hq hh,
          ite_eq_right (hne i).1, map_zero]
      · rw [dite_eq_right hq, AlgHom.comp_apply, etaQuadHom_idem hn h2n S i hi hh,
          ite_eq_right (hne i).1, map_zero]
    · rw [dite_eq_right hi]
      by_cases hi2 : (i : ℕ) < S.t
      · rw [dite_eq_left hi2, AlgHom.comp_apply, etaMatSelfHom_idem hn h2n S i hi hi2 hh,
          ite_eq_right (hne i).1, map_zero]
      · rw [dite_eq_right hi2, AlgHom.comp_apply, etaMatPairHom_idem hn h2n S i (not_lt.mp hi2) hh,
          ite_eq_right (hne i).1, ite_eq_right (hne i).2]
        have h0 : diagMat (0 : blockFieldL S i) 0 = 0 := by
          ext r c; fin_cases r <;> fin_cases c <;> simp
        rw [h0, map_zero]
  by_cases hj : (j : ℕ) < S.r
  · rw [blockIdemA_of_lt_r S j hj, idemF_def]
    exact eval_of_f (f_mem_allFactorsList S j) (f_ne_g_and_reciprocal_g hn h2n S j)
  · have hj_ge : S.r ≤ (j : ℕ) := not_lt.mp hj
    rw [blockIdemA_of_r_le S j hj_ge, map_add, idemF_def, idemFRec_def,
      eval_of_f (f_mem_allFactorsList S j) (f_ne_g_and_reciprocal_g hn h2n S j),
      eval_of_f (reciprocal_f_mem_allFactorsList S j hj_ge) (fun i' ↦ by
        obtain ⟨h1, h2⟩ := f_ne_g_and_reciprocal_g hn h2n S j i'
        have hf0 := f_coeff_zero_ne_zero hn S j
        have hg0 := g_coeff_zero_ne_zero hn S i'
        refine ⟨fun heq ↦ h2 ?_, fun heq ↦ h1 ?_⟩
        · have h := congrArg reciprocal heq
          rwa [reciprocal_reciprocal (S.f_monic j) hf0] at h
        · have h := congrArg reciprocal heq
          rwa [reciprocal_reciprocal (S.f_monic j) hf0,
            reciprocal_reciprocal (S.g_monic i') hg0] at h),
      add_zero]

/-- Evaluation of $\tau_j$ on $e'_i$: always $0$. -/
theorem wedderburnTau_blockIdemB {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) (j : Fin (S.r + S.s)) :
    wedderburnTau hn h2n S j (blockIdemB S i) = 0 := by
  have eval_of_g : ∀ {h : F[X]}, h ∈ allFactorsList S →
      (∀ j' : Fin (S.r + S.s), h ≠ S.f j' ∧ h ≠ reciprocal (S.f j')) →
      wedderburnTau hn h2n S j (cyclicToQAlg F n (genIdem F (2 * n) h)) = 0 := by
    intro h hh hne
    dsimp only [wedderburnTau]
    by_cases hj : (j : ℕ) < delta n
    · rw [dite_eq_left hj, AlgHom.comp_apply, tauProdHom_idem hn h2n S j hj hh,
        ite_eq_right (hne j).1, map_zero]
    · rw [dite_eq_right hj]
      by_cases hj2 : (j : ℕ) < S.r
      · rw [dite_eq_left hj2, AlgHom.comp_apply, tauMatSelfHom_idem hn h2n S j hj hj2 hh,
          ite_eq_right (hne j).1, map_zero]
      · rw [dite_eq_right hj2, AlgHom.comp_apply, tauMatPairHom_idem hn h2n S j (not_lt.mp hj2) hh,
          ite_eq_right (hne j).1, ite_eq_right (hne j).2]
        have h0 : diagMat (0 : blockFieldF S j) 0 = 0 := by
          ext r c; fin_cases r <;> fin_cases c <;> simp
        rw [h0, map_zero]
  by_cases hi : (i : ℕ) < S.t
  · rw [blockIdemB_of_lt_t S i hi, idemG_def]
    exact eval_of_g (g_mem_allFactorsList S i) (fun j' ↦ by
      obtain ⟨h1, h2⟩ := f_ne_g_and_reciprocal_g hn h2n S j' i
      refine ⟨h1.symm, fun heq ↦ ?_⟩
      have hf0 := f_coeff_zero_ne_zero hn S j'
      have h := congrArg reciprocal heq
      rw [reciprocal_reciprocal (S.f_monic j') hf0] at h
      exact h2 h.symm)
  · have hi_ge : S.t ≤ (i : ℕ) := not_lt.mp hi
    rw [blockIdemB_of_t_le S i hi_ge, map_add, idemG_def, idemGRec_def,
      eval_of_g (g_mem_allFactorsList S i) (fun j' ↦ by
        obtain ⟨h1, h2⟩ := f_ne_g_and_reciprocal_g hn h2n S j' i
        refine ⟨h1.symm, fun heq ↦ ?_⟩
        have hf0 := f_coeff_zero_ne_zero hn S j'
        have h := congrArg reciprocal heq
        rw [reciprocal_reciprocal (S.f_monic j') hf0] at h
        exact h2 h.symm),
      eval_of_g (reciprocal_g_mem_allFactorsList S i hi_ge) (fun j' ↦ by
        obtain ⟨h1, h2⟩ := f_ne_g_and_reciprocal_g hn h2n S j' i
        refine ⟨h2.symm, fun heq ↦ ?_⟩
        have hf0 := f_coeff_zero_ne_zero hn S j'
        have hg0 := g_coeff_zero_ne_zero hn S i
        have h := congrArg reciprocal heq
        rw [reciprocal_reciprocal (S.g_monic i) hg0,
          reciprocal_reciprocal (S.f_monic j') hf0] at h
        exact h1 h.symm),
      add_zero]

/-- Evaluation of $\eta_{i'}$ on $e'_i$: equals $1$ if $i' = i$ and $0$ otherwise. -/
theorem wedderburnEta_blockIdemB [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i i' : Fin (S.t + S.k)) :
    wedderburnEta hn h2n S i' (blockIdemB S i) = if i' = i then 1 else 0 := by
  classical
  have hgi_mem := g_mem_allFactorsList S i
  by_cases hi : (i : ℕ) < S.t
  · rw [blockIdemB_of_lt_t S i hi, idemG_def]
    dsimp only [wedderburnEta]
    by_cases hi1 : (i' : ℕ) < mu n
    · rw [dite_eq_left hi1]
      by_cases hq : IsSquare (-1 : F)
      · rw [dite_eq_left hq, AlgHom.comp_apply, etaProdHom_idem hn h2n S i' hi1 hq hgi_mem]
        by_cases heq : i' = i
        · rw [ite_eq_left heq, ite_eq_left (congrArg S.g heq.symm), map_one]
        · rw [ite_eq_right heq, ite_eq_right (fun h ↦ heq ((g_eq_iff hn h2n S i i').mp h).symm),
            map_zero]
      · rw [dite_eq_right hq, AlgHom.comp_apply, etaQuadHom_idem hn h2n S i' hi1 hgi_mem]
        by_cases heq : i' = i
        · rw [ite_eq_left heq, ite_eq_left (congrArg S.g heq.symm), map_one]
        · rw [ite_eq_right heq, ite_eq_right (fun h ↦ heq ((g_eq_iff hn h2n S i i').mp h).symm),
            map_zero]
    · rw [dite_eq_right hi1]
      by_cases hi2 : (i' : ℕ) < S.t
      · rw [dite_eq_left hi2, AlgHom.comp_apply, etaMatSelfHom_idem hn h2n S i' hi1 hi2 hgi_mem]
        by_cases heq : i' = i
        · rw [ite_eq_left heq, ite_eq_left (congrArg S.g heq.symm), map_one]
        · rw [ite_eq_right heq, ite_eq_right (fun h ↦ heq ((g_eq_iff hn h2n S i i').mp h).symm),
            map_zero]
      · have hi'ge : S.t ≤ (i' : ℕ) := not_lt.mp hi2
        have hne1 : S.g i ≠ S.g i' := fun h ↦ by
          have := congrArg Fin.val ((g_eq_iff hn h2n S i i').mp h); omega
        have hne2 : S.g i ≠ reciprocal (S.g i') := g_ne_reciprocal_g_of_lt_t hn h2n S hi hi'ge
        have hne_ii' : i' ≠ i := fun h ↦ by subst h; omega
        rw [dite_eq_right hi2, ite_eq_right hne_ii', AlgHom.comp_apply,
          etaMatPairHom_idem hn h2n S i' hi'ge hgi_mem, ite_eq_right hne1, ite_eq_right hne2]
        have h0 : diagMat (0 : blockFieldL S i') 0 = 0 := by
          ext r c; fin_cases r <;> fin_cases c <;> simp
        rw [h0, map_zero]
  · have hi_ge : S.t ≤ (i : ℕ) := not_lt.mp hi
    have hrgi_mem := reciprocal_g_mem_allFactorsList S i hi_ge
    rw [blockIdemB_of_t_le S i hi_ge, idemG_def, idemGRec_def]
    dsimp only [wedderburnEta]
    by_cases hi1 : (i' : ℕ) < mu n
    · have hne_ii' : i' ≠ i := fun h ↦ by subst h; have := S.mu_le_t; omega
      have hne1 : S.g i ≠ S.g i' := fun h ↦ hne_ii' ((g_eq_iff hn h2n S i i').mp h).symm
      have hne2 : reciprocal (S.g i) ≠ S.g i' :=
        (g_ne_reciprocal_g_of_lt_t hn h2n S (lt_of_lt_of_le hi1 S.mu_le_t) hi_ge).symm
      rw [dite_eq_left hi1, ite_eq_right hne_ii']
      by_cases hq : IsSquare (-1 : F)
      · rw [dite_eq_left hq, map_add, AlgHom.comp_apply, AlgHom.comp_apply,
          etaProdHom_idem hn h2n S i' hi1 hq hgi_mem,
          etaProdHom_idem hn h2n S i' hi1 hq hrgi_mem,
          ite_eq_right hne1, ite_eq_right hne2, map_zero, add_zero]
      · rw [dite_eq_right hq, map_add, AlgHom.comp_apply, AlgHom.comp_apply,
          etaQuadHom_idem hn h2n S i' hi1 hgi_mem,
          etaQuadHom_idem hn h2n S i' hi1 hrgi_mem,
          ite_eq_right hne1, ite_eq_right hne2, map_zero, add_zero]
    · rw [dite_eq_right hi1]
      by_cases hi2 : (i' : ℕ) < S.t
      · have hne_ii' : i' ≠ i := fun h ↦ by subst h; omega
        have hne1 : S.g i ≠ S.g i' := fun h ↦ hne_ii' ((g_eq_iff hn h2n S i i').mp h).symm
        have hne2 : reciprocal (S.g i) ≠ S.g i' :=
          (g_ne_reciprocal_g_of_lt_t hn h2n S hi2 hi_ge).symm
        rw [dite_eq_left hi2, ite_eq_right hne_ii', map_add, AlgHom.comp_apply, AlgHom.comp_apply,
          etaMatSelfHom_idem hn h2n S i' hi1 hi2 hgi_mem,
          etaMatSelfHom_idem hn h2n S i' hi1 hi2 hrgi_mem,
          ite_eq_right hne1, ite_eq_right hne2, map_zero, add_zero]
      · have hi'ge : S.t ≤ (i' : ℕ) := not_lt.mp hi2
        rw [dite_eq_right hi2, map_add, AlgHom.comp_apply, AlgHom.comp_apply,
          etaMatPairHom_idem hn h2n S i' hi'ge hgi_mem,
          etaMatPairHom_idem hn h2n S i' hi'ge hrgi_mem]
        by_cases heq : i' = i
        · subst heq
          have hne := g_ne_reciprocal_g_of_t_le hn h2n S i' hi_ge
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_right hne,
            ite_eq_left rfl]
          have h1 : diagMat (1 : blockFieldL S i') 0 + diagMat 0 1 = 1 := by
            ext r c; fin_cases r <;> fin_cases c <;> simp
          rw [← map_add, h1, map_one]
        · have hne1 : S.g i ≠ S.g i' := fun h ↦ heq ((g_eq_iff hn h2n S i i').mp h).symm
          have hne4 : reciprocal (S.g i) ≠ reciprocal (S.g i') := fun h ↦
            hne1 (reciprocal_g_inj hn S h)
          have hne2 : S.g i ≠ reciprocal (S.g i') :=
            g_ne_reciprocal_g_of_t_le_ne hn h2n S hi_ge hi'ge
          have hne3 : reciprocal (S.g i) ≠ S.g i' :=
            (g_ne_reciprocal_g_of_t_le_ne hn h2n S hi'ge hi_ge).symm
          rw [ite_eq_right heq, ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3,
            ite_eq_right hne4]
          have h0 : diagMat (0 : blockFieldL S i') 0 + diagMat 0 0 = 0 := by
            ext r c; fin_cases r <;> fin_cases c <;> simp
          rw [← map_add, h0, map_zero]

private lemma finite_blockAlgA {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) : Module.Finite F (BlockAlgA S j) := by
  by_cases hj : (j : ℕ) < delta n
  · exact Module.Finite.equiv (blockAlgAEquivProd S j hj).symm.toLinearEquiv
  · exact Module.Finite.equiv (blockAlgAEquivMat S j hj).symm.toLinearEquiv

private lemma finite_blockAlgB {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) : Module.Finite F (BlockAlgB S i) := by
  by_cases hi : (i : ℕ) < mu n
  · by_cases hq : IsSquare (-1 : F)
    · exact Module.Finite.equiv (blockAlgBEquivProd S i hi hq).symm.toLinearEquiv
    · have hne : ((Polynomial.X : F[X]) ^ 2 + 1) ≠ 0 := by
        intro h0
        have hd := congrArg Polynomial.natDegree h0
        simp at hd
      have hfinQ : Module.Finite F (QuadNegOneField F) :=
        Module.Finite.of_basis (AdjoinRoot.powerBasis hne).basis
      exact Module.Finite.equiv (blockAlgBEquivQuad S i hi hq).symm.toLinearEquiv
  · exact Module.Finite.equiv (blockAlgBEquivMat S i hi).symm.toLinearEquiv

private lemma finrank_blockAlgA {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) :
    Module.finrank F (BlockAlgA S j) =
      if (j : ℕ) < S.r then 2 * (S.f j).natDegree else 4 * (S.f j).natDegree := by
  by_cases hj : (j : ℕ) < delta n
  · have hjr : (j : ℕ) < S.r := lt_of_lt_of_le hj S.delta_le_r
    rw [ite_eq_left hjr, (blockAlgAEquivProd S j hj).toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_self]
    have hdeg : (S.f j).natDegree = 1 := by
      by_cases hj0 : (j : ℕ) = 0
      · have h0lt : 0 < S.r + S.s :=
          lt_of_lt_of_le (delta_pos n) (Nat.le_add_right_of_le S.delta_le_r)
        have hjeq : j = ⟨0, h0lt⟩ := Fin.ext hj0
        rw [hjeq, S.f_zero, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
      · rcases Nat.even_or_odd n with hev | hodd
        · have hj1 : (j : ℕ) = 1 := by have := delta_le_two n; omega
          have h1lt : 1 < S.r + S.s := by omega
          have hjeq : j = ⟨1, h1lt⟩ := Fin.ext hj1
          rw [hjeq, S.f_one_of_even hev h1lt, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]
        · exfalso; rw [delta_of_odd hodd] at hj; omega
    omega
  · rw [(blockAlgAEquivMat S j hj).toLinearEquiv.finrank_eq,
      Module.finrank_matrix F _ (Fin 2) (Fin 2), Fintype.card_fin]
    by_cases hjr : (j : ℕ) < S.r
    · rw [ite_eq_left hjr, blockFieldF_of_lt_r S j hj hjr]
      have hfd := (finrank_adjoin_add_inv (S.f_monic j) (S.f_irreducible j)
        (S.f_selfReciprocal j hjr) (f_ne_X_sub_one_of_not_lt_delta hn h2n S j hj)
        (f_ne_X_add_one_of_not_lt_delta hn h2n S j hj) (aeval_rootF hn S j)).2
      omega
    · rw [ite_eq_right hjr, blockFieldF_of_r_le S j (not_lt.mp hjr),
        IntermediateField.adjoin.finrank ⟨S.f j, S.f_monic j, aeval_rootF hn S j⟩]
      have hmin : minpoly F (rootF S j) = S.f j :=
        (minpoly.eq_of_irreducible_of_monic (S.f_irreducible j)
          (aeval_rootF hn S j) (S.f_monic j)).symm
      rw [hmin]

private lemma finrank_blockAlgB {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) :
    Module.finrank F (BlockAlgB S i) =
      if (i : ℕ) < S.t then 2 * (S.g i).natDegree else 4 * (S.g i).natDegree := by
  by_cases hi : (i : ℕ) < mu n
  · have hit : (i : ℕ) < S.t := lt_of_lt_of_le hi S.mu_le_t
    rw [ite_eq_left hit]
    have hdeg : (S.g i).natDegree = 1 := by
      rcases Nat.even_or_odd n with hev | hodd
      · exfalso; rw [mu_of_even hev] at hi; omega
      · have hi0 : (i : ℕ) = 0 := by rw [mu_of_odd hodd] at hi; omega
        have h0lt : 0 < S.t + S.k := lt_of_lt_of_le (by rw [mu_of_odd hodd]; exact Nat.one_pos)
          (Nat.le_add_right_of_le S.mu_le_t)
        have hieq : i = ⟨0, h0lt⟩ := Fin.ext hi0
        rw [hieq, S.g_zero_of_odd hodd h0lt, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]
    rw [hdeg]
    by_cases hq : IsSquare (-1 : F)
    · rw [(blockAlgBEquivProd S i hi hq).toLinearEquiv.finrank_eq,
        Module.finrank_prod, Module.finrank_self]
    · have hne : ((Polynomial.X : F[X]) ^ 2 + 1) ≠ 0 := by
        intro h0; have hd := congrArg Polynomial.natDegree h0; simp at hd
      rw [(blockAlgBEquivQuad S i hi hq).toLinearEquiv.finrank_eq,
        (AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim hne]
      simp
  · rw [(blockAlgBEquivMat S i hi).toLinearEquiv.finrank_eq,
      Module.finrank_matrix F _ (Fin 2) (Fin 2), Fintype.card_fin]
    by_cases hit : (i : ℕ) < S.t
    · rw [ite_eq_left hit, blockFieldL_of_lt_t S i hi hit]
      have hfd := (finrank_adjoin_add_inv (S.g_monic i) (S.g_irreducible i)
        (S.g_selfReciprocal i hit) (g_ne_X_sub_one h2n S i)
        (g_ne_X_add_one_of_not_lt_mu hn h2n S i hi) (aeval_rootG hn S i)).2
      omega
    · rw [ite_eq_right hit, blockFieldL_of_t_le S i (not_lt.mp hit),
        IntermediateField.adjoin.finrank ⟨S.g i, S.g_monic i, aeval_rootG hn S i⟩]
      have hmin : minpoly F (rootG S i) = S.g i :=
        (minpoly.eq_of_irreducible_of_monic (S.g_irreducible i)
          (aeval_rootG hn S i) (S.g_monic i)).symm
      rw [hmin]

/-- The $F$-vector space dimension of `WedderburnAlgebra S` equals $4n$. -/
theorem finrank_wedderburnAlgebra {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) :
    Module.finrank F (WedderburnAlgebra S) = 4 * n := by
  have : ∀ j, Module.Finite F (BlockAlgA S j) := finite_blockAlgA S
  have : ∀ i, Module.Finite F (BlockAlgB S i) := finite_blockAlgB S
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp_rw [finrank_blockAlgA hn h2n S, finrank_blockAlgB hn h2n S]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hA1 : ∀ j : Fin S.r,
      (if (Fin.castAdd S.s j : ℕ) < S.r then 2 * (S.f (Fin.castAdd S.s j)).natDegree
        else 4 * (S.f (Fin.castAdd S.s j)).natDegree) =
      2 * (S.f ⟨j, Nat.lt_add_right S.s j.2⟩).natDegree := fun j ↦ by
    simp only [Fin.val_castAdd, ite_eq_left j.2]; rfl
  have hA2 : ∀ j : Fin S.s,
      (if (Fin.natAdd S.r j : ℕ) < S.r then 2 * (S.f (Fin.natAdd S.r j)).natDegree
        else 4 * (S.f (Fin.natAdd S.r j)).natDegree) =
      2 * (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ *
        reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)).natDegree := fun j ↦ by
    simp only [Fin.val_natAdd, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right S.r j))]
    have hf0 := f_coeff_zero_ne_zero hn S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩
    have hm1 := S.f_monic ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩
    have hm2 := monic_reciprocal hf0
    rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, natDegree_reciprocal hf0]
    dsimp [Fin.natAdd]; ring
  have hB1 : ∀ i : Fin S.t,
      (if (Fin.castAdd S.k i : ℕ) < S.t then 2 * (S.g (Fin.castAdd S.k i)).natDegree
        else 4 * (S.g (Fin.castAdd S.k i)).natDegree) =
      2 * (S.g ⟨i, Nat.lt_add_right S.k i.2⟩).natDegree := fun i ↦ by
    simp only [Fin.val_castAdd, ite_eq_left i.2]; rfl
  have hB2 : ∀ i : Fin S.k,
      (if (Fin.natAdd S.t i : ℕ) < S.t then 2 * (S.g (Fin.natAdd S.t i)).natDegree
        else 4 * (S.g (Fin.natAdd S.t i)).natDegree) =
      2 * (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ *
        reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)).natDegree := fun i ↦ by
    simp only [Fin.val_natAdd, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right S.t i))]
    have hg0 := g_coeff_zero_ne_zero hn S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩
    have hm1 := S.g_monic ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩
    have hm2 := monic_reciprocal hg0
    rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, natDegree_reciprocal hg0]
    dsimp [Fin.natAdd]; ring
  simp_rw [hA1, hA2, hB1, hB2, ← Finset.mul_sum]
  have hmA1 : (∏ j : Fin S.r, S.f ⟨j, Nat.lt_add_right S.s j.2⟩).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ S.f_monic _
  have hmA2 : (∏ j : Fin S.s, S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ *
      reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦
      (S.f_monic _).mul (monic_reciprocal (f_coeff_zero_ne_zero hn S _))
  have hmB1 : (∏ i : Fin S.t, S.g ⟨i, Nat.lt_add_right S.k i.2⟩).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ S.g_monic _
  have hmB2 : (∏ i : Fin S.k, S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ *
      reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦
      (S.g_monic _).mul (monic_reciprocal (g_coeff_zero_ne_zero hn S _))
  have hdegF : (∑ j : Fin S.r, (S.f ⟨j, Nat.lt_add_right S.s j.2⟩).natDegree) +
      (∑ j : Fin S.s, (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ *
        reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)).natDegree) = n := by
    rw [← Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ S.f_monic _),
      ← Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦
        (S.f_monic _).mul (monic_reciprocal (f_coeff_zero_ne_zero hn S _))),
      ← Polynomial.natDegree_mul hmA1.ne_zero hmA2.ne_zero, S.prod_f_eq,
      ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hdegG : (∑ i : Fin S.t, (S.g ⟨i, Nat.lt_add_right S.k i.2⟩).natDegree) +
      (∑ i : Fin S.k, (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ *
        reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)).natDegree) = n := by
    rw [← Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ S.g_monic _),
      ← Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦
        (S.g_monic _).mul (monic_reciprocal (g_coeff_zero_ne_zero hn S _))),
      ← Polynomial.natDegree_mul hmB1.ne_zero hmB2.ne_zero, S.prod_g_eq,
      ← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
  omega

/-- Surjectivity of the Wedderburn homomorphism
$\rho : F[Q_{4n}] \to_a[F] \mathrm{WedderburnAlgebra}(S)$. -/
theorem wedderburnHom_surjective [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) :
    Function.Surjective (wedderburnHom hn h2n S) := by
  classical
  rintro ⟨a, b⟩
  choose x hx using fun j ↦ wedderburnTau_surjective hn h2n S j (a j)
  choose y hy using fun i ↦ wedderburnEta_surjective hn h2n S i (b i)
  refine ⟨(∑ j : Fin (S.r + S.s), x j * blockIdemA S j) +
    (∑ i : Fin (S.t + S.k), y i * blockIdemB S i), ?_⟩
  refine Prod.ext (funext fun j' ↦ ?_) (funext fun i' ↦ ?_)
  · simp [wedderburnHom_apply, wedderburnTau_blockIdemA hn h2n S,
      wedderburnTau_blockIdemB hn h2n S, hx]
  · simp [wedderburnHom_apply, wedderburnEta_blockIdemA hn h2n S,
      wedderburnEta_blockIdemB hn h2n S, hy]

/-- Bijectivity of the Wedderburn homomorphism $\rho$. -/
theorem wedderburnHom_bijective [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) :
    Function.Bijective (wedderburnHom hn h2n S) := by
  have : ∀ j, Module.Finite F (BlockAlgA S j) := finite_blockAlgA S
  have : ∀ i, Module.Finite F (BlockAlgB S i) := finite_blockAlgB S
  have : Module.Finite F (QGroupAlg F n) := finite_qGroupAlg hn
  have hsurj := wedderburnHom_surjective hn h2n S
  refine ⟨?_, hsurj⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (wedderburnHom hn h2n S).toLinearMap)
    ((finrank_qGroupAlg (F := F) hn).trans (finrank_wedderburnAlgebra hn h2n S).symm)).mpr hsurj

/-- The explicit Wedderburn $F$-algebra isomorphism
$$\rho : F[Q_{4n}] \xrightarrow{\sim} \left(\bigoplus_{j=1}^{r+s} A_j\right) \oplus
  \left(\bigoplus_{i=1}^{t+k} B_i\right).$$ -/
noncomputable def wedderburnEquiv [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) :
    QGroupAlg F n ≃ₐ[F] WedderburnAlgebra S :=
  AlgEquiv.ofBijective (wedderburnHom hn h2n S) (wedderburnHom_bijective hn h2n S)

@[simp]
theorem wedderburnEquiv_apply [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (w : QGroupAlg F n) :
    wedderburnEquiv hn h2n S w = wedderburnHom hn h2n S w := rfl

/-- Image of the central idempotent $e_j$ under $\rho$ (`\eqref{eq:idemj}`). -/
theorem wedderburnEquiv_blockIdemA [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) :
    wedderburnEquiv hn h2n S (blockIdemA S j) = (Pi.single j 1, 0) := by
  classical
  refine Prod.ext (funext fun j' ↦ ?_) (funext fun i' ↦ ?_)
  · by_cases h : j' = j
    · subst h; simp [wedderburnTau_blockIdemA hn h2n S]
    · simp [wedderburnTau_blockIdemA hn h2n S, h]
  · simp [wedderburnEta_blockIdemA hn h2n S]

/-- Image of the central idempotent $e'_i$ under $\rho$ (`\eqref{eq:idemi}`). -/
theorem wedderburnEquiv_blockIdemB [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) :
    wedderburnEquiv hn h2n S (blockIdemB S i) = (0, Pi.single i 1) := by
  classical
  refine Prod.ext (funext fun j' ↦ ?_) (funext fun i' ↦ ?_)
  · simp [wedderburnTau_blockIdemB hn h2n S]
  · by_cases h : i' = i
    · subst h; simp [wedderburnEta_blockIdemB hn h2n S]
    · simp [wedderburnEta_blockIdemB hn h2n S, h]

/-- Recovery of the central idempotent $e_j = \rho^{-1}(0, \dots, \mathrm{id}_{A_j}, \dots, 0)$
(`\eqref{eq:idemj}`). -/
theorem wedderburnEquiv_symm_single_left [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) :
    (wedderburnEquiv hn h2n S).symm (Pi.single j 1, 0) = blockIdemA S j := by
  rw [← wedderburnEquiv_blockIdemA hn h2n S j, AlgEquiv.symm_apply_apply]

/-- Recovery of the central idempotent $e'_i = \rho^{-1}(0, \dots, \mathrm{id}_{B_i}, \dots, 0)$
(`\eqref{eq:idemi}`). -/
theorem wedderburnEquiv_symm_single_right [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) :
    (wedderburnEquiv hn h2n S).symm (0, Pi.single i 1) = blockIdemB S i := by
  rw [← wedderburnEquiv_blockIdemB hn h2n S i, AlgEquiv.symm_apply_apply]

theorem blockIdemA_mul_self [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) :
    blockIdemA S j * blockIdemA S j = blockIdemA S j := by
  apply (wedderburnEquiv hn h2n S).injective
  rw [map_mul, wedderburnEquiv_blockIdemA hn h2n S j]
  refine Prod.ext (funext fun j' ↦ ?_) (funext fun _ ↦ by simp)
  by_cases h : j' = j
  · subst h; simp
  · simp [h]

theorem blockIdemB_mul_self [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) :
    blockIdemB S i * blockIdemB S i = blockIdemB S i := by
  apply (wedderburnEquiv hn h2n S).injective
  rw [map_mul, wedderburnEquiv_blockIdemB hn h2n S i]
  refine Prod.ext (funext fun _ ↦ by simp) (funext fun i' ↦ ?_)
  by_cases h : i' = i
  · subst h; simp
  · simp [h]

theorem blockIdemA_mul_eq_zero [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) {j j' : Fin (S.r + S.s)} (hne : j ≠ j') :
    blockIdemA S j * blockIdemA S j' = 0 := by
  apply (wedderburnEquiv hn h2n S).injective
  rw [map_mul, wedderburnEquiv_blockIdemA hn h2n S j, wedderburnEquiv_blockIdemA hn h2n S j',
    map_zero]
  refine Prod.ext (funext fun k ↦ ?_) (funext fun _ ↦ by simp)
  by_cases hk : k = j
  · subst hk; simp [hne]
  · simp [hk]

theorem blockIdemB_mul_eq_zero [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) {i i' : Fin (S.t + S.k)} (hne : i ≠ i') :
    blockIdemB S i * blockIdemB S i' = 0 := by
  apply (wedderburnEquiv hn h2n S).injective
  rw [map_mul, wedderburnEquiv_blockIdemB hn h2n S i, wedderburnEquiv_blockIdemB hn h2n S i',
    map_zero]
  refine Prod.ext (funext fun _ ↦ by simp) (funext fun k ↦ ?_)
  by_cases hk : k = i
  · subst hk; simp [hne]
  · simp [hk]

theorem blockIdemA_mul_blockIdemB_eq_zero [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (i : Fin (S.t + S.k)) :
    blockIdemA S j * blockIdemB S i = 0 := by
  apply (wedderburnEquiv hn h2n S).injective
  rw [map_mul, wedderburnEquiv_blockIdemA hn h2n S j, wedderburnEquiv_blockIdemB hn h2n S i,
    map_zero]
  ext <;> simp

theorem blockIdemB_mul_blockIdemA_eq_zero [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (j : Fin (S.r + S.s)) :
    blockIdemB S i * blockIdemA S j = 0 := by
  rw [blockIdemA_commute hn h2n S j, blockIdemA_mul_blockIdemB_eq_zero hn h2n S j i]

end WedderburnIso

section ComponentEval

variable {F : Type*} [Field F]

theorem blockAlgAEquivProd_wedderburnTau_qRot {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : (j : ℕ) < delta n) :
    blockAlgAEquivProd S j hj (wedderburnTau hn h2n S j (qRot F n)) =
      (rootCoeffA j, rootCoeffA j) := by
  dsimp only [wedderburnTau]
  rw [dite_eq_left hj, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.apply_symm_apply,
    tauProdHom_qRot]

theorem blockAlgAEquivProd_wedderburnTau_qRef {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : (j : ℕ) < delta n) :
    blockAlgAEquivProd S j hj (wedderburnTau hn h2n S j (qRef F n)) = (1, -1) := by
  dsimp only [wedderburnTau]
  rw [dite_eq_left hj, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.apply_symm_apply,
    tauProdHom_qRef]

theorem blockAlgAEquivProd_wedderburnTau_idemF {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : (j : ℕ) < delta n) :
    blockAlgAEquivProd S j hj (wedderburnTau hn h2n S j (idemF S j)) = 1 := by
  dsimp only [wedderburnTau]
  rw [dite_eq_left hj, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.apply_symm_apply,
    idemF_def, tauProdHom_idem hn h2n S j hj (f_mem_allFactorsList S j), ite_eq_left rfl]

theorem blockAlgAEquivMat_wedderburnTau_idemF_of_lt_r {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj1 : ¬ (j : ℕ) < delta n) (hj2 : (j : ℕ) < S.r) :
    blockAlgAEquivMat S j hj1 (wedderburnTau hn h2n S j (idemF S j)) = 1 := by
  dsimp only [wedderburnTau]
  rw [dite_eq_right hj1, dite_eq_left hj2, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, idemF_def,
    tauMatSelfHom_idem hn h2n S j hj1 hj2 (f_mem_allFactorsList S j), ite_eq_left rfl]

theorem blockAlgAEquivMat_wedderburnTau_idemF_of_r_le {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj1 : ¬ (j : ℕ) < delta n) (hj2 : S.r ≤ (j : ℕ)) :
    blockAlgAEquivMat S j hj1 (wedderburnTau hn h2n S j (idemF S j)) = diagMat 1 0 := by
  dsimp only [wedderburnTau]
  have hne := f_ne_reciprocal_f_of_r_le hn h2n S j hj2
  rw [dite_eq_right hj1, dite_eq_right (not_lt.mpr hj2), AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, idemF_def,
    tauMatPairHom_idem hn h2n S j hj2 (f_mem_allFactorsList S j),
    ite_eq_left rfl, ite_eq_right hne.symm]

theorem blockAlgAEquivMat_wedderburnTau_idemFRec {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj1 : ¬ (j : ℕ) < delta n) (hj2 : S.r ≤ (j : ℕ)) :
    blockAlgAEquivMat S j hj1 (wedderburnTau hn h2n S j (idemFRec S j)) = diagMat 0 1 := by
  dsimp only [wedderburnTau]
  have hne := f_ne_reciprocal_f_of_r_le hn h2n S j hj2
  rw [dite_eq_right hj1, dite_eq_right (not_lt.mpr hj2), AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, idemFRec_def,
    tauMatPairHom_idem hn h2n S j hj2 (reciprocal_f_mem_allFactorsList S j hj2),
    ite_eq_right hne, ite_eq_left rfl]

theorem blockAlgAEquivMat_wedderburnTau_eval {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj1 : ¬ (j : ℕ) < delta n) (hj2 : S.r ≤ (j : ℕ))
    (u v : F[X]) :
    let α : blockFieldF S j := ⟨rootF S j, by
      rw [blockFieldF_of_r_le S j hj2]
      exact IntermediateField.mem_adjoin_simple_self F _⟩
    blockAlgAEquivMat S j hj1 (wedderburnTau hn h2n S j
      (Polynomial.aeval (qRot F n) u + qRef F n * Polynomial.aeval (qRot F n) v)) =
      Matrix.of fun r c =>
        if r = 0 then (if c = 0 then Polynomial.aeval α u else Polynomial.aeval α⁻¹ v)
        else (if c = 0 then Polynomial.aeval α v else Polynomial.aeval α⁻¹ u) := by
  intro α
  dsimp only [wedderburnTau]
  rw [dite_eq_right hj1, dite_eq_right (not_lt.mpr hj2), AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, map_add, map_mul,
    ← Polynomial.aeval_algHom_apply _ (qRot F n) u,
    ← Polynomial.aeval_algHom_apply _ (qRot F n) v,
    tauMatPairHom_qRot hn S j hj2, tauMatPairHom_qRef hn S j hj2, aeval_diagMat, aeval_diagMat]
  ext r c
  fin_cases r <;> fin_cases c <;> (simp [Matrix.mul_apply]; rfl)

theorem blockAlgBEquivProd_wedderburnEta_qRot [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : IsSquare (-1 : F)) :
    blockAlgBEquivProd S i hi hq (wedderburnEta hn h2n S i (qRot F n)) = (-1, -1) := by
  dsimp only [wedderburnEta]
  rw [dite_eq_left hi, dite_eq_left hq, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, etaProdHom_qRot]

theorem blockAlgBEquivProd_wedderburnEta_qRef [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : IsSquare (-1 : F)) :
    blockAlgBEquivProd S i hi hq (wedderburnEta hn h2n S i (qRef F n)) =
      (sqrtNegOne hq, -sqrtNegOne hq) := by
  dsimp only [wedderburnEta]
  rw [dite_eq_left hi, dite_eq_left hq, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, etaProdHom_qRef]

theorem blockAlgBEquivProd_wedderburnEta_idemG [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : IsSquare (-1 : F)) :
    blockAlgBEquivProd S i hi hq (wedderburnEta hn h2n S i (idemG S i)) = 1 := by
  dsimp only [wedderburnEta]
  rw [dite_eq_left hi, dite_eq_left hq, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, idemG_def,
    etaProdHom_idem hn h2n S i hi hq (g_mem_allFactorsList S i), ite_eq_left rfl]

theorem blockAlgBEquivQuad_wedderburnEta_qRot [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : ¬ IsSquare (-1 : F)) :
    blockAlgBEquivQuad S i hi hq (wedderburnEta hn h2n S i (qRot F n)) = -1 := by
  dsimp only [wedderburnEta]
  rw [dite_eq_left hi, dite_eq_right hq, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, etaQuadHom_qRot]

theorem blockAlgBEquivQuad_wedderburnEta_qRef [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : ¬ IsSquare (-1 : F)) :
    blockAlgBEquivQuad S i hi hq (wedderburnEta hn h2n S i (qRef F n)) =
      AdjoinRoot.root ((Polynomial.X : F[X]) ^ 2 + 1) := by
  dsimp only [wedderburnEta]
  rw [dite_eq_left hi, dite_eq_right hq, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, etaQuadHom_qRef]

theorem blockAlgBEquivQuad_wedderburnEta_idemG [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : ¬ IsSquare (-1 : F)) :
    blockAlgBEquivQuad S i hi hq (wedderburnEta hn h2n S i (idemG S i)) = 1 := by
  dsimp only [wedderburnEta]
  rw [dite_eq_left hi, dite_eq_right hq, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, idemG_def,
    etaQuadHom_idem hn h2n S i hi (g_mem_allFactorsList S i), ite_eq_left rfl]

theorem blockAlgBEquivMat_wedderburnEta_idemG_of_lt_t [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi1 : ¬ (i : ℕ) < mu n) (hi2 : (i : ℕ) < S.t) :
    blockAlgBEquivMat S i hi1 (wedderburnEta hn h2n S i (idemG S i)) = 1 := by
  dsimp only [wedderburnEta]
  rw [dite_eq_right hi1, dite_eq_left hi2, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, idemG_def,
    etaMatSelfHom_idem hn h2n S i hi1 hi2 (g_mem_allFactorsList S i), ite_eq_left rfl]

theorem blockAlgBEquivMat_wedderburnEta_idemG_of_t_le [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi1 : ¬ (i : ℕ) < mu n) (hi2 : S.t ≤ (i : ℕ)) :
    blockAlgBEquivMat S i hi1 (wedderburnEta hn h2n S i (idemG S i)) = diagMat 1 0 := by
  dsimp only [wedderburnEta]
  have hne := g_ne_reciprocal_g_of_t_le hn h2n S i hi2
  rw [dite_eq_right hi1, dite_eq_right (not_lt.mpr hi2), AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, idemG_def,
    etaMatPairHom_idem hn h2n S i hi2 (g_mem_allFactorsList S i),
    ite_eq_left rfl, ite_eq_right hne.symm]

theorem blockAlgBEquivMat_wedderburnEta_idemGRec [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi1 : ¬ (i : ℕ) < mu n) (hi2 : S.t ≤ (i : ℕ)) :
    blockAlgBEquivMat S i hi1 (wedderburnEta hn h2n S i (idemGRec S i)) = diagMat 0 1 := by
  dsimp only [wedderburnEta]
  have hne := g_ne_reciprocal_g_of_t_le hn h2n S i hi2
  rw [dite_eq_right hi1, dite_eq_right (not_lt.mpr hi2), AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, idemGRec_def,
    etaMatPairHom_idem hn h2n S i hi2 (reciprocal_g_mem_allFactorsList S i hi2),
    ite_eq_right hne, ite_eq_left rfl]

theorem blockAlgBEquivMat_wedderburnEta_eval [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi1 : ¬ (i : ℕ) < mu n) (hi2 : S.t ≤ (i : ℕ))
    (u v : F[X]) :
    let β : blockFieldL S i := ⟨rootG S i, by
      rw [blockFieldL_of_t_le S i hi2]
      exact IntermediateField.mem_adjoin_simple_self F _⟩
    blockAlgBEquivMat S i hi1 (wedderburnEta hn h2n S i
      (Polynomial.aeval (qRot F n) u + qRef F n * Polynomial.aeval (qRot F n) v)) =
      Matrix.of fun r c =>
        if r = 0 then (if c = 0 then Polynomial.aeval β u else -Polynomial.aeval β⁻¹ v)
        else (if c = 0 then Polynomial.aeval β v else Polynomial.aeval β⁻¹ u) := by
  intro β
  dsimp only [wedderburnEta]
  rw [dite_eq_right hi1, dite_eq_right (not_lt.mpr hi2), AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, map_add, map_mul,
    ← Polynomial.aeval_algHom_apply _ (qRot F n) u,
    ← Polynomial.aeval_algHom_apply _ (qRot F n) v,
    etaMatPairHom_qRot hn S i hi2, etaMatPairHom_qRef hn S i hi2, aeval_diagMat, aeval_diagMat]
  ext r c
  fin_cases r <;> fin_cases c <;> (simp [Matrix.mul_apply]; rfl)

end ComponentEval

end Papers.arxiv_2501_01502
