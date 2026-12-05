module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkata Gandikota, Elena Grigorescu, Vatsal
   Jha, S. Venkitesh, "Noisy-Syndrome Decoding of Hypergraph Product Codes", arXiv:2510.07602,
   https://arxiv.org/abs/2510.07602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.Basic
public import Papers.arxiv_2510_07602.RSDFTDecoder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 & Theorem 4.4: Syndrome Decoding of Folded Reed–Solomon Codes

This module formalizes Section 5 and Theorem 4.4 of
*Noisy-Syndrome Decoding of Hypergraph Product Codes* (`arXiv:2510.07602`), building on
`RSDFTDecoder` and `PaperLib.InformationTheory.Coding.FoldedReedSolomon.Basic`:
* **FRS folding, ideal-theoretic block divisibility, key equation, dual convolution, and Toeplitz
  syndrome system** (Section 5.1–5.2): `frsUnfold` / `frsFold`, `frsBlock_eq_zero_iff_dvd_idftPoly`,
  the block error-locator polynomial `frsBlockLocatorPoly` satisfying `(X^{sn} - 1) ∣ Λ * E`,
  circular convolution `cyclic_conv_eq_zero_of_dvd_X_pow_sub_one` (`\eqref{eq:dual}`), and the
  Toeplitz linear system `frsBlockLocatorPoly_satisfies_toeplitz` (`\eqref{eq:syndrome-system}`).
* **Theorem 4.4 (Repaired, `thm_frs_syndrome_repaired`)**: exact syndrome decoding of
  `FRS_q^{(s)}(γ; sn; k)` for every block error pattern of folded Hamming weight
  `d ≤ ⌊(n - ⌊(k - 1) / s⌋ - 1) / 2⌋`.
* **Public 0-sorry counterexamples** to the two literal discrepancies in Theorem 4.4 / Section 5:
  - `frs_even_distance_not_uniquely_decodable`: over `GaloisField 2 4` (`s = 3, n = 5, k = 4`),
    the folded distance `D = 4` is even, so two distinct weight-`2 = ⌊D / 2⌋` errors have identical
    syndromes;
  - `frs_toeplitz_system_not_unique`: over `GaloisField 2 4` (`s = 3, n = 5, k = 1`), a weight-`1`
    block error with unfolded weight `1 < 3` yields a rank-deficient `11 × 3` Toeplitz system with
    distinct solutions.
-/

public section

noncomputable section

open Matrix Polynomial

namespace Papers.arxiv_2510_07602

/-! ### 1. FRS folding, key equation, dual convolution, and Toeplitz system -/

section FRSStructure

/-- Arithmetic identity for `finProdFinEquiv`: `(finProdFinEquiv (i, j) : ℕ) = i * s + j`. -/
private lemma val_finProdFinEquiv {n s : ℕ} (i : Fin n) (j : Fin s) :
    (finProdFinEquiv (i, j) : ℕ) = (i : ℕ) * s + (j : ℕ) := by
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  ring

/-- Unfold an FRS vector `w : Fin n → Fin s → F` into a length-`n * s` vector over `F` aligning
block `(i, j)` with coordinate `i * s + j`. -/
def frsUnfold {F : Type*} {n s : ℕ} (w : Fin n → Fin s → F) : Fin (n * s) → F :=
  fun t ↦ w (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

/-- Fold a length-`n * s` vector `v : Fin (n * s) → F` into `n` blocks of size `s`. -/
def frsFold {F : Type*} {n s : ℕ} (v : Fin (n * s) → F) : Fin n → Fin s → F :=
  fun i j ↦ v (finProdFinEquiv (i, j))

/-- `frsFold` is a left inverse to `frsUnfold`. -/
theorem frsFold_frsUnfold {F : Type*} {n s : ℕ} (w : Fin n → Fin s → F) :
    frsFold (frsUnfold w) = w := by
  ext i j
  rw [frsFold, frsUnfold, Equiv.symm_apply_apply]

/-- `frsUnfold` is a left inverse to `frsFold`. -/
theorem frsUnfold_frsFold {F : Type*} {n s : ℕ} (v : Fin (n * s) → F) :
    frsUnfold (frsFold v) = v := by
  ext t
  rw [frsUnfold, frsFold, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Entry evaluation of `frsUnfold` at `finProdFinEquiv (i, j)`. -/
theorem frsUnfold_finProdFinEquiv {F : Type*} {n s : ℕ} (w : Fin n → Fin s → F)
    (i : Fin n) (j : Fin s) :
    frsUnfold w (finProdFinEquiv (i, j)) = w i j := by
  rw [frsUnfold, Equiv.symm_apply_apply]

/-- `frsUnfold` is additive. -/
theorem frsUnfold_add {F : Type*} [Add F] {n s : ℕ} (w₁ w₂ : Fin n → Fin s → F) :
    frsUnfold (w₁ + w₂) = frsUnfold w₁ + frsUnfold w₂ := by
  ext t; rfl

/-- Unfolded Hamming weight is at most `s` times the folded block Hamming weight. -/
theorem hammingNorm_frsUnfold_le {F : Type*} [Zero F] [DecidableEq F] {n s : ℕ}
    (w : Fin n → Fin s → F) :
    hammingNorm (frsUnfold w) ≤ s * hammingNorm w := by
  classical
  let S_unfold : Finset (Fin (n * s)) := Finset.univ.filter fun t ↦ frsUnfold w t ≠ 0
  let S_blocks : Finset (Fin n) := Finset.univ.filter fun i ↦ w i ≠ 0
  have hmap : S_unfold.map finProdFinEquiv.symm.toEmbedding ⊆
      S_blocks ×ˢ (Finset.univ : Finset (Fin s)) := by
    intro p hp
    rw [Finset.mem_map] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_product, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, fun h0 ↦ ht.2 ?_⟩, Finset.mem_univ _⟩
    have h0' : w (finProdFinEquiv.symm t).1 = 0 := h0
    dsimp only [frsUnfold]
    rw [h0']
    rfl
  have hcard : S_unfold.card ≤ S_blocks.card * s := by
    have h := Finset.card_le_card hmap
    rwa [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
  rw [mul_comm s]
  exact hcard

/-- Exact equivalence between `InformationTheory.frsCode γ s n k` and the unfolded Reed–Solomon
code `TauCeti.reedSolomonCode (fun t : Fin (n * s) ↦ γ ^ (t : ℕ)) k`. -/
theorem mem_frsCode_iff_frsUnfold_mem_reedSolomonCode {F : Type*} [Field F] {γ : F} {n s k : ℕ}
    {c : Fin n → Fin s → F} :
    c ∈ InformationTheory.frsCode γ s n k ↔
      frsUnfold c ∈ TauCeti.reedSolomonCode (fun t : Fin (n * s) ↦ γ ^ (t : ℕ)) k := by
  rw [InformationTheory.mem_frsCode, TauCeti.mem_reedSolomonCode]
  constructor
  · rintro ⟨f, hf, hfev⟩
    refine ⟨f, hf, fun t ↦ ?_⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    rw [frsUnfold_finProdFinEquiv, val_finProdFinEquiv]
    exact hfev i j
  · rintro ⟨f, hf, hfev⟩
    refine ⟨f, hf, fun i j ↦ ?_⟩
    have h := hfev (finProdFinEquiv (i, j))
    rwa [frsUnfold_finProdFinEquiv, val_finProdFinEquiv] at h

/-- The degree-`s` block vanishing polynomial `∏_{j < s} (X - γ^{i s + j})` for block `i`. -/
def frsBlockPoly {F : Type*} [CommRing F] {n : ℕ} (γ : F) (s : ℕ) (i : Fin n) : F[X] :=
  ∏ j : Fin s, (Polynomial.X - Polynomial.C (γ ^ ((i : ℕ) * s + (j : ℕ))))

/-- Block divisibility equivalence (Section 5.1–5.2, L745 & L765):
block `i` of `e` is zero iff `frsBlockPoly γ s i ∣ idftPoly γ (n * s) (frsUnfold e)`. -/
theorem frsBlock_eq_zero_iff_dvd_idftPoly {F : Type*} [Field F] {γ : F} {n s : ℕ}
    (hγ : IsPrimitiveRoot γ (n * s)) (hm : ((n * s : ℕ) : F) ≠ 0)
    (e : Fin n → Fin s → F) (i : Fin n) :
    e i = 0 ↔ frsBlockPoly γ s i ∣ idftPoly γ (n * s) (frsUnfold e) := by
  have hinj := injective_pow_fin_of_isPrimitiveRoot hγ
  constructor
  · intro hei
    rw [frsBlockPoly]
    refine Finset.prod_dvd_of_coprime ?_ fun j _ ↦ ?_
    · intro j₁ _ j₂ _ hj
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ?_))
      intro heq
      have hfin : finProdFinEquiv (i, j₁) = finProdFinEquiv (i, j₂) := by
        apply hinj
        dsimp only
        rw [val_finProdFinEquiv, val_finProdFinEquiv]
        exact heq
      have hp := finProdFinEquiv.injective hfin
      exact hj (congrArg Prod.snd hp)
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      have hev := idftPoly_eval hγ hm (frsUnfold e) (finProdFinEquiv (i, j))
      rw [frsUnfold_finProdFinEquiv, val_finProdFinEquiv, hei] at hev
      exact hev
  · intro hdvd
    ext j
    have hlin : (Polynomial.X - Polynomial.C (γ ^ ((i : ℕ) * s + (j : ℕ)))) ∣
        idftPoly γ (n * s) (frsUnfold e) :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans hdvd
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at hlin
    have hev := idftPoly_eval hγ hm (frsUnfold e) (finProdFinEquiv (i, j))
    rw [frsUnfold_finProdFinEquiv, val_finProdFinEquiv] at hev
    rw [← hev]
    exact hlin

/-- The normalized block error-locator polynomial `Λ(X)` of Section 5.2 (`L767–768`), satisfying
`Λ(0) = 1` and `deg Λ = s · wt(e)`. -/
def frsBlockLocatorPoly {F : Type*} [Field F] [DecidableEq F] (γ : F) (s n : ℕ)
    (e : Fin n → Fin s → F) : F[X] :=
  ∏ i ∈ Finset.univ.filter fun i : Fin n ↦ e i ≠ 0,
    ∏ j : Fin s, (1 - Polynomial.C ((γ ^ ((i : ℕ) * s + (j : ℕ)))⁻¹) * Polynomial.X)

/-- Constant coefficient `(frsBlockLocatorPoly γ s n e).coeff 0 = 1`. -/
theorem frsBlockLocatorPoly_coeff_zero {F : Type*} [Field F] [DecidableEq F] (γ : F) (s n : ℕ)
    (e : Fin n → Fin s → F) :
    (frsBlockLocatorPoly γ s n e).coeff 0 = 1 := by
  rw [frsBlockLocatorPoly]
  refine Finset.prod_induction _ (fun p : F[X] ↦ p.coeff 0 = 1)
    (fun p q hp hq ↦ by rw [Polynomial.mul_coeff_zero, hp, hq, mul_one])
    (by simp) fun i _ ↦ ?_
  refine Finset.prod_induction _ (fun p : F[X] ↦ p.coeff 0 = 1)
    (fun p q hp hq ↦ by rw [Polynomial.mul_coeff_zero, hp, hq, mul_one])
    (by simp) fun j _ ↦ ?_
  simp

/-- Exact degree `(frsBlockLocatorPoly γ s n e).natDegree = s * hammingNorm e` when `γ ≠ 0`. -/
theorem frsBlockLocatorPoly_natDegree {F : Type*} [Field F] [DecidableEq F] {γ : F} (hγ0 : γ ≠ 0)
    (s n : ℕ) (e : Fin n → Fin s → F) :
    (frsBlockLocatorPoly γ s n e).natDegree = s * hammingNorm e := by
  have hfactor : ∀ a : F, a ≠ 0 →
      (1 - Polynomial.C a * Polynomial.X : F[X]) ≠ 0 ∧
      (1 - Polynomial.C a * Polynomial.X : F[X]).natDegree = 1 := fun a ha ↦ by
    have hc1 : (1 - Polynomial.C a * Polynomial.X : F[X]).coeff 1 = -a := by
      simp [Polynomial.coeff_one]
    have hne : (1 - Polynomial.C a * Polynomial.X : F[X]) ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.coeff_zero] at hc1
      exact ha (neg_eq_zero.mp hc1.symm)
    have hle : (1 - Polynomial.C a * Polynomial.X : F[X]).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    have hge : 1 ≤ (1 - Polynomial.C a * Polynomial.X : F[X]).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hc1]; exact neg_ne_zero.mpr ha)
    exact ⟨hne, by omega⟩
  rw [frsBlockLocatorPoly, Polynomial.natDegree_prod]
  · calc ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ e i ≠ 0,
            (∏ j : Fin s,
              (1 - Polynomial.C ((γ ^ ((i : ℕ) * s + (j : ℕ)))⁻¹) * Polynomial.X)).natDegree
        = ∑ _i ∈ Finset.univ.filter fun i : Fin n ↦ e i ≠ 0, s := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Polynomial.natDegree_prod]
          · calc ∑ j : Fin s,
                    (1 - Polynomial.C ((γ ^ ((i : ℕ) * s + (j : ℕ)))⁻¹) * Polynomial.X).natDegree
                = ∑ _j : Fin s, 1 := Finset.sum_congr rfl fun j _ ↦
                    (hfactor _ (inv_ne_zero (pow_ne_zero _ hγ0))).2
              _ = s := by simp
          · exact fun j _ ↦ (hfactor _ (inv_ne_zero (pow_ne_zero _ hγ0))).1
      _ = s * hammingNorm e := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  · intro i _
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hfactor _ (inv_ne_zero (pow_ne_zero _ hγ0))).1

/-- **Key Equation (`L772`)**:
`(X^{sn} - 1) ∣ frsBlockLocatorPoly γ s n e * idftPoly γ (n * s) (frsUnfold e)`. -/
theorem X_pow_sub_one_dvd_frsBlockLocatorPoly_mul_idftPoly {F : Type*} [Field F] [DecidableEq F]
    {γ : F} {n s : ℕ} (hm_pos : 0 < n * s) (hγ : IsPrimitiveRoot γ (n * s))
    (hm : ((n * s : ℕ) : F) ≠ 0) (e : Fin n → Fin s → F) :
    (Polynomial.X ^ (n * s) - 1) ∣
      frsBlockLocatorPoly γ s n e * idftPoly γ (n * s) (frsUnfold e) := by
  have hγ0 : γ ≠ 0 := hγ.ne_zero (Nat.ne_of_gt hm_pos)
  have hinj := injective_pow_fin_of_isPrimitiveRoot hγ
  rw [← prod_X_sub_pow_eq_X_pow_sub_one hm_pos hγ]
  refine Finset.prod_dvd_of_coprime ?_ fun t _ ↦ ?_
  · intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ hij (hinj heq)))
  · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_mul]
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    by_cases hei : e i = 0
    · have hev := idftPoly_eval hγ hm (frsUnfold e) (finProdFinEquiv (i, j))
      rw [frsUnfold_finProdFinEquiv, hei, Pi.zero_apply] at hev
      rw [hev, mul_zero]
    · have hroot : (frsBlockLocatorPoly γ s n e).eval (γ ^ (finProdFinEquiv (i, j) : ℕ)) = 0 := by
        rw [frsBlockLocatorPoly, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩) ?_
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, val_finProdFinEquiv]
        rw [inv_mul_cancel₀ (pow_ne_zero _ hγ0), sub_self]
      rw [hroot, zero_mul]

/-- The FRS syndrome vector `S = (E_k, ..., E_{ns-1})` of Section 5.2 (`L781`). -/
def frsSyndrome {F : Type*} [Field F] (γ : F) (s n k : ℕ) (e : Fin n → Fin s → F) :
    Fin (n * s - k) → F :=
  fun r ↦ (idftPoly γ (n * s) (frsUnfold e)).coeff (k + (r : ℕ))

/-- Adding any FRS codeword does not change the FRS syndrome. -/
theorem frsSyndrome_add_codeword {F : Type*} [Field F] {γ : F} {n s k : ℕ}
    (hγ : IsPrimitiveRoot γ (n * s)) (hm : ((n * s : ℕ) : F) ≠ 0) (hk : k ≤ n * s)
    {c : Fin n → Fin s → F} (hc : c ∈ InformationTheory.frsCode γ s n k)
    (e : Fin n → Fin s → F) :
    frsSyndrome γ s n k (c + e) = frsSyndrome γ s n k e := by
  have hc_rs := mem_frsCode_iff_frsUnfold_mem_reedSolomonCode.mp hc
  have hzero := (mem_reedSolomonCode_iff_idftPoly_coeff_eq_zero hγ hm hk).mp hc_rs
  ext r
  simp only [frsSyndrome, frsUnfold_add, idftPoly_add, Polynomial.coeff_add]
  rw [hzero (k + r.1) (Nat.le_add_right _ _) (by omega), zero_add]

/-- **Dual circular convolution (`\eqref{eq:dual}`, L776)**:
whenever `Λ, E ∈ F[X]` satisfy `Λ.natDegree < m`, `E.natDegree < m`, and `(X^m - 1) ∣ Λ * E`,
the cyclic convolution `∑_{l < m} Λ_l E_{(t - l) mod m}` vanishes for every `t < m`. -/
theorem cyclic_conv_eq_zero_of_dvd_X_pow_sub_one {F : Type*} [Field F] {m : ℕ}
    {Λ E : F[X]} (hΛ : Λ ∈ Polynomial.degreeLT F m) (hE : E ∈ Polynomial.degreeLT F m)
    (hdvd : (Polynomial.X ^ m - 1) ∣ Λ * E) (t : Fin m) :
    ∑ l : Fin m, Λ.coeff (l : ℕ) * E.coeff (((t : ℕ) + m - (l : ℕ)) % m) = 0 := by
  have hΛ0 : ∀ j, m ≤ j → Λ.coeff j = 0 := fun j hj ↦ by
    by_cases h : Λ = 0
    · simp [h]
    · rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h] at hΛ
      have : Λ.natDegree < m := by exact_mod_cast hΛ
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hE0 : ∀ j, m ≤ j → E.coeff j = 0 := fun j hj ↦ by
    by_cases h : E = 0
    · simp [h]
    · rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h] at hE
      have : E.natDegree < m := by exact_mod_cast hE
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ0 : ∀ j, m ≤ j → Q.coeff j = 0 := fun j hj ↦ by
    by_cases hq : Q = 0
    · simp [hq]
    · have hm_pos : 0 < m := Fin.pos t
      have hdeg_Xm : (Polynomial.X ^ m - (1 : F[X])).natDegree = m := by
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow m
        · rw [Polynomial.natDegree_neg, Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
          exact hm_pos
      have hXm_ne : (Polynomial.X ^ m - (1 : F[X])) ≠ 0 := by
        intro h0
        have := congrArg Polynomial.natDegree h0
        rw [hdeg_Xm, Polynomial.natDegree_zero] at this
        omega
      have hdeg_prod : (Λ * E).natDegree < 2 * m := by
        by_cases hΛz : Λ = 0
        · simp [hΛz]; omega
        · by_cases hEz : E = 0
          · simp [hEz]; omega
          · rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hΛz] at hΛ
            rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hEz] at hE
            have d1 : Λ.natDegree < m := by exact_mod_cast hΛ
            have d2 : E.natDegree < m := by exact_mod_cast hE
            exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
      rw [hQ, Polynomial.natDegree_mul hXm_ne hq, hdeg_Xm] at hdeg_prod
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hsum_zero : (Λ * E).coeff (t : ℕ) + (Λ * E).coeff ((t : ℕ) + m) = 0 := by
    rw [hQ, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_sub]
    have hc1 : (Polynomial.X ^ m * Q).coeff (t : ℕ) = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp [show ¬ m ≤ (t : ℕ) by omega]
    have hc2 : (Polynomial.X ^ m * Q).coeff ((t : ℕ) + m) = Q.coeff (t : ℕ) :=
      Polynomial.coeff_X_pow_mul Q m (t : ℕ)
    have hc3 : Q.coeff ((t : ℕ) + m) = 0 := hQ0 _ (by omega)
    rw [hc1, hc2, hc3]
    ring
  have hpart1 : (Λ * E).coeff (t : ℕ) =
      ∑ l ∈ Finset.univ.filter fun l : Fin m ↦ (l : ℕ) ≤ (t : ℕ),
        Λ.coeff (l : ℕ) * E.coeff (((t : ℕ) + m - (l : ℕ)) % m) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Λ.coeff a * E.coeff b) (t : ℕ)]
    refine Finset.sum_bij (fun l hl ↦ ⟨l, by have := Finset.mem_range.mp hl; omega⟩) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hl; dsimp; omega⟩
    · intro l₁ _ l₂ _ h; exact congrArg Fin.val h
    · intro l hl
      rw [Finset.mem_filter] at hl
      exact ⟨l.1, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
    · intro l hl
      have hlt : l ≤ (t : ℕ) := by have := Finset.mem_range.mp hl; omega
      have hmod : ((t : ℕ) + m - l) % m = (t : ℕ) - l := by
        rw [show (t : ℕ) + m - l = ((t : ℕ) - l) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      simp [hmod]
  have hpart2 : (Λ * E).coeff ((t : ℕ) + m) =
      ∑ l ∈ Finset.univ.filter fun l : Fin m ↦ ¬ ((l : ℕ) ≤ (t : ℕ)),
        Λ.coeff (l : ℕ) * E.coeff (((t : ℕ) + m - (l : ℕ)) % m) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Λ.coeff a * E.coeff b) ((t : ℕ) + m)]
    have hsub : Finset.Ico ((t : ℕ) + 1) m ⊆ Finset.range (((t : ℕ) + m).succ) := fun x hx ↦ by
      rw [Finset.mem_Ico] at hx
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun l hl ↦ ⟨l, (Finset.mem_Ico.mp hl).2⟩) ?_ ?_ ?_ ?_
      · intro l hl
        rw [Finset.mem_Ico] at hl
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro l₁ _ l₂ _ h; exact congrArg Fin.val h
      · intro l hl
        rw [Finset.mem_filter] at hl
        exact ⟨l.1, Finset.mem_Ico.mpr ⟨by omega, l.2⟩, Fin.ext rfl⟩
      · intro l hl
        rw [Finset.mem_Ico] at hl
        have hmod : ((t : ℕ) + m - l) % m = (t : ℕ) + m - l :=
          Nat.mod_eq_of_lt (by omega)
        simp [hmod]
    · intro l hl hnot
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Ico] at hnot
      by_cases hlm : m ≤ l
      · rw [hΛ0 l hlm, zero_mul]
      · have hle : l ≤ (t : ℕ) := by omega
        rw [hE0 ((t : ℕ) + m - l) (by omega), mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin m ↦ (l : ℕ) ≤ (t : ℕ)),
    ← hpart1, ← hpart2]
  exact hsum_zero

/-- The `(L - d) × d` Toeplitz syndrome matrix of `\eqref{eq:syndrome-system}` (`L785–790`). -/
def toeplitzSyndromeMatrix {F : Type*} {L : ℕ} (S : Fin L → F) (d : ℕ) :
    Matrix (Fin (L - d)) (Fin d) F :=
  Matrix.of fun i j ↦ S ⟨d + (i : ℕ) - ((j : ℕ) + 1), by omega⟩

/-- The right-hand side vector `-(S_d, ..., S_{L-1})ᵀ` of `\eqref{eq:syndrome-system}`
(`L798–803`). -/
def toeplitzSyndromeRHS {F : Type*} [Neg F] {L : ℕ} (S : Fin L → F) (d : ℕ) :
    Fin (L - d) → F :=
  fun i ↦ -S ⟨d + (i : ℕ), by omega⟩

/-- **Equation (`\eqref{eq:syndrome-system}`)**: the coefficients `(Λ_1, ..., Λ_{sd})` of
`frsBlockLocatorPoly γ s n e` satisfy the Toeplitz syndrome linear system whenever
`s * hammingNorm e < n * s`. -/
theorem frsBlockLocatorPoly_satisfies_toeplitz {F : Type*} [Field F] [DecidableEq F]
    {γ : F} {n s k : ℕ} (hm_pos : 0 < n * s) (hγ : IsPrimitiveRoot γ (n * s))
    (hm : ((n * s : ℕ) : F) ≠ 0) (hk : k ≤ n * s)
    (e : Fin n → Fin s → F) (hd_lt : s * hammingNorm e < n * s) :
    let Λ := frsBlockLocatorPoly γ s n e
    let S := frsSyndrome γ s n k e
    let d' := s * hammingNorm e
    toeplitzSyndromeMatrix S d' *ᵥ (fun j : Fin d' ↦ Λ.coeff ((j : ℕ) + 1)) =
      toeplitzSyndromeRHS S d' := by
  intro Λ S d'
  have hγ0 : γ ≠ 0 := hγ.ne_zero (Nat.ne_of_gt hm_pos)
  have hΛ_deg : Λ.natDegree = d' := frsBlockLocatorPoly_natDegree hγ0 s n e
  have hΛ_lt : Λ ∈ Polynomial.degreeLT F (n * s) := by
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : Λ = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0, hΛ_deg]; exact_mod_cast hd_lt
  have hdvd := X_pow_sub_one_dvd_frsBlockLocatorPoly_mul_idftPoly hm_pos hγ hm e
  ext i
  let t : Fin (n * s) := ⟨k + d' + (i : ℕ), by omega⟩
  have hconv := cyclic_conv_eq_zero_of_dvd_X_pow_sub_one hΛ_lt
    (idftPoly_mem_degreeLT γ (n * s) (frsUnfold e)) hdvd t
  have hsplit : ∑ l : Fin (n * s), Λ.coeff (l : ℕ) *
      (idftPoly γ (n * s) (frsUnfold e)).coeff (((t : ℕ) + n * s - (l : ℕ)) % (n * s)) =
      Λ.coeff 0 * S ⟨d' + (i : ℕ), by omega⟩ +
      ∑ j : Fin d', S ⟨d' + (i : ℕ) - ((j : ℕ) + 1), by omega⟩ * Λ.coeff ((j : ℕ) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ Λ.coeff l *
      (idftPoly γ (n * s) (frsUnfold e)).coeff (((t : ℕ) + n * s - l) % (n * s))) (n * s)]
    rw [← Finset.sum_subset (s₁ := Finset.range (d' + 1))
      (Finset.range_mono (by omega))]
    · rw [Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · have hmod : ((t : ℕ) + n * s - 0) % (n * s) = k + (d' + (i : ℕ)) := by
          have hlt : k + d' + (i : ℕ) < n * s := by omega
          simp only [t, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          omega
        rw [hmod]
        rfl
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmod : ((t : ℕ) + n * s - ((j : ℕ) + 1)) % (n * s) =
            k + (d' + (i : ℕ) - ((j : ℕ) + 1)) := by
          have heq : (t : ℕ) + n * s - ((j : ℕ) + 1) =
              (k + (d' + (i : ℕ) - ((j : ℕ) + 1))) + n * s := by
            dsimp only [t]; omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, mul_comm]
        rfl
    · intro l hl hnot
      rw [Finset.mem_range] at hnot
      have hgt : Λ.natDegree < l := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  rw [hsplit, frsBlockLocatorPoly_coeff_zero, one_mul] at hconv
  simp only [toeplitzSyndromeMatrix, toeplitzSyndromeRHS, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  exact eq_neg_of_add_eq_zero_right hconv

end FRSStructure

/-! ### 2. Theorem 4.4 (Repaired) and public 0-sorry counterexamples -/

section FRSTheoremAndCounterexamples

/-- Explicit syndrome decoder for `FRS_q^{(s)}(γ; sn; k)` via unfolding + `dftSyndromeDecode`. -/
def frsSyndromeDecode {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (s n k : ℕ) (S : Fin (n * s - k) → F) : Fin n → Fin s → F :=
  frsFold (dftSyndromeDecode γ (n * s) k S)

/-- **Theorem 4.4 (Repaired)**:
for `1 ≤ s`, `1 ≤ k ≤ n * s`, a primitive `(n * s)`-th root of unity `γ` with
`((n * s : ℕ) : F) ≠ 0`, `frsSyndromeDecode` uniquely recovers every folded error vector
`e : Fin n → Fin s → F` of block Hamming weight `d ≤ ⌊(n - ⌊(k - 1) / s⌋ - 1) / 2⌋` from the
syndrome `frsSyndrome γ s n k (c + e)` for every codeword `c ∈ FRS_q^{(s)}(γ; sn; k)`. -/
theorem thm_frs_syndrome_repaired {F : Type*} [Field F] [DecidableEq F]
    {γ : F} {s n k : ℕ} (hs : 1 ≤ s) (hk1 : 1 ≤ k) (hk : k ≤ n * s)
    (hγ : IsPrimitiveRoot γ (n * s)) (hm : ((n * s : ℕ) : F) ≠ 0)
    {c e : Fin n → Fin s → F} (hc : c ∈ InformationTheory.frsCode γ s n k)
    (he : hammingNorm e ≤ (n - (k - 1) / s - 1) / 2) :
    frsSyndromeDecode γ s n k (frsSyndrome γ s n k (c + e)) = e := by
  rw [frsSyndrome_add_codeword hγ hm hk hc e]
  have h2sd : 2 * (s * hammingNorm e) ≤ n * s - k := by
    set q := (k - 1) / s
    set r := (k - 1) % s
    have hdiv : q * s + r = k - 1 := by
      rw [mul_comm]
      exact Nat.div_add_mod (k - 1) s
    have hr : r < s := Nat.mod_lt (k - 1) hs
    have hk_le : k ≤ (q + 1) * s := by
      have : (q + 1) * s = q * s + s := by ring
      omega
    by_cases hnq : n ≤ q
    · have h0 : hammingNorm e = 0 := by omega
      simp [h0]
    · have h2d : 2 * hammingNorm e ≤ n - q - 1 := by omega
      have hmul : s * (2 * hammingNorm e) ≤ s * (n - q - 1) := Nat.mul_le_mul_left s h2d
      have hright : s * (n - q - 1) = n * s - (q + 1) * s := by
        have hq1_le : q + 1 ≤ n := by omega
        have hqs_le : (q + 1) * s ≤ n * s := Nat.mul_le_mul_right s hq1_le
        have hsub : n - q - 1 = n - (q + 1) := by omega
        rw [hsub]
        zify [hq1_le, hqs_le]
        ring
      have hswap : 2 * (s * hammingNorm e) = s * (2 * hammingNorm e) := by ring
      omega
  have hunf : 2 * hammingNorm (frsUnfold e) ≤ n * s - k :=
    (Nat.mul_le_mul_left 2 (hammingNorm_frsUnfold_le e)).trans h2sd
  have hsyn : frsSyndrome γ s n k e =
      fun r : Fin (n * s - k) ↦ (idftPoly γ (n * s) (frsUnfold e)).coeff (k + (r : ℕ)) := rfl
  dsimp only [frsSyndromeDecode]
  rw [hsyn, dftSyndromeDecode_correct hγ hm hk (frsUnfold e) hunf, frsFold_frsUnfold]

/-- **Disproof of the literal even-distance bound in Theorem 4.4 (`main.tex:703–705`)**:
over `GaloisField 2 4` (`q = 16`, `s = 3, n = 5, k = 4`), the folded minimum distance is
`D = 5 - ⌊3 / 3⌋ = 4`, so the paper's literal bound `⌊D / 2⌋ = 2` allows weight-`2` block errors.
Yet there exist distinct weight-`2` block errors `e₁ ≠ e₂` with identical FRS syndromes (and hence
no syndrome decoder can uniquely decode all errors of weight `≤ ⌊(n - ⌊(k - 1) / s⌋) / 2⌋`). -/
theorem frs_even_distance_not_uniquely_decodable :
    let _ : DecidableEq (GaloisField 2 4) := Classical.decEq _
    ∃ (γ : GaloisField 2 4), IsPrimitiveRoot γ (5 * 3) ∧
      ∃ (e₁ e₂ : Fin 5 → Fin 3 → GaloisField 2 4),
        e₁ ≠ e₂ ∧
        hammingNorm e₁ ≤ (5 - (4 - 1) / 3) / 2 ∧
        hammingNorm e₂ ≤ (5 - (4 - 1) / 3) / 2 ∧
        frsSyndrome γ 3 5 4 e₁ = frsSyndrome γ 3 5 4 e₂ := by
  intro _
  obtain ⟨γ, hγ⟩ := exists_isPrimitiveRoot_galoisField_two 4 (by decide)
  change IsPrimitiveRoot γ (5 * 3) at hγ
  have hm : ((5 * 3 : ℕ) : GaloisField 2 4) ≠ 0 := by
    rw [natCast_eq_one_of_isPrimitiveRoot_charTwo (by decide) hγ]
    exact one_ne_zero
  let f : (GaloisField 2 4)[X] := frsBlockPoly (n := 5) γ 3 (0 : Fin 5)
  have hf_deg : f ∈ Polynomial.degreeLT (GaloisField 2 4) 4 := by
    rw [Polynomial.mem_degreeLT]
    have hmonic : f.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero]
    have hnat : f.natDegree = 3 := by
      dsimp only [f, frsBlockPoly]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    rw [hnat]; decide
  let c : Fin 5 → Fin 3 → GaloisField 2 4 := InformationTheory.frsEncode γ 3 5 f
  have hc_mem : c ∈ InformationTheory.frsCode γ 3 5 4 :=
    InformationTheory.mem_frsCode.mpr
      ⟨f, hf_deg, fun i j ↦ (InformationTheory.frsEncode_apply γ 3 5 f i j).symm⟩
  have hc0 : c 0 = 0 := by
    ext j
    simp only [c, InformationTheory.frsEncode_apply, f, frsBlockPoly, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hc1_ne : c 1 ≠ 0 := by
    intro h0
    have h10 : f.eval (γ ^ (1 * 3 + 0)) = 0 := by
      simpa [c, InformationTheory.frsEncode_apply] using congrFun h0 0
    simp only [f, frsBlockPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h10
    obtain ⟨j, _, hj⟩ := h10
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    have hinj := injective_pow_fin_of_isPrimitiveRoot hγ
    have hfin : (⟨3, by decide⟩ : Fin (5 * 3)) = ⟨j.1, by omega⟩ :=
      hinj (by simpa using hj)
    have hval : (3 : ℕ) = j.1 := congrArg Fin.val hfin
    omega
  let e₁ : Fin 5 → Fin 3 → GaloisField 2 4 := fun i ↦ if i.1 = 1 ∨ i.1 = 2 then c i else 0
  let e₂ : Fin 5 → Fin 3 → GaloisField 2 4 := fun i ↦ if i.1 = 3 ∨ i.1 = 4 then c i else 0
  have he_sum : c + e₂ = e₁ := by
    ext i j
    fin_cases i
    · simp [e₁, e₂, hc0]
    · simp [e₁, e₂]
    · simp [e₁, e₂]
    · simp [e₁, e₂, CharTwo.add_self_eq_zero]
    · simp [e₁, e₂, CharTwo.add_self_eq_zero]
  have hne : e₁ ≠ e₂ := by
    intro h
    have h1 : c 1 = 0 := by simpa [e₁, e₂] using congrFun h 1
    exact hc1_ne h1
  have hwt1 : hammingNorm e₁ ≤ 2 := by
    have hsub : (Finset.univ.filter fun i : Fin 5 ↦ e₁ i ≠ 0) ⊆ {1, 2} := by
      intro i hi
      rw [Finset.mem_filter] at hi
      fin_cases i <;> simp [e₁] at hi ⊢
    exact (Finset.card_le_card hsub).trans (by decide)
  have hwt2 : hammingNorm e₂ ≤ 2 := by
    have hsub : (Finset.univ.filter fun i : Fin 5 ↦ e₂ i ≠ 0) ⊆ {3, 4} := by
      intro i hi
      rw [Finset.mem_filter] at hi
      fin_cases i <;> simp [e₂] at hi ⊢
    exact (Finset.card_le_card hsub).trans (by decide)
  refine ⟨γ, hγ, e₁, e₂, hne, hwt1, hwt2, ?_⟩
  rw [← he_sum, frsSyndrome_add_codeword hγ hm (by decide) hc_mem e₂]

/-- **Disproof of uniqueness of the `sd`-column Toeplitz system (`\eqref{eq:syndrome-system}`,
`main.tex:806–810`)**:
over `GaloisField 2 4` (`q = 16`, `s = 3, n = 5, k = 1`), even for a single-block error (`d = 1`,
strictly below the unique decoding radius `(5 - 0 - 1) / 2 = 2`), when only `1 < s * d = 3`
unfolded coordinate is nonzero, the `11 × 3` Toeplitz system `\eqref{eq:syndrome-system}` is
rank-deficient and admits distinct solutions `v₁ ≠ v₂`. -/
theorem frs_toeplitz_system_not_unique :
    let _ : DecidableEq (GaloisField 2 4) := Classical.decEq _
    ∃ (γ : GaloisField 2 4), IsPrimitiveRoot γ (5 * 3) ∧
      ∃ (e : Fin 5 → Fin 3 → GaloisField 2 4),
        hammingNorm e = 1 ∧
        ∃ (v₁ v₂ : Fin (3 * 1) → GaloisField 2 4),
          v₁ ≠ v₂ ∧
          toeplitzSyndromeMatrix (frsSyndrome γ 3 5 1 e) (3 * 1) *ᵥ v₁ =
            toeplitzSyndromeRHS (frsSyndrome γ 3 5 1 e) (3 * 1) ∧
          toeplitzSyndromeMatrix (frsSyndrome γ 3 5 1 e) (3 * 1) *ᵥ v₂ =
            toeplitzSyndromeRHS (frsSyndrome γ 3 5 1 e) (3 * 1) := by
  intro _
  obtain ⟨γ, hγ⟩ := exists_isPrimitiveRoot_galoisField_two 4 (by decide)
  change IsPrimitiveRoot γ (5 * 3) at hγ
  have hm1 : ((5 * 3 : ℕ) : GaloisField 2 4) = 1 :=
    natCast_eq_one_of_isPrimitiveRoot_charTwo (by decide) hγ
  let e : Fin 5 → Fin 3 → GaloisField 2 4 :=
    fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have he_wt : hammingNorm e = 1 := by
    have hset : (Finset.univ.filter fun i : Fin 5 ↦ e i ≠ 0) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hne
        by_contra hi0
        apply hne
        ext j; simp [e, hi0]
      · rintro rfl h0
        have := congrFun h0 0
        simp [e] at this
    simp [hammingNorm, hset]
  have hS_const : ∀ r : Fin (5 * 3 - 1), frsSyndrome γ 3 5 1 e r = 1 := by
    intro r
    simp only [frsSyndrome, idftPoly_coeff γ (5 * 3) (frsUnfold e) (by omega : 1 + r.1 < 5 * 3),
      hm1, inv_one, one_mul]
    rw [Finset.sum_eq_single (0 : Fin (5 * 3))]
    · have h0 : frsUnfold e 0 = 1 := by
        have h : finProdFinEquiv.symm (0 : Fin (5 * 3)) = (0, 0) := by
          apply finProdFinEquiv.injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          rw [val_finProdFinEquiv]
          decide
        simp [frsUnfold, h, e]
      simp [h0]
    · intro t _ ht
      have h0 : frsUnfold e t = 0 := by
        obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
        rw [frsUnfold_finProdFinEquiv]
        have hne : ¬ (i = 0 ∧ j = 0) := by
          rintro ⟨rfl, rfl⟩
          apply ht
          apply Fin.ext
          rw [val_finProdFinEquiv]
          decide
        simp [e, hne]
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ 0) h
  let v₁ : Fin 3 → GaloisField 2 4 := Pi.single 0 1
  let v₂ : Fin 3 → GaloisField 2 4 := Pi.single 1 1
  have hv_ne : v₁ ≠ v₂ := by
    intro h
    have := congrFun h 0
    simp [v₁, v₂] at this
  refine ⟨γ, hγ, e, he_wt, v₁, v₂, hv_ne, ?_, ?_⟩
  · ext i
    simp only [toeplitzSyndromeMatrix, toeplitzSyndromeRHS, Matrix.mulVec, dotProduct,
      Matrix.of_apply, hS_const, v₁, Pi.single_apply]
    simp [CharTwo.neg_eq]
  · ext i
    simp only [toeplitzSyndromeMatrix, toeplitzSyndromeRHS, Matrix.mulVec, dotProduct,
      Matrix.of_apply, hS_const, v₂, Pi.single_apply]
    simp [CharTwo.neg_eq]

end FRSTheoremAndCounterexamples

end Papers.arxiv_2510_07602

end
