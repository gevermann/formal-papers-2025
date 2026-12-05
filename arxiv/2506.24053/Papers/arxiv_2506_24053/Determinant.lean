module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Krushnachandra
   Panigrahy, "Positivity of GCD tensors and their determinants", arXiv:2506.24053,
   https://arxiv.org/abs/2506.24053, DOI: https://doi.org/10.1016/j.laa.2025.11.007. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.Determinant
public import Papers.arxiv_2506_24053.Factorization
public import Papers.arxiv_2506_24053.MeetSemilattice

/-!
# Resultant Determinants of GCD Tensors and Meet Tensors (`arXiv:2506.24053v2`, Sections 1, 3 & 4)

Complete formalization of the tensor determinant theorems of Choudhury–Panigrahy,
*Positivity of GCD tensors and their determinants* (`arXiv:2506.24053v2`), built over
`PaperLib.LinearAlgebra.StructuredTensor.Determinant`, `Papers.arxiv_2506_24053.Factorization`,
and `Papers.arxiv_2506_24053.MeetSemilattice`:

## Main declarations (in `namespace Papers.arxiv_2506_24053`)

* `det_genProd_recall`, `det_ofMatrix_genProd_ofMatrix_recall`, `det_diagonal_recall`: 1-line
  recalls of the three cited determinant preliminaries from Section 3 (Theorem 3.2
  `\label{thmdet2}`, Lemma 3.3 `\label{lemdet2}`, and Lemma 3.4 `\label{lemdet3}`).
* `det_gcdTensor_comp_perm`, `det_entryMap_natGcdTensor_comp_perm`, `det_meetTensor_comp_perm`:
  Theorem 3.6 part 2 (`\label{thmsmlr}`, invariance of the resultant determinant of GCD tensors,
  entrywise arithmetic lifts, and meet tensors under arbitrary index permutations).
* `det_gcdTensor_of_isFactorClosed`: Theorem 1.9 (`\label{detgcd}`, Theorem 1.8 in `v1`;
  $\det(\mathcal{T}_{[S]}) = \prod_{i=1}^n \Phi(s_i)^{(m-1)^{(n-1)}}$ for factor-closed $S$).
* `det_entryMap_natGcdTensor`: Theorem 3.8 (`\label{gcdmult}`,
  $\det(g[\mathcal{T}_{[S]}]) = \prod_{i=1}^n (g * \mu)(s_i)^{(m-1)^{(n-1)}}$ for factor-closed
  $S$, generalized to arbitrary arithmetic functions $g : \mathrm{ArithmeticFunction}\,\mathbb{R}$).
* `det_gcdTensor_of_isGcdClosed`: Theorem 3.9 (Section 3 final theorem,
  $\det(\mathcal{T}_{[S]}) = \prod_{i=1}^n \Psi_S(s_i)^{(m-1)^{(n-1)}}$ for GCD-closed $S$).
* `det_meetTensor_of_isMeetClosed`,
  `det_meetTensor_divisibilityPosNat_eq_det_gcdTensor`: Theorem 4.6 (`\label{thm:detmtnsr}`,
  $\det(\mathcal{T}_{[S]}^g) = \prod_{i=1}^n \Psi_{S, g}(s_i)^{(m-1)^{(n-1)}}$ on meet-closed
  subsets of general meet semilattices `[SemilatticeInf U]`, plus its specialization bridge back to
  `gcdTensor`).
* `GcdTensorDetConjectureAt`, `GcdTensorDetConjecture`, `gcdTensorDetConjectureAt_def`,
  `gcdTensorDetConjecture_def`, `gcdTensorDetConjectureAt_two`,
  `gcdTensorDetConjectureAt_of_n_le_one`: canonical `Prop` formalization of open Conjecture 1
  (Section 3, lines 515–521) together with its unconditional proofs for order $m = 2$ (all $n$)
  and dimension $n \le 1$ (all $m \ge 2$).
* `det_gcdTensor_four_one_two_three_witness`, `det_entryMap_natGcdTensor_rpow_two_witness`,
  `det_gcdTensor_three_two_four_six_witness`, `det_meetTensor_finset_inter_witness`: concrete
  higher-order intended-domain joint non-vacuity witnesses on $S = \{1, 2, 3\}$ ($m = 4$ and
  $m = 3$ with `rpowArith 2`), $S = \{2, 4, 6\}$ ($m = 3$, GCD-closed non-factor-closed), and
  `(Finset ℕ, ∩)` ($m = 3$, $n = 4$).

## Source correspondence

* `GCD-tensor-v9.tex` (`arXiv:2506.24053v2`):
  - Theorem 1.9 (`\label{detgcd}`, lines 154–157 & 494–513; Theorem 1.8 in `v1`):
    `det_gcdTensor_of_isFactorClosed`.
  - Theorem 3.2 (`\label{thmdet2}`, lines 405–408): `det_genProd_recall`.
  - Lemma 3.3 (`\label{lemdet2}`, lines 410–414): `det_ofMatrix_genProd_ofMatrix_recall`.
  - Lemma 3.4 (`\label{lemdet3}`, lines 416–418): `det_diagonal_recall`.
  - Theorem 3.6 part 2 (`\label{thmsmlr}`, lines 425–444):
    `det_gcdTensor_comp_perm`, `det_entryMap_natGcdTensor_comp_perm`, `det_meetTensor_comp_perm`.
  - Conjecture 1 (Section 3, lines 515–521):
    `GcdTensorDetConjectureAt`, `GcdTensorDetConjecture`, `gcdTensorDetConjectureAt_def`,
    `gcdTensorDetConjecture_def`, `gcdTensorDetConjectureAt_two`,
    `gcdTensorDetConjectureAt_of_n_le_one`.
  - Theorem 3.8 (`\label{gcdmult}`, lines 524–538):
    `det_entryMap_natGcdTensor`, `det_entryMap_natGcdTensor_rpow_two_witness`.
  - Theorem 3.9 (Section 3 final theorem, lines 540–552):
    `det_gcdTensor_of_isGcdClosed`.
  - Theorem 4.6 (`\label{thm:detmtnsr}`, lines 617–622):
    `det_meetTensor_of_isMeetClosed`, `det_meetTensor_divisibilityPosNat_eq_det_gcdTensor`.
-/

@[expose] public section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Matrix

namespace Papers.arxiv_2506_24053

open CubicTensor PaperLib.CubicTensor


/-! ### Section 0: Cited determinant preliminaries (Theorem 3.2, Lemmas 3.3–3.4) -/

/-- **Theorem 3.2 (`\label{thmdet2}`, Shao–Shan–Zhang 2013 Theorem 2.1)**:
`det (A · B) = (det A) ^ ((k - 1) ^ (n - 1)) * (det B) ^ ((m - 1) ^ n)`. -/
theorem det_genProd_recall {m k n : ℕ} {R : Type*} [CommRing R]
    (hm : 2 ≤ m) (hk : 2 ≤ k) (hn : 1 ≤ n) (A : CubicTensor m n R) (B : CubicTensor k n R) :
    (A.genProd B).det = A.det ^ ((k - 1) ^ (n - 1)) * B.det ^ ((m - 1) ^ n) :=
  det_genProd hm hk hn A B

/-- **Lemma 3.3 (`\label{lemdet2}`, Shao 2013 Lemma 2.1)**:
`det (Q₁ · A · Q₂) = det (Q₁ · I · Q₂) * det A`. -/
theorem det_ofMatrix_genProd_ofMatrix_recall {m n : ℕ} {R : Type*} [CommRing R]
    (hm : 2 ≤ m) (hn : 1 ≤ n) (A : CubicTensor m n R) (Q₁ Q₂ : Matrix (Fin n) (Fin n) R) :
    (((ofMatrix Q₁).genProd A).genProd (ofMatrix Q₂)).det =
      (((ofMatrix Q₁).genProd (identity m n : CubicTensor m n R)).genProd
        (ofMatrix Q₂)).det * A.det :=
  det_ofMatrix_genProd_ofMatrix hm hn A Q₁ Q₂

/-- **Lemma 3.4**: determinant of an $m$th-order $n$-dimensional diagonal
tensor `diagonal d`. -/
theorem det_diagonal_recall {m n : ℕ} {R : Type*} [CommRing R]
    (hm : 2 ≤ m) (d : Fin n → R) :
    (diagonal (m := m) d).det = ∏ i : Fin n, (d i) ^ ((m - 1) ^ (n - 1)) :=
  det_diagonal hm d

/-! ### Section 1: Permutation invariance of tensor determinants (Theorem 3.6 part 2) -/

/-- **Theorem 3.6 part 2**: for `2 ≤ m`, any tuple `s : Fin n → ℕ`, and any
permutation `σ : Equiv.Perm (Fin n)`, rearranging `s` by `σ` preserves `(gcdTensor m s).det`. -/
theorem det_gcdTensor_comp_perm {m n : ℕ} (hm : 2 ≤ m) (s : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (gcdTensor m (s ∘ σ)).det = (gcdTensor m s).det :=
  (CubicTensor.IsPermCongruent.det_eq hm (isPermCongruent_gcdTensor_comp_perm m s σ)).symm

/-- Permutation invariance of the determinant of `(natGcdTensor m s).entryMap g` (`2 ≤ m`). -/
theorem det_entryMap_natGcdTensor_comp_perm {R : Type*} [CommRing R] {m n : ℕ}
    (hm : 2 ≤ m) (s : Fin n → ℕ) (g : ℕ → R) (σ : Equiv.Perm (Fin n)) :
    ((natGcdTensor m (s ∘ σ)).entryMap g).det = ((natGcdTensor m s).entryMap g).det :=
  (CubicTensor.IsPermCongruent.det_eq hm
    (isPermCongruent_entryMap_natGcdTensor_comp_perm m s g σ)).symm

/-- Permutation invariance of `(meetTensor hm' g s).det` under any rearrangement `s ∘ σ`
(`2 ≤ m`). -/
theorem det_meetTensor_comp_perm {U : Type*} [SemilatticeInf U] {m n : ℕ}
    (hm : 2 ≤ m) (g : U → ℝ) (s : Fin n → U) (σ : Equiv.Perm (Fin n)) :
    (meetTensor (by omega : 1 ≤ m) g (s ∘ σ)).det = (meetTensor (by omega : 1 ≤ m) g s).det :=
  (CubicTensor.IsPermCongruent.det_eq hm
    (isPermCongruent_meetTensor_comp_perm (by omega : 1 ≤ m) g s σ)).symm

/-! ### Section 2: Resultant determinants of GCD tensors (Theorems 1.9, 3.8 & 3.9) -/

private lemma det_castOrder_ofMatrix_genProd_diagonal_genProd_transpose {m n : ℕ}
    (hm : 2 ≤ m) {hord : ((2 - 1) * (m - 1) + 1 - 1) * (2 - 1) + 1 = m}
    (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.det = 1) (d : Fin n → ℝ) :
    (castOrder hord (((ofMatrix E).genProd (diagonal (m := m) d)).genProd (ofMatrix Eᵀ))).det =
      ∏ i : Fin n, (d i) ^ ((m - 1) ^ (n - 1)) := by
  by_cases hn : 1 ≤ n
  · simp [det_castOrder, det_ofMatrix_genProd_ofMatrix_eq hm hn, hE, det_diagonal hm]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [det_of_dimension_zero hm]
    simp

/-- **Theorem 1.9 (`\label{detgcd}`, Theorem 1.8 in `v1`)**: for every order `2 ≤ m` and every
injective tuple `s : Fin n → ℕ` whose image is factor-closed,
`(gcdTensor m s).det = ∏ i : Fin n, ((s i).totient : ℝ) ^ ((m - 1) ^ (n - 1))`. -/
theorem det_gcdTensor_of_isFactorClosed {m n : ℕ} (hm : 2 ≤ m) {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hS : (Finset.univ.image s).IsFactorClosed) :
    (gcdTensor m s).det = ∏ i : Fin n, ((s i).totient : ℝ) ^ ((m - 1) ^ (n - 1)) := by
  have hs_pos : ∀ i : Fin n, 0 < s i :=
    fun i ↦ hS.pos_of_mem (Finset.mem_image_of_mem s (Finset.mem_univ i))
  rw [gcdTensor_eq_genProd_diagonal_totient (by omega : 1 ≤ m) hs_inj hS]
  exact det_castOrder_ofMatrix_genProd_diagonal_genProd_transpose hm _
    (det_dvdRectMatrix_self hs_inj hs_pos) _

/-- **Theorem 3.8**: for every order `2 ≤ m`, every injective tuple
`s : Fin n → ℕ` whose image is factor-closed, and every arithmetic function
`g : ArithmeticFunction ℝ`,
`((natGcdTensor m s).entryMap g).det = ∏ i : Fin n, ((g * μ) (s i)) ^ ((m - 1) ^ (n - 1))`. -/
theorem det_entryMap_natGcdTensor {m n : ℕ} (hm : 2 ≤ m) {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hS : (Finset.univ.image s).IsFactorClosed)
    (g : ArithmeticFunction ℝ) :
    ((natGcdTensor m s).entryMap g).det =
      ∏ i : Fin n,
        ((g * (μ : ArithmeticFunction ℝ)) (s i)) ^ ((m - 1) ^ (n - 1)) := by
  have hs_pos : ∀ i : Fin n, 0 < s i :=
    fun i ↦ hS.pos_of_mem (Finset.mem_image_of_mem s (Finset.mem_univ i))
  rw [entryMap_natGcdTensor_eq_genProd_diagonal_moebius (by omega : 1 ≤ m) hs_inj hS g]
  exact det_castOrder_ofMatrix_genProd_diagonal_genProd_transpose hm _
    (det_dvdRectMatrix_self hs_inj hs_pos) _

/-- **Theorem 3.9 (Section 3 final theorem)**: for every order `2 ≤ m` and every injective tuple
`s : Fin n → ℕ` whose image is GCD-closed, `(gcdTensor m s).det` equals
`∏ i : Fin n, (genTotient (Finset.univ.image s) (s i)) ^ ((m - 1) ^ (n - 1))`. -/
theorem det_gcdTensor_of_isGcdClosed {m n : ℕ} (hm : 2 ≤ m) {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hS : IsGcdClosed (Finset.univ.image s)) :
    (gcdTensor m s).det =
      ∏ i : Fin n, (genTotient (Finset.univ.image s) (s i)) ^ ((m - 1) ^ (n - 1)) := by
  have hs_pos : ∀ i : Fin n, 0 < s i :=
    fun i ↦ hS.pos_of_mem (Finset.mem_image_of_mem s (Finset.mem_univ i))
  rw [gcdTensor_eq_genProd_diagonal_genTotient (by omega : 1 ≤ m) hs_inj hS]
  exact det_castOrder_ofMatrix_genProd_diagonal_genProd_transpose hm _
    (det_dvdRectMatrix_self hs_inj hs_pos) _

/-! ### Section 3: Resultant determinants of meet tensors (Theorem 4.6) -/

/-- **Theorem 4.6**: for every order `2 ≤ m`, any meet semilattice `U`,
any real-valued function `g : U → ℝ`, and any injective tuple `s : Fin n → U` whose image is
meet-closed,
`(meetTensor hm' g s).det = ∏ i : Fin n, (genMeetTotient S g (s i)) ^ ((m - 1) ^ (n - 1))`. -/
theorem det_meetTensor_of_isMeetClosed {U : Type*} [SemilatticeInf U] {m n : ℕ}
    (hm : 2 ≤ m) (g : U → ℝ) {s : Fin n → U} (hs_inj : Function.Injective s)
    (hS : IsMeetClosed (Finset.univ.map ⟨s, hs_inj⟩)) :
    (meetTensor (by omega : 1 ≤ m) g s).det =
      ∏ i : Fin n,
        (genMeetTotient (Finset.univ.map ⟨s, hs_inj⟩) g (s i)) ^ ((m - 1) ^ (n - 1)) := by
  rw [meetTensor_eq_genProd_diagonal (by omega : 1 ≤ m) g hs_inj hS]
  exact det_castOrder_ofMatrix_genProd_diagonal_genProd_transpose hm _
    (det_leRectMatrix_self (R := ℝ) hs_inj) _

/-- Specialization bridge for determinants: on `DivisibilityPosNat`, the resultant determinant of
`meetTensor` with `g x = (x.toPNat.val : ℝ)` equals `(gcdTensor m s).det`. -/
theorem det_meetTensor_divisibilityPosNat_eq_det_gcdTensor {m n : ℕ} (hm : 2 ≤ m)
    {s : Fin n → ℕ} (hs_pos : ∀ i, 0 < s i) :
    (meetTensor (by omega : 1 ≤ m) (fun x : DivisibilityPosNat ↦ (x.toPNat.val : ℝ))
        (fun i ↦ DivisibilityPosNat.ofNatPos (s i) (hs_pos i))).det =
      (gcdTensor m s).det := by
  rw [meetTensor_divisibilityPosNat_eq_gcdTensor (by omega : 1 ≤ m) hs_pos]

/-! ### Section 4: Open Conjecture 1 and unconditional `m = 2` and `n ≤ 1` cases -/

/-- **Conjecture 1 (`GCD-tensor-v9.tex`, lines 515–521)** at fixed order `m` and dimension `n`:
for every tuple `s : Fin n → ℕ` of `n` distinct positive integers,
`∏ i : Fin n, ((s i).totient : ℝ) ^ ((m - 1) ^ (n - 1)) ≤ (gcdTensor m s).det`, with equality
holding if and only if `Finset.univ.image s` is factor-closed. -/
def GcdTensorDetConjectureAt (m n : ℕ) : Prop :=
  ∀ {s : Fin n → ℕ}, Function.Injective s → (∀ i : Fin n, 0 < s i) →
    (∏ i : Fin n, ((s i).totient : ℝ) ^ ((m - 1) ^ (n - 1)) ≤ (gcdTensor m s).det) ∧
      ((gcdTensor m s).det = ∏ i : Fin n, ((s i).totient : ℝ) ^ ((m - 1) ^ (n - 1)) ↔
        (Finset.univ.image s).IsFactorClosed)

/-- Global form of **Conjecture 1 (`GCD-tensor-v9.tex`, lines 515–521)** across all `m ≥ 2` and
`n ≥ 2`. -/
def GcdTensorDetConjecture : Prop :=
  ∀ {m n : ℕ}, 2 ≤ m → 2 ≤ n → GcdTensorDetConjectureAt m n

theorem gcdTensorDetConjectureAt_def (m n : ℕ) :
    GcdTensorDetConjectureAt m n =
      (∀ {s : Fin n → ℕ}, Function.Injective s → (∀ i : Fin n, 0 < s i) →
        (∏ i : Fin n, ((s i).totient : ℝ) ^ ((m - 1) ^ (n - 1)) ≤ (gcdTensor m s).det) ∧
          ((gcdTensor m s).det = ∏ i : Fin n, ((s i).totient : ℝ) ^ ((m - 1) ^ (n - 1)) ↔
            (Finset.univ.image s).IsFactorClosed)) := rfl

theorem gcdTensorDetConjecture_def :
    GcdTensorDetConjecture =
      (∀ {m n : ℕ}, 2 ≤ m → 2 ≤ n → GcdTensorDetConjectureAt m n) := rfl

/-- Unconditional proof of `GcdTensorDetConjectureAt 2 n` for every dimension `n : ℕ`. -/
theorem gcdTensorDetConjectureAt_two (n : ℕ) : GcdTensorDetConjectureAt 2 n := by
  intro s hs_inj hs_pos
  have hexp : ∀ i : Fin n,
      ((s i).totient : ℝ) ^ ((2 - 1) ^ (n - 1)) = ((s i).totient : ℝ) := fun i ↦ by
    simp
  simp only [hexp, det_two_eq_toMatrix_det]
  exact ⟨prod_totient_le_det_toMatrix_gcdTensor hs_inj hs_pos,
    det_toMatrix_gcdTensor_eq_prod_totient_iff hs_inj hs_pos⟩

/-- Unconditional proof of `GcdTensorDetConjectureAt m n` for every order `2 ≤ m` and dimension
`n ≤ 1`. -/
theorem gcdTensorDetConjectureAt_of_n_le_one {m n : ℕ} (hm : 2 ≤ m) (hn : n ≤ 1) :
    GcdTensorDetConjectureAt m n := by
  intro s _ hs_pos
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · rw [det_of_dimension_zero hm]
    simp
  · have hdiag : gcdTensor m s = diagonal (m := m) (fun i : Fin 1 ↦ (s i : ℝ)) := by
      funext idx
      have hidx : idx = fun _ ↦ 0 := funext fun k ↦ Subsingleton.elim _ _
      rw [hidx, gcdTensor_apply_const (by omega : 1 ≤ m) s 0,
        diagonal_apply_const (by omega : 0 < m)]
    have hdet : (gcdTensor m s).det = (s 0 : ℝ) := by
      rw [hdiag, det_diagonal hm]
      simp
    have hrhs : ∏ i : Fin 1, ((s i).totient : ℝ) ^ ((m - 1) ^ (1 - 1)) = ((s 0).totient : ℝ) := by
      simp
    rw [hdet, hrhs]
    refine ⟨by exact_mod_cast Nat.totient_le (s 0), ?_⟩
    have himg : Finset.univ.image s = {s 0} := by
      ext x; simp
    rw [himg]
    constructor
    · intro heq
      have htot : s 0 = (s 0).totient := by exact_mod_cast heq
      have hs0_one : s 0 = 1 := by
        by_contra hne
        have hlt := Nat.totient_lt (s 0) (by have := hs_pos 0; omega)
        omega
      rw [hs0_one]
      decide
    · intro hfc
      have h1_mem : 1 ∈ ({s 0} : Finset ℕ) :=
        hfc.mem_of_dvd (Finset.mem_singleton_self _) (one_dvd _)
      have hs0_one : s 0 = 1 := (Finset.mem_singleton.mp h1_mem).symm
      simp [hs0_one]

/-! ### Section 5: Higher-order intended-domain joint non-vacuity witnesses -/

/-- Joint intended-domain witness for **Theorem 1.9** (Theorem 1.8 in `v1`) at quartic order
`m = 4`, dimension `n = 3`, on the factor-closed set `s = ![1, 2, 3] : Fin 3 → ℕ`:
`(gcdTensor 4 ![1, 2, 3]).det = 1 ^ 9 * 1 ^ 9 * 2 ^ 9 = 512`. -/
theorem det_gcdTensor_four_one_two_three_witness :
    let s : Fin 3 → ℕ := ![1, 2, 3]
    Function.Injective s ∧
      (Finset.univ.image s).IsFactorClosed ∧
      (gcdTensor 4 s).det = 512 := by
  dsimp only
  have hs_inj : Function.Injective (![1, 2, 3] : Fin 3 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hfc : (Finset.univ.image (![1, 2, 3] : Fin 3 → ℕ)).IsFactorClosed := by decide
  refine ⟨hs_inj, hfc, ?_⟩
  rw [det_gcdTensor_of_isFactorClosed (by decide) hs_inj hfc]
  have h1 : Nat.totient 1 = 1 := by decide
  have h2 : Nat.totient 2 = 1 := by decide
  have h3 : Nat.totient 3 = 2 := by decide
  simp [Fin.prod_univ_three, h1, h2, h3]
  norm_num

/-- Joint intended-domain witness for **Theorem 3.8** at cubic order
`m = 3`, dimension `n = 3`, on the factor-closed set `s = ![1, 2, 3] : Fin 3 → ℕ` and
multiplicative arithmetic function `g = rpowArith 2` ($k \mapsto k^2$, with $(g * \mu)(k) > 0$
for all $k > 0$):
`((natGcdTensor 3 ![1, 2, 3]).entryMap (rpowArith 2)).det = 1 ^ 4 * 3 ^ 4 * 8 ^ 4 = 331776`. -/
theorem det_entryMap_natGcdTensor_rpow_two_witness :
    let s : Fin 3 → ℕ := ![1, 2, 3]
    let g : ArithmeticFunction ℝ := rpowArith 2
    Function.Injective s ∧
      (Finset.univ.image s).IsFactorClosed ∧
      g.IsMultiplicative ∧
      (∀ k : ℕ, 0 < k → 0 < (g * (μ : ArithmeticFunction ℝ)) k) ∧
      ((natGcdTensor 3 s).entryMap g).det = 331776 := by
  dsimp only
  let s : Fin 3 → ℕ := ![1, 2, 3]
  let g : ArithmeticFunction ℝ := rpowArith 2
  have hs_inj : Function.Injective s := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢
  have hfc : (Finset.univ.image s).IsFactorClosed := by decide
  have hg_mult : g.IsMultiplicative := isMultiplicative_rpowArith 2
  have hg_pos : ∀ k : ℕ, 0 < k → 0 < (g * (μ : ArithmeticFunction ℝ)) k :=
    fun k hk ↦ rpowArith_mul_moebius_pos (by norm_num) hk
  have hconv : ∀ x : ℕ, (g * (μ : ArithmeticFunction ℝ)) x =
      ∑ d ∈ Nat.divisorsAntidiagonal x, g d.1 * (μ d.2 : ℝ) := by
    intro x
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp
  have hdiv1 : Nat.divisorsAntidiagonal 1 = {(1, 1)} := by decide
  have hdiv2 : Nat.divisorsAntidiagonal 2 = {(1, 2), (2, 1)} := by decide
  have hdiv3 : Nat.divisorsAntidiagonal 3 = {(1, 3), (3, 1)} := by decide
  have h1 : (g * (μ : ArithmeticFunction ℝ)) 1 = 1 := by
    rw [hconv 1, hdiv1, Finset.sum_singleton]
    simp [g]
  have h2 : (g * (μ : ArithmeticFunction ℝ)) 2 = 3 := by
    rw [hconv 2, hdiv2, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hmu2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
    simp [g, hmu2]
    norm_num
  have h3 : (g * (μ : ArithmeticFunction ℝ)) 3 = 8 := by
    rw [hconv 3, hdiv3, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hmu3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
    simp [g, hmu3]
    norm_num
  refine ⟨hs_inj, hfc, hg_mult, hg_pos, ?_⟩
  rw [det_entryMap_natGcdTensor (by decide) hs_inj hfc g, Fin.prod_univ_three]
  have hs0 : s 0 = 1 := rfl
  have hs1 : s 1 = 2 := rfl
  have hs2 : s 2 = 3 := rfl
  rw [hs0, hs1, hs2, h1, h2, h3]
  norm_num

/-- Joint intended-domain witness for **Theorem 3.9** at cubic order `m = 3`, dimension `n = 3`,
on the GCD-closed yet **non-factor-closed** set `s = ![2, 4, 6] : Fin 3 → ℕ`:
`(gcdTensor 3 ![2, 4, 6]).det = 2 ^ 4 * 2 ^ 4 * 4 ^ 4 = 65536`. -/
theorem det_gcdTensor_three_two_four_six_witness :
    let s : Fin 3 → ℕ := ![2, 4, 6]
    Function.Injective s ∧
      IsGcdClosed (Finset.univ.image s) ∧
      ¬ (Finset.univ.image s).IsFactorClosed ∧
      (gcdTensor 3 s).det = 65536 := by
  dsimp only
  let s : Fin 3 → ℕ := ![2, 4, 6]
  have hs_inj : Function.Injective s := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢
  have hgcd : IsGcdClosed (Finset.univ.image s) := by decide
  have hnot_fc : ¬ (Finset.univ.image s).IsFactorClosed := by decide
  let S : Finset ℕ := Finset.univ.image s
  have hS_eq : S = {2, 4, 6} := by decide
  have hpsi2 : genTotient S 2 = 2 := by
    rw [genTotient_eq_sub (by decide), hS_eq]
    have hfilt : (({2, 4, 6} : Finset ℕ).erase 2).filter (· ∣ 2) = ∅ := by decide
    rw [hfilt]; norm_num
  have hpsi4 : genTotient S 4 = 2 := by
    rw [genTotient_eq_sub (by decide), hS_eq]
    have hfilt : (({2, 4, 6} : Finset ℕ).erase 4).filter (· ∣ 4) = {2} := by decide
    rw [hfilt, Finset.sum_singleton, ← hS_eq, hpsi2]
    norm_num
  have hpsi6 : genTotient S 6 = 4 := by
    rw [genTotient_eq_sub (by decide), hS_eq]
    have hfilt : (({2, 4, 6} : Finset ℕ).erase 6).filter (· ∣ 6) = {2} := by decide
    rw [hfilt, Finset.sum_singleton, ← hS_eq, hpsi2]
    norm_num
  refine ⟨hs_inj, hgcd, hnot_fc, ?_⟩
  rw [det_gcdTensor_of_isGcdClosed (by decide) hs_inj hgcd]
  change ∏ i : Fin 3, (genTotient S (s i)) ^ ((3 - 1) ^ (3 - 1)) = 65536
  rw [Fin.prod_univ_three]
  have hs0 : s 0 = 2 := rfl
  have hs1 : s 1 = 4 := rfl
  have hs2 : s 2 = 6 := rfl
  rw [hs0, hs1, hs2, hpsi2, hpsi4, hpsi6]
  norm_num

/-- Joint intended-domain witness for **Theorem 4.6** at cubic order
`m = 3`, dimension `n = 4`, on the infinite, non-linear, top-free meet semilattice `(Finset ℕ, ∩)`
with `s = ![∅, {0}, {1}, {0, 1}]` and `g A = (2 : ℝ) ^ A.card`:
`¬ s 1 ≤ s 2 ∧ ¬ s 2 ≤ s 1` and `(meetTensor (by decide : 1 ≤ 3) g s).det = 1`. -/
theorem det_meetTensor_finset_inter_witness :
    let s : Fin 4 → Finset ℕ := ![∅, {0}, {1}, {0, 1}]
    let g : Finset ℕ → ℝ := fun A ↦ (2 : ℝ) ^ A.card
    (¬ s 1 ≤ s 2 ∧ ¬ s 2 ≤ s 1) ∧
      (meetTensor (by decide : 1 ≤ 3) g s).det = 1 := by
  dsimp only
  let s : Fin 4 → Finset ℕ := ![∅, {0}, {1}, {0, 1}]
  let g : Finset ℕ → ℝ := fun A ↦ (2 : ℝ) ^ A.card
  have hincomp : ¬ s 1 ≤ s 2 ∧ ¬ s 2 ≤ s 1 := by decide
  have hs_inj : Function.Injective s := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hmc : IsMeetClosed (Finset.univ.map ⟨s, hs_inj⟩) := by
    rw [isMeetClosed_iff]
    intro x hx y hy
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx hy ⊢
    rcases hx with ⟨i, rfl⟩; rcases hy with ⟨j, rfl⟩
    fin_cases i <;> fin_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
  let S : Finset (Finset ℕ) := Finset.univ.map ⟨s, hs_inj⟩
  have hS_eq : S = {∅, {0}, {1}, {0, 1}} := by
    change Finset.univ.map ⟨s, hs_inj⟩ = {∅, {0}, {1}, {0, 1}}
    rw [Finset.map_eq_image]
    simp only [Function.Embedding.coeFn_mk]
    decide
  have hpsi0 : genMeetTotient S g ∅ = 1 := by
    rw [genMeetTotient_eq_sub g (hS_eq ▸ by decide), hS_eq]
    have hfilt : (({∅, {0}, {1}, {0, 1}} : Finset (Finset ℕ)).erase ∅).filter (· ≤ ∅) = ∅ := by
      decide
    rw [hfilt]; simp [g]
  have hpsi1 : genMeetTotient S g {0} = 1 := by
    rw [genMeetTotient_eq_sub g (hS_eq ▸ by decide), hS_eq]
    have hfilt :
        (({∅, {0}, {1}, {0, 1}} : Finset (Finset ℕ)).erase {0}).filter (· ≤ {0}) = {∅} := by
      decide
    rw [hfilt, Finset.sum_singleton, ← hS_eq, hpsi0]
    simp [g]; norm_num
  have hpsi2 : genMeetTotient S g {1} = 1 := by
    rw [genMeetTotient_eq_sub g (hS_eq ▸ by decide), hS_eq]
    have hfilt :
        (({∅, {0}, {1}, {0, 1}} : Finset (Finset ℕ)).erase {1}).filter (· ≤ {1}) = {∅} := by
      decide
    rw [hfilt, Finset.sum_singleton, ← hS_eq, hpsi0]
    simp [g]; norm_num
  have hpsi3 : genMeetTotient S g {0, 1} = 1 := by
    rw [genMeetTotient_eq_sub g (hS_eq ▸ by decide), hS_eq]
    have hfilt :
        (({∅, {0}, {1}, {0, 1}} : Finset (Finset ℕ)).erase {0, 1}).filter (· ≤ {0, 1}) =
          {∅, {0}, {1}} := by decide
    rw [hfilt, ← hS_eq]
    have hsum : ∑ y ∈ ({∅, {0}, {1}} : Finset (Finset ℕ)), genMeetTotient S g y =
        genMeetTotient S g ∅ + genMeetTotient S g {0} + genMeetTotient S g {1} := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        add_assoc]
    rw [hsum, hpsi0, hpsi1, hpsi2]
    have hcard : ({0, 1} : Finset ℕ).card = 2 := by decide
    simp [g, hcard]
    norm_num
  refine ⟨hincomp, ?_⟩
  rw [det_meetTensor_of_isMeetClosed (by decide) g hs_inj hmc]
  change ∏ i : Fin 4, (genMeetTotient S g (s i)) ^ ((3 - 1) ^ (4 - 1)) = 1
  rw [Fin.prod_univ_four]
  have hs0 : s 0 = ∅ := rfl
  have hs1 : s 1 = {0} := rfl
  have hs2 : s 2 = {1} := rfl
  have hs3 : s 3 = {0, 1} := rfl
  rw [hs0, hs1, hs2, hs3, hpsi0, hpsi1, hpsi2, hpsi3]
  norm_num


end Papers.arxiv_2506_24053
