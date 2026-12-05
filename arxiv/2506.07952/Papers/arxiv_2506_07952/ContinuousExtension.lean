module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07952.RowAntitoneMatrices
public import Papers.arxiv_2506_07952.Submodularity

import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous Extension of Integer-Lattice Functions (`arXiv:2506.07952`)

Formalization of Bach's continuous extension `f_↓` on `[0:m]^n` (`def: cts-extension`), the
canonical Frobenius pairing `frobeniusPairing`, permutation invariance, algebraic linearity laws,
the extension and rounding properties (`prop:LEproperties` items (a)–(c)), and the
continuous-relaxation equivalence (`prop:equivContRel`) from George Orfanides, Tim Hoheisel, and
Marwa El Halabi, *Discrete and Continuous Difference of Submodular Minimization*
(`arXiv:2506.07952v1`).

## Main declarations

- **Extension & pairing**: `Papers.arxiv_2506_07952.frobeniusPairing`,
  `Papers.arxiv_2506_07952.bachExtReal`, `Papers.arxiv_2506_07952.bachExt`,
  `Papers.arxiv_2506_07952.bachSubgrad`, `Papers.arxiv_2506_07952.roundMatrix`.
- **Permutation invariance & algebra**: `Papers.arxiv_2506_07952.bachExtReal_eq_sum_of_perm`,
  `Papers.arxiv_2506_07952.bachExtReal_add`, `Papers.arxiv_2506_07952.bachExtReal_sub`,
  `Papers.arxiv_2506_07952.bachExtReal_neg`, `Papers.arxiv_2506_07952.bachExtReal_smul_fun`,
  `Papers.arxiv_2506_07952.bachExtReal_smul_nonneg_mat`,
  `Papers.arxiv_2506_07952.frobeniusPairing_bachSubgrad_eq_bachExtReal`.
- **Extension, rounding & continuous relaxation**:
  `Papers.arxiv_2506_07952.bachExtReal_thetaInv`,
  `Papers.arxiv_2506_07952.prop_LE_extension`,
  `Papers.arxiv_2506_07952.prop_LE_round`,
  `Papers.arxiv_2506_07952.prop_equivContRel`,
  `Papers.arxiv_2506_07952.prop_LE_min_equiv`.

## Source correspondence

- `preliminaries.tex` (`\label{def: cts-extension}`, `\label{prop:LEproperties}` items (a)–(c)),
  `DSMinIntegerLattice.tex`, and
  `appendix-proofs.tex`: all declarations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section ExtensionDefs

/-- On `Fin n → Fin (m + 1)`, `IsNormalizedOn Set.univ F` is equivalent to `F 0 = 0`. -/
theorem isNormalizedOn_univ_iff_zero {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) :
    IsNormalizedOn (Set.univ : Set (Fin n → Fin (m + 1))) F ↔ F 0 = 0 := by
  rw [isNormalizedOn_iff]
  refine ⟨?_, fun hF0 ↦ ⟨0, Set.mem_univ _, fun x _ i ↦ Fin.zero_le (x i), hF0⟩⟩
  rintro ⟨xMin, -, hxMin, hF0⟩
  have hx0 : xMin = 0 := le_antisymm (hxMin 0 (Set.mem_univ _)) (fun i ↦ Fin.zero_le (xMin i))
  rwa [hx0] at hF0

/-- Canonical Frobenius bilinear pairing `∑ i, ∑ j, X i j * Y i j` on `Matrix (Fin n) (Fin m) ℝ`
compatible with the global `Matrix.module` instance. -/
noncomputable def frobeniusPairing (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y ↦ ∑ i : Fin n, ∑ j : Fin m, X i j * Y i j)
    (fun X₁ X₂ Y ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun c X Y ↦ by simp [Finset.mul_sum, mul_assoc])
    (fun X Y₁ Y₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun c X Y ↦ by simp [Finset.mul_sum, mul_left_comm])

theorem frobeniusPairing_def (n m : ℕ) (X Y : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusPairing n m X Y = ∑ i : Fin n, ∑ j : Fin m, X i j * Y i j := rfl

@[simp]
theorem frobeniusPairing_apply (n m : ℕ) (X Y : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusPairing n m X Y = ∑ i : Fin n, ∑ j : Fin m, X i j * Y i j := rfl

/-- Symmetry of `frobeniusPairing`. -/
theorem frobeniusPairing_symm (n m : ℕ) (X Y : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusPairing n m X Y = frobeniusPairing n m Y X := by
  simp only [frobeniusPairing_apply, mul_comm]

open scoped InnerProductSpace Matrix.Norms.Frobenius in
/-- Agreement of `frobeniusPairing` with the scoped Frobenius inner product `⟪X, Y⟫_ℝ`. -/
theorem frobeniusPairing_eq_inner (n m : ℕ) (X Y : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusPairing n m X Y = ⟪X, Y⟫_ℝ :=
  (Matrix.frobenius_real_inner_eq_sum_mul X Y).symm

/-- Real-valued continuous extension formula `f_↓(X)` (`def: cts-extension`) evaluated via
`canonicalPerm X` and `chainVec`. -/
noncomputable def bachExtReal {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ r : Fin (n * m),
    matFlat X (canonicalPerm X r) *
      (F (chainVec (canonicalPerm X) r.succ) - F (chainVec (canonicalPerm X) r.castSucc))

theorem bachExtReal_def {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    bachExtReal F X =
      ∑ r : Fin (n * m),
        matFlat X (canonicalPerm X r) *
          (F (chainVec (canonicalPerm X) r.succ) - F (chainVec (canonicalPerm X) r.castSucc)) :=
  rfl

/-- Extended-real continuous extension `f_↓ : ℝ^{n × m} → EReal`, equal to `bachExtReal F X` on
`rowAntitoneMat n m` (`ℝ_↓^{n×m}`) and `⊤` outside. -/
noncomputable def bachExt {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : EReal := by
  classical exact if X ∈ rowAntitoneMat n m then (bachExtReal F X : EReal) else ⊤

theorem bachExt_def {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    bachExt F X =
      (by classical exact if X ∈ rowAntitoneMat n m then (bachExtReal F X : EReal) else ⊤) :=
  rfl

@[simp]
theorem bachExt_of_mem {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    {X : Matrix (Fin n) (Fin m) ℝ} (hX : X ∈ rowAntitoneMat n m) :
    bachExt F X = (bachExtReal F X : EReal) := by
  classical simp [bachExt_def, hX]

@[simp]
theorem bachExt_of_notMem {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    {X : Matrix (Fin n) (Fin m) ℝ} (hX : X ∉ rowAntitoneMat n m) :
    bachExt F X = ⊤ := by
  classical simp [bachExt_def, hX]

@[simp]
theorem bachExt_ne_bot {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : bachExt F X ≠ ⊥ := by
  classical by_cases hX : X ∈ rowAntitoneMat n m <;> simp [hX]

@[simp]
theorem bachExt_ne_top_iff {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : bachExt F X ≠ ⊤ ↔ X ∈ rowAntitoneMat n m := by
  classical simp [bachExt_def]

theorem toReal_bachExt_of_mem {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    {X : Matrix (Fin n) (Fin m) ℝ} (hX : X ∈ rowAntitoneMat n m) :
    (bachExt F X).toReal = bachExtReal F X := by
  simp [bachExt_of_mem F hX]

/-- Candidate subgradient matrix `Y` (`prop:LEproperties` item (e)) associated to permutation `σ`:
`Y_{p_r, q_r} = F(y^r) - F(y^{r-1})`. -/
noncomputable def bachSubgrad {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (σ : Equiv.Perm (Fin (n * m))) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    let r := σ.symm (finProdFinEquiv (i, j))
    F (chainVec σ r.succ) - F (chainVec σ r.castSucc)

theorem bachSubgrad_def {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (σ : Equiv.Perm (Fin (n * m))) (i : Fin n) (j : Fin m) :
    bachSubgrad F σ i j =
      F (chainVec σ (σ.symm (finProdFinEquiv (i, j))).succ) -
        F (chainVec σ (σ.symm (finProdFinEquiv (i, j))).castSucc) := rfl

@[simp]
theorem bachSubgrad_apply_perm {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (σ : Equiv.Perm (Fin (n * m))) (r : Fin (n * m)) :
    bachSubgrad F σ (matIdx (σ r)).1 (matIdx (σ r)).2 =
      F (chainVec σ r.succ) - F (chainVec σ r.castSucc) := by
  simp [bachSubgrad_def]

end ExtensionDefs

section TelescopingAndSums

/-- Telescoping sum over `Fin N` for successive differences `g k.succ - g k.castSucc`. -/
theorem sum_fin_sub_eq {N : ℕ} (g : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (g k.succ - g k.castSucc) = g (Fin.last N) - g 0 := by
  induction N with
  | zero => simp [Fin.last]
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i ↦ g i.castSucc)
    have hcongr : ∑ i : Fin N, (g i.castSucc.succ - g i.castSucc.castSucc) =
        ∑ i : Fin N, (g i.succ.castSucc - g i.castSucc.castSucc) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.castSucc_succ]
    rw [hcongr, hprev]
    have hlast : g (Fin.last (N + 1)) = g (Fin.last N).succ := rfl
    have h0 : g (0 : Fin (N + 2)) = g (0 : Fin (N + 1)).castSucc := rfl
    have hmid : g (Fin.last N).castSucc = g (Fin.last N).castSucc := rfl
    rw [hlast, h0]; ring

/-- Prefix telescoping sum over `k : Fin N` with `k < d`. -/
theorem sum_fin_sub_take {N : ℕ} (g : Fin (N + 1) → ℝ) {d : ℕ} (hd : d ≤ N) :
    (∑ k : Fin N, if (k : ℕ) < d then g k.succ - g k.castSucc else 0) =
      g ⟨d, Nat.lt_succ_of_le hd⟩ - g 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd_lt : d < N := hd
    let dFin : Fin N := ⟨d, hd_lt⟩
    have hsplit : ∀ k : Fin N,
        (if (k : ℕ) < d + 1 then g k.succ - g k.castSucc else 0) =
          (if (k : ℕ) < d then g k.succ - g k.castSucc else 0) +
            (if k = dFin then g dFin.succ - g dFin.castSucc else 0) := fun k ↦ by
      by_cases hk : k = dFin
      · subst hk; simp [dFin]
      · have hne : (k : ℕ) ≠ d := fun h ↦ hk (Fin.ext h)
        have hiff : (k : ℕ) < d + 1 ↔ (k : ℕ) < d := by omega
        simp [hk, hiff]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [ih (Nat.le_of_lt hd_lt)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hc : dFin.castSucc = (⟨d, Nat.lt_succ_of_le (Nat.le_of_lt hd_lt)⟩ : Fin (N + 1)) := rfl
    have hs : dFin.succ = (⟨d + 1, Nat.lt_succ_of_le hd⟩ : Fin (N + 1)) := rfl
    rw [hc, hs]; ring

/-- Suffix telescoping sum over `k : Fin N` with `s ≤ k`:
`∑ k, (if s ≤ k then b k.castSucc - b k.succ else 0) = b s - b (Fin.last N)`. -/
theorem sum_fin_sub_drop {N : ℕ} (b : Fin (N + 1) → ℝ) (s : Fin (N + 1)) :
    (∑ k : Fin N, if (s : ℕ) ≤ (k : ℕ) then b k.castSucc - b k.succ else 0) =
      b s - b (Fin.last N) := by
  have hsplit : ∀ k : Fin N,
      (if (s : ℕ) ≤ (k : ℕ) then b k.castSucc - b k.succ else 0) +
        (if (k : ℕ) < (s : ℕ) then b k.castSucc - b k.succ else 0) =
      -(b k.succ - b k.castSucc) := fun k ↦ by
    by_cases hk : (s : ℕ) ≤ (k : ℕ)
    · simp [hk, not_lt.2 hk]
    · have hlt : (k : ℕ) < (s : ℕ) := Nat.lt_of_not_ge hk
      simp [hk, hlt]
  have htot := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hsplit k
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_fin_sub_eq b] at htot
  have hneg_take : (∑ k : Fin N, if (k : ℕ) < (s : ℕ) then b k.castSucc - b k.succ else 0) =
      -(b s - b 0) := by
    have hcongr : (∑ k : Fin N, if (k : ℕ) < (s : ℕ) then b k.castSucc - b k.succ else 0) =
        -(∑ k : Fin N, if (k : ℕ) < (s : ℕ) then b k.succ - b k.castSucc else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hcongr, sum_fin_sub_take b (Nat.le_of_lt_succ s.isLt)]
  rw [hneg_take] at htot
  linarith

/-- Reindexing a double matrix sum by any permutation `σ : Equiv.Perm (Fin (n * m))`. -/
theorem sum_matIdx_perm {n m : ℕ} (σ : Equiv.Perm (Fin (n * m))) (g : Fin n → Fin m → ℝ) :
    (∑ i : Fin n, ∑ j : Fin m, g i j) =
      ∑ r : Fin (n * m), g (matIdx (σ r)).1 (matIdx (σ r)).2 := by
  calc ∑ i : Fin n, ∑ j : Fin m, g i j
      = ∑ p : Fin n × Fin m, g p.1 p.2 :=
        (Fintype.sum_prod_type fun p : Fin n × Fin m ↦ g p.1 p.2).symm
    _ = ∑ r : Fin (n * m), g (matIdx r).1 (matIdx r).2 :=
        (Equiv.sum_comp finProdFinEquiv.symm fun p ↦ g p.1 p.2).symm
    _ = ∑ r : Fin (n * m), g (matIdx (σ r)).1 (matIdx (σ r)).2 :=
        (Equiv.sum_comp σ fun r ↦ g (matIdx r).1 (matIdx r).2).symm

end TelescopingAndSums

section PermutationInvariance

/-- Coordinate `(chainVec σ r i : ℕ)` equals the count of steps `s < r` in row `i`. -/
theorem chainVec_val_eq_sum_lt {n m : ℕ} (σ : Equiv.Perm (Fin (n * m)))
    (r : Fin (n * m + 1)) (i : Fin n) :
    (chainVec σ r i : ℕ) =
      ∑ s : Fin (n * m), if (s : ℕ) < (r : ℕ) ∧ (matIdx (σ s)).1 = i then 1 else 0 := by
  rcases r with ⟨rval, hr⟩
  induction rval with
  | zero =>
    have hr0 : (⟨0, hr⟩ : Fin (n * m + 1)) = 0 := rfl
    simp [hr0, chainVec_zero]
  | succ k ih =>
    have hk : k < n * m := Nat.lt_of_succ_lt_succ hr
    let r0 : Fin (n * m) := ⟨k, hk⟩
    have hr_cast : (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (n * m + 1)) = r0.castSucc := rfl
    have hr_succ : (⟨k + 1, hr⟩ : Fin (n * m + 1)) = r0.succ := rfl
    have ihk := ih (Nat.lt_succ_of_lt hk)
    rw [hr_cast] at ihk
    rw [hr_succ, chainVec_succ_val, ihk]
    have hstep : ∀ s : Fin (n * m),
        (if (s : ℕ) < k + 1 ∧ (matIdx (σ s)).1 = i then (1 : ℕ) else 0) =
          (if (s : ℕ) < k ∧ (matIdx (σ s)).1 = i then 1 else 0) +
            if s = r0 ∧ (matIdx (σ r0)).1 = i then 1 else 0 := fun s ↦ by
      by_cases hsr : s = r0
      · subst hsr; simp [r0]
      · have hsne : (s : ℕ) ≠ k := fun h ↦ hsr (Fin.ext h)
        have hiff : (s : ℕ) < k + 1 ↔ (s : ℕ) < k := by omega
        simp [hsr, hiff]
    simp_rw [Fin.val_succ, show (r0 : ℕ) = k from rfl, hstep, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single r0]
    · by_cases hi : i = (matIdx (σ r0)).1
      · simp [hi]
      · simp [hi, Ne.symm hi]
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ r0) h

private lemma chainVec_eq_of_strict_jump {n m M : ℕ} (hNM : n * m = M + 1)
    {X : Matrix (Fin n) (Fin m) ℝ} {σ τ : Equiv.Perm (Fin (n * m))}
    (hσ : IsNonIncreasingPerm X σ) (hτ : IsNonIncreasingPerm X τ)
    {j : Fin M} (hjump : matFlat X (σ (Fin.cast hNM.symm j.succ)) <
      matFlat X (σ (Fin.cast hNM.symm j.castSucc))) :
    chainVec σ (Fin.cast (by omega) j.succ.castSucc) =
      chainVec τ (Fin.cast (by omega) j.succ.castSucc) := by
  have heq_tup : matFlat X ∘ σ = matFlat X ∘ τ := Tuple.unique_antitone hσ hτ
  let c : ℝ := matFlat X (σ (Fin.cast hNM.symm j.succ))
  have hc_eq : c = matFlat X (τ (Fin.cast hNM.symm j.succ)) := congrFun heq_tup _
  have hjump_τ : matFlat X (τ (Fin.cast hNM.symm j.succ)) <
      matFlat X (τ (Fin.cast hNM.symm j.castSucc)) := by
    have h1 : matFlat X (τ (Fin.cast hNM.symm j.succ)) =
        matFlat X (σ (Fin.cast hNM.symm j.succ)) := (congrFun heq_tup _).symm
    have h2 : matFlat X (τ (Fin.cast hNM.symm j.castSucc)) =
        matFlat X (σ (Fin.cast hNM.symm j.castSucc)) := (congrFun heq_tup _).symm
    rw [h1, h2]
    exact hjump
  have hpred_aux : ∀ (π : Equiv.Perm (Fin (n * m))), IsNonIncreasingPerm X π →
      matFlat X (π (Fin.cast hNM.symm j.succ)) <
        matFlat X (π (Fin.cast hNM.symm j.castSucc)) →
      ∀ s : Fin (n * m),
        (s : ℕ) < ((j.succ.castSucc : Fin (M + 2)) : ℕ) ↔
          matFlat X (π (Fin.cast hNM.symm j.succ)) < matFlat X (π s) := by
    intro π hπ hj s
    have hval_j : ((j.succ.castSucc : Fin (M + 2)) : ℕ) = (j : ℕ) + 1 := rfl
    constructor
    · intro hs
      have hle : s ≤ Fin.cast hNM.symm j.castSucc := by
        rw [← Fin.val_fin_le, Fin.val_cast, Fin.val_castSucc]; omega
      exact lt_of_lt_of_le hj (hπ hle)
    · intro hgt
      by_contra hnot
      have hle : Fin.cast hNM.symm j.succ ≤ s := by
        rw [← Fin.val_fin_le, Fin.val_cast, Fin.val_succ]; omega
      exact (not_le_of_gt hgt) (hπ hle)
  have hpred_σ := hpred_aux σ hσ hjump
  have hpred_τ := hpred_aux τ hτ hjump_τ
  ext i
  rw [chainVec_val_eq_sum_lt, chainVec_val_eq_sum_lt]
  have hsum_σ :
      (∑ s : Fin (n * m),
        if (s : ℕ) < (Fin.cast (by omega) j.succ.castSucc : Fin (n * m + 1)).1 ∧
            (matIdx (σ s)).1 = i
          then 1 else 0) =
      ∑ u : Fin (n * m), if c < matFlat X u ∧ (matIdx u).1 = i then 1 else 0 := by
    calc (∑ s : Fin (n * m),
          if (s : ℕ) < (Fin.cast (by omega) j.succ.castSucc : Fin (n * m + 1)).1 ∧
              (matIdx (σ s)).1 = i
            then 1 else 0)
        = ∑ s : Fin (n * m), if c < matFlat X (σ s) ∧ (matIdx (σ s)).1 = i then 1 else 0 :=
          Finset.sum_congr rfl fun s _ ↦ by simp only [Fin.val_cast, hpred_σ s, c]
      _ = ∑ u : Fin (n * m), if c < matFlat X u ∧ (matIdx u).1 = i then 1 else 0 :=
          Equiv.sum_comp σ (fun u ↦ if c < matFlat X u ∧ (matIdx u).1 = i then 1 else 0)
  have hsum_τ :
      (∑ s : Fin (n * m),
        if (s : ℕ) < (Fin.cast (by omega) j.succ.castSucc : Fin (n * m + 1)).1 ∧
            (matIdx (τ s)).1 = i
          then 1 else 0) =
      ∑ u : Fin (n * m), if c < matFlat X u ∧ (matIdx u).1 = i then 1 else 0 := by
    calc (∑ s : Fin (n * m),
          if (s : ℕ) < (Fin.cast (by omega) j.succ.castSucc : Fin (n * m + 1)).1 ∧
              (matIdx (τ s)).1 = i
            then 1 else 0)
        = ∑ s : Fin (n * m), if c < matFlat X (τ s) ∧ (matIdx (τ s)).1 = i then 1 else 0 :=
          Finset.sum_congr rfl fun s _ ↦ by simp only [Fin.val_cast, hpred_τ s, hc_eq]
      _ = ∑ u : Fin (n * m), if c < matFlat X u ∧ (matIdx u).1 = i then 1 else 0 :=
          Equiv.sum_comp τ (fun u ↦ if c < matFlat X u ∧ (matIdx u).1 = i then 1 else 0)
  rw [hsum_σ, hsum_τ]

private lemma abel_sum_perm {M : ℕ} (a : Fin (M + 1) → ℝ) (S : Fin (M + 2) → ℝ) :
    ∑ r : Fin (M + 1), a r * (S r.succ - S r.castSucc) =
      (∑ j : Fin M, (a j.castSucc - a j.succ) * S j.succ.castSucc) +
        a (Fin.last M) * S (Fin.last (M + 1)) - a 0 * S 0 := by
  have hsplit : ∑ r : Fin (M + 1), a r * (S r.succ - S r.castSucc) =
      (∑ r : Fin (M + 1), a r * S r.succ) - ∑ r : Fin (M + 1), a r * S r.castSucc := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ r : Fin (M + 1), a r * S r.succ =
      (∑ j : Fin M, a j.castSucc * S j.succ.castSucc) +
        a (Fin.last M) * S (Fin.last (M + 1)) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
  have h2 : ∑ r : Fin (M + 1), a r * S r.castSucc =
      a 0 * S 0 + ∑ j : Fin M, a j.succ * S j.succ.castSucc :=
    Fin.sum_univ_succ (fun r : Fin (M + 1) ↦ a r * S r.castSucc)
  rw [hsplit, h1, h2]
  have hcomb : (∑ j : Fin M, a j.castSucc * S j.succ.castSucc) -
      ∑ j : Fin M, a j.succ * S j.succ.castSucc =
      ∑ j : Fin M, (a j.castSucc - a j.succ) * S j.succ.castSucc := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- **Permutation invariance of `bachExtReal` (`preliminaries.tex:127`)**: any non-increasing
permutation `σ` of `X` yields the same continuous-extension sum `bachExtReal F X`. -/
theorem bachExtReal_eq_sum_of_perm {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    {X : Matrix (Fin n) (Fin m) ℝ} {σ : Equiv.Perm (Fin (n * m))}
    (hσ : IsNonIncreasingPerm X σ) :
    ∑ r : Fin (n * m), matFlat X (σ r) * (F (chainVec σ r.succ) - F (chainVec σ r.castSucc)) =
      bachExtReal F X := by
  rw [bachExtReal_def]
  set τ := canonicalPerm X
  have hτ : IsNonIncreasingPerm X τ := isNonIncreasingPerm_canonicalPerm X
  by_cases h0 : n * m = 0
  · have hempty : IsEmpty (Fin (n * m)) := ⟨fun r ↦ absurd r.isLt (by omega)⟩
    have huniv : (Finset.univ : Finset (Fin (n * m))) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun r _ ↦ hempty.elim r
    rw [huniv, Finset.sum_empty, Finset.sum_empty]
  · set M := n * m - 1
    have hNM : n * m = M + 1 := by omega
    let e : Fin (M + 1) ≃ Fin (n * m) := finCongr hNM.symm
    let e' : Fin (M + 2) ≃ Fin (n * m + 1) := finCongr (by omega)
    have hsum_perm (π : Equiv.Perm (Fin (n * m))) :
        ∑ r : Fin (n * m), matFlat X (π r) *
          (F (chainVec π r.succ) - F (chainVec π r.castSucc)) =
        ∑ r : Fin (M + 1), matFlat X (π (e r)) *
          (F (chainVec π (e' r.succ)) - F (chainVec π (e' r.castSucc))) := by
      refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
      have hs : (e r).succ = e' r.succ := Fin.ext (by simp [e, e'])
      have hc : (e r).castSucc = e' r.castSucc := Fin.ext (by simp [e, e'])
      rw [hs, hc]
    rw [hsum_perm σ, hsum_perm τ,
      abel_sum_perm (fun r ↦ matFlat X (σ (e r))) (fun r' ↦ F (chainVec σ (e' r'))),
      abel_sum_perm (fun r ↦ matFlat X (τ (e r))) (fun r' ↦ F (chainVec τ (e' r')))]
    have heq_tup : matFlat X ∘ σ = matFlat X ∘ τ := Tuple.unique_antitone hσ hτ
    have ha : ∀ r : Fin (M + 1), matFlat X (σ (e r)) = matFlat X (τ (e r)) :=
      fun r ↦ congrFun heq_tup (e r)
    have hzero : chainVec σ (e' 0) = chainVec τ (e' 0) := by
      have hz : e' 0 = 0 := Fin.ext (by simp [e'])
      rw [hz, chainVec_zero, chainVec_zero]
    have hlast : chainVec σ (e' (Fin.last (M + 1))) = chainVec τ (e' (Fin.last (M + 1))) := by
      have hl : e' (Fin.last (M + 1)) = Fin.last (n * m) := Fin.ext (by simp [e', hNM])
      rw [hl, chainVec_last, chainVec_last]
    have hmid : ∑ j : Fin M,
          (matFlat X (σ (e j.castSucc)) - matFlat X (σ (e j.succ))) *
            F (chainVec σ (e' j.succ.castSucc)) =
        ∑ j : Fin M,
          (matFlat X (τ (e j.castSucc)) - matFlat X (τ (e j.succ))) *
            F (chainVec τ (e' j.succ.castSucc)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hle : matFlat X (σ (e j.succ)) ≤ matFlat X (σ (e j.castSucc)) :=
        hσ (Fin.mk_le_mk.2 (Nat.le_succ _))
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← ha j.castSucc, ← ha j.succ, heq, sub_self, zero_mul, zero_mul]
      · rw [ha j.castSucc, ha j.succ]
        have hc := chainVec_eq_of_strict_jump hNM hσ hτ (j := j) hlt
        rw [show Fin.cast (by omega) j.succ.castSucc = e' j.succ.castSucc from rfl] at hc
        rw [hc]
    rw [hmid, ha (Fin.last M), ha 0, hlast, hzero]

/-- Abel-summation form of `bachExtReal F X` when `F 0 = 0` and `n * m = M + 1`. -/
theorem bachExtReal_eq_abel_of_zero {n m M : ℕ} (hNM : n * m = M + 1)
    {F : (Fin n → Fin (m + 1)) → ℝ} (hF0 : F 0 = 0) (X : Matrix (Fin n) (Fin m) ℝ) :
    let σ := canonicalPerm X
    let e : Fin (M + 1) ≃ Fin (n * m) := finCongr hNM.symm
    let e' : Fin (M + 2) ≃ Fin (n * m + 1) := finCongr (by omega)
    bachExtReal F X =
      (∑ j : Fin M, (matFlat X (σ (e j.castSucc)) - matFlat X (σ (e j.succ))) *
        F (chainVec σ (e' j.succ.castSucc))) +
      matFlat X (σ (e (Fin.last M))) * F (fun _ ↦ Fin.last m) := by
  intro σ e e'
  rw [bachExtReal_def]
  have hsum : ∑ r : Fin (n * m), matFlat X (σ r) *
        (F (chainVec σ r.succ) - F (chainVec σ r.castSucc)) =
      ∑ r : Fin (M + 1), matFlat X (σ (e r)) *
        (F (chainVec σ (e' r.succ)) - F (chainVec σ (e' r.castSucc))) := by
    refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    have hs : (e r).succ = e' r.succ := Fin.ext (by simp [e, e'])
    have hc : (e r).castSucc = e' r.castSucc := Fin.ext (by simp [e, e'])
    rw [hs, hc]
  rw [hsum, abel_sum_perm (fun r ↦ matFlat X (σ (e r))) (fun r' ↦ F (chainVec σ (e' r')))]
  have h0 : chainVec σ (e' 0) = 0 := by
    rw [show e' 0 = 0 from Fin.ext (by simp [e']), chainVec_zero]
  have hl : chainVec σ (e' (Fin.last (M + 1))) = fun _ ↦ Fin.last m := by
    rw [show e' (Fin.last (M + 1)) = Fin.last (n * m) from Fin.ext (by simp [e', hNM]),
      chainVec_last]
  rw [h0, hF0, mul_zero, sub_zero, hl]

end PermutationInvariance

section AlgebraAndPairings

/-- Additivity of `bachExtReal` in the discrete function (`prop:LEproperties` item (f)). -/
theorem bachExtReal_add {n m : ℕ} (G H : (Fin n → Fin (m + 1)) → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    bachExtReal (G + H) X = bachExtReal G X + bachExtReal H X := by
  simp only [bachExtReal_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Linearity of `bachExtReal` under function subtraction (`prop:LEproperties` item (f)). -/
theorem bachExtReal_sub {n m : ℕ} (G H : (Fin n → Fin (m + 1)) → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    bachExtReal (fun x ↦ G x - H x) X = bachExtReal G X - bachExtReal H X := by
  simp only [bachExtReal_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Negating `F` negates `bachExtReal F`. -/
theorem bachExtReal_neg {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    bachExtReal (-F) X = -bachExtReal F X := by
  simp only [bachExtReal_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Scaling `F` scales `bachExtReal F`. -/
theorem bachExtReal_smul_fun {n m : ℕ} (c : ℝ) (F : (Fin n → Fin (m + 1)) → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    bachExtReal (fun x ↦ c * F x) X = c * bachExtReal F X := by
  simp only [bachExtReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Adding a constant to `F` does not change `bachExtReal F`. -/
theorem bachExtReal_add_const {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) (c : ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    bachExtReal (fun x ↦ F x + c) X = bachExtReal F X := by
  simp [bachExtReal_def]

/-- `bachExtReal F 0 = 0` for any `F`. -/
@[simp]
theorem bachExtReal_zero {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) :
    bachExtReal F (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  simp [bachExtReal_def, matFlat_def]

/-- Positive homogeneity of `bachExtReal F` in the matrix argument `X` (`0 ≤ c`). -/
theorem bachExtReal_smul_nonneg_mat {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    bachExtReal F (c • X) = c * bachExtReal F X := by
  let σ := canonicalPerm X
  have hσ : IsNonIncreasingPerm (c • X) σ :=
    isNonIncreasingPerm_smul_nonneg (isNonIncreasingPerm_canonicalPerm X) hc
  rw [← bachExtReal_eq_sum_of_perm F hσ, bachExtReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only [σ]
  simp only [matFlat_def, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- Frobenius pairing with `bachSubgrad F σ` equals `bachExtReal F X` whenever `σ` is a
non-increasing permutation of `X`. -/
theorem frobeniusPairing_bachSubgrad_eq_bachExtReal {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    {X : Matrix (Fin n) (Fin m) ℝ} {σ : Equiv.Perm (Fin (n * m))}
    (hσ : IsNonIncreasingPerm X σ) :
    frobeniusPairing n m X (bachSubgrad F σ) = bachExtReal F X := by
  rw [frobeniusPairing_apply, sum_matIdx_perm σ, ← bachExtReal_eq_sum_of_perm F hσ]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [bachSubgrad_apply_perm, matFlat_def]

/-- Pairing `bachSubgrad F σ` with the all-ones matrix equals `F ((m, ..., m)) - F 0`. -/
theorem frobeniusPairing_allOnes_bachSubgrad {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (σ : Equiv.Perm (Fin (n * m))) :
    frobeniusPairing n m (Matrix.of (fun (_ : Fin n) (_ : Fin m) ↦ (1 : ℝ))) (bachSubgrad F σ) =
      F (fun _ ↦ Fin.last m) - F 0 := by
  rw [frobeniusPairing_apply, sum_matIdx_perm σ]
  have hsum : (∑ r : Fin (n * m),
      Matrix.of (fun (_ : Fin n) (_ : Fin m) ↦ (1 : ℝ)) (matIdx (σ r)).1 (matIdx (σ r)).2 *
        bachSubgrad F σ (matIdx (σ r)).1 (matIdx (σ r)).2) =
      ∑ r : Fin (n * m), (F (chainVec σ r.succ) - F (chainVec σ r.castSucc)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.of_apply, one_mul, bachSubgrad_apply_perm]
  rw [hsum, sum_fin_sub_eq (fun r ↦ F (chainVec σ r)), chainVec_last, chainVec_zero]

end AlgebraAndPairings

section ExtensionAndRounding

private lemma sum_thetaInv_eq {n m : ℕ} (x : Fin n → Fin (m + 1)) (i : Fin n) :
    (∑ j : Fin m, thetaInv x i j) = (x i : ℝ) := by
  have h1 := thetaMap_coe_eq_mulVec_one (thetaInv_mem_rowAntitoneBinMat x) i
  rw [thetaMap_thetaInv] at h1
  simpa [Matrix.mulVec, dotProduct] using h1.symm

/-- **Continuous extension at `Θ⁻¹(x)` (`prop:LEproperties` item (a))**. -/
theorem bachExtReal_thetaInv {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} (hF0 : F 0 = 0)
    (x : Fin n → Fin (m + 1)) : bachExtReal F (thetaInv x) = F x := by
  let X := thetaInv x
  have hX : X ∈ rowAntitoneBinMat n m := thetaInv_mem_rowAntitoneBinMat x
  let σ := canonicalPerm X
  have hσ : IsNonIncreasingPerm X σ := isNonIncreasingPerm_canonicalPerm X
  let d : ℕ := ∑ i : Fin n, (x i : ℕ)
  have hd_le : d ≤ n * m := calc
    d = ∑ i : Fin n, (x i : ℕ) := rfl
    _ ≤ ∑ _i : Fin n, m := Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (x i).isLt
    _ = n * m := by simp
  have hsum_X : ∑ r : Fin (n * m), matFlat X (σ r) = (d : ℝ) := by
    rw [Equiv.sum_comp σ (matFlat X), ← Equiv.sum_comp finProdFinEquiv (matFlat X),
      Fintype.sum_prod_type]
    simp only [matFlat_finProdFinEquiv]
    calc ∑ i : Fin n, ∑ j : Fin m, X i j
        = ∑ i : Fin n, (x i : ℝ) := Finset.sum_congr rfl fun i _ ↦ sum_thetaInv_eq x i
      _ = (d : ℝ) := by simp [d]
  have hbin : ∀ r : Fin (n * m), matFlat X (σ r) = 0 ∨ matFlat X (σ r) = 1 := fun r ↦ by
    simp only [matFlat_def]; simpa using hX.2 (matIdx (σ r)).1 (matIdx (σ r)).2
  have hval : ∀ r : Fin (n * m),
      matFlat X (σ r) = if (r : ℕ) < d then 1 else 0 := fun r ↦ by
    by_cases hr : (r : ℕ) < d
    · simp only [hr, ↓reduceIte]
      by_contra hne
      have h0 : matFlat X (σ r) = 0 := (hbin r).resolve_right hne
      have hle_sum : ∑ s : Fin (n * m), matFlat X (σ s) ≤ (r : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun s : Fin (n * m) ↦ s < r) (fun s ↦ matFlat X (σ s))]
        have hzero : ∑ s ∈ Finset.univ.filter (fun s : Fin (n * m) ↦ ¬ s < r),
            matFlat X (σ s) = 0 := Finset.sum_eq_zero fun s hs ↦ by
          have hrs : r ≤ s := not_lt.1 (Finset.mem_filter.1 hs).2
          have hle : matFlat X (σ s) ≤ 0 := h0 ▸ hσ hrs
          rcases hbin s with hs0 | hs1
          · exact hs0
          · rw [hs1] at hle; norm_num at hle
        have hfilt_eq : Finset.univ.filter (fun s : Fin (n * m) ↦ s < r) = Finset.Iio r := by
          ext s; simp
        rw [hzero, add_zero, hfilt_eq]
        have hle1 : ∑ s ∈ Finset.Iio r, matFlat X (σ s) ≤ ∑ _s ∈ Finset.Iio r, (1 : ℝ) :=
          Finset.sum_le_sum fun s _ ↦ by rcases hbin s with h0' | h1' <;> [simp [h0']; simp [h1']]
        refine hle1.trans ?_
        simp [Fin.card_Iio]
      rw [hsum_X] at hle_sum
      have hdr : (d : ℝ) < (d : ℝ) := lt_of_le_of_lt hle_sum (by exact_mod_cast hr)
      exact lt_irrefl _ hdr
    · simp only [hr, ↓reduceIte]
      by_contra hne
      have h1 : matFlat X (σ r) = 1 := (hbin r).resolve_left hne
      have hge_sum : ((r : ℕ) + 1 : ℝ) ≤ ∑ s : Fin (n * m), matFlat X (σ s) := by
        have hle_part : ∑ s ∈ Finset.Iic r, matFlat X (σ s) ≤
            ∑ s : Fin (n * m), matFlat X (σ s) :=
          Finset.sum_le_univ_sum_of_nonneg fun s ↦ by
            rcases hbin s with h0' | h1' <;> [simp [h0']; simp [h1']]
        have heq_part : ∑ s ∈ Finset.Iic r, matFlat X (σ s) = ∑ _s ∈ Finset.Iic r, (1 : ℝ) :=
          Finset.sum_congr rfl fun s hs ↦ by
            have hge : 1 ≤ matFlat X (σ s) := h1 ▸ hσ (Finset.mem_Iic.1 hs)
            rcases hbin s with hs0 | hs1
            · rw [hs0] at hge; norm_num at hge
            · exact hs1
        refine le_trans ?_ (heq_part.symm.trans_le hle_part)
        simp [Fin.card_Iic]
      rw [hsum_X] at hge_sum
      have hlt : d ≤ (r : ℕ) := not_lt.1 hr
      have hbad : (d : ℝ) + 1 ≤ (d : ℝ) := le_trans (by exact_mod_cast Nat.succ_le_succ hlt) hge_sum
      linarith
  let dFin : Fin (n * m + 1) := ⟨d, Nat.lt_succ_of_le hd_le⟩
  have hchain : chainVec σ dFin = x := by
    ext i
    rw [chainVec_val_eq_sum_lt]
    have h1 : (∑ s : Fin (n * m), if (s : ℕ) < (dFin : ℕ) ∧ (matIdx (σ s)).1 = i then 1 else 0) =
        ∑ s : Fin (n * m), if matFlat X (σ s) = 1 ∧ (matIdx (σ s)).1 = i then 1 else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hval s]
      by_cases hs : (s : ℕ) < d <;> simp [dFin, hs]
    rw [h1, Equiv.sum_comp σ (fun u ↦ if matFlat X u = 1 ∧ (matIdx u).1 = i then 1 else 0)]
    have h2 : (∑ u : Fin (n * m), if matFlat X u = 1 ∧ (matIdx u).1 = i then 1 else 0) =
        ∑ j : Fin m, if X i j = 1 then 1 else 0 := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [matFlat_finProdFinEquiv]
      · intro i' _ hi'
        exact Finset.sum_eq_zero fun j _ ↦ by simp [matIdx_finProdFinEquiv, hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h2]
    have h3 : ((∑ j : Fin m, if X i j = 1 then 1 else 0 : ℕ) : ℝ) = ((x i : ℕ) : ℝ) := by
      push_cast
      have hx_eq : ∑ j : Fin m, (if X i j = 1 then (1 : ℝ) else 0) = ∑ j : Fin m, X i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hb : X i j = 0 ∨ X i j = 1 := by simpa using hX.2 i j
        rcases hb with h0 | h1' <;> [simp [h0]; simp [h1']]
      rw [hx_eq]
      exact sum_thetaInv_eq x i
    exact_mod_cast h3
  rw [bachExtReal_def]
  have hsum_d : (∑ r : Fin (n * m), matFlat X (σ r) *
      (F (chainVec σ r.succ) - F (chainVec σ r.castSucc))) =
      ∑ r : Fin (n * m),
        if (r : ℕ) < d then F (chainVec σ r.succ) - F (chainVec σ r.castSucc) else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hval r]
    split_ifs <;> simp
  rw [hsum_d, sum_fin_sub_take (fun r ↦ F (chainVec σ r)) hd_le, hchain, chainVec_zero, hF0,
    sub_zero]

/-- **Extension property on `{0, 1}_↓^{n×m}` (`prop:LEproperties` item (a))**:
`f_↓(X) = F(Θ(X))` for every normalized `F` and binary row non-increasing matrix `X`. -/
theorem prop_LE_extension {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} (hF0 : F 0 = 0)
    {X : Matrix (Fin n) (Fin m) ℝ} (hX : X ∈ rowAntitoneBinMat n m) :
    bachExtReal F X = F (thetaMap X) ∧ bachExt F X = (F (thetaMap X) : EReal) := by
  have hr : bachExtReal F X = F (thetaMap X) := by
    nth_rw 1 [← thetaInv_thetaMap hX]
    exact bachExtReal_thetaInv hF0 (thetaMap X)
  exact ⟨hr, by rw [bachExt_of_mem F (rowAntitoneUnitMat_subset_rowAntitoneMat n m
    (rowAntitoneBinMat_subset_rowAntitoneUnitMat n m hX)), hr]⟩

/-- Rounding operator `roundMatrix F X` (`prop:LEproperties` item (c)) returning a minimizer of `F`
among the chain vectors `{y^0, ..., y^{nm}}` induced by `canonicalPerm X`. -/
noncomputable def roundMatrix {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : Fin n → Fin (m + 1) :=
  chainVec (canonicalPerm X)
    (Finset.univ.exists_min_image (fun r : Fin (n * m + 1) ↦ F (chainVec (canonicalPerm X) r))
      Finset.univ_nonempty).choose

theorem roundMatrix_mem_chain {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    ∃ r : Fin (n * m + 1), roundMatrix F X = chainVec (canonicalPerm X) r :=
  ⟨_, rfl⟩

theorem roundMatrix_le_chain {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (r : Fin (n * m + 1)) :
    F (roundMatrix F X) ≤ F (chainVec (canonicalPerm X) r) :=
  (Finset.univ.exists_min_image (fun s : Fin (n * m + 1) ↦ F (chainVec (canonicalPerm X) s))
    Finset.univ_nonempty).choose_spec.2 r (Finset.mem_univ r)

/-- **Rounding bound (`prop:LEproperties` item (c))**: for normalized `F` and `X ∈ [0,1]_↓^{n×m}`,
`F(round(X)) ≤ f_↓(X)`. -/
theorem prop_LE_round {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} (hF0 : F 0 = 0)
    {X : Matrix (Fin n) (Fin m) ℝ} (hX : X ∈ rowAntitoneUnitMat n m) :
    F (roundMatrix F X) ≤ bachExtReal F X := by
  by_cases h0 : n * m = 0
  · have hempty : IsEmpty (Fin (n * m)) := ⟨fun r ↦ absurd r.isLt (by omega)⟩
    have huniv : (Finset.univ : Finset (Fin (n * m))) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun r _ ↦ hempty.elim r
    have hExt0 : bachExtReal F X = 0 := by rw [bachExtReal_def, huniv, Finset.sum_empty]
    rw [hExt0, ← hF0, ← chainVec_zero (canonicalPerm X)]
    exact roundMatrix_le_chain F X 0
  · set M := n * m - 1
    have hNM : n * m = M + 1 := by omega
    let σ := canonicalPerm X
    let e : Fin (M + 1) ≃ Fin (n * m) := finCongr hNM.symm
    let e' : Fin (M + 2) ≃ Fin (n * m + 1) := finCongr (by omega)
    let a : Fin (M + 1) → ℝ := fun r ↦ matFlat X (σ (e r))
    have ha_icc : ∀ r, 0 ≤ a r ∧ a r ≤ 1 := fun r ↦ by
      simp only [a, matFlat_def]; exact hX.2 _ _
    have hσ : IsNonIncreasingPerm X σ := isNonIncreasingPerm_canonicalPerm X
    have habel := bachExtReal_eq_abel_of_zero hNM hF0 X
    dsimp only at habel
    rw [habel]
    have hw_mid : ∀ j : Fin M, 0 ≤ a j.castSucc - a j.succ := fun j ↦
      sub_nonneg.2 (hσ (Fin.mk_le_mk.2 (Nat.le_succ _)))
    have hw_last : 0 ≤ a (Fin.last M) := (ha_icc _).1
    have hw_first : 0 ≤ 1 - a 0 := sub_nonneg.2 (ha_icc _).2
    have hsum_w : (1 - a 0) + (∑ j : Fin M, (a j.castSucc - a j.succ)) + a (Fin.last M) = 1 := by
      have hneg : ∑ j : Fin M, (a j.castSucc - a j.succ) =
          -∑ j : Fin M, (a j.succ - a j.castSucc) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hneg, sum_fin_sub_eq a]; ring
    have hm_mid : ∑ j : Fin M, (a j.castSucc - a j.succ) * F (roundMatrix F X) ≤
        ∑ j : Fin M, (a j.castSucc - a j.succ) * F (chainVec σ (e' j.succ.castSucc)) :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (roundMatrix_le_chain F X _) (hw_mid j)
    have hm_last : a (Fin.last M) * F (roundMatrix F X) ≤
        a (Fin.last M) * F (fun _ ↦ Fin.last m) := by
      have hch : chainVec σ (Fin.last (n * m)) = fun _ ↦ Fin.last m := chainVec_last σ
      rw [← hch]
      exact mul_le_mul_of_nonneg_left (roundMatrix_le_chain F X _) hw_last
    have hm_first : (1 - a 0) * F (roundMatrix F X) ≤ (1 - a 0) * F (chainVec σ 0) :=
      mul_le_mul_of_nonneg_left (roundMatrix_le_chain F X 0) hw_first
    rw [chainVec_zero, hF0, mul_zero] at hm_first
    have htot : ((1 - a 0) + (∑ j : Fin M, (a j.castSucc - a j.succ)) + a (Fin.last M)) *
        F (roundMatrix F X) ≤
        (∑ j : Fin M, (a j.castSucc - a j.succ) * F (chainVec σ (e' j.succ.castSucc))) +
          a (Fin.last M) * F (fun _ ↦ Fin.last m) := by
      rw [add_mul, add_mul, Finset.sum_mul]
      linarith
    rw [hsum_w, one_mul] at htot
    exact htot

/-- **Equivalence between discrete problem and continuous relaxation (`prop:equivContRel`,
`DSMinIntegerLattice.tex:139`)**: holds for EVERY normalized `F : [0:m]^n → ℝ` (no submodularity
needed). -/
theorem prop_equivContRel {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} (hF0 : F 0 = 0) :
    sInf (Set.range F) = sInf (bachExtReal F '' rowAntitoneUnitMat n m) ∧
      (∀ xstar : Fin n → Fin (m + 1), IsMinOn F Set.univ xstar →
        IsMinOn (bachExtReal F) (rowAntitoneUnitMat n m) (thetaInv xstar)) ∧
      (∀ Xstar ∈ rowAntitoneUnitMat n m,
        IsMinOn (bachExtReal F) (rowAntitoneUnitMat n m) Xstar →
        IsMinOn F Set.univ (roundMatrix F Xstar)) := by
  have hle_ext : sInf (bachExtReal F '' rowAntitoneUnitMat n m) ≤ sInf (Set.range F) := by
    refine le_csInf (Set.range_nonempty F) ?_
    rintro _ ⟨x, rfl⟩
    rw [← bachExtReal_thetaInv hF0 x]
    refine csInf_le ?_ ⟨thetaInv x, rowAntitoneBinMat_subset_rowAntitoneUnitMat n m
        (thetaInv_mem_rowAntitoneBinMat x), rfl⟩
    refine ⟨sInf (Set.range F), ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    exact le_trans (csInf_le (Set.finite_range F).bddBelow ⟨roundMatrix F X, rfl⟩)
      (prop_LE_round hF0 hX)
  have hle_F : sInf (Set.range F) ≤ sInf (bachExtReal F '' rowAntitoneUnitMat n m) := by
    refine le_csInf ⟨bachExtReal F 0, 0, zero_mem_rowAntitoneUnitMat n m, rfl⟩ ?_
    rintro _ ⟨X, hX, rfl⟩
    exact le_trans (csInf_le (Set.finite_range F).bddBelow ⟨roundMatrix F X, rfl⟩)
      (prop_LE_round hF0 hX)
  refine ⟨le_antisymm hle_F hle_ext, fun xstar hxstar ↦ ?_, fun Xstar hXstar hmin ↦ ?_⟩
  · rw [isMinOn_iff] at hxstar ⊢
    intro X hX
    have h1 := prop_LE_round hF0 hX
    have h2 : F xstar ≤ F (roundMatrix F X) := hxstar (roundMatrix F X) (Set.mem_univ _)
    have h3 : bachExtReal F (thetaInv xstar) = F xstar := bachExtReal_thetaInv hF0 xstar
    linarith
  · rw [isMinOn_iff] at hmin ⊢
    intro x _
    have h1 := prop_LE_round hF0 hXstar
    have h2 := hmin (thetaInv x) (rowAntitoneBinMat_subset_rowAntitoneUnitMat n m
      (thetaInv_mem_rowAntitoneBinMat x))
    have h3 : bachExtReal F (thetaInv x) = F x := bachExtReal_thetaInv hF0 x
    linarith

/-- **Submodular minimum equivalence (`prop:LEproperties` item (b))**: for normalized `F`,
`min_x F(x) = min_{X ∈ [0,1]_↓^{n×m}} f_↓(X)` (holding even without submodularity, as in
`prop_equivContRel`). -/
theorem prop_LE_min_equiv {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} (hF0 : F 0 = 0) :
    sInf (Set.range F) = sInf (bachExtReal F '' rowAntitoneUnitMat n m) :=
  (prop_equivContRel hF0).1

end ExtensionAndRounding

end Papers.arxiv_2506_07952
