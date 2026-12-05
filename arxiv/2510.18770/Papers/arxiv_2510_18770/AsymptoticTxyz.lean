module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Emily McMillon, JD Nir,
   Amanda Redlich, "Long paths need not minimize $H$-colorings among trees", arXiv:2510.18770v1,
   https://arxiv.org/abs/2510.18770. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2510_18770.AutomorphicSimilarity
public import Papers.arxiv_2510_18770.TxyzOrbits

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Asymptotic Homomorphism Analysis of $T(x, y, z)$ and Specialization to $T(7, 1, 9)$

This module formalizes the asymptotic eigenvalue and parity-decomposition analysis of $H$-colorings
into the spherically symmetric trees $T(x, y, z)$ from `arXiv:2510.18770v1` (Section 3):
`Papers.arxiv_2510_18770.txyzLambda`, `Papers.arxiv_2510_18770.txyzMu`,
`Papers.arxiv_2510_18770.txyzEigenvalues`, `Papers.arxiv_2510_18770.txyzCodd`,
`Papers.arxiv_2510_18770.txyzCPrimeOdd`, `Papers.arxiv_2510_18770.txyzCeven`,
`Papers.arxiv_2510_18770.txyzCPrimeEven`, their $2 \times 2$ linear system inversions and
rational-bracketing bounds, `Papers.arxiv_2510_18770.eventually_odd_isLeontovichAt_Txyz_7_1_9`,
and `Papers.arxiv_2510_18770.eventually_even_homCount_pathGraph_lt_enGraph_Txyz_7_1_9`,
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_18770

open SimpleGraph
open scoped Matrix

/-! ### Explicit Eigenvalues $\pm \lambda, \pm \mu$ of $M(T(x, y, z))$ -/

section Eigenvalues

/-- Largest eigenvalue $\lambda$ of the automorphic similarity matrix $M(T(x, y, z))$. -/
noncomputable def txyzLambda (x y z : ℕ) : ℝ :=
  Real.sqrt (((x + y + z : ℝ) + Real.sqrt ((x + y + z : ℝ) ^ 2 - 4 * (x : ℝ) * (z : ℝ))) / 2)
/-- Definitional unfolding of `txyzLambda`. -/
theorem txyzLambda_def (x y z : ℕ) : txyzLambda x y z = Real.sqrt
    (((x + y + z : ℝ) + Real.sqrt ((x + y + z : ℝ) ^ 2 - 4 * (x : ℝ) * (z : ℝ))) / 2) := by rfl
/-- Second positive eigenvalue $\mu$ of the automorphic similarity matrix $M(T(x, y, z))$. -/
noncomputable def txyzMu (x y z : ℕ) : ℝ :=
  Real.sqrt (((x + y + z : ℝ) - Real.sqrt ((x + y + z : ℝ) ^ 2 - 4 * (x : ℝ) * (z : ℝ))) / 2)
/-- Definitional unfolding of `txyzMu`. -/
theorem txyzMu_def (x y z : ℕ) : txyzMu x y z = Real.sqrt
    (((x + y + z : ℝ) - Real.sqrt ((x + y + z : ℝ) ^ 2 - 4 * (x : ℝ) * (z : ℝ))) / 2) := by rfl
/-- Four-tuple `![λ, μ, -λ, -μ]` of roots of the characteristic polynomial of $M(T(x, y, z))$. -/
noncomputable def txyzEigenvalues (x y z : ℕ) : Fin 4 → ℝ :=
  ![txyzLambda x y z, txyzMu x y z, -txyzLambda x y z, -txyzMu x y z]
/-- Definitional unfolding of `txyzEigenvalues`. -/
theorem txyzEigenvalues_def (x y z : ℕ) : txyzEigenvalues x y z =
    ![txyzLambda x y z, txyzMu x y z, -txyzLambda x y z, -txyzMu x y z] := by rfl
/-- Entrywise evaluation of `txyzEigenvalues`. -/
@[simp] theorem txyzEigenvalues_apply (x y z : ℕ) (j : Fin 4) : txyzEigenvalues x y z j =
    ![txyzLambda x y z, txyzMu x y z, -txyzLambda x y z, -txyzMu x y z] j := by rfl

/-- For `0 < x, y, z`, the biquadratic discriminant strictly exceeds `(x - z) ^ 2`. -/
theorem txyzDiscriminant_gt_sq_sub {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ((x : ℝ) - (z : ℝ)) ^ 2 < (x + y + z : ℝ) ^ 2 - 4 * (x : ℝ) * (z : ℝ) := by
  have hxR : (0 : ℝ) < x := Nat.cast_pos.mpr hx; have hyR : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hzR : (0 : ℝ) < z := Nat.cast_pos.mpr hz; nlinarith
/-- Strict positivity of `(x + y + z) ^ 2 - 4 * x * z` for `0 < x, y, z`. -/
theorem txyzDiscriminant_pos {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < (x + y + z : ℝ) ^ 2 - 4 * (x : ℝ) * (z : ℝ) :=
  lt_of_le_of_lt (sq_nonneg _) (txyzDiscriminant_gt_sq_sub hx hy hz)
/-- The biquadratic discriminant is strictly bounded above by `(x + y + z) ^ 2` for `0 < x, z`. -/
theorem txyzDiscriminant_lt_sq_sum {x y z : ℕ} (hx : 0 < x) (hz : 0 < z) :
    (x + y + z : ℝ) ^ 2 - 4 * (x : ℝ) * (z : ℝ) < (x + y + z : ℝ) ^ 2 := by
  have hxR : (0 : ℝ) < x := Nat.cast_pos.mpr hx; have hzR : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  nlinarith

private lemma sqrt_disc_lt_sum {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Real.sqrt ((x + y + z : ℝ) ^ 2 - 4 * (x : ℝ) * (z : ℝ)) < (x + y + z : ℝ) :=
  (Real.sqrt_lt_sqrt (txyzDiscriminant_pos hx hy hz).le
    (txyzDiscriminant_lt_sq_sum hx hz)).trans_eq (Real.sqrt_sq (by positivity))
private lemma sq_txyzLambda_priv (x y z : ℕ) : (txyzLambda x y z) ^ 2 =
    ((x + y + z : ℝ) + Real.sqrt ((x + y + z : ℝ) ^ 2 - 4 * (x : ℝ) * (z : ℝ))) / 2 := by
  rw [txyzLambda_def]; exact Real.sq_sqrt (by positivity)
private lemma sq_txyzMu_priv {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (txyzMu x y z) ^ 2 =
      ((x + y + z : ℝ) - Real.sqrt ((x + y + z : ℝ) ^ 2 - 4 * (x : ℝ) * (z : ℝ))) / 2 := by
  rw [txyzMu_def]; apply Real.sq_sqrt; linarith [sqrt_disc_lt_sum hx hy hz]

/-- Strict positivity `0 < txyzMu x y z` when `0 < x, y, z`. -/
theorem txyzMu_pos {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < txyzMu x y z := by
  rw [txyzMu_def]; apply Real.sqrt_pos.mpr; linarith [sqrt_disc_lt_sum hx hy hz]
/-- Strict eigenvalue ordering `txyzMu x y z < txyzLambda x y z` when `0 < x, y, z`. -/
theorem txyzMu_lt_txyzLambda {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    txyzMu x y z < txyzLambda x y z := by
  rw [txyzMu_def, txyzLambda_def]
  have hpos := Real.sqrt_pos.mpr (txyzDiscriminant_pos hx hy hz)
  exact Real.sqrt_lt_sqrt (by linarith [sqrt_disc_lt_sum hx hy hz]) (by linarith)
/-- Strict positivity `0 < txyzLambda x y z` when `0 < x, y, z`. -/
theorem txyzLambda_pos {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < txyzLambda x y z :=
  lt_trans (txyzMu_pos hx hy hz) (txyzMu_lt_txyzLambda hx hy hz)

private lemma biquad_txyz_eq_prod {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (s : ℝ) :
    s ^ 2 - (x + y + z : ℝ) * s + (x : ℝ) * (z : ℝ) =
      (s - (txyzLambda x y z) ^ 2) * (s - (txyzMu x y z) ^ 2) := by
  have hsum : (txyzLambda x y z) ^ 2 + (txyzMu x y z) ^ 2 = (x + y + z : ℝ) := by
    rw [sq_txyzLambda_priv, sq_txyzMu_priv hx hy hz]; ring
  have hmul : (txyzLambda x y z) ^ 2 * (txyzMu x y z) ^ 2 = (x : ℝ) * (z : ℝ) := by
    rw [sq_txyzLambda_priv, sq_txyzMu_priv hx hy hz]
    linear_combination -Real.sq_sqrt (txyzDiscriminant_pos hx hy hz).le / 4
  rw [← hsum, ← hmul]; ring

/-- When `0 < x, y, z`, the four entries of `txyzEigenvalues x y z` are pairwise distinct. -/
theorem injective_txyzEigenvalues {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Function.Injective (txyzEigenvalues x y z) := by
  have hmu := txyzMu_pos hx hy hz; have hmulam := txyzMu_lt_txyzLambda hx hy hz
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [txyzEigenvalues_apply] at hij ⊢ <;> linarith
/-- Every entry of `txyzEigenvalues x y z` is a root of the real characteristic polynomial of
`txyzMatrix x y z` when `0 < x, y, z`. -/
theorem isRoot_charpoly_txyzMatrix_txyzEigenvalues {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (j : Fin 4) :
    ((txyzMatrix x y z).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot (txyzEigenvalues x y z j) := by
  rw [charpoly_txyzMatrix, Polynomial.IsRoot.def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add, Nat.cast_mul]
  have hq := biquad_txyz_eq_prod hx hy hz ((txyzEigenvalues x y z j) ^ 2)
  rw [show ((txyzEigenvalues x y z j) ^ 2) ^ 2 = (txyzEigenvalues x y z j) ^ 4 by ring] at hq
  rw [hq]; fin_cases j <;> simp [txyzEigenvalues_apply]

private lemma sq_txyzMu_lt_xz {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (txyzMu x y z) ^ 2 < (x : ℝ) ∧ (txyzMu x y z) ^ 2 < (z : ℝ) := by
  have hxR : (0 : ℝ) < x := Nat.cast_pos.mpr hx; have hyR : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hzR : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have hlt : (txyzMu x y z) ^ 2 < (txyzLambda x y z) ^ 2 :=
    sq_lt_sq' (by linarith [txyzMu_pos hx hy hz, txyzLambda_pos hx hy hz])
      (txyzMu_lt_txyzLambda hx hy hz)
  have hbx := biquad_txyz_eq_prod hx hy hz x; have hbz := biquad_txyz_eq_prod hx hy hz z
  exact ⟨by by_contra hc; push Not at hc; nlinarith, by by_contra hc; push Not at hc; nlinarith⟩

private lemma txyzMu_and_txyzLambda_bounds_of_quartic {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {mu_l mu_u lam_l lam_u : ℝ}
    (h0 : 0 < mu_l) (hmu : mu_l < mu_u) (hmulam : mu_u < lam_l) (hlam : lam_l < lam_u)
    (hf_mul : 0 < mu_l ^ 4 - (x + y + z : ℝ) * mu_l ^ 2 + (x : ℝ) * (z : ℝ))
    (hf_muu : mu_u ^ 4 - (x + y + z : ℝ) * mu_u ^ 2 + (x : ℝ) * (z : ℝ) < 0)
    (hf_laml : lam_l ^ 4 - (x + y + z : ℝ) * lam_l ^ 2 + (x : ℝ) * (z : ℝ) < 0)
    (hf_lamu : 0 < lam_u ^ 4 - (x + y + z : ℝ) * lam_u ^ 2 + (x : ℝ) * (z : ℝ)) :
    (mu_l < txyzMu x y z ∧ txyzMu x y z < mu_u) ∧
      (lam_l < txyzLambda x y z ∧ txyzLambda x y z < lam_u) := by
  have hq (t : ℝ) : t ^ 4 - (x + y + z : ℝ) * t ^ 2 + (x : ℝ) * (z : ℝ) =
      (t ^ 2 - (txyzLambda x y z) ^ 2) * (t ^ 2 - (txyzMu x y z) ^ 2) := by
    linear_combination biquad_txyz_eq_prod hx hy hz (t ^ 2)
  rw [hq] at hf_mul hf_muu hf_laml hf_lamu
  have hmu_pos := txyzMu_pos hx hy hz; have hlt := txyzMu_lt_txyzLambda hx hy hz
  have hsq_lt : (txyzMu x y z) ^ 2 < (txyzLambda x y z) ^ 2 := by nlinarith
  have hbetween {t : ℝ} (ht : (t ^ 2 - (txyzLambda x y z) ^ 2) * (t ^ 2 - (txyzMu x y z) ^ 2) < 0) :
      (txyzMu x y z) ^ 2 < t ^ 2 ∧ t ^ 2 < (txyzLambda x y z) ^ 2 :=
    ⟨by by_contra hc; push Not at hc; nlinarith, by by_contra hc; push Not at hc; nlinarith⟩
  obtain ⟨h1, h2⟩ := hbetween hf_muu; obtain ⟨_, h3⟩ := hbetween hf_laml
  have h4 : mu_l ^ 2 < (txyzLambda x y z) ^ 2 := by nlinarith
  have h5 : mu_l ^ 2 < (txyzMu x y z) ^ 2 := by by_contra hc; push Not at hc; nlinarith
  have h6 : (txyzMu x y z) ^ 2 < lam_u ^ 2 := by nlinarith
  have h7 : (txyzLambda x y z) ^ 2 < lam_u ^ 2 := by by_contra hc; push Not at hc; nlinarith
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

end Eigenvalues

/-! ### Parity Decomposition, $2 \times 2$ Inversion, and Rational Bracketing -/

section ParityAndInversion

private lemma isSymmetric_Txyz_local (x y z : ℕ) : (Txyz x y z).toDigraph.IsSymmetric :=
  fun u v huv ↦ ((Txyz x y z).toDigraph_adj v u).mpr (((Txyz x y z).toDigraph_adj u v).mp huv).symm
private noncomputable def orbitEquivLocal {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    AutomorphicOrbit (Txyz x y z).toDigraph ≃ Fin 4 :=
  automorphicOrbitEquiv (Txyz x y z).toDigraph txyzDepth (surjective_txyzDepth (by omega) hy hz)
    (fun _ _ ↦ automorphicallySimilar_iff.trans (exists_iso_Txyz_iff_txyzDepth_eq hx hy hz))
private lemma orbitEquivLocal_symm_eq_orbitProj {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (i : Fin 4) :
    (orbitEquivLocal hx hy hz).symm i =
      orbitProj (Txyz x y z).toDigraph (txyzRep (by omega) hy hz i) := by
  apply (orbitEquivLocal hx hy hz).injective; rw [Equiv.apply_symm_apply]
  dsimp only [orbitEquivLocal]; rw [automorphicOrbitEquiv_orbitProj, txyzDepth_txyzRep]
private lemma orbitProj_eq_txyzRep_iff {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (w : TxyzVertex x y z) (j : Fin 4) :
    orbitProj (Txyz x y z).toDigraph w =
      orbitProj (Txyz x y z).toDigraph (txyzRep (by omega) hy hz j) ↔ txyzDepth w = j := by
  rw [orbitProj_eq_iff, automorphicallySimilar_iff,
    exists_iso_Txyz_iff_txyzDepth_eq hx hy hz, txyzDepth_txyzRep]
private lemma reindex_automorphicMatrix_Txyz {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    Matrix.reindex (orbitEquivLocal hx hy hz) (orbitEquivLocal hx hy hz)
      (automorphicMatrix (Txyz x y z).toDigraph) = txyzMatrix x y z := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    orbitEquivLocal_symm_eq_orbitProj hx hy hz, automorphicMatrix_orbitProj]
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ by
      rw [(Txyz x y z).toDigraph_adj, orbitProj_eq_txyzRep_iff hx hy hz]),
    natCard_adj_Txyz_txyzDepth_eq, txyzDepth_txyzRep]
private lemma orbitSizeVec_comp_orbitEquivLocal {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    orbitSizeVec (Txyz x y z).toDigraph ∘ (orbitEquivLocal hx hy hz).symm = txyzSizeVec x y z := by
  funext i; simp only [Function.comp_apply, orbitSizeVec_apply,
    orbitEquivLocal_symm_eq_orbitProj hx hy hz]
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ orbitProj_eq_txyzRep_iff hx hy hz w i),
    natCard_txyzDepth_eq]
private lemma homCount_pathAppend_four_local {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (v₀ : Fin 4) {seed : Fin 4 → ℕ}
    (hseed : ∀ u, pinnedHomCount (pathGraph 4) v₀ (Txyz x y z).toDigraph u = seed (txyzDepth u))
    (n : ℕ) : homCount (pathAppend (pathGraph 4) v₀ n) (Txyz x y z).toDigraph =
      txyzSizeVec x y z ⬝ᵥ ((txyzMatrix x y z ^ n) *ᵥ seed) := by
  have hfin : Finite (TxyzVertex x y z) := finite_txyzVertex x y z
  rw [homCount_pathAppend_eq_of_orbitEquiv _ _ (isSymmetric_Txyz_local x y z)
      (orbitEquivLocal hx hy hz) n,
    orbitSizeVec_comp_orbitEquivLocal hx hy hz, reindex_automorphicMatrix_Txyz hx hy hz]
  congr 2; funext i; simp [Function.comp_apply, orbitEquivLocal_symm_eq_orbitProj hx hy hz, hseed]
private lemma homCount_pathGraph_add_four_eq_private {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (n : ℕ) :
    homCount (pathGraph (n + 4)) (Txyz x y z).toDigraph =
      txyzSizeVec x y z ⬝ᵥ ((txyzMatrix x y z ^ n) *ᵥ txyzLeafSeed x y z) :=
  (homCount_congr_left (pathAppendPathFourLeafIso n).symm).trans
    (homCount_pathAppend_four_local hx hy hz 0 (pinnedHomCount_pathGraph_four_zero_Txyz x y z) n)
private lemma homCount_enGraph_add_four_eq_private {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (n : ℕ) :
    homCount (enGraph (n + 4)) (Txyz x y z).toDigraph =
      txyzSizeVec x y z ⬝ᵥ ((txyzMatrix x y z ^ n) *ᵥ txyzNonleafSeed x y z) :=
  (homCount_congr_left (pathAppendPathFourNonleafIso n).symm).trans
    (homCount_pathAppend_four_local hx hy hz 1 (pinnedHomCount_pathGraph_four_one_Txyz x y z) n)

private lemma exists_seed_coeffs {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (v₀ : Fin 4) :
    ∃ c : Fin 4 → ℝ, ∀ n : ℕ,
      (homCount (pathAppend (pathGraph 4) v₀ n) (Txyz x y z).toDigraph : ℝ) =
        c 0 * (txyzLambda x y z) ^ n + c 1 * (txyzMu x y z) ^ n +
          c 2 * (-txyzLambda x y z) ^ n + c 3 * (-txyzMu x y z) ^ n := by
  have hfin : Finite (TxyzVertex x y z) := finite_txyzVertex x y z; have hx0 : 0 < x := by omega
  obtain ⟨c, hc⟩ := exists_coeffs_of_orbitEquiv_roots (isSymmetric_Txyz_local x y z)
    (orbitEquivLocal hx hy hz) (injective_txyzEigenvalues hx0 hy hz)
    (fun j ↦ reindex_automorphicMatrix_Txyz hx hy hz ▸
      isRoot_charpoly_txyzMatrix_txyzEigenvalues hx0 hy hz j) (pathGraph 4) v₀
  exact ⟨c, fun n ↦ by rw [hc n, Fin.sum_univ_four]; simp [txyzEigenvalues_apply, add_assoc]⟩

/-- Spectral coefficients `(c₁, d₁, c₂, d₂)` for `pathGraph (n + 4)` into `Txyz x y z`. -/
noncomputable def txyzPathCoeffs {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : Fin 4 → ℝ :=
  (exists_seed_coeffs hx hy hz 0).choose
/-- Spectral coefficients `(c'₁, d'₁, c'₂, d'₂)` for `enGraph (n + 4)` into `Txyz x y z`. -/
noncomputable def txyzEnCoeffs {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : Fin 4 → ℝ :=
  (exists_seed_coeffs hx hy hz 1).choose
/-- Four-term spectral expansion of `homCount (pathGraph (n + 4)) (Txyz x y z).toDigraph`. -/
theorem homCount_pathGraph_add_four_Txyz_eq_coeffs {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (n : ℕ) :
    (homCount (pathGraph (n + 4)) (Txyz x y z).toDigraph : ℝ) =
      txyzPathCoeffs hx hy hz 0 * (txyzLambda x y z) ^ n +
        txyzPathCoeffs hx hy hz 1 * (txyzMu x y z) ^ n +
        txyzPathCoeffs hx hy hz 2 * (-txyzLambda x y z) ^ n +
        txyzPathCoeffs hx hy hz 3 * (-txyzMu x y z) ^ n := by
  rw [homCount_congr_left (pathAppendPathFourLeafIso n).symm]
  exact (exists_seed_coeffs hx hy hz 0).choose_spec n
/-- Four-term spectral expansion of `homCount (enGraph (n + 4)) (Txyz x y z).toDigraph`. -/
theorem homCount_enGraph_add_four_Txyz_eq_coeffs {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (n : ℕ) :
    (homCount (enGraph (n + 4)) (Txyz x y z).toDigraph : ℝ) =
      txyzEnCoeffs hx hy hz 0 * (txyzLambda x y z) ^ n +
        txyzEnCoeffs hx hy hz 1 * (txyzMu x y z) ^ n +
        txyzEnCoeffs hx hy hz 2 * (-txyzLambda x y z) ^ n +
        txyzEnCoeffs hx hy hz 3 * (-txyzMu x y z) ^ n := by
  rw [homCount_congr_left (pathAppendPathFourNonleafIso n).symm]
  exact (exists_seed_coeffs hx hy hz 1).choose_spec n
/-- Factored `(-1) ^ n` expansion of `homCount (pathGraph (n + 4)) (Txyz x y z).toDigraph`. -/
theorem homCount_pathGraph_add_four_Txyz_eq_parity {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (n : ℕ) :
    (homCount (pathGraph (n + 4)) (Txyz x y z).toDigraph : ℝ) =
      (txyzPathCoeffs hx hy hz 0 + (-1 : ℝ) ^ n * txyzPathCoeffs hx hy hz 2) *
        (txyzLambda x y z) ^ n +
      (txyzPathCoeffs hx hy hz 1 + (-1 : ℝ) ^ n * txyzPathCoeffs hx hy hz 3) *
        (txyzMu x y z) ^ n := by
  rw [homCount_pathGraph_add_four_Txyz_eq_coeffs hx hy hz n,
    neg_eq_neg_one_mul (txyzLambda x y z), neg_eq_neg_one_mul (txyzMu x y z), mul_pow, mul_pow]
  ring
/-- Factored `(-1) ^ n` expansion of `homCount (enGraph (n + 4)) (Txyz x y z).toDigraph`. -/
theorem homCount_enGraph_add_four_Txyz_eq_parity {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (n : ℕ) :
    (homCount (enGraph (n + 4)) (Txyz x y z).toDigraph : ℝ) =
      (txyzEnCoeffs hx hy hz 0 + (-1 : ℝ) ^ n * txyzEnCoeffs hx hy hz 2) *
        (txyzLambda x y z) ^ n +
      (txyzEnCoeffs hx hy hz 1 + (-1 : ℝ) ^ n * txyzEnCoeffs hx hy hz 3) *
        (txyzMu x y z) ^ n := by
  rw [homCount_enGraph_add_four_Txyz_eq_coeffs hx hy hz n,
    neg_eq_neg_one_mul (txyzLambda x y z), neg_eq_neg_one_mul (txyzMu x y z), mul_pow, mul_pow]
  ring

/-- Odd-parity leading coefficient `c_odd = c₁ - c₂` for `pathGraph (n + 4)` into `Txyz x y z`. -/
noncomputable def txyzCodd {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ℝ :=
  txyzPathCoeffs hx hy hz 0 - txyzPathCoeffs hx hy hz 2
/-- Definitional unfolding of `txyzCodd`. -/
theorem txyzCodd_def {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    txyzCodd hx hy hz = txyzPathCoeffs hx hy hz 0 - txyzPathCoeffs hx hy hz 2 := by rfl
/-- Odd-parity secondary coefficient `d_odd = d₁ - d₂` for `pathGraph (n + 4)` into `Txyz x y z`. -/
noncomputable def txyzDodd {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ℝ :=
  txyzPathCoeffs hx hy hz 1 - txyzPathCoeffs hx hy hz 3
/-- Odd-parity leading coefficient `c'_odd = c'₁ - c'₂` for `enGraph (n + 4)` into `Txyz x y z`. -/
noncomputable def txyzCPrimeOdd {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ℝ :=
  txyzEnCoeffs hx hy hz 0 - txyzEnCoeffs hx hy hz 2
/-- Definitional unfolding of `txyzCPrimeOdd`. -/
theorem txyzCPrimeOdd_def {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    txyzCPrimeOdd hx hy hz = txyzEnCoeffs hx hy hz 0 - txyzEnCoeffs hx hy hz 2 := by rfl
/-- Odd-parity secondary coefficient `d'_odd = d'₁ - d'₂` for `enGraph (n + 4)`. -/
noncomputable def txyzDPrimeOdd {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ℝ :=
  txyzEnCoeffs hx hy hz 1 - txyzEnCoeffs hx hy hz 3
/-- Even-parity leading coefficient `c_even = c₁ + c₂` for `pathGraph (n + 4)` into `Txyz x y z`. -/
noncomputable def txyzCeven {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ℝ :=
  txyzPathCoeffs hx hy hz 0 + txyzPathCoeffs hx hy hz 2
/-- Definitional unfolding of `txyzCeven`. -/
theorem txyzCeven_def {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    txyzCeven hx hy hz = txyzPathCoeffs hx hy hz 0 + txyzPathCoeffs hx hy hz 2 := by rfl
/-- Even-parity secondary coefficient `d_even = d₁ + d₂` for `pathGraph (n + 4)`. -/
noncomputable def txyzDeven {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ℝ :=
  txyzPathCoeffs hx hy hz 1 + txyzPathCoeffs hx hy hz 3
/-- Even-parity leading coefficient `c'_even = c'₁ + c'₂` for `enGraph (n + 4)`. -/
noncomputable def txyzCPrimeEven {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ℝ :=
  txyzEnCoeffs hx hy hz 0 + txyzEnCoeffs hx hy hz 2
/-- Definitional unfolding of `txyzCPrimeEven`. -/
theorem txyzCPrimeEven_def {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    txyzCPrimeEven hx hy hz = txyzEnCoeffs hx hy hz 0 + txyzEnCoeffs hx hy hz 2 := by rfl
/-- Even-parity secondary coefficient `d'_even = d'₁ + d'₂` for `enGraph (n + 4)`. -/
noncomputable def txyzDPrimeEven {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ℝ :=
  txyzEnCoeffs hx hy hz 1 + txyzEnCoeffs hx hy hz 3

/-- Odd-`k` spectral expansion of `homCount (pathGraph (k + 4)) (Txyz x y z).toDigraph`. -/
theorem homCount_pathGraph_add_four_Txyz_of_odd {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) {k : ℕ} (hk : Odd k) :
    (homCount (pathGraph (k + 4)) (Txyz x y z).toDigraph : ℝ) =
      txyzCodd hx hy hz * (txyzLambda x y z) ^ k + txyzDodd hx hy hz * (txyzMu x y z) ^ k := by
  rw [homCount_pathGraph_add_four_Txyz_eq_parity hx hy hz k, hk.neg_one_pow, txyzCodd_def]
  dsimp only [txyzDodd]; ring
/-- Odd-`k` spectral expansion of `homCount (enGraph (k + 4)) (Txyz x y z).toDigraph`. -/
theorem homCount_enGraph_add_four_Txyz_of_odd {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) {k : ℕ} (hk : Odd k) :
    (homCount (enGraph (k + 4)) (Txyz x y z).toDigraph : ℝ) =
      txyzCPrimeOdd hx hy hz * (txyzLambda x y z) ^ k +
        txyzDPrimeOdd hx hy hz * (txyzMu x y z) ^ k := by
  rw [homCount_enGraph_add_four_Txyz_eq_parity hx hy hz k, hk.neg_one_pow, txyzCPrimeOdd_def]
  dsimp only [txyzDPrimeOdd]; ring
/-- Even-`k` spectral expansion of `homCount (pathGraph (k + 4)) (Txyz x y z).toDigraph`. -/
theorem homCount_pathGraph_add_four_Txyz_of_even {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) {k : ℕ} (hk : Even k) :
    (homCount (pathGraph (k + 4)) (Txyz x y z).toDigraph : ℝ) =
      txyzCeven hx hy hz * (txyzLambda x y z) ^ k + txyzDeven hx hy hz * (txyzMu x y z) ^ k := by
  rw [homCount_pathGraph_add_four_Txyz_eq_parity hx hy hz k, hk.neg_one_pow, txyzCeven_def]
  dsimp only [txyzDeven]; ring
/-- Even-`k` spectral expansion of `homCount (enGraph (k + 4)) (Txyz x y z).toDigraph`. -/
theorem homCount_enGraph_add_four_Txyz_of_even {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) {k : ℕ} (hk : Even k) :
    (homCount (enGraph (k + 4)) (Txyz x y z).toDigraph : ℝ) =
      txyzCPrimeEven hx hy hz * (txyzLambda x y z) ^ k +
        txyzDPrimeEven hx hy hz * (txyzMu x y z) ^ k := by
  rw [homCount_enGraph_add_four_Txyz_eq_parity hx hy hz k, hk.neg_one_pow, txyzCPrimeEven_def]
  dsimp only [txyzDPrimeEven]; ring

/-- $2 \times 2$ matrix equation relating `(homCount P_5, homCount P_7)` to `(c_odd, d_odd)`. -/
theorem txyzOddSystem_pathGraph {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    ![(homCount (pathGraph 5) (Txyz x y z).toDigraph : ℝ),
      (homCount (pathGraph 7) (Txyz x y z).toDigraph : ℝ)] =
      ![![txyzLambda x y z, txyzMu x y z], ![(txyzLambda x y z) ^ 3, (txyzMu x y z) ^ 3]] *ᵥ
        ![txyzCodd hx hy hz, txyzDodd hx hy hz] := by
  have h1 := homCount_pathGraph_add_four_Txyz_of_odd hx hy hz (k := 1) (by decide)
  have h3 := homCount_pathGraph_add_four_Txyz_of_odd hx hy hz (k := 3) (by decide)
  funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, h1, h3, mul_comm]
/-- $2 \times 2$ matrix equation relating `(homCount E_5, homCount E_7)` to `(c'_odd, d'_odd)`. -/
theorem txyzOddSystem_enGraph {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    ![(homCount (enGraph 5) (Txyz x y z).toDigraph : ℝ),
      (homCount (enGraph 7) (Txyz x y z).toDigraph : ℝ)] =
      ![![txyzLambda x y z, txyzMu x y z], ![(txyzLambda x y z) ^ 3, (txyzMu x y z) ^ 3]] *ᵥ
        ![txyzCPrimeOdd hx hy hz, txyzDPrimeOdd hx hy hz] := by
  have h1 := homCount_enGraph_add_four_Txyz_of_odd hx hy hz (k := 1) (by decide)
  have h3 := homCount_enGraph_add_four_Txyz_of_odd hx hy hz (k := 3) (by decide)
  funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, h1, h3, mul_comm]

private lemma solve_odd_lead {lam mu c d p₁ p₃ : ℝ} (hmu : 0 < mu) (hmulam : mu < lam)
    (h1 : p₁ = c * lam ^ 1 + d * mu ^ 1) (h3 : p₃ = c * lam ^ 3 + d * mu ^ 3) :
    c = (p₃ - mu ^ 2 * p₁) / (lam * (lam ^ 2 - mu ^ 2)) := by
  rw [eq_div_iff (mul_pos (lt_trans hmu hmulam) (by nlinarith)).ne', h1, h3]; ring
private lemma solve_even_lead {lam mu c d p₀ p₂ : ℝ} (hmu : 0 < mu) (hmulam : mu < lam)
    (h0 : p₀ = c * lam ^ 0 + d * mu ^ 0) (h2 : p₂ = c * lam ^ 2 + d * mu ^ 2) :
    c = (p₂ - mu ^ 2 * p₀) / (lam ^ 2 - mu ^ 2) := by
  have hden : lam ^ 2 - mu ^ 2 ≠ 0 := by nlinarith
  rw [eq_div_iff hden, h0, h2]; ring

/-- Explicit $2 \times 2$ inversion formula for `txyzCodd` from `P_5` and `P_7`. -/
theorem txyzCodd_eq {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    txyzCodd hx hy hz = ((homCount (pathGraph 7) (Txyz x y z).toDigraph : ℝ) -
        (txyzMu x y z) ^ 2 * (homCount (pathGraph 5) (Txyz x y z).toDigraph : ℝ)) /
      (txyzLambda x y z * ((txyzLambda x y z) ^ 2 - (txyzMu x y z) ^ 2)) :=
  solve_odd_lead (txyzMu_pos (by omega) hy hz) (txyzMu_lt_txyzLambda (by omega) hy hz)
    (homCount_pathGraph_add_four_Txyz_of_odd hx hy hz (k := 1) (by decide))
    (homCount_pathGraph_add_four_Txyz_of_odd hx hy hz (k := 3) (by decide))
/-- Explicit $2 \times 2$ inversion formula for `txyzCPrimeOdd` from `E_5` and `E_7`. -/
theorem txyzCPrimeOdd_eq {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    txyzCPrimeOdd hx hy hz = ((homCount (enGraph 7) (Txyz x y z).toDigraph : ℝ) -
        (txyzMu x y z) ^ 2 * (homCount (enGraph 5) (Txyz x y z).toDigraph : ℝ)) /
      (txyzLambda x y z * ((txyzLambda x y z) ^ 2 - (txyzMu x y z) ^ 2)) :=
  solve_odd_lead (txyzMu_pos (by omega) hy hz) (txyzMu_lt_txyzLambda (by omega) hy hz)
    (homCount_enGraph_add_four_Txyz_of_odd hx hy hz (k := 1) (by decide))
    (homCount_enGraph_add_four_Txyz_of_odd hx hy hz (k := 3) (by decide))
/-- Explicit $2 \times 2$ inversion formula for `txyzCeven` from `P_4` and `P_6`. -/
theorem txyzCeven_eq {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    txyzCeven hx hy hz = ((homCount (pathGraph 6) (Txyz x y z).toDigraph : ℝ) -
        (txyzMu x y z) ^ 2 * (homCount (pathGraph 4) (Txyz x y z).toDigraph : ℝ)) /
      ((txyzLambda x y z) ^ 2 - (txyzMu x y z) ^ 2) :=
  solve_even_lead (txyzMu_pos (by omega) hy hz) (txyzMu_lt_txyzLambda (by omega) hy hz)
    (homCount_pathGraph_add_four_Txyz_of_even hx hy hz (k := 0) (by decide))
    (homCount_pathGraph_add_four_Txyz_of_even hx hy hz (k := 2) (by decide))
/-- Explicit $2 \times 2$ inversion formula for `txyzCPrimeEven` from `E_4` and `E_6`. -/
theorem txyzCPrimeEven_eq {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    txyzCPrimeEven hx hy hz = ((homCount (enGraph 6) (Txyz x y z).toDigraph : ℝ) -
        (txyzMu x y z) ^ 2 * (homCount (enGraph 4) (Txyz x y z).toDigraph : ℝ)) /
      ((txyzLambda x y z) ^ 2 - (txyzMu x y z) ^ 2) :=
  solve_even_lead (txyzMu_pos (by omega) hy hz) (txyzMu_lt_txyzLambda (by omega) hy hz)
    (homCount_enGraph_add_four_Txyz_of_even hx hy hz (k := 0) (by decide))
    (homCount_enGraph_add_four_Txyz_of_even hx hy hz (k := 2) (by decide))

private lemma mu_sq_mul_lt_cube_dotProduct {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) {h : Fin 4 → ℕ} (hh1 : 1 ≤ h 1) :
    0 < ((txyzSizeVec x y z ⬝ᵥ ((txyzMatrix x y z ^ 3) *ᵥ h) : ℕ) : ℝ) -
          (txyzMu x y z) ^ 2 * ((txyzSizeVec x y z ⬝ᵥ ((txyzMatrix x y z ^ 1) *ᵥ h) : ℕ) : ℝ) ∧
      0 < ((txyzSizeVec x y z ⬝ᵥ ((txyzMatrix x y z ^ 1) *ᵥ h) : ℕ) : ℝ) := by
  have hx0 : 0 < x := by omega
  let v : Fin 4 → ℕ := txyzMatrix x y z *ᵥ h
  have hv0 : 1 ≤ v 0 := by
    have hv_eq : v 0 = x * h 1 := by simp [v, Matrix.mulVec, dotProduct]
    nlinarith
  have hp1 : txyzSizeVec x y z ⬝ᵥ ((txyzMatrix x y z ^ 1) *ᵥ h) =
      v 0 + x * v 1 + x * y * v 2 + x * y * z * v 3 := by
    simp [v, pow_one, dotProduct, Fin.sum_univ_four]
  have hp3 : txyzSizeVec x y z ⬝ᵥ ((txyzMatrix x y z ^ 3) *ᵥ h) =
      x * (1 + y) * v 0 + x * (x + y + y * z) * v 1 +
        x * y * (1 + y + z) * v 2 + x * y * z * (1 + z) * v 3 := by
    have hpow : (txyzMatrix x y z ^ 3) *ᵥ h = txyzMatrix x y z *ᵥ (txyzMatrix x y z *ᵥ v) := by
      simp [v, pow_succ', Matrix.mulVec_mulVec]
    rw [hpow]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  rw [hp1, hp3]; push_cast
  obtain ⟨hmux, hmuz⟩ := sq_txyzMu_lt_xz hx0 hy hz
  have hv0R : (0 : ℝ) < v 0 := Nat.cast_pos.mpr hv0
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have ht0 : 0 < ((x : ℝ) * (1 + y) - (txyzMu x y z) ^ 2) * v 0 := mul_pos (by nlinarith) hv0R
  have ht1 : 0 ≤ (x : ℝ) * ((x : ℝ) + y + y * z - (txyzMu x y z) ^ 2) * v 1 :=
    mul_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by positivity)
  have ht2 : 0 ≤ (x : ℝ) * y * (1 + y + z - (txyzMu x y z) ^ 2) * v 2 :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have ht3 : 0 ≤ (x : ℝ) * y * z * (1 + z - (txyzMu x y z) ^ 2) * v 3 :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  exact ⟨by linarith, by positivity⟩

private lemma path_five_seven_pos {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    0 < (homCount (pathGraph 7) (Txyz x y z).toDigraph : ℝ) -
        (txyzMu x y z) ^ 2 * (homCount (pathGraph 5) (Txyz x y z).toDigraph : ℝ) ∧
      0 < (homCount (pathGraph 5) (Txyz x y z).toDigraph : ℝ) := by
  rw [show pathGraph 5 = pathGraph (1 + 4) from rfl, show pathGraph 7 = pathGraph (3 + 4) from rfl,
    homCount_pathGraph_add_four_eq_private hx hy hz 1,
    homCount_pathGraph_add_four_eq_private hx hy hz 3]
  exact mu_sq_mul_lt_cube_dotProduct hx hy hz (by simp [txyzLeafSeed_apply]; nlinarith)

/-- Strict positivity `0 < txyzCodd` for all `2 ≤ x`, `1 ≤ y`, `1 ≤ z`. -/
theorem txyzCodd_pos {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    0 < txyzCodd hx hy hz := by
  have hx0 : 0 < x := by omega
  have hmu := txyzMu_pos hx0 hy hz; have hmulam := txyzMu_lt_txyzLambda hx0 hy hz
  rw [txyzCodd_eq hx hy hz]
  exact div_pos (path_five_seven_pos hx hy hz).1 (mul_pos (lt_trans hmu hmulam) (by nlinarith))
/-- Rational lower-bound inequality for `txyzCodd` from bracketing bounds on `txyzMu` and
`txyzLambda`. -/
theorem lt_txyzCodd_of_bounds {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    {mu_l mu_u lam_u : ℝ} (hmu_l_pos : 0 < mu_l) (hmu_l : mu_l < txyzMu x y z)
    (hmu_u : txyzMu x y z < mu_u) (hlam_u : txyzLambda x y z < lam_u) :
    ((homCount (pathGraph 7) (Txyz x y z).toDigraph : ℝ) -
        mu_u ^ 2 * (homCount (pathGraph 5) (Txyz x y z).toDigraph : ℝ)) /
      (lam_u * (lam_u ^ 2 - mu_l ^ 2)) < txyzCodd hx hy hz := by
  have hx0 : 0 < x := by omega
  have hmu := txyzMu_pos hx0 hy hz; have hmulam := txyzMu_lt_txyzLambda hx0 hy hz
  have hlam : 0 < txyzLambda x y z := lt_trans hmu hmulam
  have hD : 0 < txyzLambda x y z * ((txyzLambda x y z) ^ 2 - (txyzMu x y z) ^ 2) :=
    mul_pos hlam (by nlinarith)
  have hDu : txyzLambda x y z * ((txyzLambda x y z) ^ 2 - (txyzMu x y z) ^ 2) <
      lam_u * (lam_u ^ 2 - mu_l ^ 2) := mul_lt_mul'' hlam_u (by nlinarith) hlam.le (by nlinarith)
  let Nl : ℝ := (homCount (pathGraph 7) (Txyz x y z).toDigraph : ℝ) -
    mu_u ^ 2 * (homCount (pathGraph 5) (Txyz x y z).toDigraph : ℝ)
  rcases le_or_gt Nl 0 with hNl | hNl
  · exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hNl (by linarith)) (txyzCodd_pos hx hy hz)
  · rw [txyzCodd_eq hx hy hz]
    have hN : Nl < (homCount (pathGraph 7) (Txyz x y z).toDigraph : ℝ) -
        (txyzMu x y z) ^ 2 * (homCount (pathGraph 5) (Txyz x y z).toDigraph : ℝ) :=
      sub_lt_sub_left (mul_lt_mul_of_pos_right (by nlinarith) (path_five_seven_pos hx hy hz).2) _
    exact (div_lt_div_of_pos_left hNl hD hDu).trans (div_lt_div_of_pos_right hN hD)
/-- Rational upper-bound inequality for `txyzCPrimeOdd` from bracketing bounds on `txyzMu` and
`txyzLambda`. -/
theorem txyzCPrimeOdd_lt_of_bounds {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    {mu_l mu_u lam_l : ℝ} (hmu_l_pos : 0 < mu_l) (hmu_l : mu_l < txyzMu x y z)
    (hmu_u : txyzMu x y z < mu_u) (hmulam_sep : mu_u < lam_l) (hlam_l : lam_l < txyzLambda x y z) :
    txyzCPrimeOdd hx hy hz < ((homCount (enGraph 7) (Txyz x y z).toDigraph : ℝ) -
        mu_l ^ 2 * (homCount (enGraph 5) (Txyz x y z).toDigraph : ℝ)) /
      (lam_l * (lam_l ^ 2 - mu_u ^ 2)) := by
  have hx0 : 0 < x := by omega
  have hmu := txyzMu_pos hx0 hy hz
  have hDl : 0 < lam_l * (lam_l ^ 2 - mu_u ^ 2) := mul_pos (by linarith) (by nlinarith)
  have hD_gt : lam_l * (lam_l ^ 2 - mu_u ^ 2) <
      txyzLambda x y z * ((txyzLambda x y z) ^ 2 - (txyzMu x y z) ^ 2) :=
    mul_lt_mul'' hlam_l (by nlinarith) (by linarith) (by nlinarith)
  have he : 0 < (homCount (enGraph 7) (Txyz x y z).toDigraph : ℝ) -
        (txyzMu x y z) ^ 2 * (homCount (enGraph 5) (Txyz x y z).toDigraph : ℝ) ∧
      0 < (homCount (enGraph 5) (Txyz x y z).toDigraph : ℝ) := by
    rw [show enGraph 5 = enGraph (1 + 4) from rfl, show enGraph 7 = enGraph (3 + 4) from rfl,
      homCount_enGraph_add_four_eq_private hx hy hz 1,
      homCount_enGraph_add_four_eq_private hx hy hz 3]
    exact mu_sq_mul_lt_cube_dotProduct hx hy hz
      (by simp only [txyzNonleafSeed_apply]; exact Nat.mul_pos (by omega) (by omega))
  have hN_lt : (homCount (enGraph 7) (Txyz x y z).toDigraph : ℝ) -
      (txyzMu x y z) ^ 2 * (homCount (enGraph 5) (Txyz x y z).toDigraph : ℝ) <
      (homCount (enGraph 7) (Txyz x y z).toDigraph : ℝ) -
      mu_l ^ 2 * (homCount (enGraph 5) (Txyz x y z).toDigraph : ℝ) :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right (by nlinarith) he.2) _
  rw [txyzCPrimeOdd_eq hx hy hz]
  exact (div_lt_div_of_pos_left he.1 hDl hD_gt).trans (div_lt_div_of_pos_right hN_lt hDl)

private lemma eventually_lt_of_lead_lt {P : ℕ → Prop} {f g : ℕ → ℕ} {lam mu c d c' d' : ℝ}
    (hmu : 0 < mu) (hmulam : mu < lam) (hlead : c' < c)
    (hf : ∀ k, P k → (f k : ℝ) = c * lam ^ k + d * mu ^ k)
    (hg : ∀ k, P k → (g k : ℝ) = c' * lam ^ k + d' * mu ^ k) :
    ∀ᶠ k in Filter.atTop, P k → g k < f k := by
  have hlam : 0 < lam := lt_trans hmu hmulam
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (mu / lam) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hmu.le hlam.le) ((div_lt_one hlam).mpr hmulam)
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (c - c') + (d - d') * (mu / lam) ^ k)
      Filter.atTop (nhds ((c - c') + (d - d') * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  rw [mul_zero, add_zero] at hlim
  filter_upwards [(tendsto_order.mp hlim).1 0 (sub_pos.mpr hlead)] with k hk hPk
  have hlam_pow : 0 < lam ^ k := pow_pos hlam k
  have hmul : 0 < lam ^ k * ((c - c') + (d - d') * (mu / lam) ^ k) := mul_pos hlam_pow hk
  have hid : lam ^ k * ((c - c') + (d - d') * (mu / lam) ^ k) =
      (c * lam ^ k + d * mu ^ k) - (c' * lam ^ k + d' * mu ^ k) := by
    rw [div_pow]; have hnez : lam ^ k ≠ 0 := hlam_pow.ne'; field_simp; ring
  rw [hid, ← hf k hPk, ← hg k hPk, sub_pos, Nat.cast_lt] at hmul; exact hmul

/-- Whenever `txyzCPrimeOdd < txyzCodd`, `E_n` admits strictly fewer homomorphisms into
`Txyz x y z` than `P_n` for all sufficiently large odd `n`. -/
theorem eventually_odd_homCount_enGraph_lt_pathGraph_of_txyzCPrimeOdd_lt {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hlead : txyzCPrimeOdd hx hy hz < txyzCodd hx hy hz) :
    ∀ᶠ n in Filter.atTop, Odd n →
      homCount (enGraph n) (Txyz x y z).toDigraph <
        homCount (pathGraph n) (Txyz x y z).toDigraph := by
  have hx0 : 0 < x := by omega
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (eventually_lt_of_lead_lt
    (txyzMu_pos hx0 hy hz) (txyzMu_lt_txyzLambda hx0 hy hz) hlead
    (fun k hk ↦ homCount_pathGraph_add_four_Txyz_of_odd hx hy hz hk)
    (fun k hk ↦ homCount_enGraph_add_four_Txyz_of_odd hx hy hz hk))
  rw [Filter.eventually_atTop]; refine ⟨K + 4, fun n hn hodd ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hodd; have hsub : 2 * m + 1 - 4 + 4 = 2 * m + 1 := by omega
  rw [← hsub]; exact hK (2 * m + 1 - 4) (by omega) ⟨m - 2, by omega⟩
/-- Whenever `txyzCeven < txyzCPrimeEven`, `P_n` admits strictly fewer homomorphisms into
`Txyz x y z` than `E_n` for all sufficiently large even `n`. -/
theorem eventually_even_homCount_pathGraph_lt_enGraph_of_txyzCeven_lt {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hlead : txyzCeven hx hy hz < txyzCPrimeEven hx hy hz) :
    ∀ᶠ n in Filter.atTop, Even n →
      homCount (pathGraph n) (Txyz x y z).toDigraph <
        homCount (enGraph n) (Txyz x y z).toDigraph := by
  have hx0 : 0 < x := by omega
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (eventually_lt_of_lead_lt
    (txyzMu_pos hx0 hy hz) (txyzMu_lt_txyzLambda hx0 hy hz) hlead
    (fun k hk ↦ homCount_enGraph_add_four_Txyz_of_even hx hy hz hk)
    (fun k hk ↦ homCount_pathGraph_add_four_Txyz_of_even hx hy hz hk))
  rw [Filter.eventually_atTop]; refine ⟨K + 4, fun n hn heven ↦ ?_⟩
  obtain ⟨m, rfl⟩ := heven; have hsub : m + m - 4 + 4 = m + m := by omega
  rw [← hsub]; exact hK (m + m - 4) (by omega) ⟨m - 2, by omega⟩

end ParityAndInversion

/-! ### Specialization to $T(7, 1, 9)$: Odd-$n$ Leontovich Property and Even-$n$ Reversal -/

section Txyz719

private def iterVec719 : ℕ → (Fin 4 → ℕ) → Fin 4 → ℕ
  | 0, v => v
  | k + 1, v => txyzMatrix 7 1 9 *ᵥ iterVec719 k v
private lemma pow_mulVec_7_1_9 (k : ℕ) (v : Fin 4 → ℕ) :
    (txyzMatrix 7 1 9 ^ k) *ᵥ v = iterVec719 k v := by
  induction k with
  | zero => simp [iterVec719]
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih]; rfl
private lemma homCount_path_719 {m k : ℕ} (hm : m = k + 4) :
    homCount (pathGraph m) (Txyz 7 1 9).toDigraph =
      txyzSizeVec 7 1 9 ⬝ᵥ iterVec719 k (txyzLeafSeed 7 1 9) := by
  subst hm; rw [homCount_pathGraph_add_four_eq_private (by decide) (by decide) (by decide),
    pow_mulVec_7_1_9]
private lemma homCount_en_719 {m k : ℕ} (hm : m = k + 4) :
    homCount (enGraph m) (Txyz 7 1 9).toDigraph =
      txyzSizeVec 7 1 9 ⬝ᵥ iterVec719 k (txyzNonleafSeed 7 1 9) := by
  subst hm; rw [homCount_enGraph_add_four_eq_private (by decide) (by decide) (by decide),
    pow_mulVec_7_1_9]

/-- Exact homomorphism count `hom(P_4, T(7, 1, 9)) = 1736`. -/
theorem homCount_pathGraph_four_Txyz_7_1_9 :
    homCount (pathGraph 4) (Txyz 7 1 9).toDigraph = 1736 := by
  rw [homCount_path_719 (k := 0) rfl]; simp [iterVec719, dotProduct, Fin.sum_univ_four]
/-- Exact homomorphism count `hom(P_5, T(7, 1, 9)) = 9366`. -/
theorem homCount_pathGraph_five_Txyz_7_1_9 :
    homCount (pathGraph 5) (Txyz 7 1 9).toDigraph = 9366 := by
  rw [homCount_path_719 (k := 1) rfl]
  simp [iterVec719, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
/-- Exact homomorphism count `hom(P_6, T(7, 1, 9)) = 19810`. -/
theorem homCount_pathGraph_six_Txyz_7_1_9 :
    homCount (pathGraph 6) (Txyz 7 1 9).toDigraph = 19810 := by
  rw [homCount_path_719 (k := 2) rfl]
  simp [iterVec719, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
private theorem homCount_pathGraph_seven_Txyz_7_1_9_aux :
    homCount (pathGraph 7) (Txyz 7 1 9).toDigraph = 106302 := by
  rw [homCount_path_719 (k := 3) rfl]
  simp [iterVec719, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
/-- Exact homomorphism count `hom(E_4, T(7, 1, 9)) = 1736`. -/
theorem homCount_enGraph_four_Txyz_7_1_9 : homCount (enGraph 4) (Txyz 7 1 9).toDigraph = 1736 := by
  rw [homCount_en_719 (k := 0) rfl]; simp [iterVec719, dotProduct, Fin.sum_univ_four]
/-- Exact homomorphism count `hom(E_5, T(7, 1, 9)) = 9492`. -/
theorem homCount_enGraph_five_Txyz_7_1_9 : homCount (enGraph 5) (Txyz 7 1 9).toDigraph = 9492 := by
  rw [homCount_en_719 (k := 1) rfl]
  simp [iterVec719, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
/-- Exact homomorphism count `hom(E_6, T(7, 1, 9)) = 20188`. -/
theorem homCount_enGraph_six_Txyz_7_1_9 : homCount (enGraph 6) (Txyz 7 1 9).toDigraph = 20188 := by
  rw [homCount_en_719 (k := 2) rfl]
  simp [iterVec719, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
/-- Exact homomorphism count `hom(E_7, T(7, 1, 9)) = 106932`. -/
theorem homCount_enGraph_seven_Txyz_7_1_9 :
    homCount (enGraph 7) (Txyz 7 1 9).toDigraph = 106932 := by
  rw [homCount_en_719 (k := 3) rfl]
  simp [iterVec719, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma mu_and_lambda_7_1_9_bounds_aux :
    (23363 / 10000 < txyzMu 7 1 9 ∧ txyzMu 7 1 9 < 23364 / 10000) ∧
      (33972 / 10000 < txyzLambda 7 1 9 ∧ txyzLambda 7 1 9 < 33973 / 10000) := by
  apply txyzMu_and_txyzLambda_bounds_of_quartic (by decide) (by decide) (by decide) <;> norm_num

/-- Rational enclosure `2.3363 < txyzMu 7 1 9 < 2.3364`. -/
theorem txyzMu_7_1_9_bounds : 23363 / 10000 < txyzMu 7 1 9 ∧ txyzMu 7 1 9 < 23364 / 10000 :=
  mu_and_lambda_7_1_9_bounds_aux.1
/-- Rational enclosure `3.3972 < txyzLambda 7 1 9 < 3.3973`. -/
theorem txyzLambda_7_1_9_bounds :
    33972 / 10000 < txyzLambda 7 1 9 ∧ txyzLambda 7 1 9 < 33973 / 10000 :=
  mu_and_lambda_7_1_9_bounds_aux.2
/-- Rational lower bound `229896697436000 / 86112348317 > 2669` on `txyzCodd` at `(7, 1, 9)`. -/
theorem lt_txyzCodd_7_1_9 : (2669 : ℝ) < (229896697436000 / 86112348317 : ℝ) ∧
    (229896697436000 / 86112348317 : ℝ) <
      txyzCodd (x := 7) (y := 1) (z := 9) (by decide) (by decide) (by decide) := by
  refine ⟨by norm_num, ?_⟩
  have h := lt_txyzCodd_of_bounds (x := 7) (y := 1) (z := 9) (by decide) (by decide) (by decide)
    (by norm_num : (0 : ℝ) < 23363 / 10000) txyzMu_7_1_9_bounds.1 txyzMu_7_1_9_bounds.2
    txyzLambda_7_1_9_bounds.2
  rw [homCount_pathGraph_seven_Txyz_7_1_9_aux, homCount_pathGraph_five_Txyz_7_1_9] at h
  exact lt_of_eq_of_lt (by norm_num) h
/-- Rational upper bound `txyzCPrimeOdd < 287092907950625 / 107616977208 < 2668` at `(7, 1, 9)`. -/
theorem txyzCPrimeOdd_7_1_9_lt :
    txyzCPrimeOdd (x := 7) (y := 1) (z := 9) (by decide) (by decide) (by decide) <
      (287092907950625 / 107616977208 : ℝ) ∧ (287092907950625 / 107616977208 : ℝ) < 2668 := by
  refine ⟨?_, by norm_num⟩
  have h := txyzCPrimeOdd_lt_of_bounds (x := 7) (y := 1) (z := 9)
    (by decide) (by decide) (by decide) (by norm_num : (0 : ℝ) < 23363 / 10000)
    txyzMu_7_1_9_bounds.1 txyzMu_7_1_9_bounds.2 (by norm_num) txyzLambda_7_1_9_bounds.1
  rw [homCount_enGraph_seven_Txyz_7_1_9, homCount_enGraph_five_Txyz_7_1_9] at h
  exact lt_of_lt_of_eq h (by norm_num)
/-- Strict odd-parity leading-coefficient separation `c'_odd < c_odd` for `T(7, 1, 9)`. -/
theorem txyzCPrimeOdd_lt_txyzCodd_7_1_9 :
    txyzCPrimeOdd (x := 7) (y := 1) (z := 9) (by decide) (by decide) (by decide) <
      txyzCodd (x := 7) (y := 1) (z := 9) (by decide) (by decide) (by decide) := by
  linarith [lt_txyzCodd_7_1_9.1, lt_txyzCodd_7_1_9.2,
    txyzCPrimeOdd_7_1_9_lt.1, txyzCPrimeOdd_7_1_9_lt.2]
/-- Eventually for odd `n`, `E_n` has fewer homomorphisms into `T(7, 1, 9)` than `P_n`. -/
theorem eventually_odd_homCount_enGraph_lt_pathGraph_Txyz_7_1_9 :
    ∀ᶠ n in Filter.atTop, Odd n →
      homCount (enGraph n) (Txyz 7 1 9).toDigraph < homCount (pathGraph n) (Txyz 7 1 9).toDigraph :=
  eventually_odd_homCount_enGraph_lt_pathGraph_of_txyzCPrimeOdd_lt
    (by decide) (by decide) (by decide) txyzCPrimeOdd_lt_txyzCodd_7_1_9
/-- The target tree `T(7, 1, 9)` is Leontovich for all sufficiently large odd `n`. -/
theorem eventually_odd_isLeontovichAt_Txyz_7_1_9 :
    ∀ᶠ n in Filter.atTop, Odd n → IsLeontovichAt (Txyz 7 1 9).toDigraph n := by
  filter_upwards [eventually_odd_homCount_enGraph_lt_pathGraph_Txyz_7_1_9] with n hn hodd
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
  exact isLeontovichAt_iff.mpr ⟨enGraph n, isTree_enGraph hn1, hn hodd⟩
/-- Strict even-parity leading-coefficient reversal `c_even < c'_even` for `T(7, 1, 9)`. -/
theorem txyzCeven_lt_txyzCPrimeEven_7_1_9 :
    txyzCeven (x := 7) (y := 1) (z := 9) (by decide) (by decide) (by decide) <
      txyzCPrimeEven (x := 7) (y := 1) (z := 9) (by decide) (by decide) (by decide) := by
  rw [txyzCeven_eq, txyzCPrimeEven_eq,
    homCount_pathGraph_six_Txyz_7_1_9, homCount_pathGraph_four_Txyz_7_1_9,
    homCount_enGraph_six_Txyz_7_1_9, homCount_enGraph_four_Txyz_7_1_9]
  have hmu := txyzMu_pos (x := 7) (y := 1) (z := 9) (by decide) (by decide) (by decide)
  have hmulam := txyzMu_lt_txyzLambda (x := 7) (y := 1) (z := 9) (by decide) (by decide) (by decide)
  exact div_lt_div_of_pos_right (by norm_num) (by nlinarith)
/-- Eventually for even `n`, `P_n` has fewer homomorphisms into `T(7, 1, 9)` than `E_n`. -/
theorem eventually_even_homCount_pathGraph_lt_enGraph_Txyz_7_1_9 :
    ∀ᶠ n in Filter.atTop, Even n →
      homCount (pathGraph n) (Txyz 7 1 9).toDigraph < homCount (enGraph n) (Txyz 7 1 9).toDigraph :=
  eventually_even_homCount_pathGraph_lt_enGraph_of_txyzCeven_lt
    (by decide) (by decide) (by decide) txyzCeven_lt_txyzCPrimeEven_7_1_9

end Txyz719

end Papers.arxiv_2510_18770
