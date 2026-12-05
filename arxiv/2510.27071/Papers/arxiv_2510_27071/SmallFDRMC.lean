module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengming Xu, Mengmeng LI, "Multilevel
   constructions of constant dimension codes based on one-factorization of complete graphs",
   arXiv:2510.27071 (v1), https://arxiv.org/abs/2510.27071v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2510_27071.OptimalFDRMC
public import Papers.arxiv_2510_27071.SkeletonConstruction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
/-!
# Special Small-Field FDRMC `[[2, 2, 4, 4, 6, 6], 8, 4]_q`

This module proves `exists_isOptimalFDRMC_224466` (`Section 3.2.1`, line 657 of Xu and Li,
`arXiv:2510.27071v1`): existence of an optimal `[[2, 2, 4, 4, 6, 6], 8, 4]_q` FDRMC over every
finite field $F$, via Lemma 2.8 for $q \ge 4$ and explicit $\mathbb{F}_q$-linear codes over
quadratic extensions with verified $4 \times 4$ minor covers for $q = 2, 3$.
-/
public section
open scoped Matrix
namespace Papers.arxiv_2510_27071
/-! ### 1. Determinant Minor Helper, Finite-Field Equivalence, and Quadratic Block Code -/
private lemma rank_ge_four_of_det4_ne_zero {F : Type*} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (r c : Fin 4 → Fin 6) (hr : ∀ i, (r i).val < m)
    (hc : ∀ j, (c j).val < n)
    (hdet : (M.submatrix (fun i ↦ ⟨(r i).val, hr i⟩) (fun j ↦ ⟨(c j).val, hc j⟩)).det ≠ 0) :
    4 ≤ M.rank := by
  let S := M.submatrix (fun i ↦ ⟨(r i).val, hr i⟩) (fun j ↦ ⟨(c j).val, hc j⟩)
  have hS : S.rank = 4 := by
    rw [Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card (Matrix.linearIndependent_cols_of_det_ne_zero hdet), Fintype.card_fin]
  exact hS ▸ Matrix.rank_submatrix_le M _ _
private def det4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
    A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
  A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
    A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
  A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
    A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
  A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
    A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))
private lemma det4_eq_det {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    det4 A = A.det := by
  rw [Matrix.det_succ_row_zero]; simp only [Fin.sum_univ_four]
  have expand3 (B : Matrix (Fin 3) (Fin 3) R) :
      B.det = B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) -
        B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) + B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) := by
    rw [Matrix.det_succ_row_zero]; simp [Fin.sum_univ_three, Matrix.det_fin_two]
    have hs : ((2 : Fin 3).succAbove 1) = 1 := rfl
    simp [hs]; ring
  simp only [expand3, Matrix.submatrix_apply]
  have h10 : ((1 : Fin 4).succAbove 0) = 0 := rfl
  have h11 : ((1 : Fin 4).succAbove 1) = 2 := rfl
  have h12 : ((1 : Fin 4).succAbove 2) = 3 := rfl
  have h20 : ((2 : Fin 4).succAbove 0) = 0 := rfl
  have h21 : ((2 : Fin 4).succAbove 1) = 1 := rfl
  have h22 : ((2 : Fin 4).succAbove 2) = 3 := rfl
  have h30 : ((3 : Fin 4).succAbove 0) = 0 := rfl
  have h31 : ((3 : Fin 4).succAbove 1) = 1 := rfl
  have h32 : ((3 : Fin 4).succAbove 2) = 2 := rfl
  dsimp [det4, Fin.val_zero, Fin.val_one]
  simp only [h10, h11, h12, h20, h21, h22, h30, h31, h32, pow_zero, one_mul, pow_one, neg_one_mul]
  norm_num; ring
private lemma zmod_ringEquiv (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime]
    (hcard : Fintype.card F = p) : Nonempty (ZMod p ≃+* F) := by
  obtain ⟨q, hq⟩ := CharP.exists F; have _ : CharP F q := hq
  obtain ⟨n, hq_prime, hq_card⟩ := FiniteField.card F q
  have hp_dvd : p ∣ q ^ (n : ℕ) := hcard ▸ hq_card ▸ dvd_rfl
  obtain rfl : q = p := ((Nat.prime_dvd_prime_iff_eq Fact.out hq_prime).mp
    (Nat.Prime.dvd_of_dvd_pow Fact.out hp_dvd)).symm
  let f : ZMod q →+* F := ZMod.castHom (dvd_refl q) F
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by rw [ZMod.card, hcard]⟩
  exact ⟨RingEquiv.ofBijective f hbij⟩
/-- Rectangular $6 \times 6$ Ferrers diagram $[2, 2, 4, 4, 6, 6]$. -/
@[expose] def diag224466 : RectFerrersDiagram 6 6 where
  colHeight := ![2, 2, 4, 4, 6, 6]
  colHeight_le j := by fin_cases j <;> decide
  colHeight_mono i j h := by fin_cases i <;> fin_cases j <;> revert h <;> decide
lemma nuMin_diag224466 : diag224466.nuMin 4 = 8 := by
  refine le_antisymm ((diag224466.nuMin_le_nuAt (i := 2) (by omega)).trans_eq (by
    rw [diag224466.nuAt_def]; decide))
    ((diag224466.le_nuMin_iff (by omega)).mpr fun i hi ↦ ?_)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    [change 8 ≤ diag224466.nuAt 4 0; change 8 ≤ diag224466.nuAt 4 1;
     change 8 ≤ diag224466.nuAt 4 2; change 8 ≤ diag224466.nuAt 4 3] <;>
    simp only [RectFerrersDiagram.nuAt_def] <;> decide
private lemma exists_isOptimalFDRMC_of_zmod_quad {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p)
    (φ : (Fin 4 → ZMod p × ZMod p) →ₗ[ZMod p] Matrix (Fin 6) (Fin 6) (ZMod p))
    (hφ_sub : ∀ q : Fin 4 → ZMod p × ZMod p, φ q ∈ diag224466.matrixSpace (ZMod p))
    (hφ_minor : ∀ q : Fin 4 → ZMod p × ZMod p, q ≠ 0 →
      ∃ (U : Matrix (Fin 6) (Fin 6) (ZMod p)) (q' : Fin 4 → ZMod p × ZMod p)
        (r c : Fin 4 → Fin 6), U * φ q = φ q' ∧ det4 ((φ q').submatrix r c) ≠ 0) :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 6) F), IsOptimalFDRMC F diag224466 4 C ∧
      IsFDRMC F diag224466 8 4 C := by
  obtain ⟨e⟩ := zmod_ringEquiv F p hcard
  let Φ : (Fin 4 → F × F) →ₗ[F] Matrix (Fin 6) (Fin 6) F :=
    { toFun := fun x i j ↦ e (φ (fun k ↦ (e.symm (x k).1, e.symm (x k).2)) i j)
      map_add' := fun x y ↦ by
        ext i j; have hfun : (fun k ↦ (e.symm (x k + y k).1, e.symm (x k + y k).2)) =
            (fun k ↦ (e.symm (x k).1, e.symm (x k).2)) +
              (fun k ↦ (e.symm (y k).1, e.symm (y k).2)) := by
          ext k <;> simp [map_add]
        change e (φ (fun k ↦ (e.symm (x k + y k).1, e.symm (x k + y k).2)) i j) =
          e (φ (fun k ↦ (e.symm (x k).1, e.symm (x k).2)) i j) +
          e (φ (fun k ↦ (e.symm (y k).1, e.symm (y k).2)) i j)
        rw [hfun, map_add, Matrix.add_apply, map_add]
      map_smul' := fun r x ↦ by
        ext i j; have hfun : (fun k ↦ (e.symm (r • x k).1, e.symm (r • x k).2)) =
            e.symm r • (fun k ↦ (e.symm (x k).1, e.symm (x k).2)) := by
          ext k <;> simp [map_mul]
        change e (φ (fun k ↦ (e.symm (r • x k).1, e.symm (r • x k).2)) i j) =
          r * e (φ (fun k ↦ (e.symm (x k).1, e.symm (x k).2)) i j)
        rw [hfun, map_smul, Matrix.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] }
  have hrank : ∀ x : Fin 4 → F × F, x ≠ 0 → 4 ≤ (Φ x).rank := by
    intro x hx
    let q : Fin 4 → ZMod p × ZMod p := fun k ↦ (e.symm (x k).1, e.symm (x k).2)
    have hq : q ≠ 0 := fun h0 ↦ hx (funext fun k ↦ Prod.ext
      (e.symm.injective ((congrArg Prod.fst (congr_fun h0 k)).trans (map_zero e.symm).symm))
      (e.symm.injective ((congrArg Prod.snd (congr_fun h0 k)).trans (map_zero e.symm).symm)))
    obtain ⟨U, q', r, c, hU, hdet⟩ := hφ_minor q hq
    have hmap : Φ x = (φ q).map e := by ext i j; rfl
    rw [hmap]
    have hmul : U.map e * (φ q).map e = (φ q').map e := by
      ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum, ← hU]
    have hrk : ((φ q').map e).rank ≤ ((φ q).map e).rank := by
      rw [← hmul]; exact Matrix.rank_mul_le_right (U.map e) ((φ q).map e)
    refine le_trans ?_ hrk
    refine rank_ge_four_of_det4_ne_zero ((φ q').map e) r c (fun i ↦ (r i).isLt)
      (fun j ↦ (c j).isLt) ?_
    have heq : ((φ q').map e).submatrix (fun i ↦ ⟨(r i).val, (r i).isLt⟩)
        (fun j ↦ ⟨(c j).val, (c j).isLt⟩) = e.toRingHom.mapMatrix ((φ q').submatrix r c) := by
      ext i j; rfl
    rw [heq, ← RingHom.map_det e.toRingHom, ← det4_eq_det]
    exact fun h0 ↦ hdet (e.injective (h0.trans (map_zero e).symm))
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro x hx; by_contra hne
    have hr := hrank x hne; rw [hx, Matrix.rank_zero] at hr; omega
  have hC : IsFDRMC F diag224466 8 4 (LinearMap.range Φ) := by
    rw [isFDRMC_iff]; refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩; rw [RectFerrersDiagram.mem_matrixSpace_iff]; intro i j hij
      change e (φ (fun k ↦ (e.symm (x k).1, e.symm (x k).2)) i j) = 0
      rw [hφ_sub _ i j hij, map_zero]
    · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, Module.finrank_prod, Module.finrank_self]
    · rintro _ ⟨x, rfl⟩ hne; exact hrank x fun h0 ↦ hne (by simp [h0])
  exact ⟨LinearMap.range Φ, by rwa [isOptimalFDRMC_iff, nuMin_diag224466], hC⟩
private def blkIdx (i j : Fin 6) : Option (Fin 6) :=
  let bi := i.val / 2; let bj := j.val / 2
  if bi = 0 ∧ bj = 0 then some 0 else if bi = 0 ∧ bj = 1 then some 1
  else if bi = 0 ∧ bj = 2 then some 2 else if bi = 1 ∧ bj = 1 then some 3
  else if bi = 1 ∧ bj = 2 then some 4 else if bi = 2 ∧ bj = 2 then some 5 else none
private lemma blkIdx_none_of_not_mem (i j : Fin 6) :
    diag224466.colHeight j ≤ i.val → blkIdx i j = none := by
  fin_cases i <;> fin_cases j <;> decide
private lemma blkIdx_diag_eq (i j : Fin 6) :
    blkIdx ⟨2 * (i.val / 2), by omega⟩ j = blkIdx i j ∧
    blkIdx ⟨2 * (i.val / 2) + 1, by omega⟩ j = blkIdx i j := by
  fin_cases i <;> fin_cases j <;> decide
private def minors4 : List ((Fin 4 → Fin 6) × (Fin 4 → Fin 6)) :=
  [(![0,1,2,5], ![2,3,4,5]), (![0,1,3,4], ![1,2,4,5]), (![0,1,2,3], ![0,3,4,5]),
   (![0,1,3,5], ![2,3,4,5]), (![0,1,2,5], ![0,1,2,4]), (![0,1,2,4], ![2,3,4,5]),
   (![0,2,3,4], ![1,2,4,5]), (![0,1,2,3], ![1,2,4,5]), (![0,1,3,4], ![1,3,4,5]),
   (![0,1,2,3], ![0,1,4,5]), (![0,1,2,3], ![0,2,3,5]), (![0,1,2,3], ![2,3,4,5]),
   (![0,1,3,4], ![0,2,4,5]), (![0,2,3,5], ![0,2,3,4])]
private def minors9 : List ((Fin 4 → Fin 6) × (Fin 4 → Fin 6)) :=
  [(![0,1,2,3], ![2,3,4,5]), (![0,1,3,5], ![0,2,4,5]), (![0,1,2,4], ![1,3,4,5]),
   (![0,2,3,4], ![2,3,4,5]), (![0,1,2,3], ![1,3,4,5]), (![0,1,3,4], ![0,2,4,5]),
   (![0,1,2,5], ![0,3,4,5]), (![0,1,2,3], ![0,1,2,4]), (![0,1,3,4], ![0,2,3,5]),
   (![0,1,3,5], ![1,2,4,5]), (![0,1,2,3], ![0,3,4,5]), (![0,1,2,4], ![0,1,4,5]),
   (![0,1,2,4], ![2,3,4,5]), (![0,1,3,5], ![1,3,4,5]), (![1,2,3,5], ![0,3,4,5])]
private def quadBlockMat {p : ℕ}
    (mulQ : ZMod p × ZMod p → ZMod p × ZMod p → ZMod p × ZMod p)
    (blkQ : ZMod p × ZMod p → ZMod p × ZMod p → Matrix (Fin 2) (Fin 2) (ZMod p))
    (cU cV : Fin 6 → Fin 4 → ZMod p × ZMod p)
    (q : Fin 4 → ZMod p × ZMod p) : Matrix (Fin 6) (Fin 6) (ZMod p) :=
  Matrix.of fun i j ↦
    match blkIdx i j with
    | none => 0
    | some idx =>
      let u := ∑ a : Fin 4, mulQ (q a) (cU idx a)
      let v := ∑ a : Fin 4, mulQ (q a) (cV idx a)
      blkQ u v ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
private def mkQuadBlockMap {p : ℕ}
    (mulQ : ZMod p × ZMod p → ZMod p × ZMod p → ZMod p × ZMod p)
    (blkQ : ZMod p × ZMod p → ZMod p × ZMod p → Matrix (Fin 2) (Fin 2) (ZMod p))
    (cU cV : Fin 6 → Fin 4 → ZMod p × ZMod p)
    (hmul_addl : ∀ x y z, mulQ (x + y) z = mulQ x z + mulQ y z)
    (hmul_smull : ∀ (s : ZMod p) x z, mulQ (s • x) z = s • mulQ x z)
    (hblk_add : ∀ u₁ u₂ v₁ v₂ r s, blkQ (u₁ + u₂) (v₁ + v₂) r s = blkQ u₁ v₁ r s + blkQ u₂ v₂ r s)
    (hblk_smul : ∀ (s : ZMod p) u v r s', blkQ (s • u) (s • v) r s' = s * blkQ u v r s') :
    (Fin 4 → ZMod p × ZMod p) →ₗ[ZMod p] Matrix (Fin 6) (Fin 6) (ZMod p) where
  toFun := quadBlockMat mulQ blkQ cU cV
  map_add' q₁ q₂ := by
    ext i j
    change quadBlockMat mulQ blkQ cU cV (q₁ + q₂) i j =
      quadBlockMat mulQ blkQ cU cV q₁ i j + quadBlockMat mulQ blkQ cU cV q₂ i j
    dsimp only [quadBlockMat, Matrix.of_apply]; cases blkIdx i j with
    | none => exact (add_zero 0).symm
    | some idx =>
      have hu : (∑ a : Fin 4, mulQ ((q₁ + q₂) a) (cU idx a)) =
          (∑ a : Fin 4, mulQ (q₁ a) (cU idx a)) + ∑ a : Fin 4, mulQ (q₂ a) (cU idx a) := by
        simp [Pi.add_apply, hmul_addl, Finset.sum_add_distrib]
      have hv : (∑ a : Fin 4, mulQ ((q₁ + q₂) a) (cV idx a)) =
          (∑ a : Fin 4, mulQ (q₁ a) (cV idx a)) + ∑ a : Fin 4, mulQ (q₂ a) (cV idx a) := by
        simp [Pi.add_apply, hmul_addl, Finset.sum_add_distrib]
      dsimp only; rw [hu, hv, hblk_add]
  map_smul' s q := by
    ext i j
    change quadBlockMat mulQ blkQ cU cV (s • q) i j =
      s * quadBlockMat mulQ blkQ cU cV q i j
    dsimp only [quadBlockMat, Matrix.of_apply]; cases blkIdx i j with
    | none => exact (mul_zero s).symm
    | some idx =>
      have hu : (∑ a : Fin 4, mulQ ((s • q) a) (cU idx a)) =
          s • (∑ a : Fin 4, mulQ (q a) (cU idx a)) := by
        simp [Pi.smul_apply, hmul_smull, Finset.smul_sum]
      have hv : (∑ a : Fin 4, mulQ ((s • q) a) (cV idx a)) =
          s • (∑ a : Fin 4, mulQ (q a) (cV idx a)) := by
        simp [Pi.smul_apply, hmul_smull, Finset.smul_sum]
      dsimp only; rw [hu, hv, hblk_smul]
private lemma mkQuadBlockMap_mem {p : ℕ}
    (mulQ : ZMod p × ZMod p → ZMod p × ZMod p → ZMod p × ZMod p)
    (blkQ : ZMod p × ZMod p → ZMod p × ZMod p → Matrix (Fin 2) (Fin 2) (ZMod p))
    (cU cV : Fin 6 → Fin 4 → ZMod p × ZMod p)
    (hmul_addl : ∀ x y z, mulQ (x + y) z = mulQ x z + mulQ y z)
    (hmul_smull : ∀ (s : ZMod p) x z, mulQ (s • x) z = s • mulQ x z)
    (hblk_add : ∀ u₁ u₂ v₁ v₂ r s, blkQ (u₁ + u₂) (v₁ + v₂) r s = blkQ u₁ v₁ r s + blkQ u₂ v₂ r s)
    (hblk_smul : ∀ (s : ZMod p) u v r s', blkQ (s • u) (s • v) r s' = s * blkQ u v r s')
    (q : Fin 4 → ZMod p × ZMod p) :
    mkQuadBlockMap mulQ blkQ cU cV hmul_addl hmul_smull hblk_add hblk_smul q ∈
      diag224466.matrixSpace (ZMod p) := by
  rw [RectFerrersDiagram.mem_matrixSpace_iff]; intro i j hij
  change quadBlockMat mulQ blkQ cU cV q i j = 0
  dsimp [quadBlockMat]; rw [blkIdx_none_of_not_mem i j hij]
private lemma diag3_mul_mkQuadBlockMap {p : ℕ}
    (mulQ : ZMod p × ZMod p → ZMod p × ZMod p → ZMod p × ZMod p)
    (blkQ : ZMod p × ZMod p → ZMod p × ZMod p → Matrix (Fin 2) (Fin 2) (ZMod p))
    (LQ : ZMod p × ZMod p → Matrix (Fin 2) (Fin 2) (ZMod p))
    (cU cV : Fin 6 → Fin 4 → ZMod p × ZMod p)
    (hmul_addl : ∀ x y z, mulQ (x + y) z = mulQ x z + mulQ y z)
    (hmul_smull : ∀ (s : ZMod p) x z, mulQ (s • x) z = s • mulQ x z)
    (hblk_add : ∀ u₁ u₂ v₁ v₂ r s, blkQ (u₁ + u₂) (v₁ + v₂) r s = blkQ u₁ v₁ r s + blkQ u₂ v₂ r s)
    (hblk_smul : ∀ (s : ZMod p) u v r s', blkQ (s • u) (s • v) r s' = s * blkQ u v r s')
    (hmul_addr : ∀ x y z, mulQ x (y + z) = mulQ x y + mulQ x z)
    (hmul_assoc : ∀ x y z, mulQ x (mulQ y z) = mulQ (mulQ x y) z)
    (hL_blk : ∀ l u v, LQ l * blkQ u v = blkQ (mulQ l u) (mulQ l v))
    (l : ZMod p × ZMod p) (q : Fin 4 → ZMod p × ZMod p) :
    (Matrix.of fun i j : Fin 6 ↦ if i.val / 2 = j.val / 2 then
        LQ l ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩ else 0) *
      mkQuadBlockMap mulQ blkQ cU cV hmul_addl hmul_smull hblk_add hblk_smul q =
      mkQuadBlockMap mulQ blkQ cU cV hmul_addl hmul_smull hblk_add hblk_smul
        (fun a ↦ mulQ l (q a)) := by
  ext i j; rw [Matrix.mul_apply]
  change (∑ k : Fin 6, (if i.val / 2 = k.val / 2 then
        LQ l ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩ else 0) *
      quadBlockMat mulQ blkQ cU cV q k j) =
    quadBlockMat mulQ blkQ cU cV (fun a ↦ mulQ l (q a)) i j
  have hrow : ∑ k : Fin 6, (if i.val / 2 = k.val / 2 then
        LQ l ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩ else 0) *
      quadBlockMat mulQ blkQ cU cV q k j =
      LQ l ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ 0 *
        quadBlockMat mulQ blkQ cU cV q ⟨2 * (i.val / 2), by omega⟩ j +
      LQ l ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ 1 *
        quadBlockMat mulQ blkQ cU cV q ⟨2 * (i.val / 2) + 1, by omega⟩ j := by
    fin_cases i <;> simp [Fin.sum_univ_six]
  rw [hrow]; dsimp [quadBlockMat]
  rw [(blkIdx_diag_eq i j).1, (blkIdx_diag_eq i j).2]
  cases h : blkIdx i j with
  | none => simp
  | some idx =>
    dsimp only
    have hL := congrFun (congrFun (hL_blk l (∑ a : Fin 4, mulQ (q a) (cU idx a))
      (∑ a : Fin 4, mulQ (q a) (cV idx a))) ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
      ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hL
    have hu : (∑ a : Fin 4, mulQ (mulQ l (q a)) (cU idx a)) =
        mulQ l (∑ a : Fin 4, mulQ (q a) (cU idx a)) := by
      simp only [Fin.sum_univ_four, hmul_addr, hmul_assoc]
    have hv : (∑ a : Fin 4, mulQ (mulQ l (q a)) (cV idx a)) =
        mulQ l (∑ a : Fin 4, mulQ (q a) (cV idx a)) := by
      simp only [Fin.sum_univ_four, hmul_addr, hmul_assoc]
    rw [hu, hv, ← hL]; fin_cases i <;> rfl
private lemma exists_minor_of_decide_any {p : ℕ}
    (minors : List ((Fin 4 → Fin 6) × (Fin 4 → Fin 6))) (M : Matrix (Fin 6) (Fin 6) (ZMod p))
    (h : minors.any (fun rc ↦ decide (det4 (M.submatrix rc.1 rc.2) ≠ 0)) = true) :
    ∃ r c : Fin 4 → Fin 6, det4 (M.submatrix r c) ≠ 0 := by
  rw [List.any_eq_true] at h
  rcases h with ⟨rc, _, hrc⟩
  exact ⟨rc.1, rc.2, of_decide_eq_true hrc⟩
private lemma exists_isOptimalFDRMC_of_quad_data {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p)
    (mulQ : ZMod p × ZMod p → ZMod p × ZMod p → ZMod p × ZMod p)
    (invQ : ZMod p × ZMod p → ZMod p × ZMod p)
    (blkQ : ZMod p × ZMod p → ZMod p × ZMod p → Matrix (Fin 2) (Fin 2) (ZMod p))
    (LQ : ZMod p × ZMod p → Matrix (Fin 2) (Fin 2) (ZMod p))
    (cU cV : Fin 6 → Fin 4 → ZMod p × ZMod p)
    (minors : List ((Fin 4 → Fin 6) × (Fin 4 → Fin 6)))
    (hmul_addl : ∀ x y z, mulQ (x + y) z = mulQ x z + mulQ y z)
    (hmul_smull : ∀ (s : ZMod p) x z, mulQ (s • x) z = s • mulQ x z)
    (hblk_add : ∀ u₁ u₂ v₁ v₂ r s, blkQ (u₁ + u₂) (v₁ + v₂) r s = blkQ u₁ v₁ r s + blkQ u₂ v₂ r s)
    (hblk_smul : ∀ (s : ZMod p) u v r s', blkQ (s • u) (s • v) r s' = s * blkQ u v r s')
    (hmul_addr : ∀ x y z, mulQ x (y + z) = mulQ x y + mulQ x z)
    (hmul_assoc : ∀ x y z, mulQ x (mulQ y z) = mulQ (mulQ x y) z)
    (hL_blk : ∀ l u v, LQ l * blkQ u v = blkQ (mulQ l u) (mulQ l v))
    (hmul_inv : ∀ l, l ≠ 0 → mulQ (invQ l) l = (1, 0))
    (hmul_zero : ∀ l, mulQ l 0 = 0)
    (hcheck1 : ∀ b c d, minors.any (fun rc ↦ decide (det4 ((quadBlockMat mulQ blkQ cU cV
      ![(1, 0), b, c, d]).submatrix rc.1 rc.2) ≠ 0)) = true)
    (hcheck2 : ∀ c d, minors.any (fun rc ↦ decide (det4 ((quadBlockMat mulQ blkQ cU cV
      ![(0, 0), (1, 0), c, d]).submatrix rc.1 rc.2) ≠ 0)) = true)
    (hcheck3 : ∀ d, minors.any (fun rc ↦ decide (det4 ((quadBlockMat mulQ blkQ cU cV
      ![(0, 0), (0, 0), (1, 0), d]).submatrix rc.1 rc.2) ≠ 0)) = true)
    (hcheck4 : minors.any (fun rc ↦ decide (det4 ((quadBlockMat mulQ blkQ cU cV
      ![(0, 0), (0, 0), (0, 0), (1, 0)]).submatrix rc.1 rc.2) ≠ 0)) = true) :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 6) F), IsOptimalFDRMC F diag224466 4 C ∧
      IsFDRMC F diag224466 8 4 C := by
  let φ := mkQuadBlockMap mulQ blkQ cU cV hmul_addl hmul_smull hblk_add hblk_smul
  refine exists_isOptimalFDRMC_of_zmod_quad hcard φ
    (mkQuadBlockMap_mem mulQ blkQ cU cV hmul_addl hmul_smull hblk_add hblk_smul)
    fun q hq ↦ ?_
  let step (l : ZMod p × ZMod p) (q' : Fin 4 → ZMod p × ZMod p)
      (hq' : ∀ a, q' a = mulQ l (q a))
      (hc : ∃ r c : Fin 4 → Fin 6, det4 ((φ q').submatrix r c) ≠ 0) :
      ∃ U q'' r c, U * φ q = φ q'' ∧ det4 ((φ q'').submatrix r c) ≠ 0 := by
    rcases hc with ⟨r, c, hdet⟩
    let U : Matrix (Fin 6) (Fin 6) (ZMod p) := Matrix.of fun i j : Fin 6 ↦
      if i.val / 2 = j.val / 2 then
        LQ l ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩ else 0
    refine ⟨U, q', r, c, ?_, hdet⟩
    rw [show q' = fun a ↦ mulQ l (q a) from funext hq']
    exact diag3_mul_mkQuadBlockMap mulQ blkQ LQ cU cV hmul_addl hmul_smull hblk_add hblk_smul
      hmul_addr hmul_assoc hL_blk l q
  have hz (l x : ZMod p × ZMod p) (hx : x = 0) : (0, 0) = mulQ l x := by
    rw [hx, hmul_zero]; rfl
  by_cases h0 : q 0 ≠ 0
  · let q' : Fin 4 → ZMod p × ZMod p :=
      ![(1, 0), mulQ (invQ (q 0)) (q 1), mulQ (invQ (q 0)) (q 2), mulQ (invQ (q 0)) (q 3)]
    refine step (invQ (q 0)) q' (fun a ↦ by
      fin_cases a
      · exact (hmul_inv _ h0).symm
      · rfl
      · rfl
      · rfl) (exists_minor_of_decide_any minors (φ q') (hcheck1 _ _ _))
  · push Not at h0
    by_cases h1 : q 1 ≠ 0
    · let q' : Fin 4 → ZMod p × ZMod p :=
        ![(0, 0), (1, 0), mulQ (invQ (q 1)) (q 2), mulQ (invQ (q 1)) (q 3)]
      refine step (invQ (q 1)) q' (fun a ↦ by
        fin_cases a
        · exact hz _ _ h0
        · exact (hmul_inv _ h1).symm
        · rfl
        · rfl) (exists_minor_of_decide_any minors (φ q') (hcheck2 _ _))
    · push Not at h1
      by_cases h2 : q 2 ≠ 0
      · let q' : Fin 4 → ZMod p × ZMod p := ![(0, 0), (0, 0), (1, 0), mulQ (invQ (q 2)) (q 3)]
        refine step (invQ (q 2)) q' (fun a ↦ by
          fin_cases a
          · exact hz _ _ h0
          · exact hz _ _ h1
          · exact (hmul_inv _ h2).symm
          · rfl) (exists_minor_of_decide_any minors (φ q') (hcheck3 _))
      · push Not at h2
        have h3 : q 3 ≠ 0 := fun h3 ↦ hq (funext fun i ↦ by fin_cases i <;> assumption)
        let q' : Fin 4 → ZMod p × ZMod p := ![(0, 0), (0, 0), (0, 0), (1, 0)]
        refine step (invQ (q 3)) q' (fun a ↦ by
          fin_cases a
          · exact hz _ _ h0
          · exact hz _ _ h1
          · exact hz _ _ h2
          · exact (hmul_inv _ h3).symm) (exists_minor_of_decide_any minors (φ q') hcheck4)
section ConcreteSmallFields
private abbrev Q2 := ZMod 2 × ZMod 2
private def mul4 (a b : Q2) : Q2 := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1 + a.2 * b.2)
private def inv4 (a : Q2) : Q2 :=
  if a = (1, 0) then (1, 0) else if a = (0, 1) then (1, 1) else if a = (1, 1) then (0, 1) else 0
private def blk4 (u v : Q2) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  let c0 := u + v; let c1 := mul4 u (0, 1) + mul4 v (1, 1)
  ![![c0.1, c1.1], ![c0.2, c1.2]]
private def L4 (l : Q2) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  let c1 := mul4 l (0, 1); ![![l.1, c1.1], ![l.2, c1.2]]
private def c4U : Fin 6 → Fin 4 → Q2
  | 0 => ![(1, 0), (1, 1), (1, 1), (1, 0)] | 1 => ![(0, 1), (0, 0), (1, 0), (1, 1)]
  | 2 => ![(0, 0), (1, 0), (1, 0), (1, 1)] | 3 => ![(0, 1), (1, 0), (1, 1), (1, 1)]
  | 4 => ![(0, 1), (1, 1), (0, 1), (0, 1)] | 5 => ![(1, 1), (1, 0), (1, 0), (1, 0)]
private def c4V : Fin 6 → Fin 4 → Q2
  | 0 => ![(1, 1), (0, 0), (1, 0), (1, 0)] | 1 => ![(1, 0), (1, 1), (0, 0), (0, 1)]
  | 2 => ![(0, 1), (1, 0), (0, 0), (1, 1)] | 3 => ![(0, 0), (0, 0), (1, 0), (0, 0)]
  | 4 => ![(0, 0), (1, 0), (1, 1), (0, 0)] | 5 => ![(0, 0), (0, 0), (1, 0), (0, 0)]
private lemma mul4_addl (x y z : Q2) : mul4 (x + y) z = mul4 x z + mul4 y z := by
  ext <;> simp [mul4] <;> ring
private lemma mul4_smull (s : ZMod 2) (x z : Q2) : mul4 (s • x) z = s • mul4 x z := by
  ext <;> simp [mul4, smul_eq_mul] <;> ring
private lemma blk4_add (u₁ u₂ v₁ v₂ : Q2) (r s : Fin 2) :
    blk4 (u₁ + u₂) (v₁ + v₂) r s = blk4 u₁ v₁ r s + blk4 u₂ v₂ r s := by
  fin_cases r <;> fin_cases s <;> simp [blk4, mul4] <;> ring
private lemma blk4_smul (s : ZMod 2) (u v : Q2) (r s' : Fin 2) :
    blk4 (s • u) (s • v) r s' = s * blk4 u v r s' := by
  fin_cases r <;> fin_cases s' <;> simp [blk4, mul4, smul_eq_mul] <;> ring
private lemma mul4_addr (x y z : Q2) : mul4 x (y + z) = mul4 x y + mul4 x z := by
  ext <;> simp [mul4] <;> ring
private lemma mul4_assoc (x y z : Q2) : mul4 x (mul4 y z) = mul4 (mul4 x y) z := by
  ext <;> simp [mul4] <;> ring
private lemma L4_blk4 (l u v : Q2) : L4 l * blk4 u v = blk4 (mul4 l u) (mul4 l v) := by
  ext r s; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases s <;> simp [L4, blk4, mul4] <;> ring
private lemma mul4_inv4 : ∀ l : Q2, l ≠ 0 → mul4 (inv4 l) l = (1, 0) := by decide
private lemma mul4_zero (l : Q2) : mul4 l 0 = 0 := by ext <;> simp [mul4]
private lemma check4_1 : ∀ b c d : Q2, minors4.any (fun rc ↦ decide (det4 ((quadBlockMat mul4
    blk4 c4U c4V ![(1, 0), b, c, d]).submatrix rc.1 rc.2) ≠ 0)) = true := by decide
private lemma check4_2 : ∀ c d : Q2, minors4.any (fun rc ↦ decide (det4 ((quadBlockMat mul4
    blk4 c4U c4V ![(0, 0), (1, 0), c, d]).submatrix rc.1 rc.2) ≠ 0)) = true := by decide
private lemma check4_3 : ∀ d : Q2, minors4.any (fun rc ↦ decide (det4 ((quadBlockMat mul4
    blk4 c4U c4V ![(0, 0), (0, 0), (1, 0), d]).submatrix rc.1 rc.2) ≠ 0)) = true := by decide
private lemma check4_4 : minors4.any (fun rc ↦ decide (det4 ((quadBlockMat mul4
    blk4 c4U c4V ![(0, 0), (0, 0), (0, 0), (1, 0)]).submatrix rc.1 rc.2) ≠ 0)) = true := by decide
private abbrev Q3 := ZMod 3 × ZMod 3
private def mul9 (a b : Q3) : Q3 := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def inv9 (a : Q3) : Q3 :=
  if a = (1, 0) then (1, 0) else if a = (2, 0) then (2, 0)
  else if a = (0, 1) then (0, 2) else if a = (0, 2) then (0, 1)
  else if a = (1, 1) then (2, 1) else if a = (1, 2) then (2, 2)
  else if a = (2, 1) then (1, 1) else if a = (2, 2) then (1, 2) else 0
private def blk9 (u v : Q3) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  let c0 := u + v; let c1 := mul9 u (0, 1) + mul9 v (0, 2)
  ![![c0.1, c1.1], ![c0.2, c1.2]]
private def L9 (l : Q3) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  let c1 := mul9 l (0, 1); ![![l.1, c1.1], ![l.2, c1.2]]
private def c9U : Fin 6 → Fin 4 → Q3
  | 0 => ![(2, 0), (0, 0), (0, 1), (2, 1)] | 1 => ![(0, 1), (1, 2), (0, 2), (1, 2)]
  | 2 => ![(2, 2), (0, 2), (2, 1), (0, 2)] | 3 => ![(0, 2), (0, 0), (1, 1), (1, 1)]
  | 4 => ![(0, 1), (1, 2), (2, 1), (2, 1)] | 5 => ![(1, 0), (2, 2), (2, 1), (1, 1)]
private def c9V : Fin 6 → Fin 4 → Q3
  | 0 => ![(1, 2), (1, 2), (1, 0), (2, 1)] | 1 => ![(1, 0), (0, 0), (0, 2), (2, 1)]
  | 2 => ![(1, 1), (2, 0), (2, 0), (1, 0)] | 3 => ![(1, 2), (0, 2), (1, 1), (2, 1)]
  | 4 => ![(0, 1), (0, 2), (2, 2), (0, 0)] | 5 => ![(0, 1), (1, 1), (1, 0), (1, 2)]
private lemma mul9_addl (x y z : Q3) : mul9 (x + y) z = mul9 x z + mul9 y z := by
  ext <;> simp [mul9] <;> ring
private lemma mul9_smull (s : ZMod 3) (x z : Q3) : mul9 (s • x) z = s • mul9 x z := by
  ext <;> simp [mul9, smul_eq_mul] <;> ring
private lemma blk9_add (u₁ u₂ v₁ v₂ : Q3) (r s : Fin 2) :
    blk9 (u₁ + u₂) (v₁ + v₂) r s = blk9 u₁ v₁ r s + blk9 u₂ v₂ r s := by
  fin_cases r <;> fin_cases s <;> simp [blk9, mul9] <;> ring
private lemma blk9_smul (s : ZMod 3) (u v : Q3) (r s' : Fin 2) :
    blk9 (s • u) (s • v) r s' = s * blk9 u v r s' := by
  fin_cases r <;> fin_cases s' <;> simp [blk9, mul9, smul_eq_mul] <;> ring
private lemma mul9_addr (x y z : Q3) : mul9 x (y + z) = mul9 x y + mul9 x z := by
  ext <;> simp [mul9] <;> ring
private lemma mul9_assoc (x y z : Q3) : mul9 x (mul9 y z) = mul9 (mul9 x y) z := by
  ext <;> simp [mul9] <;> ring
private lemma L9_blk9 (l u v : Q3) : L9 l * blk9 u v = blk9 (mul9 l u) (mul9 l v) := by
  ext r s; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases s <;> simp [L9, blk9, mul9] <;> ring
private lemma mul9_inv9 : ∀ l : Q3, l ≠ 0 → mul9 (inv9 l) l = (1, 0) := by decide
private lemma mul9_zero (l : Q3) : mul9 l 0 = 0 := by ext <;> simp [mul9]
private lemma check9_1_0 : ∀ b : ZMod 3, ∀ c d : Q3, minors9.any (fun rc ↦ decide (det4
    ((quadBlockMat mul9 blk9 c9U c9V ![(1, 0), (0, b), c, d]).submatrix rc.1 rc.2) ≠ 0)) =
    true := by decide
private lemma check9_1_1 : ∀ b : ZMod 3, ∀ c d : Q3, minors9.any (fun rc ↦ decide (det4
    ((quadBlockMat mul9 blk9 c9U c9V ![(1, 0), (1, b), c, d]).submatrix rc.1 rc.2) ≠ 0)) =
    true := by decide
private lemma check9_1_2 : ∀ b : ZMod 3, ∀ c d : Q3, minors9.any (fun rc ↦ decide (det4
    ((quadBlockMat mul9 blk9 c9U c9V ![(1, 0), (2, b), c, d]).submatrix rc.1 rc.2) ≠ 0)) =
    true := by decide
private lemma check9_1 (b c d : Q3) : minors9.any (fun rc ↦ decide (det4 ((quadBlockMat mul9
    blk9 c9U c9V ![(1, 0), b, c, d]).submatrix rc.1 rc.2) ≠ 0)) = true := by
  rcases b with ⟨b1, b2⟩; fin_cases b1
  · exact check9_1_0 b2 c d
  · exact check9_1_1 b2 c d
  · exact check9_1_2 b2 c d
private lemma check9_2 : ∀ c d : Q3, minors9.any (fun rc ↦ decide (det4 ((quadBlockMat mul9
    blk9 c9U c9V ![(0, 0), (1, 0), c, d]).submatrix rc.1 rc.2) ≠ 0)) = true := by decide
private lemma check9_3 : ∀ d : Q3, minors9.any (fun rc ↦ decide (det4 ((quadBlockMat mul9
    blk9 c9U c9V ![(0, 0), (0, 0), (1, 0), d]).submatrix rc.1 rc.2) ≠ 0)) = true := by decide
private lemma check9_4 : minors9.any (fun rc ↦ decide (det4 ((quadBlockMat mul9
    blk9 c9U c9V ![(0, 0), (0, 0), (0, 0), (1, 0)]).submatrix rc.1 rc.2) ≠ 0)) = true := by decide
end ConcreteSmallFields
/-- Existence of an optimal `[[2, 2, 4, 4, 6, 6], 8, 4]_q` FDRMC over every finite field $F$
(Section 3.2.1, line 657; citing Antrobus--Gluesing-Luerssen Example III.16 for $q = 2, 3$ and
Lemma 2.8 for $q \ge 4$). -/
theorem exists_isOptimalFDRMC_224466 (F : Type*) [Field F] [Finite F] :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 6) F), IsOptimalFDRMC F diag224466 4 C ∧
      IsFDRMC F diag224466 8 4 C := by
  let _ : Fintype F := Fintype.ofFinite F
  have h2_le := Fintype.one_lt_card (α := F)
  by_cases h4 : 4 ≤ Fintype.card F
  · let μ : Fin 3 → ℕ := ![2, 2, 2]
    let k : Fin 3 → ℕ := ![1, 2, 3]
    have hk_mono : StrictMono k := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> revert h <;> decide
    have hsum : (∑ s : Fin 3, μ s) = 6 := by decide
    have hsup : Finset.univ.sup μ = 2 := by decide
    have hk_last : k ⟨3 - 1, by omega⟩ * Finset.univ.sup μ = 6 := by simp [k, hsup]
    have hD : (blockMultiplesDiagram (by omega : 1 ≤ 3) μ k hk_mono).castDim hk_last hsum =
        diag224466 := by
      refine RectFerrersDiagram.ext (funext fun j ↦ ?_)
      fin_cases j
      · rfl
      · rfl
      · change k 1 * Finset.univ.sup μ = 4; rw [hsup]; decide
      · change k 1 * Finset.univ.sup μ = 4; rw [hsup]; decide
      · change k 2 * Finset.univ.sup μ = 6; rw [hsup]; decide
      · change k 2 * Finset.univ.sup μ = 6; rw [hsup]; decide
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_block_multiples F (by omega : 1 ≤ 3) μ k
      (fun s ↦ by fin_cases s <;> decide) (fun s ↦ by fin_cases s <;> decide) hk_mono
      (by simp [k]; omega) (by omega : 1 ≤ 4) (by simp [hsum])
    let eR : Matrix (Fin (k ⟨3 - 1, by omega⟩ * Finset.univ.sup μ)) (Fin (∑ s : Fin 3, μ s)) F
        ≃ₗ[F] Matrix (Fin 6) (Fin 6) F :=
      Matrix.reindexLinearEquiv F F (finCongr hk_last) (finCongr hsum)
    have hdim_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin (∑ s : Fin 3, μ s) ↦
        j.val < (∑ s : Fin 3, μ s) - (4 - 1)),
        (blockMultiplesDiagram (by omega : 1 ≤ 3) μ k hk_mono).colHeight j) = 8 := by
      have hcol (j : Fin (∑ s : Fin 3, μ s)) :
          (blockMultiplesDiagram (by omega : 1 ≤ 3) μ k hk_mono).colHeight j =
            diag224466.colHeight (Fin.cast hsum j) := by
        have := congrArg (fun X : RectFerrersDiagram 6 6 ↦ X.colHeight (Fin.cast hsum j)) hD
        simpa [RectFerrersDiagram.colHeight_castDim] using this
      rw [Finset.sum_congr rfl fun j _ ↦ hcol j]
      have heq := Finset.sum_equiv (Fin.castOrderIso hsum).toEquiv
        (s := Finset.univ.filter (fun j : Fin (∑ s : Fin 3, μ s) ↦
          j.val < (∑ s : Fin 3, μ s) - (4 - 1)))
        (t := Finset.univ.filter (fun j : Fin 6 ↦ j.val < 6 - (4 - 1)))
        (f := fun j ↦ diag224466.colHeight (Fin.cast hsum j))
        (g := fun j ↦ diag224466.colHeight j)
        (fun j ↦ by simp [hsum]) (fun _ _ ↦ rfl)
      rw [heq]; decide
    have hC' : IsFDRMC F diag224466 8 4 (C.map eR.toLinearMap) := by
      rw [isFDRMC_iff] at hC ⊢
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨A, hA, rfl⟩; rw [RectFerrersDiagram.mem_matrixSpace_iff]; intro i j hij
        rw [← hD, RectFerrersDiagram.colHeight_castDim] at hij
        change A (Fin.cast hk_last.symm i) (Fin.cast hsum.symm j) = 0
        exact hC.1 hA _ _ (by simpa using hij)
      · rw [LinearEquiv.finrank_map_eq, hC.2.1, hdim_sum]
      · rintro _ ⟨A, hA, rfl⟩ hne
        have hr := hC.2.2 A hA fun h0 ↦ hne (by simp [h0])
        simpa [eR, Matrix.rank_submatrix] using hr
    exact ⟨C.map eR.toLinearMap, by rwa [isOptimalFDRMC_iff, nuMin_diag224466], hC'⟩
  · have h23 : Fintype.card F = 2 ∨ Fintype.card F = 3 := by omega
    rcases h23 with h2 | h3
    · exact exists_isOptimalFDRMC_of_quad_data h2 mul4 inv4 blk4 L4 c4U c4V minors4
        mul4_addl mul4_smull blk4_add blk4_smul mul4_addr mul4_assoc L4_blk4 mul4_inv4 mul4_zero
        check4_1 check4_2 check4_3 check4_4
    · exact exists_isOptimalFDRMC_of_quad_data h3 mul9 inv9 blk9 L9 c9U c9V minors9
        mul9_addl mul9_smull blk9_add blk9_smul mul9_addr mul9_assoc L9_blk9 mul9_inv9 mul9_zero
        check9_1 check9_2 check9_3 check9_4
end Papers.arxiv_2510_27071
