module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Zeguan
   Wu, Pouya Sampourmahani, Jun-Kai You, Tamás Terlaky, "Optimal Scaling Quantum Interior Point
   Method for Linear Optimization", arXiv:2512.04510, https://arxiv.org/abs/2512.04510, DOI:
   https://doi.org/10.1109/QCE65121.2025.00044.. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04510.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Khachiyan Lower Bound for Basic Optimal Solutions (`arXiv:2512.04510`, Lemma 1)

Formalizes Lemma 1 (`lemma: L bound`, `main.tex:497-499`, originally due to Khachiyan 1980):
for any integer-data linear program `(A, b, c)` with binary input length `L` and any basic
optimal solution `(x*, y*, s*) ∈ 𝒫𝒟*`, every positive coordinate satisfies `x*_i ≥ 2^{-L}` and
`s*_i ≥ 2^{-L}`.

The proof combines `TauCeti.LinearAlgebra.Matrix.AbsoluteValue.abs_det_le_prod_sum_abs` with
Cramer's rule on nonsingular `r × r` integer submatrices of `A`.

## Main results

- `IntLP.submatrix_det_natAbs_le_two_pow`: every square integer submatrix of `A` satisfies
  `|det| ≤ 2^L`.
- `lemma_L_bound_primal`: if `x*_i > 0` for a basic optimal solution, then `x*_i ≥ 2^{-L}`.
- `lemma_L_bound_dual`: if `s*_i > 0` for a basic optimal solution, then `s*_i ≥ 2^{-L}`.
- `lemma_L_bound`: combined statement of Lemma 1 (`main.tex:497-499`).
- `lemma_L_bound_nonvacuity`: unconditional non-degenerate witness inhabiting all hypotheses.
-/

public section

namespace Papers.arxiv_2512_04510

open Matrix Finset

/-- Elementary bound `∑ j ∈ s, f j ≤ ∏ j ∈ s, (f j + 1)` for natural-valued functions. -/
private theorem sum_le_prod_add_one {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ j ∈ s, f j ≤ ∏ j ∈ s, (f j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hprod_ge : 1 ≤ ∏ j ∈ s, (f j + 1) :=
      Finset.one_le_prod fun j _ ↦ Nat.succ_le_succ (Nat.zero_le _)
    calc f a + ∑ j ∈ s, f j
        ≤ f a + ∏ j ∈ s, (f j + 1) := Nat.add_le_add_left ih (f a)
      _ ≤ f a * ∏ j ∈ s, (f j + 1) + 1 * ∏ j ∈ s, (f j + 1) := by
          rw [one_mul]
          exact Nat.add_le_add_right (Nat.le_mul_of_pos_right (f a) hprod_ge) _
      _ = (f a + 1) * ∏ j ∈ s, (f j + 1) := by ring

/-- Determinant bound for any `r × r` submatrix of an integer LP matrix `A`:
`|det(A[rIdx, cIdx])| ≤ 2 ^ L`. -/
theorem IntLP.submatrix_det_natAbs_le_two_pow {m n r : ℕ} (lp : IntLP m n)
    (rIdx : Fin r ↪ Fin m) (cIdx : Fin r ↪ Fin n) :
    (lp.A.submatrix rIdx cIdx).det.natAbs ≤ 2 ^ lp.inputBitLength := by
  have hdet_int : |(lp.A.submatrix rIdx cIdx).det| ≤
      ∏ i : Fin r, ∑ j : Fin r, |lp.A (rIdx i) (cIdx j)| :=
    Matrix.abs_det_le_prod_sum_abs (lp.A.submatrix rIdx cIdx)
  have hnat_det : (lp.A.submatrix rIdx cIdx).det.natAbs ≤
      ∏ i : Fin r, ∑ j : Fin r, (lp.A (rIdx i) (cIdx j)).natAbs := by
    have hcast : ((lp.A.submatrix rIdx cIdx).det.natAbs : ℤ) ≤
        ((∏ i : Fin r, ∑ j : Fin r, (lp.A (rIdx i) (cIdx j)).natAbs : ℕ) : ℤ) := by
      simpa [Int.natCast_natAbs] using hdet_int
    exact_mod_cast hcast
  have hrow (i : Fin r) :
      ∑ j : Fin r, (lp.A (rIdx i) (cIdx j)).natAbs ≤
        ∏ j : Fin n, ((lp.A (rIdx i) j).natAbs + 1) := by
    calc ∑ j : Fin r, (lp.A (rIdx i) (cIdx j)).natAbs
        ≤ ∏ j : Fin r, ((lp.A (rIdx i) (cIdx j)).natAbs + 1) :=
          sum_le_prod_add_one Finset.univ (fun j ↦ (lp.A (rIdx i) (cIdx j)).natAbs)
      _ = ∏ j ∈ Finset.univ.map cIdx, ((lp.A (rIdx i) j).natAbs + 1) := by
          rw [Finset.prod_map]
      _ ≤ ∏ j ∈ Finset.univ, ((lp.A (rIdx i) j).natAbs + 1) :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
            (fun _ _ _ ↦ Nat.succ_le_succ (Nat.zero_le _))
  have hprod : ∏ i : Fin r, ∑ j : Fin r, (lp.A (rIdx i) (cIdx j)).natAbs ≤
      ∏ i : Fin m, ∏ j : Fin n, ((lp.A i j).natAbs + 1) := by
    calc ∏ i : Fin r, ∑ j : Fin r, (lp.A (rIdx i) (cIdx j)).natAbs
        ≤ ∏ i : Fin r, ∏ j : Fin n, ((lp.A (rIdx i) j).natAbs + 1) :=
          Finset.prod_le_prod fun i _ ↦ hrow i
      _ = ∏ i ∈ Finset.univ.map rIdx, ∏ j : Fin n, ((lp.A i j).natAbs + 1) := by
          rw [Finset.prod_map]
      _ ≤ ∏ i ∈ Finset.univ, ∏ j : Fin n, ((lp.A i j).natAbs + 1) :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
            (fun i _ _ ↦ Finset.one_le_prod fun j _ ↦ Nat.succ_le_succ (Nat.zero_le _))
  have hclog : ∏ i : Fin m, ∏ j : Fin n, ((lp.A i j).natAbs + 1) ≤
      2 ^ (∑ i : Fin m, ∑ j : Fin n, Nat.clog 2 ((lp.A i j).natAbs + 1)) := by
    have hpow : 2 ^ (∑ i : Fin m, ∑ j : Fin n, Nat.clog 2 ((lp.A i j).natAbs + 1)) =
        ∏ i : Fin m, ∏ j : Fin n, 2 ^ Nat.clog 2 ((lp.A i j).natAbs + 1) := by
      simp only [Finset.prod_pow_eq_pow_sum]
    rw [hpow]
    exact Finset.prod_le_prod fun i _ ↦
      Finset.prod_le_prod fun j _ ↦ Nat.le_pow_clog (by norm_num) _
  exact hnat_det.trans <| hprod.trans <| hclog.trans
    (Nat.pow_le_pow_right (by norm_num) lp.sum_clog_A_le_inputBitLength)

/-- Cramer's rule over `ℤ → ℝ`: if `(G.map Int.cast) *ᵥ u = rhs.map Int.cast`, then
`(G.det : ℝ) • u` equals the cast of `G.cramer rhs`. -/
private theorem intCast_cramer_eq_det_smul {r : ℕ}
    {G : Matrix (Fin r) (Fin r) ℤ} {rhs : Fin r → ℤ} {u : Fin r → ℝ}
    (hGu : G.map (Int.cast : ℤ → ℝ) *ᵥ u = fun k ↦ (rhs k : ℝ)) :
    (fun k ↦ (G.cramer rhs k : ℝ)) = (G.det : ℝ) • u := by
  have h := (Int.castRingHom ℝ).map_mulVec (Matrix.adjugate G) rhs
  simp only [eq_intCast, Int.coe_castRingHom] at h
  have hadj : (Matrix.adjugate G).map (Int.cast : ℤ → ℝ) =
      Matrix.adjugate (G.map (Int.cast : ℤ → ℝ)) :=
    (Int.castRingHom ℝ).map_adjugate G
  have hdet : ((G.det : ℤ) : ℝ) = (G.map (Int.cast : ℤ → ℝ)).det :=
    (Int.castRingHom ℝ).map_det G
  calc (fun k ↦ (G.cramer rhs k : ℝ))
      = (Matrix.adjugate G).map (Int.cast : ℤ → ℝ) *ᵥ fun k ↦ (rhs k : ℝ) := by
        rw [Matrix.cramer_eq_adjugate_mulVec]
        exact funext h
    _ = (G.det : ℝ) • u := by
        rw [← hGu, Matrix.mulVec_mulVec, hadj, Matrix.adjugate_mul,
          Matrix.smul_mulVec, Matrix.one_mulVec, hdet]

/-- If `M : Matrix (Fin m) (Fin r) ℝ` has injective `mulVec`, then there exists an `r`-row
embedding `rIdx : Fin r ↪ Fin m` such that `M.submatrix rIdx id` is nonsingular. -/
private theorem exists_nonsingular_row_submatrix {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    (hinj : Function.Injective M.mulVec) :
    ∃ rIdx : Fin r ↪ Fin m, (M.submatrix rIdx id).det ≠ 0 := by
  classical
  have hgram_inj : ∀ v : Fin r → ℝ, (Mᵀ * M) *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hdot : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = 0 := by
      calc (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = ((M *ᵥ v) ᵥ* M) ⬝ᵥ v := by
            rw [Matrix.dotProduct_mulVec]
        _ = (Mᵀ *ᵥ (M *ᵥ v)) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = ((Mᵀ * M) *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by simp [hv]
    have hMv : M *ᵥ v = 0 := dotProduct_self_eq_zero.mp hdot
    exact hinj (by simpa [Matrix.mulVec_zero] using hMv)
  have hgram_det : (Mᵀ * M).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (hgram_inj v hv)
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin m ↦ M i)) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    let w : Fin m → ℝ := M *ᵥ ((Mᵀ * M)⁻¹ *ᵥ f)
    have hw : Mᵀ *ᵥ w = f := by
      calc Mᵀ *ᵥ (M *ᵥ ((Mᵀ * M)⁻¹ *ᵥ f))
          = (Mᵀ * M) *ᵥ ((Mᵀ * M)⁻¹ *ᵥ f) := by rw [Matrix.mulVec_mulVec]
        _ = ((Mᵀ * M) * (Mᵀ * M)⁻¹) *ᵥ f := by rw [Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ f := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hgram_det)]
        _ = f := Matrix.one_mulVec f
    have hlin : ∑ i : Fin m, w i • M i = f := by
      funext k
      have hk := congrFun hw k
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm] using hk
    rw [← hlin]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ :=
    exists_linearIndependent ℝ (Set.range (fun i : Fin m ↦ M i))
  rw [hspan] at hs_span
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  have hs_range : Set.range ((↑) : s → Fin r → ℝ) = s := Subtype.range_coe
  let b : Module.Basis s ℝ (Fin r → ℝ) := Module.Basis.mk hs_ind (by rw [hs_range, hs_span])
  have hcard : Fintype.card s = r := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi, Fintype.card_fin] at h1
    omega
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ x : s, ∃ i : Fin m, M i = x.1 := fun x ↦ hs_sub x.2
  let f : s → Fin m := fun x ↦ (hpre x).choose
  have hf_eq : ∀ x : s, M (f x) = x.1 := fun x ↦ (hpre x).choose_spec
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    rw [← hf_eq x, ← hf_eq y, hxy]
  let rIdx : Fin r ↪ Fin m := ⟨f ∘ e, hf_inj.comp e.injective⟩
  refine ⟨rIdx, ?_⟩
  intro hdet0
  have hdetT : (M.submatrix rIdx id)ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hcomb : ∑ k : Fin r, u k • (e k).1 = 0 := by
    funext j
    have hj := congrFun hu j
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      rIdx, hf_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
  have hind_fin : LinearIndependent ℝ (fun k : Fin r ↦ (e k).1) :=
    hs_ind.comp e e.injective
  have hu_all : ∀ k : Fin r, u k = 0 := fun k ↦
    Fintype.linearIndependent_iff.mp hind_fin u hcomb k
  exact hu0 (funext hu_all)

/-- Helper converting `|det G| * v ≥ 1` and `|det G| ≤ 2^L` into `2^{-L} ≤ v`. -/
private theorem inv_two_pow_le_of_int_mul {L : ℕ} {d p : ℤ} {v : ℝ}
    (hv : 0 < v) (hdp : (d : ℝ) * v = (p : ℝ)) (hd0 : d ≠ 0)
    (hdL : d.natAbs ≤ 2 ^ L) :
    (2 : ℝ) ^ (-(L : ℤ)) ≤ v := by
  have hp0 : p ≠ 0 := by
    intro hp
    have hmul : (d : ℝ) * v = 0 := by simpa [hp] using hdp
    rcases mul_eq_zero.mp hmul with hdR | hv0
    · exact hd0 (by exact_mod_cast hdR)
    · exact hv.ne' hv0
  have hp_ge : (1 : ℝ) ≤ |(p : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |p| := Int.one_le_abs hp0
    exact_mod_cast h1
  have hd_pos : (0 : ℝ) < |(d : ℝ)| := abs_pos.mpr (by exact_mod_cast hd0)
  have hd_le : |(d : ℝ)| ≤ (2 : ℝ) ^ L := by
    have h1 : |(d : ℝ)| = (d.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [h1]
    exact_mod_cast hdL
  have habs_eq : |(d : ℝ)| * v = |(p : ℝ)| := by
    calc |(d : ℝ)| * v = |(d : ℝ)| * |v| := by rw [abs_of_pos hv]
      _ = |(d : ℝ) * v| := (abs_mul _ _).symm
      _ = |(p : ℝ)| := by rw [hdp]
  have hv_ge : ((2 : ℝ) ^ L)⁻¹ ≤ v := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    rw [inv_le_comm₀ h2pos hv]
    calc v⁻¹ = |(d : ℝ)| / |(p : ℝ)| := by
          rw [eq_div_iff (by linarith : |(p : ℝ)| ≠ 0), ← habs_eq]
          field_simp [hv.ne']
      _ ≤ |(d : ℝ)| / 1 := div_le_div_of_nonneg_left hd_pos.le (by norm_num) hp_ge
      _ = |(d : ℝ)| := div_one _
      _ ≤ (2 : ℝ) ^ L := hd_le
  simpa [_root_.zpow_neg, zpow_natCast] using hv_ge

/-- **Lemma 1, primal part** (`lemma: L bound`, `main.tex:497-499`):
for an integer LP `(A, b, c)` with bit-length `L` and a basic optimal solution `(x*, y*, s*)`,
every positive primal coordinate satisfies `x*_i ≥ 2^{-L}`. -/
theorem lemma_L_bound_primal {m n : ℕ} (lp : IntLP m n)
    {x : Fin n → ℝ} {y : Fin m → ℝ} {s : Fin n → ℝ}
    (hbasic : lp.toStandardLP.IsBasicOptimal x y s)
    {i : Fin n} (hxi : 0 < x i) :
    (2 : ℝ) ^ (-(lp.inputBitLength : ℤ)) ≤ x i := by
  classical
  rw [StandardLP.isBasicOptimal_iff, StandardLP.mem_optimalSet_iff,
    StandardLP.isPrimalBasic_iff, StandardLP.isDualBasic_iff] at hbasic
  obtain ⟨⟨hAx_eq, _, _, _, _⟩, hPbasic, _⟩ := hbasic
  set S : Finset (Fin n) := Finset.univ.filter (fun j ↦ x j ≠ 0)
  set r : ℕ := S.card
  let eC : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let cIdx : Fin r ↪ Fin n := ⟨fun k ↦ (eC k).1, Subtype.val_injective.comp eC.injective⟩
  set AR : Matrix (Fin m) (Fin n) ℝ := lp.toStandardLP.A
  let M : Matrix (Fin m) (Fin r) ℝ := AR.submatrix id cIdx
  have hMinj : Function.Injective M.mulVec := by
    intro u₁ u₂ h12
    have hsub : M *ᵥ (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
    let w : Fin n → ℝ := fun j ↦ if hj : j ∈ S then (u₁ - u₂) (eC.symm ⟨j, hj⟩) else 0
    have hw_supp : ∀ j, x j = 0 → w j = 0 := by
      intro j hj
      have hjS : j ∉ S := by simp [S, hj]
      simp [w, hjS]
    have hAw : AR *ᵥ w = 0 := by
      funext t
      have ht := congrFun hsub t
      rw [← ht]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.submatrix_apply, id_eq]
      calc ∑ j : Fin n, AR t j * w j
          = ∑ j ∈ S, AR t j * w j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
            simp [w, hjS]
        _ = ∑ j : S, AR t j.1 * w j.1 := (Finset.sum_coe_sort S _).symm
        _ = ∑ k : Fin r, AR t (eC k).1 * (u₁ - u₂) k := by
            refine Fintype.sum_equiv eC.symm _ _ fun j ↦ ?_
            simp [w, j.2]
    have hw0 : w = 0 := hPbasic w hw_supp hAw
    funext k
    have hk := congrFun hw0 (eC k).1
    have hmem : (eC k).1 ∈ S := (eC k).2
    simp only [w, hmem, ↓reduceDIte, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hk
    have hsub_eq : (⟨(eC k).1, hmem⟩ : S) = eC k := rfl
    rw [hsub_eq, Equiv.symm_apply_apply] at hk
    exact hk
  obtain ⟨rIdx, hdetR⟩ := exists_nonsingular_row_submatrix M hMinj
  set G : Matrix (Fin r) (Fin r) ℤ := lp.A.submatrix rIdx cIdx
  have hGmap : G.map (Int.cast : ℤ → ℝ) = M.submatrix rIdx id := by
    ext t k
    simp [G, M, AR, IntLP.toStandardLP_A]
  have hGdet0 : G.det ≠ 0 := by
    intro h0
    apply hdetR
    have hcast : ((G.det : ℤ) : ℝ) = (G.map (Int.cast : ℤ → ℝ)).det :=
      (Int.castRingHom ℝ).map_det G
    rw [← hGmap, ← hcast, h0, Int.cast_zero]
  have hGx : G.map (Int.cast : ℤ → ℝ) *ᵥ (fun k ↦ x (cIdx k)) =
      fun t ↦ (lp.b (rIdx t) : ℝ) := by
    funext t
    have hAx := congrFun hAx_eq (rIdx t)
    rw [← IntLP.toStandardLP_b, ← hAx]
    simp only [Matrix.mulVec, dotProduct, hGmap, M, Matrix.submatrix_apply, id_eq,
      IntLP.toStandardLP_A, AR]
    symm
    calc ∑ j : Fin n, (lp.A.map (Int.cast : ℤ → ℝ)) (rIdx t) j * x j
        = ∑ j ∈ S, (lp.A.map (Int.cast : ℤ → ℝ)) (rIdx t) j * x j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
          have hxj : x j = 0 := by simpa [S] using hjS
          simp [hxj]
      _ = ∑ j : S, (lp.A.map (Int.cast : ℤ → ℝ)) (rIdx t) j.1 * x j.1 :=
          (Finset.sum_coe_sort S _).symm
      _ = ∑ k : Fin r, (lp.A.map (Int.cast : ℤ → ℝ)) (rIdx t) (cIdx k) * x (cIdx k) := by
          refine Fintype.sum_equiv eC.symm _ _ fun j ↦ ?_
          simp [cIdx]
  have hcramer := intCast_cramer_eq_det_smul hGx
  have hiS : i ∈ S := by simp [S, hxi.ne']
  set k₀ : Fin r := eC.symm ⟨i, hiS⟩
  have hk₀ : cIdx k₀ = i := by simp [cIdx, k₀]
  have hdp : (G.det : ℝ) * x i = (G.cramer (fun t ↦ lp.b (rIdx t)) k₀ : ℝ) := by
    have hk := congrFun hcramer k₀
    simpa [Pi.smul_apply, smul_eq_mul, hk₀] using hk.symm
  exact inv_two_pow_le_of_int_mul hxi hdp hGdet0 (lp.submatrix_det_natAbs_le_two_pow rIdx cIdx)

/-- **Lemma 1, dual part** (`lemma: L bound`, `main.tex:497-499`):
for an integer LP `(A, b, c)` with bit-length `L` and a basic optimal solution `(x*, y*, s*)`,
every positive dual slack coordinate satisfies `s*_i ≥ 2^{-L}`. -/
theorem lemma_L_bound_dual {m n : ℕ} (lp : IntLP m n)
    {x : Fin n → ℝ} {y : Fin m → ℝ} {s : Fin n → ℝ}
    (hbasic : lp.toStandardLP.IsBasicOptimal x y s)
    {i : Fin n} (hsi : 0 < s i) :
    (2 : ℝ) ^ (-(lp.inputBitLength : ℤ)) ≤ s i := by
  classical
  rw [StandardLP.isBasicOptimal_iff, StandardLP.mem_optimalSet_iff,
    StandardLP.isPrimalBasic_iff, StandardLP.isDualBasic_iff] at hbasic
  obtain ⟨⟨_, hAys_eq, _, _, _⟩, _, hDbasic⟩ := hbasic
  set AR : Matrix (Fin m) (Fin n) ℝ := lp.toStandardLP.A
  let col : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (fun t ↦ AR t j)
  set Z : Finset (Fin n) := Finset.univ.filter (fun j ↦ s j = 0)
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    Submodule.span ℝ (Set.range (fun j : Z ↦ col j.1))
  have hcol_mem : col i ∈ W := by
    let p : EuclideanSpace ℝ (Fin m) := W.starProjection (col i)
    let v : EuclideanSpace ℝ (Fin m) := col i - p
    have hv_orth : v ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal (col i)
    have hAtv_zero : ∀ j : Fin n, s j = 0 → (ARᵀ *ᵥ v.ofLp) j = 0 := by
      intro j hj
      have hjZ : j ∈ Z := by simp [Z, hj]
      have hcolj : col j ∈ W := Submodule.subset_span ⟨⟨j, hjZ⟩, rfl⟩
      have hinner : @inner ℝ _ _ (col j) v = 0 := (Submodule.mem_orthogonal W v).mp hv_orth _ hcolj
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, col, mul_comm] using hinner
    have hAtv : ARᵀ *ᵥ v.ofLp = 0 := hDbasic v.ofLp hAtv_zero
    have hinner_i : @inner ℝ _ _ (col i) v = 0 := by
      have hi := congrFun hAtv i
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, col, mul_comm] using hi
    have hinner_p : @inner ℝ _ _ p v = 0 :=
      (Submodule.mem_orthogonal W v).mp hv_orth _ (Submodule.starProjection_apply_mem W (col i))
    have hvv : @inner ℝ _ _ v v = 0 := by
      calc @inner ℝ _ _ v v = @inner ℝ _ _ (col i - p) v := rfl
        _ = @inner ℝ _ _ (col i) v - @inner ℝ _ _ p v := inner_sub_left _ _ _
        _ = 0 := by rw [hinner_i, hinner_p, sub_zero]
    have hv0 : v = 0 := inner_self_eq_zero.mp hvv
    have hcol_eq : col i = p := sub_eq_zero.mp hv0
    rw [hcol_eq]
    exact Submodule.starProjection_apply_mem W (col i)
  obtain ⟨Bset, hB_sub, hB_span, hB_ind⟩ :=
    exists_linearIndependent ℝ (Set.range (fun j : Z ↦ col j.1))
  have hB_fin : Bset.Finite := (Set.finite_range _).subset hB_sub
  let _ : Fintype Bset := hB_fin.fintype
  set r : ℕ := Fintype.card Bset
  let eB : Fin r ≃ Bset := (Fintype.equivFinOfCardEq rfl).symm
  have hpre : ∀ u : Bset, ∃ j : Z, col j.1 = u.1 := fun u ↦ hB_sub u.2
  let f : Bset → Z := fun u ↦ (hpre u).choose
  have hf_eq : ∀ u : Bset, col (f u).1 = u.1 := fun u ↦ (hpre u).choose_spec
  have hf_inj : Function.Injective (fun u : Bset ↦ (f u).1) := by
    intro u₁ u₂ h12
    dsimp only at h12
    apply Subtype.ext
    rw [← hf_eq u₁, ← hf_eq u₂, h12]
  let cIdx : Fin r ↪ Fin n := ⟨fun k ↦ (f (eB k)).1, hf_inj.comp eB.injective⟩
  have hcIdx_zero : ∀ k : Fin r, s (cIdx k) = 0 := fun k ↦
    (Finset.mem_filter.mp (f (eB k)).2).2
  have hcol_mem' : col i ∈ Submodule.span ℝ (Set.range (fun k : Fin r ↦ col (cIdx k))) := by
    have hrange : Set.range (fun k : Fin r ↦ col (cIdx k)) = Bset := by
      ext u
      simp only [Set.mem_range, cIdx, Function.Embedding.coeFn_mk, hf_eq]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (eB k).2, fun hu ↦ ⟨eB.symm ⟨u, hu⟩, by simp⟩⟩
    rw [hrange, hB_span]
    exact hcol_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hcol_mem'
  obtain ⟨α, hα⟩ := hcol_mem'
  let M : Matrix (Fin m) (Fin r) ℝ := AR.submatrix id cIdx
  have hMinj : Function.Injective M.mulVec := by
    intro u₁ u₂ h12
    have hsub : M *ᵥ (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
    have hcomb : ∑ k : Fin r, (u₁ - u₂) k • (eB k).1 = 0 := by
      ext t
      have ht : (M *ᵥ (u₁ - u₂)) t = 0 := congrFun hsub t
      rw [WithLp.ofLp_zero, Pi.zero_apply, ← ht]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.submatrix_apply, id_eq, ← hf_eq, col,
        WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        cIdx, Function.Embedding.coeFn_mk]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hind_fin : LinearIndependent ℝ (fun k : Fin r ↦ (eB k).1) :=
      hB_ind.comp eB eB.injective
    funext k
    have hk := Fintype.linearIndependent_iff.mp hind_fin (u₁ - u₂) hcomb k
    exact sub_eq_zero.mp hk
  obtain ⟨rIdx, hdetR⟩ := exists_nonsingular_row_submatrix M hMinj
  set G : Matrix (Fin r) (Fin r) ℤ := lp.A.submatrix rIdx cIdx
  have hGmap : G.map (Int.cast : ℤ → ℝ) = M.submatrix rIdx id := by
    ext t k
    simp [G, M, AR, IntLP.toStandardLP_A]
  have hGdet0 : G.det ≠ 0 := by
    intro h0
    apply hdetR
    have hcast : ((G.det : ℤ) : ℝ) = (G.map (Int.cast : ℤ → ℝ)).det :=
      (Int.castRingHom ℝ).map_det G
    rw [← hGmap, ← hcast, h0, Int.cast_zero]
  have hGα : G.map (Int.cast : ℤ → ℝ) *ᵥ α = fun t ↦ (lp.A (rIdx t) i : ℝ) := by
    funext t
    have ht := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u.ofLp (rIdx t)) hα
    have hcol_i : (col i).ofLp (rIdx t) = (lp.A (rIdx t) i : ℝ) := by
      simp [col, AR, IntLP.toStandardLP_A]
    rw [← hcol_i, ← ht]
    simp only [Matrix.mulVec, dotProduct, hGmap, M, Matrix.submatrix_apply, id_eq, col,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      AR, IntLP.toStandardLP_A]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hcramer := intCast_cramer_eq_det_smul hGα
  have hAty_c : ∀ k : Fin r, (ARᵀ *ᵥ y) (cIdx k) = (lp.c (cIdx k) : ℝ) := fun k ↦ by
    have hk := congrFun hAys_eq (cIdx k)
    have hs0 := hcIdx_zero k
    simpa [AR, hs0] using hk
  have hAty_i : (ARᵀ *ᵥ y) i = ∑ k : Fin r, α k * (lp.c (cIdx k) : ℝ) := by
    have hdot : (ARᵀ *ᵥ y) i = ∑ t : Fin m, (col i).ofLp t * y t := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, col]
    rw [hdot, ← hα]
    have hexp : ∑ t : Fin m, (∑ k : Fin r, α k • col (cIdx k)).ofLp t * y t =
        ∑ t : Fin m, ∑ k : Fin r, α k * (AR t (cIdx k) * y t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, col, mul_assoc]
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hAty_c k]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  have hsi_eq : s i = (lp.c i : ℝ) - (ARᵀ *ᵥ y) i := by
    have hi := congrFun hAys_eq i
    simp only [Pi.add_apply, IntLP.toStandardLP_c] at hi
    linarith
  set rhsZ : Fin r → ℤ := fun t ↦ lp.A (rIdx t) i
  set numZ : ℤ := G.det * lp.c i - ∑ k : Fin r, G.cramer rhsZ k * lp.c (cIdx k)
  have hdp : (G.det : ℝ) * s i = (numZ : ℝ) := by
    rw [hsi_eq, hAty_i, mul_sub, Finset.mul_sum]
    simp only [numZ, Int.cast_sub, Int.cast_mul, Int.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrFun hcramer k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    rw [← mul_assoc, ← hk]
  exact inv_two_pow_le_of_int_mul hsi hdp hGdet0 (lp.submatrix_det_natAbs_le_two_pow rIdx cIdx)

/-- **Lemma 1** (`lemma: L bound`, `main.tex:497-499`, Khachiyan 1980):
Let `(x*, y*, s*) ∈ 𝒫𝒟*` be a basic optimal solution of an integer LP `(A, b, c)` with bit-length
`L`. If `x*_i > 0`, then `x*_i ≥ 2^{-L}`; if `s*_i > 0`, then `s*_i ≥ 2^{-L}`. -/
theorem lemma_L_bound {m n : ℕ} (lp : IntLP m n)
    {x : Fin n → ℝ} {y : Fin m → ℝ} {s : Fin n → ℝ}
    (hbasic : lp.toStandardLP.IsBasicOptimal x y s) (i : Fin n) :
    (0 < x i → (2 : ℝ) ^ (-(lp.inputBitLength : ℤ)) ≤ x i) ∧
    (0 < s i → (2 : ℝ) ^ (-(lp.inputBitLength : ℤ)) ≤ s i) :=
  ⟨fun hxi ↦ lemma_L_bound_primal lp hbasic hxi,
   fun hsi ↦ lemma_L_bound_dual lp hbasic hsi⟩

/-- Non-degenerate joint-hypothesis witness for Lemma 1 (`m = 1, n = 2`, integer LP
`min 1·x₀ + 3·x₁` s.t. `2·x₀ + 1·x₁ = 1, x ≥ 0`, basic optimal solution `x* = (1/2, 0)`,
`y* = (1/2)`, `s* = (0, 5/2)` with both a positive primal coordinate and a positive dual slack). -/
theorem lemma_L_bound_nonvacuity :
    ∃ (lp : IntLP 1 2) (x : Fin 2 → ℝ) (y : Fin 1 → ℝ) (s : Fin 2 → ℝ),
      lp.toStandardLP.IsBasicOptimal x y s ∧ 0 < x 0 ∧ 0 < s 1 := by
  let lp : IntLP 1 2 :=
    { A := Matrix.of fun _ j ↦ if j = 0 then (2 : ℤ) else 1
      b := fun _ ↦ 1
      c := fun j ↦ if j = 0 then 1 else 3 }
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then (1 / 2 : ℝ) else 0
  let y : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let s : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else (5 / 2 : ℝ)
  refine ⟨lp, x, y, s, ?_, by norm_num [x], by norm_num [s]⟩
  rw [StandardLP.isBasicOptimal_iff, StandardLP.mem_optimalSet_iff,
    StandardLP.isPrimalBasic_iff, StandardLP.isDualBasic_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · funext i; fin_cases i
    simp [lp, x, Matrix.mulVec, dotProduct]
  · funext j; fin_cases j
    · simp [lp, y, s, Matrix.mulVec, dotProduct]
    · simp [lp, y, s, Matrix.mulVec, dotProduct]; norm_num
  · simp [x, s, dotProduct, Fin.sum_univ_two]
  · intro j; fin_cases j <;> norm_num [x]
  · intro j; fin_cases j <;> norm_num [s]
  · intro w hw hAw
    have hw1 : w 1 = 0 := hw 1 (by simp [x])
    have h0 := congrFun hAw 0
    simp only [lp, IntLP.toStandardLP_A, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff,
      hw1, mul_zero, add_zero, Pi.zero_apply, Int.cast_ofNat] at h0
    funext j; fin_cases j
    · simp only [Fin.zero_eta, Pi.zero_apply]
      linarith
    · exact hw1
  · intro v hv
    have hv0 := hv 0 (by simp [s])
    simp only [lp, IntLP.toStandardLP_A, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, ↓reduceIte,
      Int.cast_ofNat] at hv0
    have hvz : v 0 = 0 := by linarith
    funext j; fin_cases j <;>
      simp [lp, Matrix.mulVec, dotProduct, hvz]

end Papers.arxiv_2512_04510
