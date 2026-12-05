module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petteri Kaski and Mateusz Michałek, "A
   Universal Sequence of Tensors for the Asymptotic Rank Conjecture", lipics-itcs-2025-64, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.64. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_64.UniversalSequences
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limited Universality of Matrix Multiplication and Tight Universal Sequences

This module formalizes Sections 3.4, 3.5, and 3.6 of the paper:
- Lemma 25, Lemma 26, and Corollary 27 (limited universality of matrix multiplication).
- Lemma 30 (support-localized `MM_Δ`), `corollary31_literal_false` (counterexample to the literal
  missing-exponent statement of Corollary 31), and `corollary31_repaired` (sharp repaired bound).
- Conjecture 1 (Strassen's asymptotic rank conjecture), Definition 33, and Theorem 5 / Theorem 34
  (universal sequence of tight zero-one-valued tensors).
-/

public section

namespace Papers.lipics_itcs_2025_64

open Cslib Cslib.Tensor Filter Finset Matrix
open scoped Topology

/-! ### Sections 3.4 & 3.5: Limited Universality of Matrix Multiplication and Corollary 31 -/

section MatrixMultiplicationUniversality

variable {F : Type*} [Field F]

/-- Support-localized restriction `MM_Δ` of `MM_{d^2}` from Section 3.5:
entries `((i₁, i₂), (j₁, j₂)), ((j₁, j₂), (k₁, k₂)), ((i₁, i₂), (k₁, k₂))` with
`(j₁, i₁) ∈ Δ_{2,3}`, `(j₂, k₁) ∈ Δ_{1,3}`, `(i₂, k₂) ∈ Δ_{1,2}`. -/
def mmDelta (F : Type*) [Zero F] [One F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) :
    Tensor F ((Fin d × Fin d) × (Fin d × Fin d))
      ((Fin d × Fin d) × (Fin d × Fin d))
      ((Fin d × Fin d) × (Fin d × Fin d)) :=
  fun a b c =>
    if a.1 = c.1 ∧ a.2 = b.1 ∧ b.2 = c.2 ∧
      (∃ u, (u, a.2.1, a.1.1) ∈ Δ) ∧
      (∃ v, (a.2.2, v, b.2.1) ∈ Δ) ∧
      (∃ w, (a.1.2, b.2.2, w) ∈ Δ)
    then 1 else 0

/-- **Lemma 30 (Limited universality of support-localized matrix multiplication):**
`MM_Δ` restricts (and hence degenerates) to `T ^ ⊠ 3` for every `T` with support in `Δ`. -/
theorem lemma30_isRestriction_tpow_three_mmDelta {d : ℕ}
    {Δ : Finset (Fin d × Fin d × Fin d)}
    {T : Tensor F (Fin d) (Fin d) (Fin d)} (hT : HasSupportIn Δ T) :
    Tensor.IsRestriction (Tensor.tpow 3 T) (mmDelta F Δ) := by
  let α : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) (Fin 3 → Fin d) F :=
    Matrix.of fun a I => if a.2.2 = I 1 ∧ a.1.2 = I 2 then T (I 0) a.2.1 a.1.1 else 0
  let β : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) (Fin 3 → Fin d) F :=
    Matrix.of fun b J => if b.1.1 = J 0 ∧ b.2.2 = J 2 then T b.1.2 (J 1) b.2.1 else 0
  let γ : Matrix (Fin 3 → Fin d) ((Fin d × Fin d) × (Fin d × Fin d)) F :=
    Matrix.of fun K c => if c.1.1 = K 0 ∧ c.2.1 = K 1 then T c.1.2 c.2.2 (K 2) else 0
  refine ⟨α, β, γ, ?_⟩
  funext I J K
  simp only [Tensor.restrict, α, β, γ, mmDelta, Matrix.of_apply, Tensor.tpow_apply]
  let a₀ : (Fin d × Fin d) × (Fin d × Fin d) := ((K 0, I 2), (J 0, I 1))
  let b₀ : (Fin d × Fin d) × (Fin d × Fin d) := ((J 0, I 1), (K 1, J 2))
  let c₀ : (Fin d × Fin d) × (Fin d × Fin d) := ((K 0, I 2), (K 1, J 2))
  rw [Fintype.sum_eq_single a₀]
  · rw [Fintype.sum_eq_single b₀]
    · rw [Fintype.sum_eq_single c₀]
      · simp only [a₀, b₀, c₀, and_self, ↓reduceIte, true_and, Fin.prod_univ_three]
        by_cases hmem : (∃ u, (u, J 0, K 0) ∈ Δ) ∧ (∃ v, (I 1, v, K 1) ∈ Δ) ∧
            (∃ w, (I 2, J 2, w) ∈ Δ)
        · rw [ite_eq_left hmem, mul_one]
        · rw [ite_eq_right hmem, mul_zero]
          by_cases h1 : (I 0, J 0, K 0) ∈ Δ
          · by_cases h2 : (I 1, J 1, K 1) ∈ Δ
            · by_cases h3 : (I 2, J 2, K 2) ∈ Δ
              · exact absurd ⟨⟨I 0, h1⟩, ⟨J 1, h2⟩, ⟨K 2, h3⟩⟩ hmem
              · simp [hasSupportIn_iff.mp hT _ _ _ h3]
            · simp [hasSupportIn_iff.mp hT _ _ _ h2]
          · simp [hasSupportIn_iff.mp hT _ _ _ h1]
      · intro c hc
        by_cases h1 : a₀.1 = c.1 ∧ a₀.2 = b₀.1 ∧ b₀.2 = c.2
        · exfalso; exact hc (Prod.ext h1.1.symm h1.2.2.symm)
        · have hfalse : ¬(a₀.1 = c.1 ∧ a₀.2 = b₀.1 ∧ b₀.2 = c.2 ∧
            (∃ u, (u, a₀.2.1, a₀.1.1) ∈ Δ) ∧ (∃ v, (a₀.2.2, v, b₀.2.1) ∈ Δ) ∧
            (∃ w, (a₀.1.2, b₀.2.2, w) ∈ Δ)) := fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
          simp [hfalse]
    · intro b hb
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hcond : a₀.1 = c.1 ∧ a₀.2 = b.1 ∧ b.2 = c.2 ∧
          (b.1.1 = J 0 ∧ b.2.2 = J 2) ∧ (c.1.1 = K 0 ∧ c.2.1 = K 1)
      · exfalso
        have hb1 : b.1 = b₀.1 := hcond.2.1.symm
        have hb2 : b.2 = b₀.2 := Prod.ext (hcond.2.2.1 ▸ hcond.2.2.2.2.2) hcond.2.2.2.1.2
        exact hb (Prod.ext hb1 hb2)
      · split_ifs <;> simp_all [a₀, b₀]
  · intro a ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hcond : (a.2.2 = I 1 ∧ a.1.2 = I 2) ∧ (b.1.1 = J 0 ∧ b.2.2 = J 2) ∧
        (c.1.1 = K 0 ∧ c.2.1 = K 1) ∧ a.1 = c.1 ∧ a.2 = b.1
    · exfalso
      have ha1 : a.1 = a₀.1 := Prod.ext (hcond.2.2.2.1 ▸ hcond.2.2.1.1) hcond.1.2
      have ha2 : a.2 = a₀.2 := Prod.ext (hcond.2.2.2.2 ▸ hcond.2.1.1) hcond.1.1
      exact ha (Prod.ext ha1 ha2)
    · split_ifs <;> simp_all [a₀]

/-- **Lemma 25 (part 1):** `MM_{d^2}` restricts to `T ^ ⊠ 3` for every `T ∈ F^{d × d × d}`. -/
theorem lemma25_isRestriction_tpow_three_mm_sq {d : ℕ} (T : Tensor F (Fin d) (Fin d) (Fin d)) :
    Tensor.IsRestriction (Tensor.tpow 3 T)
      (Tensor.mm (d ^ 2) (d ^ 2) (d ^ 2) : Tensor F _ _ _) := by
  have h1 := lemma30_isRestriction_tpow_three_mmDelta (Δ := Finset.univ) (hasSupportIn_univ T)
  have hre : mmDelta F (Finset.univ : Finset (Fin d × Fin d × Fin d)) =
      let e1 : Fin (d ^ 2) ≃ Fin d × Fin d := (finCongr (sq d)).trans finProdFinEquiv.symm
      let e : Fin (d ^ 2) × Fin (d ^ 2) ≃ (Fin d × Fin d) × (Fin d × Fin d) := e1.prodCongr e1
      Tensor.reindex e e e (Tensor.mm (d ^ 2) (d ^ 2) (d ^ 2) : Tensor F _ _ _) := by
    by_cases hd : d = 0
    · subst hd
      funext a; exact Fin.elim0 a.1.1
    · have hne : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      funext a b c
      simp only [mmDelta, Tensor.reindex_apply, Tensor.mm_apply, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply, Finset.mem_univ, exists_const, and_true, Prod.map,
        Equiv.apply_eq_iff_eq]
  rw [hre] at h1
  exact h1.trans (Tensor.isRestriction_reindex _ _ _ _)

/-- **Lemma 26:** `MM_{d^{2k}}` restricts to `T ^ ⊠ (3k)` for every `T ∈ F^{d × d × d}`. -/
theorem lemma26_isRestriction_tpow_three_mul_mm {d : ℕ} (k : ℕ)
    (T : Tensor F (Fin d) (Fin d) (Fin d)) :
    Tensor.IsRestriction (Tensor.tpow (3 * k) T)
      (Tensor.mm (d ^ (2 * k)) (d ^ (2 * k)) (d ^ (2 * k)) : Tensor F _ _ _) := by
  let Tk : Tensor F (Fin (d ^ k)) (Fin (d ^ k)) (Fin (d ^ k)) :=
    Tensor.reindex finFunctionFinEquiv finFunctionFinEquiv finFunctionFinEquiv (Tensor.tpow k T)
  have h1 := lemma25_isRestriction_tpow_three_mm_sq Tk
  have hpow_eq : (d ^ k) ^ 2 = d ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have h2 : Tensor.IsRestriction (Tensor.tpow 3 Tk)
      (Tensor.mm (d ^ (2 * k)) (d ^ (2 * k)) (d ^ (2 * k)) : Tensor F _ _ _) :=
    h1.trans (Tensor.isRestriction_mm_of_eq hpow_eq hpow_eq hpow_eq)
  have h3 : Tensor.IsRestriction (Tensor.tpow (3 * k) T) (Tensor.tpow 3 Tk) := by
    rw [tpow_reindex_eq_reindex, tpow_tpow_eq_reindex]
    let e : (Fin (3 * k) → Fin d) ≃ (Fin 3 → Fin (d ^ k)) :=
      ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin d))).trans
        (Equiv.curry _ _ _)).trans (Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv)
    have hre : Tensor.reindex (Equiv.arrowCongr (Equiv.refl (Fin 3)) finFunctionFinEquiv)
        (Equiv.arrowCongr (Equiv.refl (Fin 3)) finFunctionFinEquiv)
        (Equiv.arrowCongr (Equiv.refl (Fin 3)) finFunctionFinEquiv)
        (Tensor.reindex
          ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin d))).trans
            (Equiv.curry _ _ _))
          ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin d))).trans
            (Equiv.curry _ _ _))
          ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin d))).trans
            (Equiv.curry _ _ _))
          (Tensor.tpow (3 * k) T)) = Tensor.reindex e e e (Tensor.tpow (3 * k) T) :=
      Tensor.reindex_reindex _ _ _ _ _ _ _
    rw [hre]
    have h := Tensor.isRestriction_reindex e.symm e.symm e.symm
      (Tensor.reindex e e e (Tensor.tpow (3 * k) T))
    rwa [Tensor.reindex_symm_reindex] at h
  exact h3.trans h2

/-- **Lemma 25 (part 2):** Every tensor `T ∈ F^{d × d × d}` satisfies `σ(T) ≤ 2 ω / 3`. -/
theorem lemma25_tensorExponent_le_two_thirds_omega {d : ℕ} (hd : 1 ≤ d)
    (T : Tensor F (Fin d) (Fin d) (Fin d)) :
    tensorExponent T ≤ 2 * omega F / 3 := by
  by_cases hT : T = 0
  · subst hT
    rw [tensorExponent_zero hd]
    linarith [two_le_omega F]
  by_cases hd2 : 2 ≤ d
  · rw [tensorExponent_eq_logb hd2 hT]
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨C, hC1, hC⟩ := exists_const_tensorRank_mm_le F (ε := 3 * ε / 2) (by positivity)
    have h3k : Tendsto (fun k : ℕ => 3 * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have hRT : asympRank T ≤ (d : ℝ) ^ (2 * omega F / 3 + ε) := by
      have hlim : Tendsto (fun k : ℕ => C ^ ((3 * k : ℕ) : ℝ)⁻¹ *
          (d : ℝ) ^ (2 * omega F / 3 + ε)) atTop (𝓝 (1 * (d : ℝ) ^ (2 * omega F / 3 + ε))) := by
        have hCpos : 0 < C := by linarith
        have h1 : Tendsto (fun k : ℕ => C ^ ((3 * k : ℕ) : ℝ)⁻¹) atTop (𝓝 (C ^ (0 : ℝ))) :=
          (Real.continuousAt_const_rpow hCpos.ne').tendsto.comp
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h3k))
        rw [Real.rpow_zero] at h1
        exact h1.mul_const _
      rw [one_mul] at hlim
      refine le_of_tendsto_of_tendsto ((tendsto_asympRank T).comp h3k) hlim ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hres := lemma26_isRestriction_tpow_three_mul_mm k T
      have hrk : (tensorRank (Tensor.tpow (3 * k) T) : ℝ) ≤
          C * ((d ^ (2 * k) : ℕ) : ℝ) ^ (omega F + 3 * ε / 2) :=
        (Nat.cast_le.mpr (tensorRank_le_of_isRestriction hres)).trans
          (hC (d ^ (2 * k)) (Nat.one_le_pow _ _ hd))
      have hk0 : ((3 * k : ℕ) : ℝ) ≠ 0 := by positivity
      calc (tensorRank (Tensor.tpow (3 * k) T) : ℝ) ^ ((3 * k : ℕ) : ℝ)⁻¹
          ≤ (C * ((d ^ (2 * k) : ℕ) : ℝ) ^ (omega F + 3 * ε / 2)) ^ ((3 * k : ℕ) : ℝ)⁻¹ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hrk (by positivity)
        _ = C ^ ((3 * k : ℕ) : ℝ)⁻¹ * (d : ℝ) ^ (2 * omega F / 3 + ε) := by
            rw [Real.mul_rpow (by linarith) (by positivity), Nat.cast_pow,
              ← Real.rpow_natCast (d : ℝ), ← Real.rpow_mul (Nat.cast_nonneg d),
              ← Real.rpow_mul (Nat.cast_nonneg d)]
            congr 2
            push_cast
            field_simp [hk0]
    calc Real.logb (d : ℝ) (asympRank T)
        ≤ Real.logb (d : ℝ) ((d : ℝ) ^ (2 * omega F / 3 + ε)) :=
          Real.logb_le_logb_of_le hd1 (by linarith [one_le_asympRank_of_ne_zero hT]) hRT
      _ = 2 * omega F / 3 + ε := Real.logb_rpow (by linarith) hd1.ne'
  · have hd1 : d = 1 := by omega
    subst hd1
    rw [tensorExponent_one]
    linarith [two_le_omega F]

/-- **Corollary 27 (Upper bound on rank via matrix multiplication):**
Whenever `|F| > 3k` and `d ≥ 1`, every `g ∈ C_{3k}^{[d]^3}` satisfies
`R(T^{(g)}) ≤ R(MM_{d^{2k}}) * (d^3 - 1 + 3k).choose (d^3 - 1)`. -/
theorem corollary27_tensorRank_compTensor_le_mm {d k : ℕ} (hd : 1 ≤ d)
    (hcard : ((3 * k : ℕ) : ENat) < ENat.card F)
    (g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (3 * k)) :
    tensorRank (compTensor F (3 * k) g.1) ≤
      tensorRank (Tensor.mm (d ^ (2 * k)) (d ^ (2 * k)) (d ^ (2 * k)) : Tensor F _ _ _) *
        (d ^ 3 - 1 + 3 * k).choose (d ^ 3 - 1) := by
  obtain ⟨S, _, hspan⟩ := exists_compTensor_eq_sum_tpow (F := F)
    (Finset.univ : Finset (Fin d × Fin d × Fin d)) hcard
  obtain ⟨lam, hlam⟩ := hspan g
  rw [hlam]
  exact calc tensorRank (∑ f, lam f • Tensor.tpow (3 * k) (S f))
      ≤ ∑ f, tensorRank (lam f • Tensor.tpow (3 * k) (S f)) := tensorRank_sum_le _ _
    _ ≤ ∑ f, tensorRank (Tensor.tpow (3 * k) (S f)) :=
        Finset.sum_le_sum fun f _ => tensorRank_smul_le _ _
    _ ≤ ∑ _f : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (3 * k),
          tensorRank (Tensor.mm (d ^ (2 * k)) (d ^ (2 * k)) (d ^ (2 * k)) : Tensor F _ _ _) :=
        Finset.sum_le_sum fun f _ =>
          tensorRank_le_of_isRestriction (lemma26_isRestriction_tpow_three_mul_mm k (S f))
    _ = Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (3 * k)) *
          tensorRank (Tensor.mm (d ^ (2 * k)) (d ^ (2 * k)) (d ^ (2 * k)) : Tensor F _ _ _) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = tensorRank (Tensor.mm (d ^ (2 * k)) (d ^ (2 * k)) (d ^ (2 * k)) : Tensor F _ _ _) *
          (d ^ 3 - 1 + 3 * k).choose (d ^ 3 - 1) := by
        rw [card_comp_univ hd (3 * k), mul_comm]

/-- **Corollary 31 (Sharp repaired form):** Whenever `|F| > 3k` and `Δ` is nonempty, every
`g ∈ C_{3k}^Δ` satisfies `R(T^{(g)}) ≤ R(MM_Δ ^ ⊠ k) * (|Δ| - 1 + 3k).choose (|Δ| - 1)`
(and hence `≤ R(MM_Δ) ^ k * (|Δ| - 1 + 3k).choose (|Δ| - 1)`). -/
theorem corollary31_repaired {d k : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)} (hΔ : Δ.Nonempty)
    (hcard : ((3 * k : ℕ) : ENat) < ENat.card F) (g : Comp Δ (3 * k)) :
    tensorRank (compTensor F (3 * k) g.1) ≤
      tensorRank (Tensor.tpow k (mmDelta F Δ)) * (Δ.card - 1 + 3 * k).choose (Δ.card - 1) ∧
    tensorRank (compTensor F (3 * k) g.1) ≤
      tensorRank (mmDelta F Δ) ^ k * (Δ.card - 1 + 3 * k).choose (Δ.card - 1) := by
  have h1 : tensorRank (compTensor F (3 * k) g.1) ≤
      tensorRank (Tensor.tpow k (mmDelta F Δ)) * (Δ.card - 1 + 3 * k).choose (Δ.card - 1) := by
    obtain ⟨S, hS_supp, hspan⟩ := exists_compTensor_eq_sum_tpow (F := F) Δ hcard
    obtain ⟨lam, hlam⟩ := hspan g
    rw [hlam]
    calc tensorRank (∑ f, lam f • Tensor.tpow (3 * k) (S f))
        ≤ ∑ f, tensorRank (lam f • Tensor.tpow (3 * k) (S f)) := tensorRank_sum_le _ _
      _ ≤ ∑ f, tensorRank (Tensor.tpow (3 * k) (S f)) :=
          Finset.sum_le_sum fun f _ => tensorRank_smul_le _ _
      _ ≤ ∑ _f : Comp Δ (3 * k), tensorRank (Tensor.tpow k (mmDelta F Δ)) := by
          refine Finset.sum_le_sum fun f _ => ?_
          have hmul_comm : 3 * k = k * 3 := Nat.mul_comm 3 k
          have hre1 : Tensor.IsRestriction (Tensor.tpow (3 * k) (S f))
              (Tensor.tpow k (Tensor.tpow 3 (S f))) := by
            rw [hmul_comm, tpow_tpow_eq_reindex]
            let e : (Fin (k * 3) → Fin d) ≃ (Fin k → Fin 3 → Fin d) :=
              (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin d))).trans
                (Equiv.curry _ _ _)
            have h := Tensor.isRestriction_reindex e.symm e.symm e.symm
              (Tensor.reindex e e e (Tensor.tpow (k * 3) (S f)))
            rwa [Tensor.reindex_symm_reindex] at h
          have hres2 : Tensor.IsRestriction (Tensor.tpow k (Tensor.tpow 3 (S f)))
              (Tensor.tpow k (mmDelta F Δ)) :=
            Tensor.IsRestriction.tprodPi fun _ =>
              lemma30_isRestriction_tpow_three_mmDelta (hS_supp f)
          exact tensorRank_le_of_isRestriction (hre1.trans hres2)
      _ = tensorRank (Tensor.tpow k (mmDelta F Δ)) * (Δ.card - 1 + 3 * k).choose (Δ.card - 1) := by
          rw [Finset.sum_const, Finset.card_univ, card_comp_eq_choose hΔ (3 * k),
            smul_eq_mul, mul_comm]
  exact ⟨h1, h1.trans (Nat.mul_le_mul_right _ (tensorRank_tpow_le k (mmDelta F Δ)))⟩

end MatrixMultiplicationUniversality

/-- **Counterexample to the literal statement of Corollary 31 (missing exponent `k`):**
For `d = 2`, `Δ = {(0, 0, 0), (1, 1, 1)}`, `k = 3` (`3k = 9`), and `g(0, 0, 0) = 4`,
`g(1, 1, 1) = 5`, over ANY field `F` (including `ℂ`), we have `R(MM_Δ) ≤ 8` and
`(|Δ| - 1 + 9).choose (|Δ| - 1) = 10`, so `R(MM_Δ) * 10 ≤ 80 < 126 = R(T^{(g)})`. -/
theorem corollary31_literal_false (F : Type*) [Field F] :
    ∃ (Δ : Finset (Fin 2 × Fin 2 × Fin 2)) (k : ℕ) (g : Comp Δ (3 * k)),
      Δ.Nonempty ∧
      tensorRank (mmDelta F Δ) * (Δ.card - 1 + 3 * k).choose (Δ.card - 1) <
        tensorRank (compTensor F (3 * k) g.1) := by
  let Δ : Finset (Fin 2 × Fin 2 × Fin 2) := {((0, 0, 0) : Fin 2 × Fin 2 × Fin 2), (1, 1, 1)}
  let gFun : Fin 2 × Fin 2 × Fin 2 → ℕ :=
    fun x => if x = (0, 0, 0) then 4 else if x = (1, 1, 1) then 5 else 0
  have hΔ_card : Δ.card = 2 := by decide
  have hg_supp : ∀ x, x ∉ Δ → gFun x = 0 := by decide
  have hg_sum : ∑ x : Fin 2 × Fin 2 × Fin 2, gFun x = 3 * 3 := by decide
  let g : Comp Δ (3 * 3) := ⟨gFun, ⟨hg_supp, hg_sum⟩⟩
  refine ⟨Δ, 3, g, ⟨(0, 0, 0), by simp [Δ]⟩, ?_⟩
  -- Step 1: `tensorRank (mmDelta F Δ) ≤ 8` (its support has cardinality 8)
  have hmm_le : tensorRank (mmDelta F Δ) ≤ 8 := by
    let e : (Fin 2 × Fin 2 × Fin 2) ≃ Fin 8 :=
      (Equiv.prodAssoc _ _ _).symm.trans
        ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin 2))).trans finProdFinEquiv)
    refine tensorRank_le_of_rank
      ⟨Matrix.of fun t a => if a = (((e.symm t).1, (e.symm t).2.2), ((e.symm t).1, (e.symm t).2.1))
          then 1 else 0,
       Matrix.of fun t b => if b =
         (((e.symm t).1, (e.symm t).2.1), ((e.symm t).2.1, (e.symm t).2.2))
          then 1 else 0,
       Matrix.of fun c t => if c =
         (((e.symm t).1, (e.symm t).2.2), ((e.symm t).2.1, (e.symm t).2.2))
          then 1 else 0, ?_⟩
    funext ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ ⟨⟨j₁', j₂'⟩, ⟨k₁, k₂⟩⟩ ⟨⟨i₁', i₂'⟩, ⟨k₁', k₂'⟩⟩
    rw [Tensor.restrict_unit]
    refine (Fintype.sum_equiv e.symm _ (fun w : Fin 2 × Fin 2 × Fin 2 =>
      (if ((i₁, i₂), (j₁, j₂)) = ((w.1, w.2.2), (w.1, w.2.1)) then (1 : F) else 0) *
      (if ((j₁', j₂'), (k₁, k₂)) = ((w.1, w.2.1), (w.2.1, w.2.2)) then 1 else 0) *
      (if ((i₁', i₂'), (k₁', k₂')) = ((w.1, w.2.2), (w.2.1, w.2.2)) then 1 else 0))
      (fun _ => rfl)).trans ?_
    have hcond : ∀ a b : Fin 2,
        (∃ u, (u, a, b) ∈ Δ) ↔ a = b := by decide
    have hcond2 : ∀ a b : Fin 2,
        (∃ v, (a, v, b) ∈ Δ) ↔ a = b := by decide
    have hcond3 : ∀ a b : Fin 2,
        (∃ w, (a, b, w) ∈ Δ) ↔ a = b := by decide
    simp only [mmDelta, hcond, hcond2, hcond3, Prod.mk.injEq]
    by_cases h : ((i₁ = i₁' ∧ i₂ = i₂') ∧ (j₁ = j₁' ∧ j₂ = j₂') ∧ (k₁ = k₁' ∧ k₂ = k₂') ∧
        j₁ = i₁ ∧ j₂ = k₁ ∧ i₂ = k₂)
    · obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
      rw [ite_eq_left (by simp)]
      rw [Fintype.sum_eq_single (j₁, j₂, i₂)]
      · simp
      · intro w hw
        have hne : ¬((j₁ = w.1 ∧ i₂ = w.2.2) ∧ j₁ = w.1 ∧ j₂ = w.2.1) := by
          rintro ⟨⟨h1, h3⟩, _, h2⟩
          exact hw (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))
        simp [hne]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases h1 : ((i₁ = w.1 ∧ i₂ = w.2.2) ∧ j₁ = w.1 ∧ j₂ = w.2.1)
      · by_cases h2 : ((j₁' = w.1 ∧ j₂' = w.2.1) ∧ k₁ = w.2.1 ∧ k₂ = w.2.2)
        · by_cases h3 : ((i₁' = w.1 ∧ i₂' = w.2.2) ∧ k₁' = w.2.1 ∧ k₂' = w.2.2)
          · exfalso
            obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h1
            obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h2
            obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h3
            exact h (by simp)
          · simp [h3]
        · simp [h2]
      · simp [h1]
  -- Step 2: `compTensor F (3 * 3) g.1` has `unit 126` as a restriction, so `126 ≤ R(T^{(g)})`
  have h126_le : 126 ≤ tensorRank (compTensor F (3 * 3) g.1) := by
    let S : Finset (Fin 9 → Fin 2) :=
      Finset.univ.filter fun I => (Finset.univ.filter fun ℓ : Fin 9 => I ℓ = 0).card = 4
    have hS_card : S.card = 126 := by
      have hbin : S.card = Nat.choose 9 4 := by
        let e : S ≃ {s : Finset (Fin 9) // s.card = 4} :=
          { toFun := fun ⟨I, hI⟩ =>
              ⟨Finset.univ.filter fun ℓ => I ℓ = 0, (Finset.mem_filter.mp hI).2⟩
            invFun := fun ⟨s, hs⟩ =>
              ⟨fun ℓ => if ℓ ∈ s then 0 else 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have heq : (Finset.univ.filter fun ℓ : Fin 9 =>
                    (if ℓ ∈ s then (0 : Fin 2) else 1) = 0) = s := by
                  ext ℓ; simp [Fin.zero_ne_one.symm]
                rw [heq]; exact hs⟩⟩
            left_inv := fun ⟨I, _⟩ => Subtype.ext (funext fun ℓ => by
              have h2 : I ℓ = 0 ∨ I ℓ = 1 := by omega
              rcases h2 with h0 | h1
              · simp [h0]
              · simp [h1])
            right_inv := fun ⟨s, _⟩ => Subtype.ext (by ext ℓ; simp [Fin.zero_ne_one.symm]) }
        rw [← Fintype.card_coe S, Fintype.card_congr e]
        simp
      rw [hbin]
      decide
    let eS : Fin 126 ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    have hres : Tensor.IsRestriction (Tensor.unit 126 : Tensor F _ _ _) (compTensor F (3 * 3) g.1)
      := by
      refine ⟨Tensor.incl (fun i => (eS i).1), Tensor.incl (fun i => (eS i).1),
        (Tensor.incl (fun i => (eS i).1))ᵀ, ?_⟩
      funext a b c
      rw [Tensor.restrict_incl]
      simp only [compTensor_apply, Tensor.unit_apply]
      have hinj : Function.Injective (fun i : Fin 126 => (eS i).1) :=
        Subtype.val_injective.comp eS.injective
      by_cases habc : a = b ∧ b = c
      · obtain ⟨rfl, rfl⟩ := habc
        rw [ite_eq_left (⟨rfl, rfl⟩ : a = a ∧ a = a)]
        refine ite_eq_left ?_
        have haS : (Finset.univ.filter fun ℓ : Fin 9 => (eS a).1 ℓ = 0).card = 4 :=
          (Finset.mem_filter.mp (eS a).2).2
        funext ⟨u, v, w⟩
        rw [tripleCount_apply]
        simp only [g, gFun]
        fin_cases u <;> fin_cases v <;> fin_cases w
        · -- (0, 0, 0)
          simpa [Prod.mk.injEq] using haS
        · -- (0, 0, 1)
          simp only [Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, Fin.reduceEq, and_false, and_true,
            ite_false]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ℓ _ ⟨h1, _, h3⟩; exact Fin.zero_ne_one (h1.symm.trans h3)
        · simp only [Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, Fin.reduceEq, and_false, false_and,
            ite_false]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ℓ _ ⟨h1, h2, _⟩; exact Fin.zero_ne_one (h1.symm.trans h2)
        · simp only [Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, Fin.reduceEq, and_false, false_and,
            ite_false]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ℓ _ ⟨h1, h2, _⟩; exact Fin.zero_ne_one (h1.symm.trans h2)
        · simp only [Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, Fin.reduceEq, and_false, false_and,
            ite_false]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ℓ _ ⟨h1, h2, _⟩; exact Fin.zero_ne_one (h2.symm.trans h1)
        · simp only [Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, Fin.reduceEq, and_false, false_and,
            ite_false]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ℓ _ ⟨h1, h2, _⟩; exact Fin.zero_ne_one (h2.symm.trans h1)
        · simp only [Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, Fin.reduceEq, and_false, false_and,
            ite_false]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ℓ _ ⟨h1, _, h3⟩; exact Fin.zero_ne_one (h3.symm.trans h1)
        · -- (1, 1, 1)
          have h1eq : (Finset.univ.filter fun ℓ : Fin 9 =>
              ((eS a).1 ℓ, (eS a).1 ℓ, (eS a).1 ℓ) = (1, 1, 1)) =
              Finset.univ.filter fun ℓ : Fin 9 => (eS a).1 ℓ ≠ 0 := by
            ext ℓ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, and_self]
            have h2 : (eS a).1 ℓ = 0 ∨ (eS a).1 ℓ = 1 := by omega
            rcases h2 with h0 | h1
            · simp [h0]
            · simp [h1]
          have hcomp : (Finset.univ.filter fun ℓ : Fin 9 => (eS a).1 ℓ = 0).card +
              (Finset.univ.filter fun ℓ : Fin 9 => (eS a).1 ℓ ≠ 0).card = 9 := by
            simpa using Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin 9))) (p := fun ℓ => (eS a).1 ℓ = 0)
          change (Finset.univ.filter fun ℓ : Fin 9 =>
              ((eS a).1 ℓ, (eS a).1 ℓ, (eS a).1 ℓ) = (1, 1, 1)).card = 5
          rw [h1eq]
          omega
      · rw [ite_eq_right habc]
        refine ite_eq_right ?_
        intro heq
        apply habc
        have hdiag : ∀ ℓ : Fin 9, (eS a).1 ℓ = (eS b).1 ℓ ∧ (eS b).1 ℓ = (eS c).1 ℓ := by
          intro ℓ
          have hpos : 0 < tripleCount (eS a).1 (eS b).1 (eS c).1
              ((eS a).1 ℓ, (eS b).1 ℓ, (eS c).1 ℓ) := by
            rw [tripleCount_apply]
            exact Finset.card_pos.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          rw [heq] at hpos
          have hmem : ((eS a).1 ℓ, (eS b).1 ℓ, (eS c).1 ℓ) ∈ Δ := by
            by_contra hnot
            rw [g.2.1 _ hnot] at hpos
            omega
          simp only [Δ, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]
        exact ⟨hinj (funext fun ℓ => (hdiag ℓ).1), hinj (funext fun ℓ => (hdiag ℓ).2)⟩
    have hlb := tensorRank_le_of_isRestriction hres
    rwa [tensorRank_unit] at hlb
  -- Compare `8 * 10 = 80 < 126`
  have hch : (Δ.card - 1 + 3 * 3).choose (Δ.card - 1) = 10 := by rw [hΔ_card]; decide
  rw [hch]
  omega

/-! ### Section 3.6: Tight Tensors, Definition 33, and Theorem 5 / Theorem 34 -/

section TightTensors

variable {F : Type*} [Field F]

/-- A subset `Δ ⊆ [d]^3` is **tight** if there exist injective functions `α, β, γ : Fin d → ℤ`
such that `α i + β j + γ k = 0` for all `(i, j, k) ∈ Δ`. -/
def IsTightSet {d : ℕ} (Δ : Finset (Fin d × Fin d × Fin d)) : Prop :=
  ∃ α β γ : Fin d → ℤ, Function.Injective α ∧ Function.Injective β ∧ Function.Injective γ ∧
    ∀ p ∈ Δ, α p.1 + β p.2.1 + γ p.2.2 = 0

/-- A tensor `T ∈ F^{d × d × d}` is **tight** if it admits a coordinate representation (an
invertible change of basis on the three legs) whose support is contained in a tight set. -/
def IsTightTensor {d : ℕ} (T : Tensor F (Fin d) (Fin d) (Fin d)) : Prop :=
  ∃ (A B C : Matrix.GeneralLinearGroup (Fin d) F) (Δ : Finset (Fin d × Fin d × Fin d)),
    IsTightSet Δ ∧ HasSupportIn Δ (Tensor.restrict A.1 B.1 C.1 T)

/-- Every tensor supported in a tight set is tight. -/
theorem isTightTensor_of_hasSupportIn {d : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)}
    (hΔ : IsTightSet Δ) {T : Tensor F (Fin d) (Fin d) (Fin d)} (hT : HasSupportIn Δ T) :
    IsTightTensor T := by
  refine ⟨1, 1, 1, Δ, hΔ, ?_⟩
  simpa [Tensor.restrict_one] using hT

/-- The unit tensor `⟨d⟩` is supported in the diagonal tight set `{(i, i, i)}`. -/
theorem isTightTensor_unit (d : ℕ) :
    IsTightTensor (Tensor.unit d : Tensor F (Fin d) (Fin d) (Fin d)) := by
  let Δ : Finset (Fin d × Fin d × Fin d) := Finset.univ.image fun i : Fin d => (i, i, i)
  refine isTightTensor_of_hasSupportIn (Δ := Δ) ?_ ?_
  · refine ⟨fun i => (i.val : ℤ), fun i => (i.val : ℤ), fun i => -2 * (i.val : ℤ),
      fun a b h => Fin.ext (Int.ofNat.inj h), fun a b h => Fin.ext (Int.ofNat.inj h),
      fun a b h => Fin.ext (Int.ofNat.inj (mul_left_cancel₀ (by norm_num : (-2 : ℤ) ≠ 0) h)), ?_⟩
    rintro ⟨i, j, k⟩ hp
    simp only [Δ, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at hp
    obtain ⟨m, rfl, rfl, rfl⟩ := hp
    ring
  · rw [hasSupportIn_iff]
    intro i j k hnot
    rw [Tensor.unit_apply]
    refine ite_eq_right ?_
    rintro ⟨rfl, rfl⟩
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- Helper: integer base-`B` encoding of a tuple `I : Fin q → Fin d` is injective when
`∀ a b, |f a - f b| < B`. -/
private theorem sum_base_injective {d q : ℕ} {f : Fin d → ℤ} (hf : Function.Injective f)
    {B : ℤ} (hB : 0 < B) (hbound : ∀ a b : Fin d, |f a - f b| < B) :
    Function.Injective (fun I : Fin q → Fin d => ∑ ℓ : Fin q, f (I ℓ) * B ^ ℓ.val) := by
  induction q with
  | zero => intro I J _; exact Subsingleton.elim I J
  | succ q ih =>
    intro I J heq
    dsimp only at heq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', ← mul_assoc] at heq
    have hdiv : B ∣ f (I 0) - f (J 0) := by
      refine ⟨(∑ ℓ : Fin q, f (J ℓ.succ) * B ^ ℓ.val) -
        ∑ ℓ : Fin q, f (I ℓ.succ) * B ^ ℓ.val, ?_⟩
      have hfactor : ∑ ℓ : Fin q, B * (f (I ℓ.succ) * B ^ ℓ.val) =
          B * ∑ ℓ : Fin q, f (I ℓ.succ) * B ^ ℓ.val := (Finset.mul_sum _ _ _).symm
      have hfactor2 : ∑ ℓ : Fin q, B * (f (J ℓ.succ) * B ^ ℓ.val) =
          B * ∑ ℓ : Fin q, f (J ℓ.succ) * B ^ ℓ.val := (Finset.mul_sum _ _ _).symm
      have hrewI : ∑ ℓ : Fin q, f (I ℓ.succ) * B * B ^ ℓ.val =
          B * ∑ ℓ : Fin q, f (I ℓ.succ) * B ^ ℓ.val := by
        rw [← hfactor]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hrewJ : ∑ ℓ : Fin q, f (J ℓ.succ) * B * B ^ ℓ.val =
          B * ∑ ℓ : Fin q, f (J ℓ.succ) * B ^ ℓ.val := by
        rw [← hfactor2]
        exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have h0 : f (I 0) = f (J 0) := by
      obtain ⟨k, hk⟩ := hdiv
      have habs := hbound (I 0) (J 0)
      rw [hk, abs_mul, abs_of_pos hB] at habs
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
        have : B ≤ B * |k| := le_mul_of_one_le_right hB.le h1
        omega
      subst hk0
      simp only [mul_zero] at hk
      omega
    have hI0 : I 0 = J 0 := hf h0
    have htail : ∑ ℓ : Fin q, f (I ℓ.succ) * B ^ ℓ.val =
        ∑ ℓ : Fin q, f (J ℓ.succ) * B ^ ℓ.val := by
      have hrewI : ∑ ℓ : Fin q, f (I ℓ.succ) * B * B ^ ℓ.val =
          B * ∑ ℓ : Fin q, f (I ℓ.succ) * B ^ ℓ.val := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hrewJ : ∑ ℓ : Fin q, f (J ℓ.succ) * B * B ^ ℓ.val =
          B * ∑ ℓ : Fin q, f (J ℓ.succ) * B ^ ℓ.val := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      exact mul_left_cancel₀ hB.ne' (by linarith)
    have hsucc : (fun ℓ : Fin q => I ℓ.succ) = (fun ℓ : Fin q => J ℓ.succ) := ih htail
    funext ℓ
    cases ℓ using Fin.cases with
    | zero => exact hI0
    | succ ℓ' => exact congrFun hsucc ℓ'

/-- Every `T^{(g)}` for `g ∈ C_q^Δ` with `Δ` tight is supported in a tight set
(on `Fin q → Fin d`). -/
theorem compTensor_tight_witness {d q : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)}
    (hΔ : IsTightSet Δ) (g : Comp Δ q) :
    ∃ α β γ : (Fin q → Fin d) → ℤ,
      Function.Injective α ∧ Function.Injective β ∧ Function.Injective γ ∧
      ∀ I J K, compTensor F q g.1 I J K ≠ 0 → α I + β J + γ K = 0 := by
  by_cases hd : d = 0
  · subst hd
    by_cases hq : q = 0
    · subst hq
      refine ⟨fun _ => 0, fun _ => 0, fun _ => 0,
        fun a b _ => Subsingleton.elim a b, fun a b _ => Subsingleton.elim a b,
        fun a b _ => Subsingleton.elim a b, fun _ _ _ _ => by ring⟩
    · refine ⟨fun I => Fin.elim0 (I ⟨0, Nat.pos_of_ne_zero hq⟩),
        fun I => Fin.elim0 (I ⟨0, Nat.pos_of_ne_zero hq⟩),
        fun I => Fin.elim0 (I ⟨0, Nat.pos_of_ne_zero hq⟩),
        fun a => Fin.elim0 (a ⟨0, Nat.pos_of_ne_zero hq⟩),
        fun a => Fin.elim0 (a ⟨0, Nat.pos_of_ne_zero hq⟩),
        fun a => Fin.elim0 (a ⟨0, Nat.pos_of_ne_zero hq⟩),
        fun I => Fin.elim0 (I ⟨0, Nat.pos_of_ne_zero hq⟩)⟩
  · obtain ⟨α₀, β₀, γ₀, hα₀, hβ₀, hγ₀, hsum₀⟩ := hΔ
    let fmax : Fin d → ℤ := fun i => max (|α₀ i|) (max (|β₀ i|) (|γ₀ i|))
    let M : ℤ := (Finset.univ : Finset (Fin d)).sup'
      ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩ fmax
    have hM0 : 0 ≤ M := by
      have h0 := Finset.le_sup' fmax (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d))
      exact (abs_nonneg _).trans ((le_max_left _ _).trans h0)
    have hα_le : ∀ a : Fin d, |α₀ a| ≤ M := fun a =>
      (le_max_left _ _).trans (Finset.le_sup' fmax (Finset.mem_univ a))
    have hβ_le : ∀ a : Fin d, |β₀ a| ≤ M := fun a =>
      ((le_max_left _ _).trans (le_max_right _ _)).trans (Finset.le_sup' fmax (Finset.mem_univ a))
    have hγ_le : ∀ a : Fin d, |γ₀ a| ≤ M := fun a =>
      ((le_max_right _ _).trans (le_max_right _ _)).trans (Finset.le_sup' fmax (Finset.mem_univ a))
    let B : ℤ := 2 * M + 1
    have hB : 0 < B := by omega
    refine ⟨fun I => ∑ ℓ : Fin q, α₀ (I ℓ) * B ^ ℓ.val,
      fun J => ∑ ℓ : Fin q, β₀ (J ℓ) * B ^ ℓ.val,
      fun K => ∑ ℓ : Fin q, γ₀ (K ℓ) * B ^ ℓ.val,
      sum_base_injective hα₀ hB (fun a b => by
        have := abs_sub (α₀ a) (α₀ b); linarith [hα_le a, hα_le b]),
      sum_base_injective hβ₀ hB (fun a b => by
        have := abs_sub (β₀ a) (β₀ b); linarith [hβ_le a, hβ_le b]),
      sum_base_injective hγ₀ hB (fun a b => by
        have := abs_sub (γ₀ a) (γ₀ b); linarith [hγ_le a, hγ_le b]), ?_⟩
    intro I J K hne
    have hIJK : tripleCount I J K = g.1 := by
      by_contra h
      simp [compTensor_apply, h] at hne
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    have hmem : (I ℓ, J ℓ, K ℓ) ∈ Δ := by
      by_contra hnot
      have hpos : 0 < tripleCount I J K (I ℓ, J ℓ, K ℓ) := by
        rw [tripleCount_apply]
        exact Finset.card_pos.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      rw [hIJK, g.2.1 _ hnot] at hpos
      omega
    have h0 := hsum₀ _ hmem
    have : α₀ (I ℓ) * B ^ ℓ.val + β₀ (J ℓ) * B ^ ℓ.val + γ₀ (K ℓ) * B ^ ℓ.val =
        (α₀ (I ℓ) + β₀ (J ℓ) + γ₀ (K ℓ)) * B ^ ℓ.val := by ring
    rw [this, h0, zero_mul]

/-- The direct sum of a finite family of tight tensors (each with tight witness on its legs) is
supported in a tight set. -/
theorem dsum_tight_witness {ι X : Type*} [Finite ι] [DecidableEq ι] [Finite X]
    {G : ι → Tensor F X X X}
    (hG : ∀ i : ι, ∃ α β γ : X → ℤ,
      Function.Injective α ∧ Function.Injective β ∧ Function.Injective γ ∧
      ∀ x y z, G i x y z ≠ 0 → α x + β y + γ z = 0) :
    ∃ α β γ : (ι × X) → ℤ,
      Function.Injective α ∧ Function.Injective β ∧ Function.Injective γ ∧
      ∀ p q r, Tensor.dsum G p q r ≠ 0 → α p + β q + γ r = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype X := Fintype.ofFinite X
  by_cases hι : IsEmpty ι
  · refine ⟨fun p => hι.elim p.1, fun p => hι.elim p.1, fun p => hι.elim p.1,
      fun p => hι.elim p.1, fun p => hι.elim p.1, fun p => hι.elim p.1,
      fun p => hι.elim p.1⟩
  by_cases hX : IsEmpty X
  · refine ⟨fun p => hX.elim p.2, fun p => hX.elim p.2, fun p => hX.elim p.2,
      fun p => hX.elim p.2, fun p => hX.elim p.2, fun p => hX.elim p.2,
      fun p => hX.elim p.2⟩
  have hne : (Finset.univ : Finset (ι × X)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨(Classical.choice (not_isEmpty_iff.mp hι), Classical.choice (not_isEmpty_iff.mp hX))⟩
  choose α₀ β₀ γ₀ hα₀ hβ₀ hγ₀ hsum₀ using hG
  let fmax : (ι × X) → ℤ := fun p => max (|α₀ p.1 p.2|) (max (|β₀ p.1 p.2|) (|γ₀ p.1 p.2|))
  let M : ℤ := (Finset.univ : Finset (ι × X)).sup' hne fmax
  have hM0 : 0 ≤ M := by
    obtain ⟨p₀, hp₀⟩ := hne
    exact (abs_nonneg _).trans ((le_max_left _ _).trans (Finset.le_sup' fmax hp₀))
  have hα_le : ∀ i x, |α₀ i x| ≤ M := fun i x =>
    (le_max_left _ _).trans (Finset.le_sup' fmax (Finset.mem_univ (i, x)))
  have hβ_le : ∀ i x, |β₀ i x| ≤ M := fun i x =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans (Finset.le_sup' fmax (Finset.mem_univ (i,
      x)))
  have hγ_le : ∀ i x, |γ₀ i x| ≤ M := fun i x =>
    ((le_max_right _ _).trans (le_max_right _ _)).trans (Finset.le_sup' fmax (Finset.mem_univ (i,
      x)))
  let S : ℤ := 3 * M + 1
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨fun p => α₀ p.1 p.2 + (eι p.1).val * S,
    fun p => β₀ p.1 p.2 + (eι p.1).val * S,
    fun p => γ₀ p.1 p.2 - 2 * (eι p.1).val * S, ?_, ?_, ?_, ?_⟩
  · intro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
    have hi : (eι i₁).val = (eι i₂).val := by
      have h1 := abs_le.mp (hα_le i₁ x₁)
      have h2 := abs_le.mp (hα_le i₂ x₂)
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt <;> nlinarith
    have hi' : i₁ = i₂ := eι.injective (Fin.ext hi)
    subst hi'
    exact Prod.ext rfl (hα₀ i₁ (by linarith))
  · intro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
    have hi : (eι i₁).val = (eι i₂).val := by
      have h1 := abs_le.mp (hβ_le i₁ x₁)
      have h2 := abs_le.mp (hβ_le i₂ x₂)
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt <;> nlinarith
    have hi' : i₁ = i₂ := eι.injective (Fin.ext hi)
    subst hi'
    exact Prod.ext rfl (hβ₀ i₁ (by linarith))
  · intro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
    have hi : (eι i₁).val = (eι i₂).val := by
      have h1 := abs_le.mp (hγ_le i₁ x₁)
      have h2 := abs_le.mp (hγ_le i₂ x₂)
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt <;> nlinarith
    have hi' : i₁ = i₂ := eι.injective (Fin.ext hi)
    subst hi'
    exact Prod.ext rfl (hγ₀ i₁ (by linarith))
  · intro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ ⟨i₃, x₃⟩ hne'
    simp only [Tensor.dsum_apply] at hne'
    by_cases h123 : i₁ = i₂ ∧ i₂ = i₃
    · obtain ⟨rfl, rfl⟩ := h123
      rw [ite_eq_left ⟨rfl, rfl⟩] at hne'
      have h0 := hsum₀ i₁ x₁ x₂ x₃ hne'
      linarith
    · rw [ite_eq_right h123] at hne'
      exact absurd rfl hne'

/-- The finite index type of pairs `(Δ, g)` where `Δ ⊆ [d]^3` is nonempty and tight, and
`g ∈ C_q^Δ`. -/
abbrev TightCompIdx (d q : ℕ) : Type :=
  Σ Δ : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ}, Comp Δ.1 q

noncomputable instance instFintypeTightCompIdx (d q : ℕ) : Fintype (TightCompIdx d q) := by
  classical
  exact Sigma.instFintype

/-- Equivalence `TightCompIdx d q × (Fin q → Fin d) ≃ Fin (|TightCompIdx d q| * d^q)`. -/
@[expose] noncomputable def tightUnivEquiv (d q : ℕ) :
    TightCompIdx d q × (Fin q → Fin d) ≃ Fin (Fintype.card (TightCompIdx d q) * d ^ q) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])

/-- **Definition 33 (Universal sequence for tight tensors and fixed `d`):**
`T_{d, q} = ⨁_{Δ tight, nonempty} ⨁_{g ∈ C_q^Δ} T^{(g)}`. -/
@[expose] noncomputable def tightUnivTensor (F : Type*) [Zero F] [One F] (d q : ℕ) :
    Tensor F (Fin (Fintype.card (TightCompIdx d q) * d ^ q))
      (Fin (Fintype.card (TightCompIdx d q) * d ^ q))
      (Fin (Fintype.card (TightCompIdx d q) * d ^ q)) :=
  Tensor.reindex (tightUnivEquiv d q) (tightUnivEquiv d q) (tightUnivEquiv d q)
    (Tensor.dsum fun p : TightCompIdx d q => compTensor F q p.2.1)

/-- The universal sequence `𝒯_d = (T_{d, q} : q = 0, 1, ...)` for tight tensors. -/
@[expose] noncomputable def tightUnivSeq (F : Type*) [Zero F] [One F] (d : ℕ) : TensorSeq F where
  size q := Fintype.card (TightCompIdx d q) * d ^ q
  tensor q := tightUnivTensor F d q

/-- Every `T_{d, q}` is zero-one-valued. -/
theorem tightUnivTensor_zero_or_one (F : Type*) [Zero F] [One F] (d q : ℕ)
    (x y z : Fin (Fintype.card (TightCompIdx d q) * d ^ q)) :
    tightUnivTensor F d q x y z = 0 ∨ tightUnivTensor F d q x y z = 1 := by
  classical
  simp only [tightUnivTensor, Tensor.reindex_apply, Tensor.dsum_apply]
  split_ifs
  · exact compTensor_zero_or_one F q _ _ _ _
  · left; rfl

end TightTensors

/-- Every `T_{d, q}` is a tight tensor. -/
theorem isTightTensor_tightUnivTensor (F : Type*) [Field F] (d q : ℕ) :
    IsTightTensor (tightUnivTensor F d q) := by
  classical
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum⟩ := dsum_tight_witness (F := F)
    (G := fun p : TightCompIdx d q => compTensor F q p.2.1)
    (fun p => compTensor_tight_witness p.1.2.2 p.2)
  let e := tightUnivEquiv d q
  let Δ : Finset (Fin (Fintype.card (TightCompIdx d q) * d ^ q) ×
      Fin (Fintype.card (TightCompIdx d q) * d ^ q) ×
      Fin (Fintype.card (TightCompIdx d q) * d ^ q)) :=
    Finset.univ.filter fun p => tightUnivTensor F d q p.1 p.2.1 p.2.2 ≠ 0
  refine isTightTensor_of_hasSupportIn (Δ := Δ) ?_ ?_
  · refine ⟨fun i => α (e.symm i), fun j => β (e.symm j), fun k => γ (e.symm k),
      hα.comp e.symm.injective, hβ.comp e.symm.injective, hγ.comp e.symm.injective, ?_⟩
    rintro ⟨i, j, k⟩ hp
    have hne : tightUnivTensor F d q i j k ≠ 0 := (Finset.mem_filter.mp hp).2
    have hne' : Tensor.dsum (fun p : TightCompIdx d q => compTensor F q p.2.1)
        (e.symm i) (e.symm j) (e.symm k) ≠ 0 := hne
    exact hsum (e.symm i) (e.symm j) (e.symm k) hne'
  · rw [hasSupportIn_iff]
    intro i j k hnot
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)

/-- The worst-case exponent `σ(Tight_d)` of tight tensors in `F^{d × d × d}`. -/
noncomputable def tightExponent (F : Type*) [Field F] (d : ℕ) : ℝ :=
  sSup {σ : ℝ | ∃ T : Tensor F (Fin d) (Fin d) (Fin d),
    IsTightTensor T ∧ T ≠ 0 ∧ σ = tensorExponent T}

/-- **Conjecture 1 (Strassen's asymptotic rank conjecture):** Every tight tensor in `F^{d × d × d}`
(`d ≥ 1`) has asymptotic rank at most `d` (equivalently, `σ(Tight_d) = 1` for all `d ≥ 2`). -/
def StrassenAsymptoticRankConjecture (F : Type*) [Field F] : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ T : Tensor F (Fin d) (Fin d) (Fin d), IsTightTensor T → asympRank T ≤ d

section TightTensors

variable {F : Type*} [Field F]

/-- Strassen's asymptotic rank conjecture is equivalent to `σ(Tight_d) = 1` for all `d ≥ 2`. -/
theorem strassenARC_iff_tightExponent_eq_one :
    StrassenAsymptoticRankConjecture F ↔ ∀ d : ℕ, 2 ≤ d → tightExponent F d = 1 := by
  have hne : ∀ d : ℕ, 1 ≤ d →
      {σ : ℝ | ∃ T : Tensor F (Fin d) (Fin d) (Fin d),
        IsTightTensor T ∧ T ≠ 0 ∧ σ = tensorExponent T}.Nonempty := fun d hd => by
    refine ⟨tensorExponent (Tensor.unit d : Tensor F _ _ _), Tensor.unit d,
      isTightTensor_unit d, ?_, rfl⟩
    intro h0
    have := congrFun (congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [Tensor.unit_apply] at this
  have hbdd : ∀ d : ℕ, 1 ≤ d →
      BddAbove {σ : ℝ | ∃ T : Tensor F (Fin d) (Fin d) (Fin d),
        IsTightTensor T ∧ T ≠ 0 ∧ σ = tensorExponent T} := fun d hd =>
    ⟨2, by rintro _ ⟨T, _, _, rfl⟩; exact tensorExponent_le_two hd T⟩
  constructor
  · intro h d hd
    apply le_antisymm
    · refine csSup_le (hne d (by omega)) ?_
      rintro σ ⟨T, hTtight, hTne, rfl⟩
      rw [tensorExponent_eq_logb hd hTne]
      have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      calc Real.logb (d : ℝ) (asympRank T)
          ≤ Real.logb (d : ℝ) (d : ℝ) :=
            Real.logb_le_logb_of_le hd1 (by linarith [one_le_asympRank_of_ne_zero hTne])
              (h d (by omega) T hTtight)
        _ = 1 := Real.logb_self_eq_one hd1
    · have hneU : (Tensor.unit d : Tensor F (Fin d) (Fin d) (Fin d)) ≠ 0 := by
        intro h0
        have := congrFun (congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩) ⟨0, by omega⟩
        simp [Tensor.unit_apply] at this
      calc (1 : ℝ) = tensorExponent (Tensor.unit d : Tensor F (Fin d) (Fin d) (Fin d)) :=
            (tensorExponent_unit hd).symm
        _ ≤ tightExponent F d :=
            le_csSup (hbdd d (by omega)) ⟨Tensor.unit d, isTightTensor_unit d, hneU, rfl⟩
  · intro h d hd T hTtight
    by_cases hT0 : T = 0
    · subst hT0; rw [asympRank_zero]; positivity
    by_cases hd2 : 2 ≤ d
    · have hle : tensorExponent T ≤ 1 :=
        (le_csSup (hbdd d hd) ⟨T, hTtight, hT0, rfl⟩).trans_eq (h d hd2)
      calc asympRank T ≤ (d : ℝ) ^ tensorExponent T := asympRank_le_rpow_tensorExponent hd T
        _ ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) hle
        _ = (d : ℝ) := Real.rpow_one _
    · have hd1 : d = 1 := by omega
      subst hd1
      simpa using asympRank_le_sq T

/-- Invertible linear change of basis preserves `asympRank` and hence `tensorExponent`. -/
theorem tensorExponent_restrict_gl {d : ℕ} (A B C : Matrix.GeneralLinearGroup (Fin d) F)
    (T : Tensor F (Fin d) (Fin d) (Fin d)) :
    tensorExponent (Tensor.restrict A.1 B.1 C.1 T) = tensorExponent T := by
  have h1 : Tensor.IsRestriction (Tensor.restrict A.1 B.1 C.1 T) T := ⟨A.1, B.1, C.1, rfl⟩
  have h2 : Tensor.IsRestriction T (Tensor.restrict A.1 B.1 C.1 T) := by
    refine ⟨A⁻¹.1, B⁻¹.1, C⁻¹.1, ?_⟩
    rw [Tensor.restrict_restrict]
    have hA : A.1 * A⁻¹.1 = 1 := Units.mul_inv A
    have hB : B.1 * B⁻¹.1 = 1 := Units.mul_inv B
    have hC : C⁻¹.1 * C.1 = 1 := Units.inv_mul C
    rw [hA, hB, hC, Tensor.restrict_one]
  exact tensorExponent_eq_of_forall_rank_eq fun p =>
    le_antisymm
      (tensorRank_le_of_isRestriction (Tensor.IsRestriction.tprodPi fun _ => h1))
      (tensorRank_le_of_isRestriction (Tensor.IsRestriction.tprodPi fun _ => h2))

/-- **Theorem 5 & Theorem 34 (A universal sequence of tensors for Strassen's conjecture):**
Over an infinite field `F`, for every `d ≥ 1`, the explicit sequence `𝒯_d` of tight zero-one-valued
tensors satisfies `σ(𝒯_d) = σ(Tight_d)`. -/
theorem theorem5_theorem34_tight_universal [Infinite F] {d : ℕ} (hd : 1 ≤ d) :
    seqExponent (tightUnivSeq F d) = tightExponent F d := by
  classical
  -- Helper: the finite set of nonempty tight subsets of `[d]^3` is nonempty
  let Δdiag : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ} :=
    ⟨Finset.univ.image fun i : Fin d => (i, i, i),
      ⟨⟨(⟨0, hd⟩, ⟨0, hd⟩, ⟨0, hd⟩), Finset.mem_image.mpr ⟨⟨0, hd⟩, Finset.mem_univ _, rfl⟩⟩,
       ⟨fun i => (i.val : ℤ), fun i => (i.val : ℤ), fun i => -2 * (i.val : ℤ),
        fun a b h => Fin.ext (Int.ofNat.inj h), fun a b h => Fin.ext (Int.ofNat.inj h),
        fun a b h => Fin.ext (Int.ofNat.inj (mul_left_cancel₀ (by norm_num : (-2 : ℤ) ≠ 0) h)),
        fun p hp => by
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
          obtain ⟨i, rfl⟩ := hp; ring⟩⟩⟩
  have htight_ne : {σ : ℝ | ∃ T : Tensor F (Fin d) (Fin d) (Fin d),
      IsTightTensor T ∧ T ≠ 0 ∧ σ = tensorExponent T}.Nonempty := by
    refine ⟨tensorExponent (Tensor.unit d : Tensor F _ _ _), Tensor.unit d,
      isTightTensor_unit d, ?_, rfl⟩
    intro h0
    have := congrFun (congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [Tensor.unit_apply] at this
  have htight_bdd : BddAbove {σ : ℝ | ∃ T : Tensor F (Fin d) (Fin d) (Fin d),
      IsTightTensor T ∧ T ≠ 0 ∧ σ = tensorExponent T} :=
    ⟨2, by rintro _ ⟨T, _, _, rfl⟩; exact tensorExponent_le_two hd T⟩
  have htight_nonneg : 0 ≤ tightExponent F d := by
    obtain ⟨σ, T, h1, h2, rfl⟩ := htight_ne
    exact (tensorExponent_nonneg T).trans (le_csSup htight_bdd ⟨T, h1, h2, rfl⟩)
  by_cases hd2 : 2 ≤ d
  · have hpos_size : ∀ q : ℕ, 1 ≤ (tightUnivSeq F d).size q := fun q => by
      simp only [tightUnivSeq]
      obtain ⟨g⟩ := nonempty_comp Δdiag.2.1 q
      have h1 : 1 ≤ Fintype.card (TightCompIdx d q) :=
        Fintype.card_pos_iff.mpr ⟨⟨Δdiag, g⟩⟩
      exact Nat.mul_pos h1 (Nat.one_le_pow q d hd)
    have hcard_bound : ∀ q : ℕ,
        Fintype.card (TightCompIdx d q) ≤
          Fintype.card {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ} *
            (d ^ 3 - 1 + q).choose (d ^ 3 - 1) := fun q => by
      rw [Fintype.card_sigma]
      calc ∑ Δ : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ},
              Fintype.card (Comp Δ.1 q)
          ≤ ∑ _Δ : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ},
              (d ^ 3 - 1 + q).choose (d ^ 3 - 1) := by
            refine Finset.sum_le_sum fun Δ _ => ?_
            rw [← card_comp_univ hd q]
            refine Fintype.card_le_of_injective
              (fun g : Comp Δ.1 q =>
                (⟨g.1, ⟨fun _ h => absurd (Finset.mem_univ _) h, g.2.2⟩⟩ :
                  Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q))
              (fun a b h => Subtype.ext (funext fun x => congrFun (congrArg Subtype.val h) x))
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    set Snum := Fintype.card {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ}
    have hSnum_pos : 1 ≤ Snum := Fintype.card_pos_iff.mpr ⟨Δdiag⟩
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    apply le_antisymm
    · -- Direction 1: `σ(𝒯_d) ≤ σ(Tight_d)`
      rw [seqExponent_le_iff (Eventually.of_forall hpos_size) htight_nonneg]
      intro ε hε
      -- For each nonempty tight `Δ`, `σ(𝒰_Δ) = σ(Δ) ≤ σ(Tight_d)`
      have hΔ_bound : ∀ Δ : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ},
          ∀ᶠ q in atTop,
            (tensorRank ((univDeltaSeq F Δ.1).tensor q) : ℝ) ≤
              ((univDeltaSeq F Δ.1).size q : ℝ) ^ (tightExponent F d + ε / 2) := fun Δ => by
        have hσ_le : supportExponent F Δ.1 ≤ tightExponent F d :=
          supportExponent_le_of_forall Δ.2.1 fun T hTsupp hTne =>
            le_csSup htight_bdd ⟨T, isTightTensor_of_hasSupportIn Δ.2.2 hTsupp, hTne, rfl⟩
        have hseq_le : seqExponent (univDeltaSeq F Δ.1) ≤ tightExponent F d := by
          rw [theorem4_theorem32_support_universal Δ.2.1]
          exact hσ_le
        have hposΔ : ∀ q, 1 ≤ (univDeltaSeq F Δ.1).size q := fun q => by
          rw [univDeltaSeq_size]
          have h1 : 1 ≤ Fintype.card (Comp Δ.1 q) := by
            rw [card_comp_eq_choose Δ.2.1 q]; exact Nat.choose_pos (by omega)
          exact Nat.mul_pos h1 (Nat.one_le_pow q d hd)
        exact (seqExponent_le_iff (Eventually.of_forall hposΔ) htight_nonneg).mp hseq_le
          (ε / 2) (half_pos hε)
      -- Intersect the finitely many `∀ᶠ q` filters
      have hall_Δ : ∀ᶠ q in atTop,
          ∀ Δ : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ},
            (tensorRank ((univDeltaSeq F Δ.1).tensor q) : ℝ) ≤
              ((univDeltaSeq F Δ.1).size q : ℝ) ^ (tightExponent F d + ε / 2) :=
        Filter.eventually_all.mpr hΔ_bound
      -- Eventually `Snum ≤ (d ^ q) ^ (ε / 2)`
      have hSnum_ev : ∀ᶠ q in atTop, (Snum : ℝ) ≤ ((d ^ q : ℕ) : ℝ) ^ (ε / 2) := by
        have hlim : Tendsto (fun q : ℕ => ((d : ℝ) ^ (ε / 2)) ^ q) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow hd1 (by positivity))
        filter_upwards [hlim.eventually_ge_atTop (Snum : ℝ)] with q hq
        refine hq.trans_eq ?_
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg d), ← Real.rpow_mul (Nat.cast_nonneg d), mul_comm]
      filter_upwards [hall_Δ, hSnum_ev] with q hqΔ hqS
      -- Bound `R(T_{d, q}) ≤ ∑_Δ R(U_{Δ, q})`
      have hrank_sum : tensorRank ((tightUnivSeq F d).tensor q) ≤
          ∑ Δ : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ},
            tensorRank ((univDeltaSeq F Δ.1).tensor q) := by
        simp only [tightUnivSeq, tightUnivTensor, univDeltaSeq_tensor, univDeltaTensor_eq,
          tensorRank_reindex]
        let r : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ} → ℕ :=
          fun Δ => tensorRank (Tensor.dsum fun g : Comp Δ.1 q => compTensor F q g.1)
        have hr : ∀ Δ, Tensor.Rank (r Δ) (Tensor.dsum fun g : Comp Δ.1 q => compTensor F q g.1) :=
          fun Δ => rank_tensorRank _
        choose α β γ hαβγ using hr
        let e : (Σ Δ : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ},
            Fin (r Δ)) ≃ Fin (∑ Δ, r Δ) :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
        refine (tensorRank_le_of_rank (r := ∑ Δ, r Δ)
          ⟨Matrix.of fun k p =>
              if h1 : (e.symm k).1 = p.1.1 then α p.1.1 (h1 ▸ (e.symm k).2) (p.1.2, p.2) else 0,
           Matrix.of fun k p =>
              if h1 : (e.symm k).1 = p.1.1 then β p.1.1 (h1 ▸ (e.symm k).2) (p.1.2, p.2) else 0,
           Matrix.of fun p k =>
              if h1 : (e.symm k).1 = p.1.1 then γ p.1.1 (p.1.2, p.2) (h1 ▸ (e.symm k).2) else 0,
           ?_⟩).trans_eq (by
             refine Finset.sum_congr rfl fun Δ _ => ?_
             exact (tensorRank_reindex _ _ _ _).symm)
        funext ⟨⟨Δ₁, g₁⟩, x⟩ ⟨⟨Δ₂, g₂⟩, y⟩ ⟨⟨Δ₃, g₃⟩, z⟩
        rw [Tensor.restrict_unit]
        refine (Fintype.sum_equiv e.symm _ (fun s : Σ Δ, Fin (r Δ) =>
          (if h1 : s.1 = Δ₁ then α Δ₁ (h1 ▸ s.2) (g₁, x) else 0) *
          (if h2 : s.1 = Δ₂ then β Δ₂ (h2 ▸ s.2) (g₂, y) else 0) *
          (if h3 : s.1 = Δ₃ then γ Δ₃ (g₃, z) (h3 ▸ s.2) else 0)) fun _ => rfl).trans ?_
        rw [Fintype.sum_sigma, Tensor.dsum_apply]
        by_cases hΔ123 : Δ₁ = Δ₂ ∧ Δ₂ = Δ₃
        · obtain ⟨rfl, rfl⟩ := hΔ123
          rw [Fintype.sum_eq_single Δ₁ (fun Δ hΔ => Finset.sum_eq_zero fun _ _ => by simp [hΔ])]
          simp only [↓reduceDIte]
          have hcomp := congrFun (congrFun (congrFun (hαβγ Δ₁) (g₁, x)) (g₂, y)) (g₃, z)
          simp only [Tensor.restrict_unit, Tensor.dsum_apply] at hcomp
          rw [hcomp]
          refine if_congr ?_ rfl rfl
          constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          · rintro ⟨h1, h2⟩; cases h1; cases h2; exact ⟨rfl, rfl⟩
        · have hfalse : ¬((⟨Δ₁, g₁⟩ : TightCompIdx d q) = ⟨Δ₂, g₂⟩ ∧
              (⟨Δ₂, g₂⟩ : TightCompIdx d q) = ⟨Δ₃, g₃⟩) := by
            rintro ⟨h1, h2⟩
            exact hΔ123 ⟨congrArg Sigma.fst h1, congrArg Sigma.fst h2⟩
          rw [ite_eq_right hfalse]
          refine Finset.sum_eq_zero fun Δ _ => Finset.sum_eq_zero fun t _ => ?_
          by_cases h1 : Δ = Δ₁
          · subst h1
            by_cases h2 : Δ = Δ₂
            · subst h2
              have h3 : Δ ≠ Δ₃ := fun h => hΔ123 ⟨rfl, h⟩
              simp [h3]
            · simp [h2]
          · simp [h1]
      -- Each `size (univDeltaSeq Δ) q ≤ size (tightUnivSeq d) q`
      have hsize_Δ_le : ∀ Δ : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ},
          ((univDeltaSeq F Δ.1).size q : ℝ) ≤ ((tightUnivSeq F d).size q : ℝ) := fun Δ => by
        simp only [univDeltaSeq_size, tightUnivSeq]
        have hle : Fintype.card (Comp Δ.1 q) ≤ Fintype.card (TightCompIdx d q) :=
          Fintype.card_le_of_injective (fun g => ⟨Δ, g⟩) (fun a b h => by cases h; rfl)
        exact_mod_cast Nat.mul_le_mul_right (d ^ q) hle
      have hcard_tight_ge1 : (1 : ℝ) ≤ (Fintype.card (TightCompIdx d q) : ℝ) := by
        obtain ⟨g⟩ := nonempty_comp Δdiag.2.1 q
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨(⟨Δdiag, g⟩ : TightCompIdx d q)⟩
      have hle_nat : ((d ^ q : ℕ) : ℝ) ≤ ((tightUnivSeq F d).size q : ℝ) := by
        simp only [tightUnivSeq, Nat.cast_mul]
        calc ((d ^ q : ℕ) : ℝ) = 1 * ((d ^ q : ℕ) : ℝ) := (one_mul _).symm
          _ ≤ (Fintype.card (TightCompIdx d q) : ℝ) * ((d ^ q : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hcard_tight_ge1 (Nat.cast_nonneg _)
      calc (tensorRank ((tightUnivSeq F d).tensor q) : ℝ)
          ≤ ∑ Δ : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ},
              (tensorRank ((univDeltaSeq F Δ.1).tensor q) : ℝ) := by exact_mod_cast hrank_sum
        _ ≤ ∑ Δ : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ},
              ((univDeltaSeq F Δ.1).size q : ℝ) ^ (tightExponent F d + ε / 2) :=
            Finset.sum_le_sum fun Δ _ => hqΔ Δ
        _ ≤ ∑ _Δ : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ},
              ((tightUnivSeq F d).size q : ℝ) ^ (tightExponent F d + ε / 2) :=
            Finset.sum_le_sum fun Δ _ =>
              Real.rpow_le_rpow (Nat.cast_nonneg _) (hsize_Δ_le Δ) (by linarith)
        _ = (Snum : ℝ) * ((tightUnivSeq F d).size q : ℝ) ^ (tightExponent F d + ε / 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((d ^ q : ℕ) : ℝ) ^ (ε / 2) *
              ((tightUnivSeq F d).size q : ℝ) ^ (tightExponent F d + ε / 2) := by gcongr
        _ ≤ ((tightUnivSeq F d).size q : ℝ) ^ (ε / 2) *
              ((tightUnivSeq F d).size q : ℝ) ^ (tightExponent F d + ε / 2) := by
            gcongr
        _ = ((tightUnivSeq F d).size q : ℝ) ^ (tightExponent F d + ε) := by
            rw [← Real.rpow_add (by exact_mod_cast hpos_size q)]
            congr 1; ring
    · -- Direction 2: `σ(Tight_d) ≤ σ(𝒯_d)`
      refine csSup_le htight_ne ?_
      rintro _ ⟨T, ⟨A, B, C, Δ, hΔtight, hTsupp⟩, hTne, rfl⟩
      by_cases hΔne : Δ.Nonempty
      · let Δ' : {Δ : Finset (Fin d × Fin d × Fin d) // Δ.Nonempty ∧ IsTightSet Δ} :=
          ⟨Δ, hΔne, hΔtight⟩
        have hT'ne : Tensor.restrict A.1 B.1 C.1 T ≠ 0 := by
          intro h0
          apply hTne
          have hinv : Tensor.restrict A⁻¹.1 B⁻¹.1 C⁻¹.1 (Tensor.restrict A.1 B.1 C.1 T) = T := by
            rw [Tensor.restrict_restrict]
            have hA : A.1 * A⁻¹.1 = 1 := Units.mul_inv A
            have hB : B.1 * B⁻¹.1 = 1 := Units.mul_inv B
            have hC : C⁻¹.1 * C.1 = 1 := Units.inv_mul C
            rw [hA, hB, hC, Tensor.restrict_one]
          rw [h0] at hinv
          rw [← hinv]
          funext x y z
          simp [Tensor.restrict]
        rw [← tensorExponent_restrict_gl A B C T]
        have hle1 : tensorExponent (Tensor.restrict A.1 B.1 C.1 T) ≤ supportExponent F Δ :=
          tensorExponent_le_supportExponent hd hTsupp hT'ne
        rw [← theorem4_theorem32_support_universal (F := F) hΔne] at hle1
        refine hle1.trans ?_
        -- Show `seqExponent (univDeltaSeq F Δ) ≤ seqExponent (tightUnivSeq F d)`
        have hposΔ : ∀ q, 1 ≤ (univDeltaSeq F Δ).size q := fun q => by
          rw [univDeltaSeq_size]
          have h1 : 1 ≤ Fintype.card (Comp Δ q) := by
            rw [card_comp_eq_choose hΔne q]; exact Nat.choose_pos (by omega)
          exact Nat.mul_pos h1 (Nat.one_le_pow q d hd)
        rw [seqExponent_le_iff (Eventually.of_forall hposΔ) (seqExponent_nonneg _)]
        intro ε hε
        set τ := seqExponent (tightUnivSeq F d)
        have hτ_bound :=
          (seqExponent_le_iff (Eventually.of_forall hpos_size) (seqExponent_nonneg _)).mp
            le_rfl (ε / 2) (half_pos hε)
        -- Compare sizes: `size(T_{d, q}) ≤ Snum * (d^3 - 1 + q).choose (d^3 - 1) * d^q`
        have hlim_extra : Tendsto (fun q : ℕ =>
            (((Snum : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ)) ^ (q : ℝ)⁻¹) ^
              (τ + ε / 2)) atTop (𝓝 ((1 : ℝ) ^ (τ + ε / 2))) := by
          have hS1 : Tendsto (fun q : ℕ => (Snum : ℝ) ^ (q : ℝ)⁻¹) atTop
              (𝓝 ((Snum : ℝ) ^ (0 : ℝ))) :=
            (Real.continuousAt_const_rpow (by positivity : (Snum : ℝ) ≠ 0)).tendsto.comp
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          rw [Real.rpow_zero] at hS1
          have hprod := hS1.mul (tendsto_choose_rpow_inv (d ^ 3 - 1))
          rw [one_mul] at hprod
          have hprod' : Tendsto (fun q : ℕ =>
              ((Snum : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ)) ^ (q : ℝ)⁻¹)
              atTop (𝓝 1) :=
            hprod.congr' (Eventually.of_forall fun q =>
              (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)).symm)
          exact (Real.continuousAt_rpow_const (1 : ℝ) (τ + ε / 2) (Or.inl one_ne_zero)).tendsto.comp
            hprod'
        rw [Real.one_rpow] at hlim_extra
        have hd_half : (1 : ℝ) < (d : ℝ) ^ (ε / 2) := Real.one_lt_rpow hd1 (by positivity)
        filter_upwards [hτ_bound, hlim_extra.eventually (gt_mem_nhds hd_half),
          eventually_ge_atTop 1] with q hqT hqex hq1
        have hrank_le : tensorRank ((univDeltaSeq F Δ).tensor q) ≤
            tensorRank ((tightUnivSeq F d).tensor q) := by
          simp only [univDeltaSeq_tensor, univDeltaTensor_eq, tightUnivSeq, tightUnivTensor,
            tensorRank_reindex]
          refine tensorRank_le_of_isRestriction ?_
          refine (Tensor.isRestriction_reindex _ _ _ _).trans ?_
          exact Tensor.isRestriction_dsum_comp (fun p : TightCompIdx d q => compTensor F q p.2.1)
            (fun g : Comp Δ q => (⟨Δ', g⟩ : TightCompIdx d q))
            (fun a b h => by cases h; rfl)
        have h1 : (tensorRank ((univDeltaSeq F Δ).tensor q) : ℝ) ≤
            ((tightUnivSeq F d).size q : ℝ) ^ (τ + ε / 2) :=
          (Nat.cast_le.mpr hrank_le).trans hqT
        have hsize_le : ((tightUnivSeq F d).size q : ℝ) ≤
            ((Snum : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ)) * ((d ^ q : ℕ) : ℝ) := by
          simp only [tightUnivSeq]
          have := Nat.mul_le_mul_right (d ^ q) (hcard_bound q)
          exact_mod_cast this
        have hex_pow : ((Snum : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ)) ^ (τ + ε / 2) ≤
            ((d ^ q : ℕ) : ℝ) ^ (ε / 2) := by
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hqex.le
            (Nat.cast_nonneg q)
          have hq0 : (q : ℝ) ≠ 0 := by positivity
          have hexp :
              (((((Snum : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ)) ^ (q : ℝ)⁻¹) ^
                (τ + ε / 2)) ^ (q : ℝ)) =
              ((Snum : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ)) ^ (τ + ε / 2) := by
            rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
            congr 1; field_simp [hq0]
          have hexpR : (((d : ℝ) ^ (ε / 2)) ^ (q : ℝ)) = ((d ^ q : ℕ) : ℝ) ^ (ε / 2) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg d), Nat.cast_pow,
              ← Real.rpow_natCast (d : ℝ), ← Real.rpow_mul (Nat.cast_nonneg d), mul_comm]
          rw [hexp, hexpR] at hpow
          exact hpow
        have hcardΔ1 : (1 : ℝ) ≤ (Fintype.card (Comp Δ q) : ℝ) := by
          rw [card_comp_eq_choose hΔne q]; exact_mod_cast Nat.choose_pos (by omega)
        calc (tensorRank ((univDeltaSeq F Δ).tensor q) : ℝ)
            ≤ (((Snum : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ)) *
                ((d ^ q : ℕ) : ℝ)) ^ (τ + ε / 2) :=
              h1.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hsize_le
                (by linarith [seqExponent_nonneg (tightUnivSeq F d)]))
          _ = ((Snum : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ)) ^ (τ + ε / 2) *
                ((d ^ q : ℕ) : ℝ) ^ (τ + ε / 2) :=
              Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
          _ ≤ ((d ^ q : ℕ) : ℝ) ^ (ε / 2) * ((d ^ q : ℕ) : ℝ) ^ (τ + ε / 2) := by gcongr
          _ = ((d ^ q : ℕ) : ℝ) ^ (τ + ε) := by
              rw [← Real.rpow_add (by positivity)]; congr 1; ring
          _ ≤ ((univDeltaSeq F Δ).size q : ℝ) ^ (τ + ε) := by
              refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_
                (by linarith [seqExponent_nonneg (tightUnivSeq F d)])
              simp only [univDeltaSeq_size, Nat.cast_mul]
              calc ((d ^ q : ℕ) : ℝ) = 1 * ((d ^ q : ℕ) : ℝ) := (one_mul _).symm
                _ ≤ (Fintype.card (Comp Δ q) : ℝ) * ((d ^ q : ℕ) : ℝ) := by gcongr
      · -- `Δ = ∅` implies `Tensor.restrict A B C T = 0`, impossible since `T ≠ 0`
        exfalso
        apply hTne
        have h0 : Tensor.restrict A.1 B.1 C.1 T = 0 := by
          funext i j k
          exact hasSupportIn_iff.mp hTsupp i j k fun hm => hΔne ⟨(i, j, k), hm⟩
        have hinv : Tensor.restrict A⁻¹.1 B⁻¹.1 C⁻¹.1 (Tensor.restrict A.1 B.1 C.1 T) = T := by
          rw [Tensor.restrict_restrict]
          have hA : A.1 * A⁻¹.1 = 1 := Units.mul_inv A
          have hB : B.1 * B⁻¹.1 = 1 := Units.mul_inv B
          have hC : C⁻¹.1 * C.1 = 1 := Units.inv_mul C
          rw [hA, hB, hC, Tensor.restrict_one]
        rw [h0] at hinv
        rw [← hinv]
        funext x y z
        simp [Tensor.restrict]
  · -- `d = 1`: both sides equal `0`
    have hd1 : d = 1 := by omega
    subst hd1
    have ht0 : tightExponent F 1 = 0 := by
      apply le_antisymm _ htight_nonneg
      refine csSup_le htight_ne ?_
      rintro _ ⟨T, _, _, rfl⟩
      rw [tensorExponent_one]
    rw [ht0]
    refine seqExponent_eq_zero_of_size_eq_one fun q => ?_
    simp only [tightUnivSeq, one_pow, mul_one]
    have hsig : ∀ (a b : {Δ : Finset (Fin 1 × Fin 1 × Fin 1) // Δ.Nonempty ∧ IsTightSet Δ}),
        a = b → ∀ (x : Comp a.1 q) (y : Comp b.1 q),
          (∀ z, x.1 z = y.1 z) → (⟨a, x⟩ : TightCompIdx 1 q) = ⟨b, y⟩ := by
      rintro a _ rfl x y hxy
      exact congrArg (Sigma.mk a) (Subtype.ext (funext hxy))
    have huniq : Unique (TightCompIdx 1 q) :=
      { default := ⟨Δdiag, ⟨fun _ => q, ⟨fun x hx => by
          exfalso
          have : x = (0, 0, 0) := by
            rcases x with ⟨a, b, c⟩
            simp [Subsingleton.elim a 0, Subsingleton.elim b 0, Subsingleton.elim c 0]
          subst this
          exact hx (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩),
          by simp⟩⟩⟩
        uniq := fun ⟨⟨Δ, hΔne, hΔt⟩, g⟩ => by
          have hΔeq : Δ = Δdiag.1 := by
            ext ⟨a, b, c⟩
            have ha : a = 0 := Subsingleton.elim a 0
            have hb : b = 0 := Subsingleton.elim b 0
            have hc : c = 0 := Subsingleton.elim c 0
            subst ha hb hc
            obtain ⟨⟨a', b', c'⟩, hm⟩ := hΔne
            rw [Subsingleton.elim a' 0, Subsingleton.elim b' 0, Subsingleton.elim c' 0] at hm
            simp [Δdiag, hm]
          refine hsig _ _ (Subtype.ext hΔeq) g _ fun x => ?_
          rcases x with ⟨a, b, c⟩
          have ha : a = 0 := Subsingleton.elim a 0
          have hb : b = 0 := Subsingleton.elim b 0
          have hc : c = 0 := Subsingleton.elim c 0
          subst ha hb hc
          have hsum : ∑ x : Fin 1 × Fin 1 × Fin 1, g.1 x = q := g.2.2
          rw [Fintype.sum_eq_single ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1))] at hsum
          · exact hsum
          · intro y hy; exact absurd (Subsingleton.elim y _) hy }
    exact Fintype.card_unique

end TightTensors

end Papers.lipics_itcs_2025_64
