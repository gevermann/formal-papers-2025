module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04921.CliffordQuot
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Cardinality and Combinatorial Counting Bounds for `GL(n, 𝔽₂)` and `Sp(2n, 𝔽₂)`

This module establishes the self-contained counting formulas and elementary lower/upper bounds
supporting Section 4.3 (`LowerBounds`) of Cleve–Ding–Schaeffer (`arXiv:2510.04921`):
- `card_GL_zmod2`: `|GL(n, 𝔽₂)| = ∏_{i < n} (2^n - 2^i)` and `2^(n^2) < 4 * |GL(n, 𝔽₂)|` (`n ≥ 1`).
- `card_symplectic_zmod2`: `|Sp(2n, 𝔽₂)| = 2^(n^2) * ∏_{j < n} (4^(j+1) - 1)`.
- `card_cliffordQuot_one`: `|CliffordQuot 1| = 24`, and `2^(2n^2 + 3n) < 2 * |CliffordQuot n|`.
- `sum_choose_le_two_pow`: the binomial tail bound `∑_{k=0}^s C(N, k) ≤ 2^(n^2)` for
  `N = d * C(n, 2)` and `s ≤ n^2 / (2 * (1 + log₂ d))`.
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset

/-! ### Cardinality and lower bound for `GL (Fin n) (ZMod 2)` -/

private theorem card_linearIndependent_zmod2 (n : ℕ) :
    ∀ k : ℕ, k ≤ n →
      @Fintype.card {f : Fin k → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) f}
        (let _ : DecidablePred (fun f : Fin k → (Fin n → ZMod 2) =>
            LinearIndependent (ZMod 2) f) := Classical.decPred _; inferInstance) =
        ∏ i : Fin k, (2 ^ n - 2 ^ i.val) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hsub : Unique {f : Fin 0 → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) f} :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
    exact Fintype.card_unique
  | succ k ih =>
    intro hkn
    let _ : DecidablePred (fun f : Fin k → (Fin n → ZMod 2) => LinearIndependent (ZMod 2) f) :=
      Classical.decPred _
    let _ : DecidablePred
        (fun f : Fin (k + 1) → (Fin n → ZMod 2) => LinearIndependent (ZMod 2) f) :=
      Classical.decPred _
    let _ : ∀ g : {g : Fin k → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) g},
        DecidablePred (fun v : Fin n → ZMod 2 => v ∉ Submodule.span (ZMod 2) (Set.range g.1)) :=
      fun _ => Classical.decPred _
    let e : {f : Fin (k + 1) → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) f} ≃
        Σ g : {g : Fin k → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) g},
          {v : Fin n → ZMod 2 // v ∉ Submodule.span (ZMod 2) (Set.range g.1)} :=
      { toFun := fun ⟨f, hf⟩ =>
          ⟨⟨f ∘ Fin.castSucc, hf.comp Fin.castSucc (Fin.castSucc_injective k)⟩,
            ⟨f (Fin.last k), by
              intro hmem
              have hnot := (linearIndependent_iff_notMem_span.mp hf) (Fin.last k)
              apply hnot
              refine Submodule.span_mono ?_ hmem
              rintro _ ⟨i, rfl⟩
              exact ⟨Fin.castSucc i, ⟨trivial, Fin.castSucc_ne_last i⟩, rfl⟩⟩⟩
        invFun := fun ⟨⟨g, hg⟩, ⟨v, hv⟩⟩ =>
          ⟨Fin.snoc g v, by
            rw [Fintype.linearIndependent_iff]
            intro c hc
            rw [Fin.sum_univ_castSucc] at hc
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
            have hlast : c (Fin.last k) = 0 := by
              by_contra hne
              have h1 : c (Fin.last k) = 1 :=
                (zmod2_eq_zero_or_one _).resolve_left hne
              rw [h1, one_smul] at hc
              have hv_eq : v = ∑ i : Fin k, c i.castSucc • g i := by
                funext t
                have ht := congrFun hc t
                simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
                  smul_eq_mul] at ht ⊢
                calc v t = (∑ i : Fin k, c i.castSucc * g i t) + v t +
                      (∑ i : Fin k, c i.castSucc * g i t) := by
                      rw [add_comm _ (v t), add_assoc, CharTwo.add_self_eq_zero, add_zero]
                  _ = ∑ i : Fin k, c i.castSucc * g i t := by rw [ht, zero_add]
              apply hv
              rw [hv_eq]
              exact Submodule.sum_mem _ fun i _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
            rw [hlast, zero_smul, add_zero] at hc
            have hrest := Fintype.linearIndependent_iff.mp hg _ hc
            intro i
            refine Fin.lastCases hlast (fun j => hrest j) i⟩
        left_inv := fun ⟨f, _⟩ => by
          apply Subtype.ext; funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := fun ⟨⟨g, hg⟩, ⟨v, hv⟩⟩ => by
          have hg' : Fin.snoc g v ∘ Fin.castSucc = g := by funext i; simp
          refine Sigma.ext (Subtype.ext hg') ?_
          exact (Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hg'])).mpr (by simp) }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hfiber : ∀ g : {g : Fin k → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) g},
        Fintype.card {v : Fin n → ZMod 2 // v ∉ Submodule.span (ZMod 2) (Set.range g.1)} =
          2 ^ n - 2 ^ k := by
      intro ⟨g, hg⟩
      let S : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range g)
      have hcardS : Fintype.card S = 2 ^ k := by
        let b : Module.Basis (Fin k) (ZMod 2) S := Module.Basis.span hg
        rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hV : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hcomp : Fintype.card {v : Fin n → ZMod 2 // ¬ (v ∈ S)} = 2 ^ n - 2 ^ k := by
        rw [Fintype.card_subtype_compl (fun v : Fin n → ZMod 2 => v ∈ S), hV]
        exact congrArg (2 ^ n - ·) hcardS
      convert hcomp
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ih (by omega),
      Fin.prod_univ_castSucc]
    simp

theorem card_GL_zmod2 (n : ℕ) :
    Fintype.card (GL (Fin n) (ZMod 2)) = ∏ i : Fin n, (2 ^ n - 2 ^ i.val) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  let _ : DecidablePred (fun f : Fin n → (Fin n → ZMod 2) => LinearIndependent (ZMod 2) f) :=
    Classical.decPred _
  let e : GL (Fin n) (ZMod 2) ≃
      {f : Fin n → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) f} :=
    { toFun := fun M =>
        ⟨fun j i => M.val i j, by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hMv : M.val *ᵥ c = 0 := by
            funext i
            have hi := congrFun hc i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
            simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
          have hc0 : c = 0 := by
            calc c = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ c := (Matrix.one_mulVec c).symm
              _ = (M.inv * M.val) *ᵥ c := by rw [M.inv_val]
              _ = M.inv *ᵥ (M.val *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = 0 := by rw [hMv, Matrix.mulVec_zero]
          intro i; exact congrFun hc0 i⟩
      invFun := fun ⟨f, hf⟩ =>
        let M : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => f j i
        have hinj : Function.Injective M.mulVecLin := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          have hlin : ∑ j : Fin n, v j • f j = 0 := by
            funext i
            have hi : (M *ᵥ v) i = 0 := congrFun hv i
            simp only [Matrix.mulVec, dotProduct, M] at hi
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
          funext j
          exact Fintype.linearIndependent_iff.mp hf _ hlin j
        have hsurj : Function.Surjective M.mulVecLin := Finite.injective_iff_surjective.mp hinj
        let le : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
          LinearEquiv.ofBijective M.mulVecLin ⟨hinj, hsurj⟩
        let Minv : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' le.symm.toLinearMap
        have h1 : M * Minv = 1 := by
          apply Matrix.toLin'.injective
          rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
          exact LinearMap.ext fun v => le.apply_symm_apply v
        have h2 : Minv * M = 1 := _root_.mul_eq_one_comm.mp h1
        ⟨M, Minv, h1, h2⟩
      left_inv := fun M => by apply Units.ext; ext i j; rfl
      right_inv := fun ⟨f, _⟩ => by apply Subtype.ext; funext j i; rfl }
  rw [Fintype.card_congr e]
  exact card_linearIndependent_zmod2 n n (le_refl n)

/-- Elementary Weierstrass lower bound `4 * |GL(n, 𝔽₂)| > 2^(n^2)` for all `n ≥ 1`. -/
theorem card_GL_zmod2_lower {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n * n) < 4 * Fintype.card (GL (Fin n) (ZMod 2)) := by
  rw [card_GL_zmod2]
  -- Factor `∏_{i < n} (2^n - 2^i) = (∏_{i < n} 2^i) * (∏_{j < n} (2^(j+1) - 1))`.
  have hfact : (∏ i : Fin n, (2 ^ n - 2 ^ i.val)) =
      (∏ i ∈ Finset.range n, 2 ^ i) * (∏ j ∈ Finset.range n, (2 ^ (j + 1) - 1)) := by
    rw [Fin.prod_univ_eq_prod_range (fun i => 2 ^ n - 2 ^ i)]
    have hsplit : ∀ i ∈ Finset.range n, 2 ^ n - 2 ^ i = 2 ^ i * (2 ^ (n - i) - 1) := by
      intro i hi
      have hlt : i < n := Finset.mem_range.mp hi
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
    congr 1
    -- Reverse index `j = n - 1 - i`.
    refine Finset.prod_nbij (fun i => n - 1 - i) (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_)
      (fun j hj => ?_) (fun i hi => ?_)
    · rw [Finset.mem_range] at hi ⊢; omega
    · rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂; dsimp only at h; omega
    · rw [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨n - 1 - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · rw [Finset.mem_range] at hi
      have : n - i = n - 1 - i + 1 := by omega
      rw [this]
  have hpow : (∏ i ∈ Finset.range n, 2 ^ i) * (∏ j ∈ Finset.range n, 2 ^ (j + 1)) =
      2 ^ (n * n) := by
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ i ∈ Finset.range n, 2 ^ i * 2 ^ (i + 1) = 2 ^ (2 * i + 1) := by
      intro i _; rw [← pow_add]; congr 1; omega
    rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
    congr 1
    clear hn hfact hterm
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; ring
  -- Inductively prove `4 * 2^m * ∏_{j<m} (2^(j+1)-1) ≥ (2^m + 2) * ∏_{j<m} 2^(j+1)` for `m ≥ 1`.
  have hind : ∀ m : ℕ, 1 ≤ m →
      (2 ^ m + 2) * (∏ j ∈ Finset.range m, 2 ^ (j + 1)) ≤
        4 * 2 ^ m * (∏ j ∈ Finset.range m, (2 ^ (j + 1) - 1)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ r =>
        have hk1 : 1 ≤ r + 1 := by omega
        have hprev := ih hk1
        conv_lhs => rw [Finset.prod_range_succ]
        conv_rhs => rw [Finset.prod_range_succ]
        set x := 2 ^ (r + 1)
        set R := ∏ j ∈ Finset.range (r + 1), (2 ^ (j + 1) - 1)
        set S := ∏ j ∈ Finset.range (r + 1), 2 ^ (j + 1)
        have hx : 2 ≤ x := by
          change 2 ≤ 2 ^ (r + 1)
          exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        have hx2 : 2 ^ (r + 1 + 1) = 2 * x := by
          change 2 ^ (r + 1 + 1) = 2 * 2 ^ (r + 1); rw [pow_succ']
        rw [hx2]
        have hstep1 : (2 * x + 2) * (S * (2 * x)) ≤ 2 * (2 * x - 1) * ((x + 2) * S) := by
          have hcoeff : (2 * x + 2) * (2 * x) ≤ 2 * (2 * x - 1) * (x + 2) := by
            zify [show 1 ≤ 2 * x by omega]; nlinarith
          calc (2 * x + 2) * (S * (2 * x)) = ((2 * x + 2) * (2 * x)) * S := by ring
            _ ≤ (2 * (2 * x - 1) * (x + 2)) * S := Nat.mul_le_mul_right S hcoeff
            _ = 2 * (2 * x - 1) * ((x + 2) * S) := by ring
        calc (2 * x + 2) * (S * (2 * x))
            ≤ 2 * (2 * x - 1) * ((x + 2) * S) := hstep1
          _ ≤ 2 * (2 * x - 1) * (4 * x * R) := Nat.mul_le_mul_left _ hprev
          _ = 4 * (2 * x) * (R * (2 * x - 1)) := by ring
  have h1 := hind n hn
  have hposS : 0 < ∏ j ∈ Finset.range n, 2 ^ (j + 1) :=
    Finset.prod_pos fun _ _ => Nat.pow_pos (by decide)
  have hstrict : 2 ^ n * (∏ j ∈ Finset.range n, 2 ^ (j + 1)) <
      4 * 2 ^ n * (∏ j ∈ Finset.range n, (2 ^ (j + 1) - 1)) := by
    have : 2 ^ n * (∏ j ∈ Finset.range n, 2 ^ (j + 1)) <
        (2 ^ n + 2) * (∏ j ∈ Finset.range n, 2 ^ (j + 1)) := by nlinarith
    exact lt_of_lt_of_le this h1
  have hstrict' : (∏ j ∈ Finset.range n, 2 ^ (j + 1)) <
      4 * (∏ j ∈ Finset.range n, (2 ^ (j + 1) - 1)) := by
    have h2n : 0 < 2 ^ n := Nat.pow_pos (by decide)
    nlinarith
  have hposA : 0 < ∏ i ∈ Finset.range n, 2 ^ i :=
    Finset.prod_pos fun _ _ => Nat.pow_pos (by decide)
  rw [hfact, ← hpow]
  calc (∏ i ∈ Finset.range n, 2 ^ i) * (∏ j ∈ Finset.range n, 2 ^ (j + 1))
      < (∏ i ∈ Finset.range n, 2 ^ i) * (4 * ∏ j ∈ Finset.range n, (2 ^ (j + 1) - 1)) :=
        Nat.mul_lt_mul_of_pos_left hstrict' hposA
    _ = 4 * ((∏ i ∈ Finset.range n, 2 ^ i) * (∏ j ∈ Finset.range n, (2 ^ (j + 1) - 1))) := by ring

/-! ### Cardinality and lower bound for `Sp(2n, 𝔽₂)` and `CliffordQuot n` -/

/-- The standard symplectic alternating bilinear form on `Fin (n + n) → ZMod 2`. -/
private def sympForm {n : ℕ} (u v : Fin (n + n) → ZMod 2) : ZMod 2 :=
  u ⬝ᵥ ((swapBlocksGL n).val *ᵥ v)

private theorem sympForm_symm {n : ℕ} (u v : Fin (n + n) → ZMod 2) :
    sympForm u v = sympForm v u := by
  have hT : (swapBlocksGL n).valᵀ = (swapBlocksGL n).val := by
    rw [swapBlocksGL_val, fromBlocksFin_transpose, Matrix.transpose_zero, Matrix.transpose_one]
  rw [sympForm, sympForm, dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hT]

private theorem sympForm_self {n : ℕ} (u : Fin (n + n) → ZMod 2) : sympForm u u = 0 := by
  rw [sympForm, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have h1 : ∀ i : Fin n,
      ((swapBlocksGL n).val *ᵥ u) (finSumFinEquiv (Sum.inl i)) =
        u (finSumFinEquiv (Sum.inr i)) := by
    intro i
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    have hL : (∑ j : Fin n, (swapBlocksGL n).val (finSumFinEquiv (Sum.inl i))
        (finSumFinEquiv (Sum.inl j)) * u (finSumFinEquiv (Sum.inl j))) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      simp only [swapBlocksGL_val, fromBlocksFin_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, zero_mul]
    have hR : (∑ j : Fin n, (swapBlocksGL n).val (finSumFinEquiv (Sum.inl i))
        (finSumFinEquiv (Sum.inr j)) * u (finSumFinEquiv (Sum.inr j))) =
        u (finSumFinEquiv (Sum.inr i)) := by
      rw [Finset.sum_eq_single i]
      · simp only [swapBlocksGL_val, fromBlocksFin_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq, one_mul]
      · intro j _ hj
        simp only [swapBlocksGL_val, fromBlocksFin_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.one_apply_ne (Ne.symm hj), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hL, zero_add, hR]
  have h2 : ∀ i : Fin n,
      ((swapBlocksGL n).val *ᵥ u) (finSumFinEquiv (Sum.inr i)) =
        u (finSumFinEquiv (Sum.inl i)) := by
    intro i
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    have hR : (∑ j : Fin n, (swapBlocksGL n).val (finSumFinEquiv (Sum.inr i))
        (finSumFinEquiv (Sum.inr j)) * u (finSumFinEquiv (Sum.inr j))) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      simp only [swapBlocksGL_val, fromBlocksFin_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul]
    have hL : (∑ j : Fin n, (swapBlocksGL n).val (finSumFinEquiv (Sum.inr i))
        (finSumFinEquiv (Sum.inl j)) * u (finSumFinEquiv (Sum.inl j))) =
        u (finSumFinEquiv (Sum.inl i)) := by
      rw [Finset.sum_eq_single i]
      · simp only [swapBlocksGL_val, fromBlocksFin_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq, one_mul]
      · intro j _ hj
        simp only [swapBlocksGL_val, fromBlocksFin_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.one_apply_ne (Ne.symm hj), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hR, add_zero, hL]
  simp_rw [h1, h2]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro i _
  rw [mul_comm (u (finSumFinEquiv (Sum.inr i))), CharTwo.add_self_eq_zero]

private theorem sympForm_add_left {n : ℕ} (u₁ u₂ v : Fin (n + n) → ZMod 2) :
    sympForm (u₁ + u₂) v = sympForm u₁ v + sympForm u₂ v := by
  simp [sympForm, add_dotProduct]

private theorem sympForm_add_right {n : ℕ} (u v₁ v₂ : Fin (n + n) → ZMod 2) :
    sympForm u (v₁ + v₂) = sympForm u v₁ + sympForm u v₂ := by
  simp [sympForm, Matrix.mulVec_add, dotProduct_add]

private theorem sympForm_smul_left {n : ℕ} (c : ZMod 2) (u v : Fin (n + n) → ZMod 2) :
    sympForm (c • u) v = c * sympForm u v := by
  simp [sympForm, smul_dotProduct]

private theorem sympForm_smul_right {n : ℕ} (c : ZMod 2) (u v : Fin (n + n) → ZMod 2) :
    sympForm u (c • v) = c * sympForm u v := by
  simp [sympForm, Matrix.mulVec_smul, dotProduct_smul]

private theorem sympForm_mulVec_of_isSymplectic {n : ℕ}
    {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)} (hM : IsSymplectic M)
    (u v : Fin (n + n) → ZMod 2) :
    sympForm (M *ᵥ u) (M *ᵥ v) = sympForm u v := by
  rw [sympForm, sympForm]
  calc (M *ᵥ u) ⬝ᵥ ((swapBlocksGL n).val *ᵥ (M *ᵥ v))
      = u ⬝ᵥ (Mᵀ *ᵥ ((swapBlocksGL n).val *ᵥ (M *ᵥ v))) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    _ = u ⬝ᵥ ((Mᵀ * (swapBlocksGL n).val * M) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = u ⬝ᵥ ((swapBlocksGL n).val *ᵥ v) := by rw [(isSymplectic_iff M).mp hM]

private theorem isSymplectic_iff_sympForm {n : ℕ}
    (M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2)) :
    IsSymplectic M ↔ ∀ i j : Fin (n + n),
      sympForm (fun k => M k i) (fun k => M k j) = (swapBlocksGL n).val i j := by
  constructor
  · intro hM i j
    have h1 := sympForm_mulVec_of_isSymplectic hM (Pi.single i 1) (Pi.single j 1)
    have hcol : ∀ t, M *ᵥ Pi.single t 1 = fun k => M k t := fun t => by
      funext k; simp
    rw [hcol i, hcol j] at h1
    rw [h1, sympForm, Matrix.mulVec_single_one]
    simp
  · intro h
    rw [isSymplectic_iff]
    ext i j
    have hij := h i j
    rw [sympForm] at hij
    rw [← hij, Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Symplectic transvection matrix `T_v(x) = x + sympForm v x • v`. -/
private def sympTransvection {n : ℕ} (v : Fin (n + n) → ZMod 2) :
    Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2) :=
  1 + Matrix.of fun i j => v i * ((swapBlocksGL n).val *ᵥ v) j

private theorem sympTransvection_mulVec {n : ℕ} (v x : Fin (n + n) → ZMod 2) :
    sympTransvection v *ᵥ x = x + sympForm v x • v := by
  funext i
  simp only [sympTransvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  congr 1
  rw [sympForm_symm, sympForm, Matrix.mulVec, dotProduct, dotProduct]
  simp only [Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  rw [mul_comm (v i)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem isSymplectic_sympTransvection {n : ℕ} (v : Fin (n + n) → ZMod 2) :
    IsSymplectic (sympTransvection v) := by
  rw [isSymplectic_iff_sympForm]
  intro i j
  have hcol : ∀ t, (fun k => sympTransvection v k t) =
      sympTransvection v *ᵥ Pi.single t 1 := fun t => by
    funext k; simp
  rw [hcol i, hcol j, sympTransvection_mulVec, sympTransvection_mulVec]
  rw [sympForm_add_left, sympForm_add_right, sympForm_add_right,
    sympForm_smul_left, sympForm_smul_right, sympForm_smul_left, sympForm_smul_right,
    sympForm_self, mul_zero, mul_zero, add_zero, sympForm_symm (Pi.single i 1) v,
    add_assoc, mul_comm (sympForm v (Pi.single j 1)), zmod2_add_self, add_zero]
  rw [sympForm, Matrix.mulVec_single_one, single_dotProduct]
  simp

/-- Transitivity of `Sp(2n, 𝔽₂)` on pairs `(u, w)` with `sympForm u w = 1`. -/
private theorem exists_symplectic_mapping_first_pair {n : ℕ}
    (u w : Fin ((n + 1) + (n + 1)) → ZMod 2) (huw : sympForm u w = 1) :
    ∃ M : Matrix (Fin ((n + 1) + (n + 1))) (Fin ((n + 1) + (n + 1))) (ZMod 2),
      IsSymplectic M ∧
      M *ᵥ Pi.single (finSumFinEquiv (Sum.inl (0 : Fin (n + 1)))) 1 = u ∧
      M *ᵥ Pi.single (finSumFinEquiv (Sum.inr (0 : Fin (n + 1)))) 1 = w := by
  let e0 : Fin ((n + 1) + (n + 1)) → ZMod 2 :=
    Pi.single (finSumFinEquiv (Sum.inl (0 : Fin (n + 1)))) 1
  let f0 : Fin ((n + 1) + (n + 1)) → ZMod 2 :=
    Pi.single (finSumFinEquiv (Sum.inr (0 : Fin (n + 1)))) 1
  have he0f0 : sympForm e0 f0 = 1 := by
    rw [sympForm, Matrix.mulVec_single_one, single_dotProduct]
    simp only [Matrix.col_apply, one_mul, swapBlocksGL_val, fromBlocksFin_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq]
  -- Step 1: map `e0 ↦ u` via at most 2 transvections.
  have hstep1 : ∃ M₁, IsSymplectic M₁ ∧ M₁ *ᵥ e0 = u := by
    by_cases heq : e0 = u
    · exact ⟨1, isSymplectic_one _, by rw [Matrix.one_mulVec, heq]⟩
    · rcases zmod2_eq_zero_or_one (sympForm e0 u) with h0 | h1
      · -- Find `z` with `sympForm e0 z = 1` and `sympForm u z = 1`.
        have hu_ne : u ≠ 0 := by
          intro hu0; rw [hu0, sympForm, zero_dotProduct] at huw; exact zero_ne_one huw
        have hnz : ∃ z, sympForm e0 z = 1 ∧ sympForm u z = 1 := by
          by_cases huf0 : sympForm u f0 = 1
          · exact ⟨f0, he0f0, huf0⟩
          · have huf0_0 : sympForm u f0 = 0 :=
              (zmod2_eq_zero_or_one _).resolve_right huf0
            by_cases hwe0 : sympForm e0 w = 1
            · exact ⟨w, hwe0, huw⟩
            · have hwe0_0 : sympForm e0 w = 0 :=
                (zmod2_eq_zero_or_one _).resolve_right hwe0
              refine ⟨f0 + w, ?_, ?_⟩
              · rw [sympForm_add_right, he0f0, hwe0_0, add_zero]
              · rw [sympForm_add_right, huf0_0, huw, zero_add]
        rcases hnz with ⟨z, hz1, hz2⟩
        refine ⟨sympTransvection (z + u) * sympTransvection (e0 + z),
          (isSymplectic_sympTransvection _).mul (isSymplectic_sympTransvection _), ?_⟩
        rw [← Matrix.mulVec_mulVec, sympTransvection_mulVec, sympTransvection_mulVec]
        have h1' : sympForm (e0 + z) e0 = 1 := by
          rw [sympForm_add_left, sympForm_self, zero_add, sympForm_symm, hz1]
        rw [h1', one_smul]
        have hsum1 : e0 + (e0 + z) = z := by
          funext k; simp only [Pi.add_apply]
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        rw [hsum1]
        have h2' : sympForm (z + u) z = 1 := by
          rw [sympForm_add_left, sympForm_self, zero_add, hz2]
        rw [h2', one_smul]
        funext k; simp only [Pi.add_apply]
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      · refine ⟨sympTransvection (e0 + u), isSymplectic_sympTransvection _, ?_⟩
        rw [sympTransvection_mulVec]
        have h1' : sympForm (e0 + u) e0 = 1 := by
          rw [sympForm_add_left, sympForm_self, zero_add, sympForm_symm, h1]
        rw [h1', one_smul]
        funext k; simp only [Pi.add_apply]
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rcases hstep1 with ⟨M₁, hM₁, hM₁e0⟩
  -- Step 2: fix `e0` and map `f0 ↦ w' := M₁⁻¹ *ᵥ w`.
  let w' : Fin ((n + 1) + (n + 1)) → ZMod 2 :=
    ((swapBlocksGL (n + 1)).val * M₁ᵀ * (swapBlocksGL (n + 1)).val) *ᵥ w
  have hM₁w' : M₁ *ᵥ w' = w := by
    dsimp only [w']; rw [Matrix.mulVec_mulVec, hM₁.mul_inv, Matrix.one_mulVec]
  have he0w' : sympForm e0 w' = 1 := by
    rw [← sympForm_mulVec_of_isSymplectic hM₁, hM₁e0, hM₁w', huw]
  have hstep2 : ∃ M₂, IsSymplectic M₂ ∧ M₂ *ᵥ e0 = e0 ∧ M₂ *ᵥ f0 = w' := by
    by_cases hwf : f0 = w'
    · exact ⟨1, isSymplectic_one _, Matrix.one_mulVec _, by rw [Matrix.one_mulVec, hwf]⟩
    · rcases zmod2_eq_zero_or_one (sympForm f0 w') with h0 | h1
      · let z := e0 + w'
        refine ⟨sympTransvection (z + w') * sympTransvection (f0 + z),
          (isSymplectic_sympTransvection _).mul (isSymplectic_sympTransvection _), ?_, ?_⟩
        · rw [← Matrix.mulVec_mulVec, sympTransvection_mulVec, sympTransvection_mulVec]
          have ha : sympForm (f0 + z) e0 = 0 := by
            rw [sympForm_add_left, sympForm_symm f0 e0, he0f0, sympForm_add_left, sympForm_self,
              zero_add, sympForm_symm w' e0, he0w', CharTwo.add_self_eq_zero]
          have hb : sympForm (z + w') e0 = 0 := by
            have hzw : z + w' = e0 := by
              funext k; simp only [z, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
            rw [hzw, sympForm_self]
          rw [ha, zero_smul, add_zero, hb, zero_smul, add_zero]
        · rw [← Matrix.mulVec_mulVec, sympTransvection_mulVec, sympTransvection_mulVec]
          have ha : sympForm (f0 + z) f0 = 1 := by
            rw [sympForm_add_left, sympForm_self, zero_add, sympForm_add_left, he0f0,
              sympForm_symm w' f0, h0, add_zero]
          rw [ha, one_smul]
          have hsum1 : f0 + (f0 + z) = z := by
            funext k; simp only [Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
          rw [hsum1]
          have hb : sympForm (z + w') z = 1 := by
            have hzw : z + w' = e0 := by
              funext k; simp only [z, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
            rw [hzw, sympForm_add_right, sympForm_self, zero_add, he0w']
          rw [hb, one_smul]
          funext k; simp only [Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      · refine ⟨sympTransvection (f0 + w'), isSymplectic_sympTransvection _, ?_, ?_⟩
        · rw [sympTransvection_mulVec]
          have ha : sympForm (f0 + w') e0 = 0 := by
            rw [sympForm_add_left, sympForm_symm f0 e0, he0f0, sympForm_symm w' e0, he0w',
              CharTwo.add_self_eq_zero]
          rw [ha, zero_smul, add_zero]
        · rw [sympTransvection_mulVec]
          have ha : sympForm (f0 + w') f0 = 1 := by
            rw [sympForm_add_left, sympForm_self, zero_add, sympForm_symm, h1]
          rw [ha, one_smul]
          funext k; simp only [Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rcases hstep2 with ⟨M₂, hM₂, hM₂e0, hM₂f0⟩
  refine ⟨M₁ * M₂, hM₁.mul hM₂, ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, hM₂e0, hM₁e0]
  · rw [← Matrix.mulVec_mulVec, hM₂f0, hM₁w']

/-- Cardinality of `Sp(2n, 𝔽₂)`: `|Sp(2n, 𝔽₂)| = 2^(n^2) * ∏_{j < n} (4^(j+1) - 1)`. -/
theorem card_symplectic_zmod2 (n : ℕ) :
    @Fintype.card {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2) // IsSymplectic M}
      (let _ : DecidablePred (IsSymplectic (n := n)) := Classical.decPred _; inferInstance) =
      2 ^ (n * n) * ∏ j ∈ Finset.range n, (4 ^ (j + 1) - 1) := by
  classical
  induction n with
  | zero =>
    simp only [Nat.zero_mul, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one]
    have huniq : Unique {M : Matrix (Fin (0 + 0)) (Fin (0 + 0)) (ZMod 2) // IsSymplectic M} :=
      { default := ⟨1, isSymplectic_one 0⟩
        uniq := fun ⟨M, _⟩ => Subtype.ext (by ext i; exact Fin.elim0 i) }
    exact Fintype.card_unique
  | succ n ih =>
    let _ : DecidablePred (IsSymplectic (n := n)) := Classical.decPred _
    let _ : DecidablePred (IsSymplectic (n := n + 1)) := Classical.decPred _
    let V := Fin ((n + 1) + (n + 1)) → ZMod 2
    let idx0L : Fin ((n + 1) + (n + 1)) := finSumFinEquiv (Sum.inl (0 : Fin (n + 1)))
    let idx0R : Fin ((n + 1) + (n + 1)) := finSumFinEquiv (Sum.inr (0 : Fin (n + 1)))
    let Pair := {p : V × V // sympForm p.1 p.2 = 1}
    let _ : DecidablePred (fun p : V × V => sympForm p.1 p.2 = 1) := Classical.decPred _
    -- Step A: Count `Pair`: `(4^(n+1) - 1) * 2^(2*n + 1)`.
    have hcard_pair : Fintype.card Pair = (4 ^ (n + 1) - 1) * 2 ^ (2 * n + 1) := by
      let _ : DecidablePred (fun u : V => u ≠ 0) := Classical.decPred _
      let _ : ∀ u : {u : V // u ≠ 0}, DecidablePred (fun w : V => sympForm u.1 w = 1) :=
        fun _ => Classical.decPred _
      let eP : Pair ≃ Σ u : {u : V // u ≠ 0}, {w : V // sympForm u.1 w = 1} :=
        { toFun := fun ⟨⟨u, w⟩, h⟩ =>
            ⟨⟨u, fun hu0 => by rw [hu0, sympForm, zero_dotProduct] at h; exact zero_ne_one h⟩,
              ⟨w, h⟩⟩
          invFun := fun ⟨⟨u, _⟩, ⟨w, h⟩⟩ => ⟨⟨u, w⟩, h⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [Fintype.card_congr eP, Fintype.card_sigma]
      have hfib : ∀ u : {u : V // u ≠ 0},
          Fintype.card {w : V // sympForm u.1 w = 1} = 2 ^ (2 * n + 1) := by
        intro ⟨u, hu⟩
        have hnz : ∃ w₀ : V, sympForm u w₀ = 1 := by
          have hΩu : (swapBlocksGL (n + 1)).val *ᵥ u ≠ 0 := by
            intro h0
            apply hu
            calc u = (1 : Matrix _ _ (ZMod 2)) *ᵥ u := (Matrix.one_mulVec u).symm
              _ = ((swapBlocksGL (n + 1)).val * (swapBlocksGL (n + 1)).val) *ᵥ u := by
                  rw [swapBlocksGL_val_mul_self]
              _ = (swapBlocksGL (n + 1)).val *ᵥ ((swapBlocksGL (n + 1)).val *ᵥ u) :=
                  (Matrix.mulVec_mulVec _ _ _).symm
              _ = 0 := by rw [h0, Matrix.mulVec_zero]
          have hex : ∃ k, ((swapBlocksGL (n + 1)).val *ᵥ u) k ≠ 0 :=
            Function.ne_iff.mp hΩu
          rcases hex with ⟨k, hk⟩
          refine ⟨Pi.single k 1, ?_⟩
          rw [sympForm_symm, sympForm, single_dotProduct, one_mul]
          exact (zmod2_eq_zero_or_one _).resolve_left hk
        rcases hnz with ⟨w₀, hw₀⟩
        let _ : DecidablePred (fun w : V => sympForm u w = 0) := Classical.decPred _
        let e01 : {w : V // sympForm u w = 0} ≃ {w : V // sympForm u w = 1} :=
          { toFun := fun ⟨w, hw⟩ => ⟨w + w₀, by rw [sympForm_add_right, hw, hw₀, zero_add]⟩
            invFun := fun ⟨w, hw⟩ => ⟨w + w₀, by
              rw [sympForm_add_right, hw, hw₀, CharTwo.add_self_eq_zero]⟩
            left_inv := fun ⟨w, _⟩ => Subtype.ext (by
              funext k; change w k + w₀ k + w₀ k = w k
              rw [add_assoc, zmod2_add_self, add_zero])
            right_inv := fun ⟨w, _⟩ => Subtype.ext (by
              funext k; change w k + w₀ k + w₀ k = w k
              rw [add_assoc, zmod2_add_self, add_zero]) }
        have htot : Fintype.card {w : V // sympForm u w ≠ 1} =
            Fintype.card V - Fintype.card {w : V // sympForm u w = 1} :=
          Fintype.card_subtype_compl (fun w : V => sympForm u w = 1)
        have hle : Fintype.card {w : V // sympForm u w = 1} ≤ Fintype.card V :=
          Fintype.card_subtype_le _
        have hne_eq : Fintype.card {w : V // sympForm u w ≠ 1} =
            Fintype.card {w : V // sympForm u w = 0} := by
          refine Fintype.card_congr
            { toFun := fun ⟨w, hw⟩ => ⟨w, (zmod2_eq_zero_or_one _).resolve_right hw⟩
              invFun := fun ⟨w, hw⟩ => ⟨w, by rw [hw]; exact zero_ne_one⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        have hVcard : Fintype.card V = 2 * 2 ^ (2 * n + 1) := by
          rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_succ']
          congr 1; omega
        have heq := Fintype.card_congr e01
        have h1 : Fintype.card {w : V // sympForm u w = 1} = 2 ^ (2 * n + 1) := by omega
        convert h1
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hcard_nz : Fintype.card {u : V // u ≠ 0} = 4 ^ (n + 1) - 1 := by
        have hVcard : Fintype.card V = 4 ^ (n + 1) := by
          rw [Fintype.card_fun, ZMod.card, Fintype.card_fin,
            show (n + 1) + (n + 1) = 2 * (n + 1) by omega, pow_mul]
          norm_num
        have hsplit : Fintype.card {u : V // u ≠ 0} =
            Fintype.card V - Fintype.card {u : V // u = 0} :=
          Fintype.card_subtype_compl (fun u : V => u = 0)
        have h0 : Fintype.card {u : V // u = 0} = 1 := by
          have : Unique {u : V // u = 0} := ⟨⟨⟨0, rfl⟩⟩, fun ⟨_, h⟩ => Subtype.ext h⟩
          exact Fintype.card_unique
        rw [hsplit, hVcard, h0]
      rw [hcard_nz]
    -- Step B: Bijection between stabilizer of `(e0, f0)` and `Sp(2n, 𝔽₂)`.
    let e0 : V := Pi.single idx0L 1
    let f0 : V := Pi.single idx0R 1
    let Stab := {N : Matrix (Fin ((n + 1) + (n + 1))) (Fin ((n + 1) + (n + 1))) (ZMod 2) //
      IsSymplectic N ∧ (fun k => N k idx0L) = e0 ∧ (fun k => N k idx0R) = f0}
    let _ : DecidablePred
        (fun N : Matrix (Fin ((n + 1) + (n + 1))) (Fin ((n + 1) + (n + 1))) (ZMod 2) =>
          IsSymplectic N ∧ (fun k => N k idx0L) = e0 ∧ (fun k => N k idx0R) = f0) :=
      Classical.decPred _
    -- Embedding `Fin (n + n) ↪ Fin ((n + 1) + (n + 1))` skipping `idx0L` and `idx0R`.
    let emb : Fin (n + n) → Fin ((n + 1) + (n + 1)) := fun k =>
      match finSumFinEquiv.symm k with
      | Sum.inl i => finSumFinEquiv (Sum.inl i.succ)
      | Sum.inr i => finSumFinEquiv (Sum.inr i.succ)
    have hemb_inj : Function.Injective emb := by
      intro k₁ k₂ h
      apply finSumFinEquiv.symm.injective
      dsimp only [emb] at h
      cases h1 : finSumFinEquiv.symm k₁ with
      | inl i₁ =>
        cases h2 : finSumFinEquiv.symm k₂ with
        | inl i₂ =>
          rw [h1, h2] at h
          have hi := Fin.succ_injective _ (Sum.inl.inj (finSumFinEquiv.injective h))
          rw [hi]
        | inr i₂ =>
          rw [h1, h2] at h; exact absurd (finSumFinEquiv.injective h) Sum.inl_ne_inr
      | inr i₁ =>
        cases h2 : finSumFinEquiv.symm k₂ with
        | inl i₂ =>
          rw [h1, h2] at h; exact absurd (finSumFinEquiv.injective h) Sum.inr_ne_inl
        | inr i₂ =>
          rw [h1, h2] at h
          have hi := Fin.succ_injective _ (Sum.inr.inj (finSumFinEquiv.injective h))
          rw [hi]
    have hemb_ne_L : ∀ k, emb k ≠ idx0L := by
      intro k h; dsimp only [emb, idx0L] at h
      cases hk : finSumFinEquiv.symm k with
      | inl i =>
        rw [hk] at h; exact Fin.succ_ne_zero i (Sum.inl.inj (finSumFinEquiv.injective h))
      | inr i =>
        rw [hk] at h; exact Sum.inr_ne_inl (finSumFinEquiv.injective h)
    have hemb_ne_R : ∀ k, emb k ≠ idx0R := by
      intro k h; dsimp only [emb, idx0R] at h
      cases hk : finSumFinEquiv.symm k with
      | inl i =>
        rw [hk] at h; exact Sum.inl_ne_inr (finSumFinEquiv.injective h)
      | inr i =>
        rw [hk] at h; exact Fin.succ_ne_zero i (Sum.inr.inj (finSumFinEquiv.injective h))
    have hidx_ne : idx0L ≠ idx0R := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
    have hΩ_emb : ∀ k₁ k₂ : Fin (n + n),
        (swapBlocksGL (n + 1)).val (emb k₁) (emb k₂) = (swapBlocksGL n).val k₁ k₂ := by
      intro k₁ k₂
      dsimp only [emb]
      rw [swapBlocksGL_val, swapBlocksGL_val, fromBlocksFin_apply, fromBlocksFin_apply]
      cases h1 : finSumFinEquiv.symm k₁ with
      | inl i₁ =>
        cases h2 : finSumFinEquiv.symm k₂ with
        | inl i₂ => simp only [Equiv.symm_apply_apply]; rfl
        | inr i₂ =>
          simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
            Fin.succ_inj]
      | inr i₁ =>
        cases h2 : finSumFinEquiv.symm k₂ with
        | inl i₂ =>
          simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.one_apply,
            Fin.succ_inj]
        | inr i₂ => simp only [Equiv.symm_apply_apply]; rfl
    -- Helper: lift `M : Sp(2n)` to `Stab` and restrict `N : Stab` to `Sp(2n)`.
    let liftMat : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2) →
        Matrix (Fin ((n + 1) + (n + 1))) (Fin ((n + 1) + (n + 1))) (ZMod 2) := fun M r c =>
      match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
      | Sum.inl i, Sum.inl j =>
          Fin.cases (Fin.cases 1 (fun _ => 0) j)
            (fun i' => Fin.cases 0 (fun j' =>
              M (finSumFinEquiv (Sum.inl i')) (finSumFinEquiv (Sum.inl j'))) j) i
      | Sum.inl i, Sum.inr j =>
          Fin.cases 0 (fun i' => Fin.cases 0 (fun j' =>
            M (finSumFinEquiv (Sum.inl i')) (finSumFinEquiv (Sum.inr j'))) j) i
      | Sum.inr i, Sum.inl j =>
          Fin.cases 0 (fun i' => Fin.cases 0 (fun j' =>
            M (finSumFinEquiv (Sum.inr i')) (finSumFinEquiv (Sum.inl j'))) j) i
      | Sum.inr i, Sum.inr j =>
          Fin.cases (Fin.cases 1 (fun _ => 0) j)
            (fun i' => Fin.cases 0 (fun j' =>
              M (finSumFinEquiv (Sum.inr i')) (finSumFinEquiv (Sum.inr j'))) j) i
    have hlift_emb : ∀ M r c, liftMat M (emb r) (emb c) = M r c := by
      intro M r c
      dsimp only [liftMat, emb]
      cases hr : finSumFinEquiv.symm r with
      | inl i =>
        have hr' : r = finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp hr
        cases hc : finSumFinEquiv.symm c with
        | inl j =>
          have hc' : c = finSumFinEquiv (Sum.inl j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hc
          simp only [Equiv.symm_apply_apply, hr', hc']; rfl
        | inr j =>
          have hc' : c = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hc
          simp only [Equiv.symm_apply_apply, hr', hc']; rfl
      | inr i =>
        have hr' : r = finSumFinEquiv (Sum.inr i) := (Equiv.symm_apply_eq finSumFinEquiv).mp hr
        cases hc : finSumFinEquiv.symm c with
        | inl j =>
          have hc' : c = finSumFinEquiv (Sum.inl j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hc
          simp only [Equiv.symm_apply_apply, hr', hc']; rfl
        | inr j =>
          have hc' : c = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hc
          simp only [Equiv.symm_apply_apply, hr', hc']; rfl
    have hstab_row0 : ∀ (N : Stab),
        (∀ c, c ≠ idx0L → N.1 idx0L c = 0) ∧ (∀ c, c ≠ idx0R → N.1 idx0R c = 0) := by
      rintro ⟨N, hN, hNL, hNR⟩
      have hcol := (isSymplectic_iff_sympForm N).mp hN
      constructor
      · intro c hc
        have h1 := hcol idx0R c
        rw [hNR] at h1
        have hL : sympForm f0 (fun k => N k c) = N idx0L c := by
          rw [sympForm, single_dotProduct, one_mul, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single idx0L]
          · simp only [idx0L, idx0R, swapBlocksGL_val, fromBlocksFin_apply,
              Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq, one_mul]
          · intro k _ hk
            have : (swapBlocksGL (n + 1)).val idx0R k = 0 := by
              rw [swapBlocksGL_val, fromBlocksFin_apply]; simp only [idx0R, Equiv.symm_apply_apply]
              cases hk' : finSumFinEquiv.symm k with
              | inl i =>
                have hi0 : i ≠ 0 := fun h => by
                  have hkeq : k = finSumFinEquiv (Sum.inl i) :=
                    (Equiv.symm_apply_eq finSumFinEquiv).mp hk'
                  rw [h] at hkeq; exact hk hkeq
                simp only [Matrix.fromBlocks_apply₂₁, Matrix.one_apply_ne (Ne.symm hi0)]
              | inr i => simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
            rw [this, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hL] at h1
        change N idx0L c = 0
        rw [h1, swapBlocksGL_val, fromBlocksFin_apply]
        simp only [idx0R, Equiv.symm_apply_apply]
        cases hc' : finSumFinEquiv.symm c with
        | inl i =>
          have hi0 : i ≠ 0 := fun h => by
            have hceq : c = finSumFinEquiv (Sum.inl i) :=
              (Equiv.symm_apply_eq finSumFinEquiv).mp hc'
            rw [h] at hceq; exact hc hceq
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.one_apply_ne (Ne.symm hi0)]
        | inr i => simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      · intro c hc
        have h1 := hcol idx0L c
        rw [hNL] at h1
        have hL : sympForm e0 (fun k => N k c) = N idx0R c := by
          rw [sympForm, single_dotProduct, one_mul, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single idx0R]
          · simp only [idx0L, idx0R, swapBlocksGL_val, fromBlocksFin_apply,
              Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq, one_mul]
          · intro k _ hk
            have : (swapBlocksGL (n + 1)).val idx0L k = 0 := by
              rw [swapBlocksGL_val, fromBlocksFin_apply]; simp only [idx0L, Equiv.symm_apply_apply]
              cases hk' : finSumFinEquiv.symm k with
              | inl i => simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
              | inr i =>
                have hi0 : i ≠ 0 := fun h => by
                  have hkeq : k = finSumFinEquiv (Sum.inr i) :=
                    (Equiv.symm_apply_eq finSumFinEquiv).mp hk'
                  rw [h] at hkeq; exact hk hkeq
                simp only [Matrix.fromBlocks_apply₁₂, Matrix.one_apply_ne (Ne.symm hi0)]
            rw [this, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hL] at h1
        change N idx0R c = 0
        rw [h1, swapBlocksGL_val, fromBlocksFin_apply]
        simp only [idx0L, Equiv.symm_apply_apply]
        cases hc' : finSumFinEquiv.symm c with
        | inl i => simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
        | inr i =>
          have hi0 : i ≠ 0 := fun h => by
            have hceq : c = finSumFinEquiv (Sum.inr i) :=
              (Equiv.symm_apply_eq finSumFinEquiv).mp hc'
            rw [h] at hceq; exact hc hceq
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.one_apply_ne (Ne.symm hi0)]
    have hsum_split_idx : ∀ (g : Fin ((n + 1) + (n + 1)) → ZMod 2),
        ∑ k, g k = g idx0L + g idx0R + ∑ k : Fin (n + n), g (emb k) := by
      intro g
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, Fin.sum_univ_succ,
        Fin.sum_univ_succ, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [emb, idx0L, idx0R, Equiv.symm_apply_apply]
      ring
    have hcase : ∀ k : Fin ((n + 1) + (n + 1)),
        k = idx0L ∨ k = idx0R ∨ ∃ r : Fin (n + n), k = emb r := by
      intro k
      cases hk : finSumFinEquiv.symm k with
      | inl i =>
        have hk' : k = finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
        refine Fin.cases (fun h => Or.inl h) (fun i' h => Or.inr (Or.inr
          ⟨finSumFinEquiv (Sum.inl i'), by dsimp only [emb]; rw [Equiv.symm_apply_apply, h]⟩)) i hk'
      | inr i =>
        have hk' : k = finSumFinEquiv (Sum.inr i) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
        refine Fin.cases (fun h => Or.inr (Or.inl h)) (fun i' h => Or.inr (Or.inr
          ⟨finSumFinEquiv (Sum.inr i'), by dsimp only [emb]; rw [Equiv.symm_apply_apply, h]⟩)) i hk'
    have hLcol : ∀ M, (fun k => liftMat M k idx0L) = e0 := by
      intro M; funext k; dsimp only [liftMat, idx0L, e0]; rw [Equiv.symm_apply_apply]
      cases hk : finSumFinEquiv.symm k with
      | inl i =>
        have hk' : k = finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
        rw [hk']; refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [Pi.single_eq_same]; rfl
        · have hne : finSumFinEquiv (m := n + 1) (n := n + 1) (Sum.inl i'.succ) ≠
              finSumFinEquiv (Sum.inl 0) := fun h =>
            Fin.succ_ne_zero i' (Sum.inl.inj (finSumFinEquiv.injective h))
          rw [Pi.single_eq_of_ne hne]; rfl
      | inr i =>
        have hk' : k = finSumFinEquiv (Sum.inr i) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
        have hne : k ≠ finSumFinEquiv (Sum.inl (0 : Fin (n + 1))) := by
          rw [hk']; intro h; exact Sum.inr_ne_inl (finSumFinEquiv.injective h)
        rw [Pi.single_eq_of_ne hne]; refine Fin.cases rfl (fun _ => rfl) i
    have hRcol : ∀ M, (fun k => liftMat M k idx0R) = f0 := by
      intro M; funext k; dsimp only [liftMat, idx0R, f0]; rw [Equiv.symm_apply_apply]
      cases hk : finSumFinEquiv.symm k with
      | inl i =>
        have hk' : k = finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
        have hne : k ≠ finSumFinEquiv (Sum.inr (0 : Fin (n + 1))) := by
          rw [hk']; intro h; exact Sum.inl_ne_inr (finSumFinEquiv.injective h)
        rw [Pi.single_eq_of_ne hne]; refine Fin.cases rfl (fun _ => rfl) i
      | inr i =>
        have hk' : k = finSumFinEquiv (Sum.inr i) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
        rw [hk']; refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [Pi.single_eq_same]; rfl
        · have hne : finSumFinEquiv (m := n + 1) (n := n + 1) (Sum.inr i'.succ) ≠
              finSumFinEquiv (Sum.inr 0) := fun h =>
            Fin.succ_ne_zero i' (Sum.inr.inj (finSumFinEquiv.injective h))
          rw [Pi.single_eq_of_ne hne]; rfl
    have hrowL : ∀ M c, c ≠ idx0L → liftMat M idx0L c = 0 := by
      intro M c hc; dsimp only [liftMat, idx0L]; rw [Equiv.symm_apply_apply]
      cases hc' : finSumFinEquiv.symm c with
      | inl j =>
        have hceq : c = finSumFinEquiv (Sum.inl j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hc'
        refine Fin.cases (fun h => absurd h hc) (fun _ _ => rfl) j hceq
      | inr j => rfl
    have hrowR : ∀ M c, c ≠ idx0R → liftMat M idx0R c = 0 := by
      intro M c hc; dsimp only [liftMat, idx0R]; rw [Equiv.symm_apply_apply]
      cases hc' : finSumFinEquiv.symm c with
      | inl j => rfl
      | inr j =>
        have hceq : c = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hc'
        refine Fin.cases (fun h => absurd h hc) (fun _ _ => rfl) j hceq
    have hΩ_LL : (swapBlocksGL (n + 1)).val idx0L idx0L = 0 := by
      simp only [idx0L, swapBlocksGL_val, fromBlocksFin_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
    have hΩ_RR : (swapBlocksGL (n + 1)).val idx0R idx0R = 0 := by
      simp only [idx0R, swapBlocksGL_val, fromBlocksFin_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    have hΩ_Lemb : ∀ k, (swapBlocksGL (n + 1)).val idx0L (emb k) = 0 := by
      intro k; dsimp only [idx0L, emb]
      rw [swapBlocksGL_val, fromBlocksFin_apply]; simp only [Equiv.symm_apply_apply]
      cases finSumFinEquiv.symm k with
      | inl _ => simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
      | inr j =>
        simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.one_apply_ne (Ne.symm (Fin.succ_ne_zero j))]
    have hΩ_Remb : ∀ k, (swapBlocksGL (n + 1)).val idx0R (emb k) = 0 := by
      intro k; dsimp only [idx0R, emb]
      rw [swapBlocksGL_val, fromBlocksFin_apply]; simp only [Equiv.symm_apply_apply]
      cases finSumFinEquiv.symm k with
      | inl j =>
        simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.one_apply_ne (Ne.symm (Fin.succ_ne_zero j))]
      | inr _ => simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    have hΩT : (swapBlocksGL (n + 1)).valᵀ = (swapBlocksGL (n + 1)).val := by
      rw [swapBlocksGL_val, fromBlocksFin_transpose, Matrix.transpose_zero, Matrix.transpose_one]
    let eStab : Stab ≃ {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2) // IsSymplectic M} :=
      { toFun := fun N =>
          ⟨Matrix.of fun r c => N.1 (emb r) (emb c), by
            rw [isSymplectic_iff_sympForm]
            intro i j
            have hcol := (isSymplectic_iff_sympForm N.1).mp N.2.1 (emb i) (emb j)
            rw [hΩ_emb] at hcol
            rw [← hcol, sympForm, sympForm, dotProduct, dotProduct, hsum_split_idx]
            have hrow := hstab_row0 N
            rw [hrow.1 (emb i) (hemb_ne_L i), hrow.2 (emb i) (hemb_ne_R i), zero_mul, zero_mul,
              add_zero, zero_add]
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, hsum_split_idx]
            rw [hrow.1 (emb j) (hemb_ne_L j), hrow.2 (emb j) (hemb_ne_R j), mul_zero, mul_zero,
              add_zero, zero_add]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hΩ_emb]; rfl⟩
        invFun := fun ⟨M, hM⟩ =>
          ⟨liftMat M, by
            refine ⟨?_, hLcol M, hRcol M⟩
            rw [isSymplectic_iff_sympForm]
            intro a b
            rcases hcase a with rfl | rfl | ⟨ra, rfl⟩ <;>
            rcases hcase b with rfl | rfl | ⟨rb, rfl⟩
            · rw [hLcol M, sympForm_self, hΩ_LL]
            · rw [hLcol M, hRcol M, sympForm, Matrix.mulVec_single_one, single_dotProduct]
              simp only [Matrix.col_apply, one_mul, idx0L, idx0R, swapBlocksGL_val,
                fromBlocksFin_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
                Matrix.one_apply_eq]
            · rw [hLcol M, sympForm, single_dotProduct, one_mul, Matrix.mulVec, dotProduct,
                hsum_split_idx]
              simp [hΩ_LL, hΩ_Lemb, hrowR M (emb rb) (hemb_ne_R rb)]
            · rw [hRcol M, hLcol M, sympForm_symm, sympForm, Matrix.mulVec_single_one,
                single_dotProduct]
              simp only [Matrix.col_apply, one_mul, idx0L, idx0R, swapBlocksGL_val,
                fromBlocksFin_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
                Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq]
            · rw [hRcol M, sympForm_self, hΩ_RR]
            · rw [hRcol M, sympForm, single_dotProduct, one_mul, Matrix.mulVec, dotProduct,
                hsum_split_idx]
              simp [hΩ_RR, hΩ_Remb, hrowL M (emb rb) (hemb_ne_L rb)]
            · rw [sympForm_symm, hLcol M, sympForm, single_dotProduct, one_mul, Matrix.mulVec,
                dotProduct, hsum_split_idx]
              have hR0 : (swapBlocksGL (n + 1)).val (emb ra) idx0L = 0 := by
                rw [← hΩT, Matrix.transpose_apply]; exact hΩ_Lemb ra
              simp [hΩ_LL, hΩ_Lemb, hrowR M (emb ra) (hemb_ne_R ra), hR0]
            · rw [sympForm_symm, hRcol M, sympForm, single_dotProduct, one_mul, Matrix.mulVec,
                dotProduct, hsum_split_idx]
              have hR0 : (swapBlocksGL (n + 1)).val (emb ra) idx0R = 0 := by
                rw [← hΩT, Matrix.transpose_apply]; exact hΩ_Remb ra
              simp [hΩ_RR, hΩ_Remb, hrowL M (emb ra) (hemb_ne_L ra), hR0]
            · rw [hΩ_emb, ← (isSymplectic_iff_sympForm M).mp hM ra rb, sympForm, sympForm,
                dotProduct, dotProduct, hsum_split_idx]
              rw [hrowL M (emb ra) (hemb_ne_L ra), hrowR M (emb ra) (hemb_ne_R ra), zero_mul,
                zero_mul, add_zero, zero_add]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [hlift_emb]
              congr 1
              rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, hsum_split_idx]
              rw [hrowL M (emb rb) (hemb_ne_L rb), hrowR M (emb rb) (hemb_ne_R rb), mul_zero,
                mul_zero, add_zero, zero_add]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [hΩ_emb, hlift_emb]⟩
        left_inv := fun N => by
          apply Subtype.ext; ext r c
          change liftMat (Matrix.of fun r' c' => N.1 (emb r') (emb c')) r c = N.1 r c
          have hrow := hstab_row0 N
          rcases hcase r with rfl | rfl | ⟨tr, rfl⟩ <;>
          rcases hcase c with rfl | rfl | ⟨tc, rfl⟩
          · exact (congrFun (hLcol _) idx0L).trans (congrFun N.2.2.1 idx0L).symm
          · exact (congrFun (hRcol _) idx0L).trans (congrFun N.2.2.2 idx0L).symm
          · rw [hrowL _ (emb tc) (hemb_ne_L tc), hrow.1 (emb tc) (hemb_ne_L tc)]
          · exact (congrFun (hLcol _) idx0R).trans (congrFun N.2.2.1 idx0R).symm
          · exact (congrFun (hRcol _) idx0R).trans (congrFun N.2.2.2 idx0R).symm
          · rw [hrowR _ (emb tc) (hemb_ne_R tc), hrow.2 (emb tc) (hemb_ne_R tc)]
          · exact (congrFun (hLcol _) (emb tr)).trans (congrFun N.2.2.1 (emb tr)).symm
          · exact (congrFun (hRcol _) (emb tr)).trans (congrFun N.2.2.2 (emb tr)).symm
          · exact hlift_emb _ tr tc
        right_inv := fun ⟨M, _⟩ => by apply Subtype.ext; ext r c; exact hlift_emb M r c }
    -- Step C: Bijection `Sp(2(n+1)) ≃ Pair × Stab` via chosen coset representatives `rep p`.
    choose rep hrep_symp hrep_e0 hrep_f0 using fun p : Pair =>
      exists_symplectic_mapping_first_pair p.1.1 p.1.2 p.2
    have hΩ_symp : IsSymplectic (swapBlocksGL (n + 1)).val := by
      rw [isSymplectic_iff, hΩT, Matrix.mul_assoc, swapBlocksGL_val_mul_self, Matrix.mul_one]
    let toPair : ∀ (M : Matrix (Fin ((n + 1) + (n + 1))) (Fin ((n + 1) + (n + 1))) (ZMod 2)),
        IsSymplectic M → Pair := fun M hM =>
      ⟨(fun k => M k idx0L, fun k => M k idx0R), by
        have h := (isSymplectic_iff_sympForm M).mp hM idx0L idx0R
        rw [h, swapBlocksGL_val, fromBlocksFin_apply]
        simp only [idx0L, idx0R, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.one_apply_eq]⟩
    let repInv : Pair → Matrix (Fin ((n + 1) + (n + 1))) (Fin ((n + 1) + (n + 1))) (ZMod 2) :=
      fun p => (swapBlocksGL (n + 1)).val * (rep p)ᵀ * (swapBlocksGL (n + 1)).val
    have hrepInv_symp : ∀ p, IsSymplectic (repInv p) := fun p =>
      (hΩ_symp.mul (hrep_symp p).transpose).mul hΩ_symp
    let eAll : {M : Matrix (Fin ((n + 1) + (n + 1))) (Fin ((n + 1) + (n + 1))) (ZMod 2) //
        IsSymplectic M} ≃ Pair × Stab :=
      { toFun := fun ⟨M, hM⟩ =>
          let p := toPair M hM
          have hcolL : (fun k => (repInv p * M) k idx0L) = e0 := by
            calc (fun k => (repInv p * M) k idx0L)
                = repInv p *ᵥ (fun k => M k idx0L) := by
                  funext k; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
              _ = repInv p *ᵥ (rep p *ᵥ e0) := by rw [hrep_e0 p]
              _ = (repInv p * rep p) *ᵥ e0 := Matrix.mulVec_mulVec _ _ _
              _ = (1 : Matrix _ _ (ZMod 2)) *ᵥ e0 := by rw [(hrep_symp p).inv_mul]
              _ = e0 := Matrix.one_mulVec e0
          have hcolR : (fun k => (repInv p * M) k idx0R) = f0 := by
            calc (fun k => (repInv p * M) k idx0R)
                = repInv p *ᵥ (fun k => M k idx0R) := by
                  funext k; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
              _ = repInv p *ᵥ (rep p *ᵥ f0) := by rw [hrep_f0 p]
              _ = (repInv p * rep p) *ᵥ f0 := Matrix.mulVec_mulVec _ _ _
              _ = (1 : Matrix _ _ (ZMod 2)) *ᵥ f0 := by rw [(hrep_symp p).inv_mul]
              _ = f0 := Matrix.one_mulVec f0
          ⟨p, ⟨repInv p * M, (hrepInv_symp p).mul hM, hcolL, hcolR⟩⟩
        invFun := fun ⟨p, ⟨N, hN, _, _⟩⟩ => ⟨rep p * N, (hrep_symp p).mul hN⟩
        left_inv := fun ⟨M, hM⟩ => by
          apply Subtype.ext
          change rep (toPair M hM) * (repInv (toPair M hM) * M) = M
          rw [← Matrix.mul_assoc, (hrep_symp (toPair M hM)).mul_inv, Matrix.one_mul]
        right_inv := fun ⟨p, ⟨N, hN, hNL, hNR⟩⟩ => by
          have hp_eq : toPair (rep p * N) ((hrep_symp p).mul hN) = p := by
            apply Subtype.ext; apply Prod.ext
            · calc (fun k => (rep p * N) k idx0L) = rep p *ᵥ (fun k => N k idx0L) := by
                    funext k; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
                _ = rep p *ᵥ e0 := by rw [hNL]
                _ = p.1.1 := hrep_e0 p
            · calc (fun k => (rep p * N) k idx0R) = rep p *ᵥ (fun k => N k idx0R) := by
                    funext k; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
                _ = rep p *ᵥ f0 := by rw [hNR]
                _ = p.1.2 := hrep_f0 p
          refine Prod.ext hp_eq ?_
          apply Subtype.ext
          change repInv (toPair (rep p * N) ((hrep_symp p).mul hN)) * (rep p * N) = N
          rw [hp_eq, ← Matrix.mul_assoc, (hrep_symp p).inv_mul, Matrix.one_mul] }
    rw [Fintype.card_congr eAll, Fintype.card_prod, hcard_pair, Fintype.card_congr eStab, ih,
      Finset.prod_range_succ]
    have hpow : 2 ^ ((n + 1) * (n + 1)) = 2 ^ (2 * n + 1) * 2 ^ (n * n) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow]; ring

theorem card_cliffordQuot_one :
    @Fintype.card (CliffordQuot 1) (cliffordQuotFintype 1) = 24 := by
  rw [card_cliffordQuot, card_symplectic_zmod2]
  norm_num

/-- Elementary lower bound `2^(2n^2 + 3n) < 2 * |CliffordQuot n|` for all `n : ℕ`. -/
theorem card_cliffordQuot_lower (n : ℕ) :
    2 ^ (2 * n * n + 3 * n) < 2 * @Fintype.card (CliffordQuot n) (cliffordQuotFintype n) := by
  rw [card_cliffordQuot, card_symplectic_zmod2]
  -- Inductively prove `3 * 4^n * ∏_{j<n} (4^(j+1) - 1) ≥ (2 * 4^n + 1) * ∏_{j<n} 4^(j+1)`.
  have hind : ∀ m : ℕ,
      (2 * 4 ^ m + 1) * (∏ j ∈ Finset.range m, 4 ^ (j + 1)) ≤
        3 * 4 ^ m * (∏ j ∈ Finset.range m, (4 ^ (j + 1) - 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [Finset.prod_range_succ]
      conv_rhs => rw [Finset.prod_range_succ]
      set x := 4 ^ k
      set P := ∏ j ∈ Finset.range k, (4 ^ (j + 1) - 1)
      set Q := ∏ j ∈ Finset.range k, 4 ^ (j + 1)
      have hx : 1 ≤ x := Nat.one_le_pow k 4 (by decide)
      have hx4 : 4 ^ (k + 1) = 4 * x := by
        change 4 ^ (k + 1) = 4 * 4 ^ k; rw [pow_succ']
      rw [hx4]
      have hstep : (2 * (4 * x) + 1) * (Q * (4 * x)) ≤ 4 * (4 * x - 1) * ((2 * x + 1) * Q) := by
        have hcoeff : (2 * (4 * x) + 1) * (4 * x) ≤ 4 * (4 * x - 1) * (2 * x + 1) := by
          zify [show 1 ≤ 4 * x by omega]; nlinarith
        calc (2 * (4 * x) + 1) * (Q * (4 * x)) = ((2 * (4 * x) + 1) * (4 * x)) * Q := by ring
          _ ≤ (4 * (4 * x - 1) * (2 * x + 1)) * Q := Nat.mul_le_mul_right Q hcoeff
          _ = 4 * (4 * x - 1) * ((2 * x + 1) * Q) := by ring
      calc (2 * (4 * x) + 1) * (Q * (4 * x))
          ≤ 4 * (4 * x - 1) * ((2 * x + 1) * Q) := hstep
        _ ≤ 4 * (4 * x - 1) * (3 * x * P) := Nat.mul_le_mul_left _ ih
        _ = 3 * (4 * x) * (P * (4 * x - 1)) := by ring
  have hQ : ∏ j ∈ Finset.range n, 4 ^ (j + 1) = 2 ^ (n * n + n) := by
    have h4 : ∀ j ∈ Finset.range n, 4 ^ (j + 1) = 2 ^ (2 * j + 2) := by
      intro j _
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, show 2 * (j + 1) = 2 * j + 2 by omega]
    rw [Finset.prod_congr rfl h4, Finset.prod_pow_eq_pow_sum]
    congr 1
    clear hind h4
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have h1 := hind n
  have hpos4 : 0 < 4 ^ n := Nat.pow_pos (by decide)
  have hposQ : 0 < ∏ j ∈ Finset.range n, 4 ^ (j + 1) :=
    Finset.prod_pos fun _ _ => Nat.pow_pos (by decide)
  have h2 : ∏ j ∈ Finset.range n, 4 ^ (j + 1) <
      2 * ∏ j ∈ Finset.range n, (4 ^ (j + 1) - 1) := by nlinarith
  rw [hQ] at h2
  have hpow : 2 ^ (2 * n * n + 3 * n) = 2 ^ (n * n) * 4 ^ n * 2 ^ (n * n + n) := by
    rw [show (4 : ℕ) ^ n = 2 ^ (2 * n) by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul],
      ← pow_add, ← pow_add]
    congr 1; ring
  have hposA : 0 < 2 ^ (n * n) * 4 ^ n :=
    mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rw [hpow]
  calc 2 ^ (n * n) * 4 ^ n * 2 ^ (n * n + n)
      < 2 ^ (n * n) * 4 ^ n * (2 * ∏ j ∈ Finset.range n, (4 ^ (j + 1) - 1)) :=
        Nat.mul_lt_mul_of_pos_left h2 hposA
    _ = 2 * (2 ^ (n * n) * (∏ j ∈ Finset.range n, (4 ^ (j + 1) - 1)) * 4 ^ n) := by ring

/-! ### Binomial tail upper bound for the depth–size tradeoff -/

private theorem choose_le_pow_div_factorial (N k : ℕ) :
    (Nat.choose N k : ℝ) ≤ (N : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  rw [le_div_iff₀ hfac_pos]
  have hnat : Nat.choose N k * Nat.factorial k ≤ N ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N k
  exact_mod_cast hnat

private theorem sum_choose_le_exp_bound {N s : ℕ} (hs : 1 ≤ s) (hsN : s ≤ N) :
    ((∑ k ∈ Finset.range (s + 1), Nat.choose N k : ℕ) : ℝ) ≤
      ((N : ℝ) * Real.exp 1 / (s : ℝ)) ^ s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hN_ge_s : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsN
  have hratio_ge1 : (1 : ℝ) ≤ (N : ℝ) / (s : ℝ) := (one_le_div hs_pos).mpr hN_ge_s
  rw [Nat.cast_sum]
  calc ∑ k ∈ Finset.range (s + 1), (Nat.choose N k : ℝ)
      ≤ ∑ k ∈ Finset.range (s + 1), (N : ℝ) ^ k / (Nat.factorial k : ℝ) :=
        Finset.sum_le_sum fun k _ => choose_le_pow_div_factorial N k
    _ = ∑ k ∈ Finset.range (s + 1),
          ((N : ℝ) / (s : ℝ)) ^ k * ((s : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_pow]; field_simp
    _ ≤ ∑ k ∈ Finset.range (s + 1),
          ((N : ℝ) / (s : ℝ)) ^ s * ((s : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hratio_ge1 hks) (by positivity)
    _ = ((N : ℝ) / (s : ℝ)) ^ s *
          ∑ k ∈ Finset.range (s + 1), (s : ℝ) ^ k / (Nat.factorial k : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ ((N : ℝ) / (s : ℝ)) ^ s * Real.exp (s : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.sum_le_exp_of_nonneg (le_of_lt hs_pos) (s + 1)
    _ = ((N : ℝ) * Real.exp 1 / (s : ℝ)) ^ s := by
        rw [mul_div_right_comm, mul_pow, ← Real.exp_nat_mul, mul_one]

/-- Zero-calculus monotonicity of `x ↦ (N e / x)^x` on `(0, N]`. -/
private theorem rpow_exp_mono {N s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htN : t ≤ N) :
    (N * Real.exp 1 / s) ^ s ≤ (N * Real.exp 1 / t) ^ t := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hN : 0 < N := lt_of_lt_of_le ht htN
  have h1 : 0 < N * Real.exp 1 / s := by positivity
  have h2 : 0 < N * Real.exp 1 / t := by positivity
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos h1 s) (Real.rpow_pos_of_pos h2 t),
    Real.log_rpow h1, Real.log_rpow h2]
  rw [Real.log_div (by positivity) (ne_of_gt hs), Real.log_div (by positivity) (ne_of_gt ht),
    Real.log_mul (ne_of_gt hN) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  have hlog1 : 0 ≤ Real.log (N / t) := Real.log_nonneg ((one_le_div ht).mpr htN)
  have hlog2 : Real.log (t / s) ≤ t / s - 1 := Real.log_le_sub_one_of_pos (div_pos ht hs)
  have hlog2' : s * Real.log (t / s) ≤ t - s := by
    have := mul_le_mul_of_nonneg_left hlog2 (le_of_lt hs)
    rwa [mul_sub, mul_div_cancel₀ _ (ne_of_gt hs), mul_one] at this
  have hdiv1 : Real.log (N / t) = Real.log N - Real.log t :=
    Real.log_div (ne_of_gt hN) (ne_of_gt ht)
  have hdiv2 : Real.log (t / s) = Real.log t - Real.log s :=
    Real.log_div (ne_of_gt ht) (ne_of_gt hs)
  rw [hdiv1] at hlog1
  rw [hdiv2] at hlog2'
  nlinarith

/-- For `d ≥ 1`, `1 + log₂ d ≤ d`. -/
theorem one_add_logb_two_le (d : ℕ) (hd : 1 ≤ d) :
    1 + Real.logb 2 (d : ℝ) ≤ (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hle : (d : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
    have hnat : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (k - 1) := by
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        clear hk
        induction k with
        | zero => simp
        | succ m ih =>
          rw [pow_succ']
          calc m + 1 + 1 ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih (Nat.one_le_pow m 2 (by decide))
            _ = 2 * 2 ^ m := by ring
    exact_mod_cast hnat d hd
  have hlog : Real.logb 2 (d : ℝ) ≤ (d - 1 : ℕ) := by
    calc Real.logb 2 (d : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (d - 1)) :=
          Real.logb_le_logb_of_le h2 hd_pos hle
      _ = ((d - 1 : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one h2, mul_one]
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  linarith

/-- Binomial tail bound used in the final depth–size tradeoff theorem: for `d ≥ 1`,
`N = d * (n * (n - 1) / 2)`, and `s ≤ n^2 / (2 * (1 + log₂ d))`, we have
`∑_{k=0}^s C(N, k) ≤ 2^(n^2)`. -/
theorem sum_choose_le_two_pow (n d s : ℕ) (hd : 1 ≤ d)
    (hs : (s : ℝ) ≤ (n : ℝ) ^ 2 / (2 * (1 + Real.logb 2 (d : ℝ)))) :
    ∑ k ∈ Finset.range (s + 1), Nat.choose (d * (n * (n - 1) / 2)) k ≤ 2 ^ (n * n) := by
  set N : ℕ := d * (n * (n - 1) / 2)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog_nonneg : 0 ≤ Real.logb 2 (d : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)
  have hden_pos : 0 < 2 * (1 + Real.logb 2 (d : ℝ)) := by linarith
  by_cases hs0 : s = 0
  · subst hs0; simp [Nat.one_le_pow]
  · have hs1 : 1 ≤ s := by omega
    set t : ℝ := (n : ℝ) ^ 2 / (2 * (1 + Real.logb 2 (d : ℝ)))
    by_cases hNt : (N : ℝ) < t
    · -- When `N < t`, we have `N ≤ n^2` directly, so `∑ C(N, k) ≤ 2^N ≤ 2^(n^2)`.
      have hN_le : N ≤ n * n := by
        have ht_le : t ≤ (n : ℝ) ^ 2 := by
          dsimp only [t]
          have h1 : (1 : ℝ) ≤ 2 * (1 + Real.logb 2 (d : ℝ)) := by linarith
          exact div_le_self (by positivity) h1
        have hN_lt : (N : ℝ) < (n : ℝ) ^ 2 := lt_of_lt_of_le hNt ht_le
        have hN_le' : (N : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
          push_cast; nlinarith
        exact_mod_cast hN_le'
      calc ∑ k ∈ Finset.range (s + 1), Nat.choose N k
          ≤ ∑ k ∈ Finset.range (N + 1), Nat.choose N k := by
            by_cases hsN : s ≤ N
            · exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
            · rw [← Finset.sum_subset (Finset.range_mono (show N + 1 ≤ s + 1 by omega))]
              intro k _ hk
              have hkgt : N < k := by
                rw [Finset.mem_range] at hk; omega
              exact Nat.choose_eq_zero_of_lt hkgt
        _ = 2 ^ N := Nat.sum_range_choose N
        _ ≤ 2 ^ (n * n) := Nat.pow_le_pow_right (by decide) hN_le
    · push Not at hNt
      have hsN : s ≤ N := by exact_mod_cast (le_trans hs hNt : (s : ℝ) ≤ (N : ℝ))
      have hreal : ((∑ k ∈ Finset.range (s + 1), Nat.choose N k : ℕ) : ℝ) ≤
          ((2 ^ (n * n) : ℕ) : ℝ) := by
        have hstep1 := sum_choose_le_exp_bound hs1 hsN
        have hstep2 : ((N : ℝ) * Real.exp 1 / (s : ℝ)) ^ s =
            ((N : ℝ) * Real.exp 1 / (s : ℝ)) ^ (s : ℝ) := (Real.rpow_natCast _ _).symm
        have hstep3 := rpow_exp_mono (by exact_mod_cast hs1 : (0 : ℝ) < (s : ℝ)) hs hNt
        have hbase_le : (N : ℝ) * Real.exp 1 / t ≤ 4 * (d : ℝ) ^ 2 := by
          have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast hs1 : (0 : ℝ) < (s : ℝ)) hs
          have h2N : 2 * (N : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ 2 := by
            have hnat : 2 * N ≤ d * (n * n) := by
              dsimp only [N]
              have h1 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
              have h2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
              calc 2 * (d * (n * (n - 1) / 2)) = d * (2 * (n * (n - 1) / 2)) := by ring
                _ ≤ d * (n * n) := Nat.mul_le_mul_left d (le_trans h1 h2)
            have := (Nat.cast_le (α := ℝ)).mpr hnat
            push_cast at this
            linarith
          have he4 : Real.exp 1 ≤ 4 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
          have hlog_le := one_add_logb_two_le d hd
          rw [div_le_iff₀ ht_pos]
          have hmul_t : 4 * (d : ℝ) ^ 2 * t =
              2 * (d : ℝ) ^ 2 * (n : ℝ) ^ 2 / (1 + Real.logb 2 (d : ℝ)) := by
            dsimp only [t]; field_simp; ring
          rw [hmul_t, le_div_iff₀ (by linarith : 0 < 1 + Real.logb 2 (d : ℝ))]
          calc (N : ℝ) * Real.exp 1 * (1 + Real.logb 2 (d : ℝ))
              ≤ (N : ℝ) * 4 * (d : ℝ) := by
                have hA : (N : ℝ) * Real.exp 1 ≤ (N : ℝ) * 4 :=
                  mul_le_mul_of_nonneg_left he4 (by positivity)
                exact mul_le_mul hA hlog_le (by linarith) (by positivity)
            _ = 2 * (2 * (N : ℝ)) * (d : ℝ) := by ring
            _ ≤ 2 * ((d : ℝ) * (n : ℝ) ^ 2) * (d : ℝ) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h2N (by norm_num)) (by positivity)
            _ = 2 * (d : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
        have hstep4 : ((N : ℝ) * Real.exp 1 / t) ^ t ≤ (4 * (d : ℝ) ^ 2) ^ t := by
          have ht_nonneg : 0 ≤ t := by positivity
          exact Real.rpow_le_rpow (by positivity) hbase_le ht_nonneg
        have h4d2 : (4 * (d : ℝ) ^ 2 : ℝ) = (2 : ℝ) ^ (2 * (1 + Real.logb 2 (d : ℝ))) := by
          rw [mul_comm (2 : ℝ) (1 + Real.logb 2 (d : ℝ)), Real.rpow_mul (by norm_num),
            Real.rpow_add (by norm_num), Real.rpow_one,
            Real.rpow_logb (by norm_num) (by norm_num) hd_pos, Real.rpow_two]
          ring
        have hstep5 : (4 * (d : ℝ) ^ 2) ^ t = ((2 ^ (n * n) : ℕ) : ℝ) := by
          rw [h4d2, ← Real.rpow_mul (by norm_num)]
          have hexp : 2 * (1 + Real.logb 2 (d : ℝ)) * t = ((n * n : ℕ) : ℝ) := by
            dsimp only [t]
            rw [mul_div_cancel₀ _ (ne_of_gt hden_pos)]
            push_cast; ring
          rw [hexp, Real.rpow_natCast]
          norm_cast
        calc ((∑ k ∈ Finset.range (s + 1), Nat.choose N k : ℕ) : ℝ)
            ≤ ((N : ℝ) * Real.exp 1 / (s : ℝ)) ^ s := hstep1
          _ = ((N : ℝ) * Real.exp 1 / (s : ℝ)) ^ (s : ℝ) := hstep2
          _ ≤ ((N : ℝ) * Real.exp 1 / t) ^ t := hstep3
          _ ≤ (4 * (d : ℝ) ^ 2) ^ t := hstep4
          _ = ((2 ^ (n * n) : ℕ) : ℝ) := hstep5
      exact_mod_cast hreal

end Papers.arxiv_2510_04921
