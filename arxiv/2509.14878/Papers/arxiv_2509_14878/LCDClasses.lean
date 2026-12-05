module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Four classes
   of LCD codes from (*)-(L,P)-twisted generalized Reed-Solomon codes", arXiv:2509.14878 (v1),
   https://arxiv.org/abs/2509.14878. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14878.ParityCheck
public import Papers.arxiv_2509_14878.VandermondeBlocks

/-!
# Four Classes of LCD $(*)$-$(\mathcal{L},\mathcal{P})$-Twisted GRS Codes

This module formalizes the four classes of linear complementary dual (LCD)
$(*)$-$(\mathcal{L},\mathcal{P})$-twisted generalized Reed--Solomon codes constructed over finite
fields from splitting binomials `X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i))` when
`n ∣ Fintype.card F - 1` (`arXiv:2509.14878`, Section 4):

1. **First-block non-unit multipliers (`v_s ∉ {-1, 0, 1}` for `s < k - 1`, `v_s ∈ {-1, 1}` for
   `s ≥ k - 1`)**: `isLCD_starLPTGRSCode_le_first` (`2 * k + 2 * ℓ + 1 ≤ n`),
   `isLCD_starLPTGRSCode_eq_first`, and `isLCD_starLPTGRSCode_eq_first_of_eta_sum_ne_zero`
   (`n = 2 * k + ℓ + r`, `r ≤ ℓ`).
2. **Last-block non-unit multipliers (`v_s ∈ {-1, 1}` for `s < n - k + 1`, `v_s ∉ {-1, 0, 1}` for
   `s ≥ n - k + 1`)**: `isLCD_starLPTGRSCode_le_last`, `isLCD_starLPTGRSCode_eq_last`, and
   `isLCD_starLPTGRSCode_eq_last_of_eta_sum_ne_zero`, deduced via `Fin.revPerm`.
3. **Existential binomial-splitting corollaries**: `exists_isLCD_starLPTGRSCode_le_first`,
   `exists_isLCD_starLPTGRSCode_eq_first`, `exists_isLCD_starLPTGRSCode_le_last`, and
   `exists_isLCD_starLPTGRSCode_eq_last`.

## Main declarations

* `Papers.arxiv_2509_14878.isLCD_starLPTGRSCode_le_first`,
  `Papers.arxiv_2509_14878.isLCD_starLPTGRSCode_eq_first`,
  `Papers.arxiv_2509_14878.isLCD_starLPTGRSCode_le_last`,
  `Papers.arxiv_2509_14878.isLCD_starLPTGRSCode_eq_last`.
* `Papers.arxiv_2509_14878.isLCD_starLPTGRSCode_eq_first_of_eta_sum_ne_zero`,
  `Papers.arxiv_2509_14878.isLCD_starLPTGRSCode_eq_last_of_eta_sum_ne_zero`.
* `Papers.arxiv_2509_14878.exists_isLCD_starLPTGRSCode_le_first`,
  `Papers.arxiv_2509_14878.exists_isLCD_starLPTGRSCode_eq_first`,
  `Papers.arxiv_2509_14878.exists_isLCD_starLPTGRSCode_le_last`,
  `Papers.arxiv_2509_14878.exists_isLCD_starLPTGRSCode_eq_last`.

## Source correspondence

* `LCD__L,P_TGRS.tex`:
  * `\label{LCD1}`, `\label{LCD1detK1}`:
    `Papers.arxiv_2509_14878.isLCD_starLPTGRSCode_le_first`,
    `Papers.arxiv_2509_14878.exists_isLCD_starLPTGRSCode_le_first`.
  * `\label{LCD2}`: `Papers.arxiv_2509_14878.isLCD_starLPTGRSCode_eq_first`,
    `Papers.arxiv_2509_14878.isLCD_starLPTGRSCode_eq_first_of_eta_sum_ne_zero`,
    `Papers.arxiv_2509_14878.exists_isLCD_starLPTGRSCode_eq_first`.
  * `\label{LCD3}`,
    `\label{K2det}`: `Papers.arxiv_2509_14878.isLCD_starLPTGRSCode_le_last`,
    `Papers.arxiv_2509_14878.exists_isLCD_starLPTGRSCode_le_last`.
  * `\label{LCD4}`: `Papers.arxiv_2509_14878.isLCD_starLPTGRSCode_eq_last`,
    `Papers.arxiv_2509_14878.isLCD_starLPTGRSCode_eq_last_of_eta_sum_ne_zero`,
    `Papers.arxiv_2509_14878.exists_isLCD_starLPTGRSCode_eq_last`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14878

open Polynomial Module TauCeti
open scoped BigOperators Matrix

/-! ### 1. Unified Stacked-Matrix Kernel Analysis for First-Block Multipliers -/

section CoreFirstBlock

private lemma ne_zero_and_sq_sub_one_ne_zero_of_notMem {F : Type*} [Field F] {x : F}
    (hx : x ∉ ({-1, 0, 1} : Set F)) : x ≠ 0 ∧ x ^ 2 - 1 ≠ 0 := by
  refine ⟨fun h0 ↦ hx (by simp [h0]), fun hsq ↦ ?_⟩
  rcases sq_eq_one_iff.mp (sub_eq_zero.mp hsq) with rfl | rfl <;> exact hx (by simp)

private lemma ne_zero_and_sq_eq_one_of_mem {F : Type*} [Field F] {x : F}
    (hx : x ∈ ({-1, 1} : Set F)) : x ≠ 0 ∧ x ^ 2 = 1 := by
  rcases Set.mem_insert_iff.mp hx with rfl | hx1
  · exact ⟨neg_ne_zero.mpr one_ne_zero, by ring⟩
  · rcases Set.mem_singleton_iff.mp hx1 with rfl; exact ⟨one_ne_zero, one_pow 2⟩

private lemma ne_zero_of_first_split {F : Type*} [Field F] {n m : ℕ} {v : Fin n → F}
    (hv_nonunit : ∀ s : Fin n, (s : ℕ) < m → v s ∉ ({-1, 0, 1} : Set F))
    (hv_unit : ∀ s : Fin n, m ≤ (s : ℕ) → v s ∈ ({-1, 1} : Set F)) (s : Fin n) : v s ≠ 0 := by
  by_cases hs : (s : ℕ) < m
  · exact (ne_zero_and_sq_sub_one_ne_zero_of_notMem (hv_nonunit s hs)).1
  · exact (ne_zero_and_sq_eq_one_of_mem (hv_unit s (Nat.le_of_not_lt hs))).1

private lemma ne_zero_of_last_split {F : Type*} [Field F] {n m : ℕ} {v : Fin n → F}
    (hv_unit : ∀ s : Fin n, (s : ℕ) < m → v s ∈ ({-1, 1} : Set F))
    (hv_nonunit : ∀ s : Fin n, m ≤ (s : ℕ) → v s ∉ ({-1, 0, 1} : Set F)) (s : Fin n) : v s ≠ 0 := by
  by_cases hs : (s : ℕ) < m
  · exact (ne_zero_and_sq_eq_one_of_mem (hv_unit s hs)).1
  · exact (ne_zero_and_sq_sub_one_ne_zero_of_notMem (hv_nonunit s (Nat.le_of_not_lt hs))).1

private lemma sum_dite_range_fin {F : Type*} [Semiring F] {N d m : ℕ} (hdm : d + m ≤ N)
    (f : Fin m → F) (g : Fin N → F) :
    (∑ t : Fin m, f t * g ⟨d + (t : ℕ), by omega⟩) =
      ∑ j : Fin N,
        (if h : d ≤ (j : ℕ) ∧ (j : ℕ) < d + m then f ⟨(j : ℕ) - d, by omega⟩ else 0) * g j := by
  have hbij :
      (∑ t : Fin m, f t * g ⟨d + (t : ℕ), by omega⟩) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ d ≤ (j : ℕ) ∧ (j : ℕ) < d + m),
          (if h : d ≤ (j : ℕ) ∧ (j : ℕ) < d + m then f ⟨(j : ℕ) - d, by omega⟩ else 0) * g j := by
    refine Finset.sum_bij (fun (t : Fin m) _ ↦ (⟨d + (t : ℕ), by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro t _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro t₁ _ t₂ _ h
      have hval := congr_arg Fin.val h; dsimp at hval; exact Fin.ext (by omega)
    · intro j hj
      have hc := (Finset.mem_filter.mp hj).2
      exact ⟨⟨(j : ℕ) - d, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro t _
      split_ifs with hc
      · congr 2; ext; dsimp; omega
      · exfalso; apply hc; dsimp; omega
  rw [hbij]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  split_ifs with hc
  · exact (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩)).elim
  · exact zero_mul _

private lemma mul_vecMul_starLPTGRSGenMatrix_eq {F : Type*} [Field F] {n ℓ k : ℕ}
    (α v : Fin n → F) (η : Fin (ℓ + 1) → F) (hk : 2 ≤ k) (a : Fin k → F) (s : Fin n) :
    v s * (a ᵥ* starLPTGRSGenMatrix α v η k) s =
      v s ^ 2 *
        (a ⟨0, by omega⟩ * (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ))) +
          ∑ i : Fin (k - 1), a ⟨(i : ℕ) + 1, by omega⟩ * α s ^ ((i : ℕ) + 1)) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  rw [vecMul_starLPTGRSGenMatrix_apply, ← mul_assoc, ← sq]
  congr 1
  rw [eval_starTwistedPoly, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hi₀ : (i₀ : ℕ) = 0 := rfl
  simp only [hi₀, ↓reduceIte]
  congr 1
  symm
  refine Finset.sum_bij (fun (i : Fin (k - 1)) _ ↦ (⟨(i : ℕ) + 1, by omega⟩ : Fin k))
    ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_erase]
    exact ⟨fun h ↦ by have := congr_arg Fin.val h; dsimp [i₀] at this; omega, Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ h
    have hval := congr_arg Fin.val h; dsimp at hval; exact Fin.ext (by omega)
  · intro idx hidx
    have hne : (idx : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hidx).1 (Fin.ext h)
    exact ⟨⟨(idx : ℕ) - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro i _; simp

private lemma mul_vecMul_starLPTGRSParityMatrix_eq {F : Type*} [Field F] [Fintype F]
    {n ℓ k : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α v : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    (hv : ∀ s, v s ≠ 0) (η : Fin (ℓ + 1) → F) (b : Fin (n - k) → F) (s : Fin n) :
    v s * (b ᵥ* starLPTGRSParityMatrix α v η k) s =
      ∑ j : Fin (n - k),
        (b j / ((n : F) * (lam : F))) *
          (α s ^ ((j : ℕ) + 1) -
            if (j : ℕ) + (ℓ + 1) < n - k then 0
            else starLPTGRSPhi α η (n - k - (j : ℕ))) := by
  rw [Matrix.vecMul_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.col_apply, starLPTGRSParityMatrix_apply]
  set term : F :=
    if (j : ℕ) + (ℓ + 1) < n - k then α s ^ (j : ℕ)
    else α s ^ (j : ℕ) -
      (-1 : F) ^ (n - 1) * puncturedProd α s * starLPTGRSOmega α η (n - k - (j : ℕ))
  have hcancel :
      v s * (b j * (((∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) * term)) =
        (b j / ((n : F) * (lam : F))) * (α s * term) := by
    rw [nodalWeight_of_X_pow_sub_C_eq_prod hn hpoly s]
    calc
      v s * (b j * ((α s / ((n : F) * (lam : F)) / v s) * term))
          = (v s * ((α s / ((n : F) * (lam : F))) / v s)) * b j * term := by ring
      _ = (b j / ((n : F) * (lam : F))) * (α s * term) := by
            rw [mul_div_cancel₀ _ (hv s)]; ring
  rw [hcancel]
  congr 1
  dsimp only [term]
  split_ifs with hj
  · rw [sub_zero, pow_succ']
  · rw [mul_sub, pow_succ', mul_puncturedProd_starLPTGRSOmega]

private lemma eq_zero_of_sq_sub_one_mul_sum_eq_zero {F : Type*} [Field F] {n m : ℕ}
    (hm : m ≤ n) {α v : Fin n → F} (hα : Function.Injective α) (hα0 : ∀ s, α s ≠ 0)
    (hv_nonunit : ∀ s : Fin n, (s : ℕ) < m → v s ∉ ({-1, 0, 1} : Set F))
    {f : Fin m → F}
    (hsum : ∀ p : Fin m,
      v ⟨(p : ℕ), by omega⟩ ^ 2 * (∑ i : Fin m, f i * α ⟨(p : ℕ), by omega⟩ ^ ((i : ℕ) + 1)) +
        -(∑ i : Fin m, f i * α ⟨(p : ℕ), by omega⟩ ^ ((i : ℕ) + 1)) = 0) :
    f = 0 := by
  let wK : Fin m → F := fun p ↦ v ⟨(p : ℕ), by omega⟩ ^ 2 - 1
  let βK : Fin m → F := fun p ↦ α ⟨(p : ℕ), by omega⟩
  let K₁ : Matrix (Fin m) (Fin m) F := Matrix.of fun p i ↦ wK p * βK p ^ ((i : ℕ) + 1)
  have hK₁ : K₁ *ᵥ f = 0 := by
    ext p
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    calc
      (∑ i : Fin m, K₁ p i * f i)
          = ∑ i : Fin m, wK p * (f i * βK p ^ ((i : ℕ) + 1)) :=
              Finset.sum_congr rfl fun _ _ ↦ by dsimp [K₁]; ring
      _ = wK p * ∑ i : Fin m, f i * βK p ^ ((i : ℕ) + 1) := by rw [← Finset.mul_sum]
      _ = v ⟨(p : ℕ), by omega⟩ ^ 2 * (∑ i : Fin m, f i * βK p ^ ((i : ℕ) + 1)) +
            -(∑ i : Fin m, f i * βK p ^ ((i : ℕ) + 1)) := by dsimp [wK]; ring
      _ = 0 := hsum p
  have hwK : ∀ p : Fin m, wK p ≠ 0 := fun p ↦
    (ne_zero_and_sq_sub_one_ne_zero_of_notMem (hv_nonunit ⟨(p : ℕ), by omega⟩ p.2)).2
  have hβK0 : ∀ p : Fin m, βK p ≠ 0 := fun p ↦ hα0 ⟨(p : ℕ), by omega⟩
  have hβK_inj : Function.Injective βK := fun p₁ p₂ h ↦ by
    have hval := congr_arg Fin.val (hα h); exact Fin.ext hval
  have hK₁_unit : IsUnit K₁ :=
    (Matrix.isUnit_iff_isUnit_det K₁).mpr
      (isUnit_iff_ne_zero.mpr (det_mul_pow_succ_ne_zero hwK hβK0 hβK_inj))
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hK₁_unit) (hK₁.trans (Matrix.mulVec_zero K₁).symm)

private lemma vecMul_fromRows_eq_zero_imp_first {F : Type*} [Field F] [Fintype F]
    {n ℓ k : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α v : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    (η : Fin (ℓ + 1) → F) (hk : 2 ≤ k) (h2kℓ : 2 * k + ℓ ≤ n)
    (hv_nonunit : ∀ s : Fin n, (s : ℕ) < k - 1 → v s ∉ ({-1, 0, 1} : Set F))
    (hv_unit : ∀ s : Fin n, k - 1 ≤ (s : ℕ) → v s ∈ ({-1, 1} : Set F))
    (hc₀ : 1 + (∑ t : Fin (ℓ + 1),
      η t * (if (k - 1 + (t : ℕ)) + (ℓ + 1) < n - k then 0
        else starLPTGRSPhi α η (n - k - (k - 1 + (t : ℕ))))) ≠ 0)
    {a : Fin k → F} {b : Fin (n - k) → F}
    (hab : a ᵥ* starLPTGRSGenMatrix α v η k + b ᵥ* starLPTGRSParityMatrix α v η k = 0) :
    a = 0 ∧ b = 0 := by
  have hα : Function.Injective α := injective_of_X_pow_sub_C_eq_prod hn hpoly
  have hα0 : ∀ s, α s ≠ 0 := ne_zero_of_X_pow_sub_C_eq_prod hn hpoly
  have hv : ∀ s : Fin n, v s ≠ 0 := ne_zero_of_first_split hv_nonunit hv_unit
  let i₀ : Fin k := ⟨0, by omega⟩
  let succK (i : Fin (k - 1)) : Fin k := ⟨(i : ℕ) + 1, by omega⟩
  let δ : Fin (n - k) → F := fun j ↦
    if (j : ℕ) + (ℓ + 1) < n - k then 0 else starLPTGRSPhi α η (n - k - (j : ℕ))
  let B₂ (s : Fin n) (j : Fin (n - k)) : F := α s ^ ((j : ℕ) + 1) - δ j
  let b' : Fin (n - k) → F := fun j ↦ b j / ((n : F) * (lam : F))
  let jTwist (t : Fin (ℓ + 1)) : Fin (n - k) := ⟨k - 1 + (t : ℕ), by omega⟩
  let c₀ : F := 1 + ∑ t : Fin (ℓ + 1), η t * δ (jTwist t)
  let aLow : Fin (n - k) → F := fun j ↦
    if h : 0 ≤ (j : ℕ) ∧ (j : ℕ) < 0 + (k - 1) then a ⟨(j : ℕ) - 0 + 1, by omega⟩ else 0
  let aTwist : Fin (n - k) → F := fun j ↦
    if h : k - 1 ≤ (j : ℕ) ∧ (j : ℕ) < (k - 1) + (ℓ + 1) then
      a i₀ * η ⟨(j : ℕ) - (k - 1), by omega⟩ else 0
  have hLow : ∀ s : Fin n,
      (∑ i : Fin (k - 1), a (succK i) * α s ^ ((i : ℕ) + 1)) =
        ∑ j : Fin (n - k), aLow j * B₂ s j := fun s ↦ by
    have hcongr :
        (∑ i : Fin (k - 1), a (succK i) * α s ^ ((i : ℕ) + 1)) =
          ∑ i : Fin (k - 1), a (succK i) * B₂ s ⟨0 + (i : ℕ), by omega⟩ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := i.2
      have hδ0 : δ ⟨0 + (i : ℕ), by omega⟩ = 0 := by
        dsimp only [δ]; split_ifs with hlt <;> [rfl; omega]
      change a (succK i) * α s ^ ((i : ℕ) + 1) =
        a (succK i) * (α s ^ ((0 + (i : ℕ)) + 1) - δ ⟨0 + (i : ℕ), by omega⟩)
      rw [hδ0, sub_zero, zero_add]
    rw [hcongr]
    exact sum_dite_range_fin (d := 0) (m := k - 1) (by omega) (fun i ↦ a (succK i)) (B₂ s)
  have hTwist : ∀ s : Fin n,
      a i₀ * (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ))) =
        a i₀ * c₀ + ∑ j : Fin (n - k), aTwist j * B₂ s j := fun s ↦ by
    have hpow : ∀ t : Fin (ℓ + 1),
        η t * α s ^ (k + (t : ℕ)) = η t * δ (jTwist t) + η t * B₂ s (jTwist t) := fun t ↦ by
      have hkt : (jTwist t : ℕ) + 1 = k + (t : ℕ) := by dsimp [jTwist]; omega
      dsimp [B₂]; rw [hkt]; ring
    rw [Finset.sum_congr rfl fun t _ ↦ hpow t, Finset.sum_add_distrib, ← add_assoc, mul_add,
      Finset.mul_sum]
    dsimp only [c₀]; congr 1
    have hmul :
        (∑ t : Fin (ℓ + 1), a i₀ * (η t * B₂ s (jTwist t))) =
          ∑ t : Fin (ℓ + 1), (a i₀ * η t) * B₂ s ⟨(k - 1) + (t : ℕ), by omega⟩ :=
      Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    rw [hmul]
    exact sum_dite_range_fin (d := k - 1) (m := ℓ + 1) (by omega) (fun t ↦ a i₀ * η t) (B₂ s)
  have hpoint : ∀ s : Fin n,
      v s * (a ᵥ* starLPTGRSGenMatrix α v η k) s +
        v s * (b ᵥ* starLPTGRSParityMatrix α v η k) s = 0 := fun s ↦ by
    have hs := congr_fun hab s
    rw [Pi.add_apply, Pi.zero_apply] at hs
    rw [← mul_add, hs, mul_zero]
  let βL : Fin ((n - k) + 1) → F := fun p ↦ α ⟨k - 1 + (p : ℕ), by omega⟩
  let δL : Fin ((n - k) + 1) → F := Fin.cases 0 δ
  let L : Matrix (Fin ((n - k) + 1)) (Fin ((n - k) + 1)) F :=
    Matrix.of fun p q ↦ if (q : ℕ) = 0 then c₀ else βL p ^ (q : ℕ) - δL q
  let uL : Fin ((n - k) + 1) → F := Fin.cases (a i₀) (fun j ↦ b' j + aLow j + aTwist j)
  have hLuL : L *ᵥ uL = 0 := by
    ext p
    let s : Fin n := ⟨k - 1 + (p : ℕ), by omega⟩
    have hv_sq : v s ^ 2 = 1 :=
      (ne_zero_and_sq_eq_one_of_mem (hv_unit s (by dsimp [s]; omega))).2
    have hps := hpoint s
    rw [mul_vecMul_starLPTGRSGenMatrix_eq α v η hk a s,
      mul_vecMul_starLPTGRSParityMatrix_eq hn hpoly hv η b s] at hps
    change v s ^ 2 *
        (a i₀ * (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ))) +
          ∑ i : Fin (k - 1), a (succK i) * α s ^ ((i : ℕ) + 1)) +
        ∑ j : Fin (n - k), b' j * B₂ s j = 0 at hps
    rw [hv_sq, one_mul, hTwist s, hLow s] at hps
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.zero_apply]
    have hhead : L p 0 * uL 0 = a i₀ * c₀ := by simp [L, uL, mul_comm]
    have htail :
        (∑ j : Fin (n - k), L p j.succ * uL j.succ) =
          ∑ j : Fin (n - k), (b' j + aLow j + aTwist j) * B₂ s j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [L, uL, βL, δL, B₂, s, mul_comm]
    rw [hhead, htail]
    have hcomb :
        a i₀ * c₀ + (∑ j : Fin (n - k), aTwist j * B₂ s j) +
            (∑ j : Fin (n - k), aLow j * B₂ s j) + (∑ j : Fin (n - k), b' j * B₂ s j) =
          a i₀ * c₀ + ∑ j : Fin (n - k), (b' j + aLow j + aTwist j) * B₂ s j := by
      rw [add_assoc (a i₀ * c₀), add_assoc (a i₀ * c₀), ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    exact hcomb.symm.trans hps
  have hβL_inj : Function.Injective βL := fun p₁ p₂ h ↦ by
    have hval := congr_arg Fin.val (hα h); dsimp at hval; exact Fin.ext (by omega)
  have hL_unit : IsUnit L :=
    (Matrix.isUnit_iff_isUnit_det L).mpr
      (isUnit_iff_ne_zero.mpr (det_firstCol_const_pow_sub_ne_zero δL hc₀ hβL_inj))
  have huL0 : uL = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hL_unit) (hLuL.trans (Matrix.mulVec_zero L).symm)
  have ha0 : a i₀ = 0 := by simpa [uL] using congr_fun huL0 0
  have hb' : ∀ j : Fin (n - k), b' j = -aLow j := fun j ↦ by
    have hj := congr_fun huL0 j.succ
    have htw0 : aTwist j = 0 := by simp [aTwist, ha0]
    simp only [uL, Fin.cases_succ, htw0, add_zero, Pi.zero_apply] at hj
    exact eq_neg_of_add_eq_zero_left hj
  have haTail0 : (fun i : Fin (k - 1) ↦ a (succK i)) = 0 := by
    refine eq_zero_of_sq_sub_one_mul_sum_eq_zero (by omega) hα hα0 hv_nonunit fun p ↦ ?_
    let s : Fin n := ⟨(p : ℕ), by omega⟩
    have hps := hpoint s
    rw [mul_vecMul_starLPTGRSGenMatrix_eq α v η hk a s,
      mul_vecMul_starLPTGRSParityMatrix_eq hn hpoly hv η b s] at hps
    change v s ^ 2 *
        (a i₀ * (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ))) +
          ∑ i : Fin (k - 1), a (succK i) * α s ^ ((i : ℕ) + 1)) +
        ∑ j : Fin (n - k), b' j * B₂ s j = 0 at hps
    have hb'_sum :
        (∑ j : Fin (n - k), b' j * B₂ s j) =
          -(∑ i : Fin (k - 1), a (succK i) * α s ^ ((i : ℕ) + 1)) := by
      rw [Finset.sum_congr rfl fun j _ ↦ show b' j * B₂ s j = -(aLow j * B₂ s j) by
        rw [hb' j, neg_mul], Finset.sum_neg_distrib, ← hLow s]
    rwa [ha0, zero_mul, zero_add, hb'_sum] at hps
  have ha_eq : a = 0 := by
    ext idx
    by_cases h0 : (idx : ℕ) = 0
    · have hidx : idx = i₀ := Fin.ext h0; rw [hidx, ha0, Pi.zero_apply]
    · let i : Fin (k - 1) := ⟨(idx : ℕ) - 1, by omega⟩
      have hidx : idx = succK i := Fin.ext (by dsimp [succK, i]; omega)
      rw [hidx]; exact congr_fun haTail0 i
  refine ⟨ha_eq, ?_⟩
  have hn_lam : (n : F) * (lam : F) ≠ 0 :=
    mul_ne_zero (natCast_ne_zero_of_dvd_card_sub_one hn) lam.ne_zero
  ext j
  exact (div_eq_zero_iff.mp (by rw [hb' j]; simp [aLow, ha_eq] : b' j = 0)).resolve_right hn_lam

private lemma isLCD_starLPTGRSCode_first_core {F : Type*} [Field F] [Fintype F]
    {n ℓ k : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α v : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    (η : Fin (ℓ + 1) → F) (hk : 2 ≤ k) (h2kℓ : 2 * k + ℓ ≤ n)
    (hv_nonunit : ∀ s : Fin n, (s : ℕ) < k - 1 → v s ∉ ({-1, 0, 1} : Set F))
    (hv_unit : ∀ s : Fin n, k - 1 ≤ (s : ℕ) → v s ∈ ({-1, 1} : Set F))
    (hc₀ : 1 + (∑ t : Fin (ℓ + 1),
      η t * (if (k - 1 + (t : ℕ)) + (ℓ + 1) < n - k then 0
        else starLPTGRSPhi α η (n - k - (k - 1 + (t : ℕ))))) ≠ 0) :
    (starLPTGRSCode α v η k).IsLCD := by
  have hα := injective_of_X_pow_sub_C_eq_prod hn hpoly
  have hv := ne_zero_of_first_split hv_nonunit hv_unit
  have hG := isGeneratorMatrix_starLPTGRSGenMatrix α v η k
  have hH := isParityCheckMatrix_starLPTGRSParityMatrix (k := k) hα hv η (by omega) (by omega)
  rw [LinearCode.isLCD_iff_rank_fromRows_eq hG hH, Fintype.card_fin]
  have hli : LinearIndependent F
      (Matrix.fromRows (starLPTGRSGenMatrix α v η k) (starLPTGRSParityMatrix α v η k)).row := by
    rw [← Matrix.vecMul_injective_iff, ← Matrix.coe_vecMulLinear, injective_iff_map_eq_zero]
    intro w hw
    rw [Matrix.vecMulLinear_apply, Matrix.vecMul_fromRows] at hw
    obtain ⟨ha, hb⟩ :=
      vecMul_fromRows_eq_zero_imp_first hn hpoly η hk h2kℓ hv_nonunit hv_unit hc₀ hw
    ext (_ | _) <;> [exact congr_fun ha _; exact congr_fun hb _]
  rw [Matrix.rank_eq_finrank_span_row, ← Set.finrank,
    ← linearIndependent_iff_card_eq_finrank_span.mp hli, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  omega

end CoreFirstBlock

/-! ### 2. The Four Main LCD Classes -/

section MainLCDClasses

/-- First LCD class of $(*)$-$(\mathcal{L},\mathcal{P})$-twisted GRS codes: over a finite field `F`
with `n ∣ Fintype.card F - 1`, if `X ^ n - C (lam : F)` splits over `α`, `2 ≤ k`,
`2 * k + 2 * ℓ + 1 ≤ n`, the first `k - 1` multipliers satisfy `v s ∉ {-1, 0, 1}`, and the
remaining `n - k + 1` multipliers satisfy `v s ∈ {-1, 1}`, then `starLPTGRSCode α v η k` is LCD. -/
theorem isLCD_starLPTGRSCode_le_first {F : Type*} [Field F] [Fintype F]
    {n ℓ k : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α v : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    (η : Fin (ℓ + 1) → F) (hk : 2 ≤ k) (hkℓ : 2 * k + 2 * ℓ + 1 ≤ n)
    (hv_nonunit : ∀ s : Fin n, (s : ℕ) < k - 1 → v s ∉ ({-1, 0, 1} : Set F))
    (hv_unit : ∀ s : Fin n, k - 1 ≤ (s : ℕ) → v s ∈ ({-1, 1} : Set F)) :
    (starLPTGRSCode α v η k).IsLCD := by
  refine isLCD_starLPTGRSCode_first_core hn hpoly η hk (by omega) hv_nonunit hv_unit ?_
  have hzero :
      (∑ t : Fin (ℓ + 1), η t * (if (k - 1 + (t : ℕ)) + (ℓ + 1) < n - k then 0
        else starLPTGRSPhi α η (n - k - (k - 1 + (t : ℕ))))) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      have ht := t.2
      split_ifs with hlt <;> [exact mul_zero _; omega]
  rw [hzero, add_zero]; exact one_ne_zero

/-- Second LCD class of $(*)$-$(\mathcal{L},\mathcal{P})$-twisted GRS codes: over a finite field `F`
with `n ∣ Fintype.card F - 1`, if `X ^ n - C (lam : F)` splits over `α`, `2 ≤ k`, `r ≤ ℓ`,
`n = 2 * k + ℓ + r`, the first `k - 1` multipliers satisfy `v s ∉ {-1, 0, 1}`, the remaining
`n - k + 1` multipliers satisfy `v s ∈ {-1, 1}`, and
`1 + ∑_{t ≥ r} η t * starLPTGRSPhi α η (ℓ + 1 + r - t) ≠ 0`, then `starLPTGRSCode α v η k` is
LCD. -/
theorem isLCD_starLPTGRSCode_eq_first {F : Type*} [Field F] [Fintype F]
    {n ℓ k r : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α v : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    (η : Fin (ℓ + 1) → F) (hk : 2 ≤ k) (hr : r ≤ ℓ) (hn_eq : n = 2 * k + ℓ + r)
    (hv_nonunit : ∀ s : Fin n, (s : ℕ) < k - 1 → v s ∉ ({-1, 0, 1} : Set F))
    (hv_unit : ∀ s : Fin n, k - 1 ≤ (s : ℕ) → v s ∈ ({-1, 1} : Set F))
    (hphi :
      1 + (∑ t ∈ Finset.univ.filter (fun t : Fin (ℓ + 1) ↦ r ≤ (t : ℕ)),
        η t * starLPTGRSPhi α η (ℓ + 1 + r - (t : ℕ))) ≠ 0) :
    (starLPTGRSCode α v η k).IsLCD := by
  refine isLCD_starLPTGRSCode_first_core hn hpoly η hk (by omega) hv_nonunit hv_unit ?_
  have hsum :
      (∑ t : Fin (ℓ + 1), η t * (if (k - 1 + (t : ℕ)) + (ℓ + 1) < n - k then 0
        else starLPTGRSPhi α η (n - k - (k - 1 + (t : ℕ))))) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (ℓ + 1) ↦ r ≤ (t : ℕ)),
        η t * starLPTGRSPhi α η (ℓ + 1 + r - (t : ℕ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht := t.2
    split_ifs with hlt hrt hrt
    · omega
    · exact mul_zero _
    · rw [show n - k - (k - 1 + (t : ℕ)) = ℓ + 1 + r - (t : ℕ) by omega]
    · omega
  rwa [hsum]

/-- Third LCD class of $(*)$-$(\mathcal{L},\mathcal{P})$-twisted GRS codes: over a finite field `F`
with `n ∣ Fintype.card F - 1`, if `X ^ n - C (lam : F)` splits over `α`, `2 ≤ k`,
`2 * k + 2 * ℓ + 1 ≤ n`, the first `n - k + 1` multipliers satisfy `v s ∈ {-1, 1}`, and the last
`k - 1` multipliers satisfy `v s ∉ {-1, 0, 1}`, then `starLPTGRSCode α v η k` is LCD. -/
theorem isLCD_starLPTGRSCode_le_last {F : Type*} [Field F] [Fintype F]
    {n ℓ k : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α v : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    (η : Fin (ℓ + 1) → F) (hk : 2 ≤ k) (hkℓ : 2 * k + 2 * ℓ + 1 ≤ n)
    (hv_unit : ∀ s : Fin n, (s : ℕ) < n - k + 1 → v s ∈ ({-1, 1} : Set F))
    (hv_nonunit : ∀ s : Fin n, n - k + 1 ≤ (s : ℕ) → v s ∉ ({-1, 0, 1} : Set F)) :
    (starLPTGRSCode α v η k).IsLCD := by
  rw [← isLCD_starLPTGRSCode_comp_equiv α v η k Fin.revPerm]
  have hpoly' : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C ((α ∘ Fin.revPerm) i)) :=
    hpoly.trans (prod_X_sub_C_comp_equiv Fin.revPerm α).symm
  refine isLCD_starLPTGRSCode_le_first hn hpoly' η hk hkℓ
    (fun s hs ↦ hv_nonunit (Fin.revPerm s) (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega))
    (fun s hs ↦ hv_unit (Fin.revPerm s) (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega))

/-- Fourth LCD class of $(*)$-$(\mathcal{L},\mathcal{P})$-twisted GRS codes: over a finite field `F`
with `n ∣ Fintype.card F - 1`, if `X ^ n - C (lam : F)` splits over `α`, `2 ≤ k`, `r ≤ ℓ`,
`n = 2 * k + ℓ + r`, the first `n - k + 1` multipliers satisfy `v s ∈ {-1, 1}`, the last `k - 1`
multipliers satisfy `v s ∉ {-1, 0, 1}`, and
`1 + ∑_{t ≥ r} η t * starLPTGRSPhi α η (ℓ + 1 + r - t) ≠ 0`, then `starLPTGRSCode α v η k` is
LCD. -/
theorem isLCD_starLPTGRSCode_eq_last {F : Type*} [Field F] [Fintype F]
    {n ℓ k r : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α v : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    (η : Fin (ℓ + 1) → F) (hk : 2 ≤ k) (hr : r ≤ ℓ) (hn_eq : n = 2 * k + ℓ + r)
    (hv_unit : ∀ s : Fin n, (s : ℕ) < n - k + 1 → v s ∈ ({-1, 1} : Set F))
    (hv_nonunit : ∀ s : Fin n, n - k + 1 ≤ (s : ℕ) → v s ∉ ({-1, 0, 1} : Set F))
    (hphi :
      1 + (∑ t ∈ Finset.univ.filter (fun t : Fin (ℓ + 1) ↦ r ≤ (t : ℕ)),
        η t * starLPTGRSPhi α η (ℓ + 1 + r - (t : ℕ))) ≠ 0) :
    (starLPTGRSCode α v η k).IsLCD := by
  rw [← isLCD_starLPTGRSCode_comp_equiv α v η k Fin.revPerm]
  have hpoly' : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C ((α ∘ Fin.revPerm) i)) :=
    hpoly.trans (prod_X_sub_C_comp_equiv Fin.revPerm α).symm
  refine isLCD_starLPTGRSCode_eq_first hn hpoly' η hk hr hn_eq
    (fun s hs ↦ hv_nonunit (Fin.revPerm s) (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega))
    (fun s hs ↦ hv_unit (Fin.revPerm s) (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega))
    (by simpa only [starLPTGRSPhi_comp_equiv] using hphi)

end MainLCDClasses

/-! ### 3. Root-Independent Quadratic Twist-Sum and Binomial-Splitting Corollaries -/

section Corollaries

/-- Closed-form `η`-sum version of `isLCD_starLPTGRSCode_eq_first`, replacing `starLPTGRSPhi` by
the root-independent bilinear sum `(lam : F) * ∑ j : Fin (ℓ - r + 1), η (r + j) * η (ℓ - j)`. -/
theorem isLCD_starLPTGRSCode_eq_first_of_eta_sum_ne_zero {F : Type*} [Field F] [Fintype F]
    {n ℓ k r : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α v : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    (η : Fin (ℓ + 1) → F) (hk : 2 ≤ k) (hr : r ≤ ℓ) (hn_eq : n = 2 * k + ℓ + r)
    (hv_nonunit : ∀ s : Fin n, (s : ℕ) < k - 1 → v s ∉ ({-1, 0, 1} : Set F))
    (hv_unit : ∀ s : Fin n, k - 1 ≤ (s : ℕ) → v s ∈ ({-1, 1} : Set F))
    (hη : 1 + (lam : F) *
      (∑ j : Fin (ℓ - r + 1), η ⟨r + (j : ℕ), by omega⟩ * η ⟨ℓ - (j : ℕ), by omega⟩) ≠ 0) :
    (starLPTGRSCode α v η k).IsLCD := by
  refine isLCD_starLPTGRSCode_eq_first hn hpoly η hk hr hn_eq hv_nonunit hv_unit ?_
  rwa [sum_eta_mul_starLPTGRSPhi_of_X_pow_sub_C_eq_prod hn hpoly η (by omega) hr]

/-- Closed-form `η`-sum version of `isLCD_starLPTGRSCode_eq_last`, replacing `starLPTGRSPhi` by
the root-independent bilinear sum `(lam : F) * ∑ j : Fin (ℓ - r + 1), η (r + j) * η (ℓ - j)`. -/
theorem isLCD_starLPTGRSCode_eq_last_of_eta_sum_ne_zero {F : Type*} [Field F] [Fintype F]
    {n ℓ k r : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α v : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    (η : Fin (ℓ + 1) → F) (hk : 2 ≤ k) (hr : r ≤ ℓ) (hn_eq : n = 2 * k + ℓ + r)
    (hv_unit : ∀ s : Fin n, (s : ℕ) < n - k + 1 → v s ∈ ({-1, 1} : Set F))
    (hv_nonunit : ∀ s : Fin n, n - k + 1 ≤ (s : ℕ) → v s ∉ ({-1, 0, 1} : Set F))
    (hη : 1 + (lam : F) *
      (∑ j : Fin (ℓ - r + 1), η ⟨r + (j : ℕ), by omega⟩ * η ⟨ℓ - (j : ℕ), by omega⟩) ≠ 0) :
    (starLPTGRSCode α v η k).IsLCD := by
  refine isLCD_starLPTGRSCode_eq_last hn hpoly η hk hr hn_eq hv_unit hv_nonunit ?_
  rwa [sum_eta_mul_starLPTGRSPhi_of_X_pow_sub_C_eq_prod hn hpoly η (by omega) hr]

/-- Existential binomial-splitting construction for the first LCD class: when
`n ∣ Fintype.card F - 1` and `orderOf lam ∣ (Fintype.card F - 1) / n`, there exist `n` distinct
nonzero roots `α : Fin n → F` of `X ^ n - C (lam : F)` such that `starLPTGRSCode α v η k` has
dimension `k` and is LCD whenever `2 ≤ k`, `2 * k + 2 * ℓ + 1 ≤ n`, `v s ∉ {-1, 0, 1}` for
`s < k - 1`, and `v s ∈ {-1, 1}` for `s ≥ k - 1`. -/
theorem exists_isLCD_starLPTGRSCode_le_first {F : Type*} [Field F] [Fintype F]
    {n ℓ k : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ}
    (hlam : orderOf lam ∣ (Fintype.card F - 1) / n) {v : Fin n → F}
    (η : Fin (ℓ + 1) → F) (hk : 2 ≤ k) (hkℓ : 2 * k + 2 * ℓ + 1 ≤ n)
    (hv_nonunit : ∀ s : Fin n, (s : ℕ) < k - 1 → v s ∉ ({-1, 0, 1} : Set F))
    (hv_unit : ∀ s : Fin n, k - 1 ≤ (s : ℕ) → v s ∈ ({-1, 1} : Set F)) :
    ∃ α : Fin n → F, (∀ i, α i ≠ 0) ∧ Function.Injective α ∧
      X ^ n - C (lam : F) = (∏ i : Fin n, (X - C (α i))) ∧
      Module.finrank F (starLPTGRSCode α v η k) = k ∧ (starLPTGRSCode α v η k).IsLCD := by
  obtain ⟨α, hα0, hα, hpoly⟩ := exists_splitting_X_pow_sub_C hn hlam
  exact ⟨α, hα0, hα, hpoly,
    finrank_starLPTGRSCode hα (ne_zero_of_first_split hv_nonunit hv_unit) η (by omega),
    isLCD_starLPTGRSCode_le_first hn hpoly η hk hkℓ hv_nonunit hv_unit⟩

/-- Existential binomial-splitting construction for the second LCD class: when
`n ∣ Fintype.card F - 1`, `orderOf lam ∣ (Fintype.card F - 1) / n`, `2 ≤ k`, `r ≤ ℓ`,
`n = 2 * k + ℓ + r`, and the root-independent twist condition
`1 + lam * ∑ j, η (r + j) * η (ℓ - j) ≠ 0` holds, there exist `n` distinct nonzero roots
`α : Fin n → F` of `X ^ n - C (lam : F)` such that `starLPTGRSCode α v η k` has dimension `k` and
is LCD. -/
theorem exists_isLCD_starLPTGRSCode_eq_first {F : Type*} [Field F] [Fintype F]
    {n ℓ k r : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ}
    (hlam : orderOf lam ∣ (Fintype.card F - 1) / n) {v : Fin n → F}
    (η : Fin (ℓ + 1) → F) (hk : 2 ≤ k) (hr : r ≤ ℓ) (hn_eq : n = 2 * k + ℓ + r)
    (hv_nonunit : ∀ s : Fin n, (s : ℕ) < k - 1 → v s ∉ ({-1, 0, 1} : Set F))
    (hv_unit : ∀ s : Fin n, k - 1 ≤ (s : ℕ) → v s ∈ ({-1, 1} : Set F))
    (hη : 1 + (lam : F) *
      (∑ j : Fin (ℓ - r + 1), η ⟨r + (j : ℕ), by omega⟩ * η ⟨ℓ - (j : ℕ), by omega⟩) ≠ 0) :
    ∃ α : Fin n → F, (∀ i, α i ≠ 0) ∧ Function.Injective α ∧
      X ^ n - C (lam : F) = (∏ i : Fin n, (X - C (α i))) ∧
      Module.finrank F (starLPTGRSCode α v η k) = k ∧ (starLPTGRSCode α v η k).IsLCD := by
  obtain ⟨α, hα0, hα, hpoly⟩ := exists_splitting_X_pow_sub_C hn hlam
  exact ⟨α, hα0, hα, hpoly,
    finrank_starLPTGRSCode hα (ne_zero_of_first_split hv_nonunit hv_unit) η (by omega),
    isLCD_starLPTGRSCode_eq_first_of_eta_sum_ne_zero hn hpoly η hk hr hn_eq hv_nonunit hv_unit hη⟩

/-- Existential binomial-splitting construction for the third LCD class: when
`n ∣ Fintype.card F - 1` and `orderOf lam ∣ (Fintype.card F - 1) / n`, there exist `n` distinct
nonzero roots `α : Fin n → F` of `X ^ n - C (lam : F)` such that `starLPTGRSCode α v η k` has
dimension `k` and is LCD whenever `2 ≤ k`, `2 * k + 2 * ℓ + 1 ≤ n`, `v s ∈ {-1, 1}` for
`s < n - k + 1`, and `v s ∉ {-1, 0, 1}` for `s ≥ n - k + 1`. -/
theorem exists_isLCD_starLPTGRSCode_le_last {F : Type*} [Field F] [Fintype F]
    {n ℓ k : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ}
    (hlam : orderOf lam ∣ (Fintype.card F - 1) / n) {v : Fin n → F}
    (η : Fin (ℓ + 1) → F) (hk : 2 ≤ k) (hkℓ : 2 * k + 2 * ℓ + 1 ≤ n)
    (hv_unit : ∀ s : Fin n, (s : ℕ) < n - k + 1 → v s ∈ ({-1, 1} : Set F))
    (hv_nonunit : ∀ s : Fin n, n - k + 1 ≤ (s : ℕ) → v s ∉ ({-1, 0, 1} : Set F)) :
    ∃ α : Fin n → F, (∀ i, α i ≠ 0) ∧ Function.Injective α ∧
      X ^ n - C (lam : F) = (∏ i : Fin n, (X - C (α i))) ∧
      Module.finrank F (starLPTGRSCode α v η k) = k ∧ (starLPTGRSCode α v η k).IsLCD := by
  obtain ⟨α, hα0, hα, hpoly⟩ := exists_splitting_X_pow_sub_C hn hlam
  exact ⟨α, hα0, hα, hpoly,
    finrank_starLPTGRSCode hα (ne_zero_of_last_split hv_unit hv_nonunit) η (by omega),
    isLCD_starLPTGRSCode_le_last hn hpoly η hk hkℓ hv_unit hv_nonunit⟩

/-- Existential binomial-splitting construction for the fourth LCD class: when
`n ∣ Fintype.card F - 1`, `orderOf lam ∣ (Fintype.card F - 1) / n`, `2 ≤ k`, `r ≤ ℓ`,
`n = 2 * k + ℓ + r`, and the root-independent twist condition
`1 + lam * ∑ j, η (r + j) * η (ℓ - j) ≠ 0` holds, there exist `n` distinct nonzero roots
`α : Fin n → F` of `X ^ n - C (lam : F)` such that `starLPTGRSCode α v η k` has dimension `k` and
is LCD. -/
theorem exists_isLCD_starLPTGRSCode_eq_last {F : Type*} [Field F] [Fintype F]
    {n ℓ k r : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ}
    (hlam : orderOf lam ∣ (Fintype.card F - 1) / n) {v : Fin n → F}
    (η : Fin (ℓ + 1) → F) (hk : 2 ≤ k) (hr : r ≤ ℓ) (hn_eq : n = 2 * k + ℓ + r)
    (hv_unit : ∀ s : Fin n, (s : ℕ) < n - k + 1 → v s ∈ ({-1, 1} : Set F))
    (hv_nonunit : ∀ s : Fin n, n - k + 1 ≤ (s : ℕ) → v s ∉ ({-1, 0, 1} : Set F))
    (hη : 1 + (lam : F) *
      (∑ j : Fin (ℓ - r + 1), η ⟨r + (j : ℕ), by omega⟩ * η ⟨ℓ - (j : ℕ), by omega⟩) ≠ 0) :
    ∃ α : Fin n → F, (∀ i, α i ≠ 0) ∧ Function.Injective α ∧
      X ^ n - C (lam : F) = (∏ i : Fin n, (X - C (α i))) ∧
      Module.finrank F (starLPTGRSCode α v η k) = k ∧ (starLPTGRSCode α v η k).IsLCD := by
  obtain ⟨α, hα0, hα, hpoly⟩ := exists_splitting_X_pow_sub_C hn hlam
  exact ⟨α, hα0, hα, hpoly,
    finrank_starLPTGRSCode hα (ne_zero_of_last_split hv_unit hv_nonunit) η (by omega),
    isLCD_starLPTGRSCode_eq_last_of_eta_sum_ne_zero hn hpoly η hk hr hn_eq hv_unit hv_nonunit hη⟩

end Corollaries

end Papers.arxiv_2509_14878
