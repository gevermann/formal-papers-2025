module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Starčić, "Isotropy groups of the
   action of orthogonal similarity on skew-symmetric and on complex orthogonal matrices",
   arXiv:2512.14871 (v1, 2025-12-16), https://arxiv.org/abs/2512.14871. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14871.UnipotentStep

/-!
# Constructive Unipotent Factorization of Alternating-Form Toeplitz Solutions (Lemma 3.3)

Constructive left-elimination factorization from Lemma 3.3 of Section 3 of
`arXiv:2512.14871v1` under standard Lean axioms:

- `altFormUnipotentSubgroup_factorization_general`: every `V ∈ 𝕍` (general alternating form `ℬ`)
  factors constructively as `V = U₀ * l.prod` via row-by-row left elimination on `V⁻¹`, with
  `U₀ ∈ 𝕍` block-diagonal upper unitriangular Toeplitz and each `U ∈ l` lying in `𝕍`, equal to
  `1` outside `{p, t}`, and carrying single-cell `(t, p)` entry `N_{α_t}^k(F)`.
- `altFormUnipotentSubgroup_factorization_const`: specialization to constant alternating form
  `constAltFormCoeffs α μ B₀`, showing `U₀ = toeplitzUnipotentAsZ α μ B₀ Z` (`(2.8)`) and every
  factor in `l` equals `toeplitzUnipotentH α μ B₀ p t hpt k F` (`(2.9)`).
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_14871

open Matrix

variable {N : ℕ} {α μ : Fin N → ℕ}

/-! ### 1. General and constant-diagonal unipotent factorization (Lemma 3.3) -/

private lemma factorization_steps_aux {N : ℕ} (α μ : Fin N → ℕ)
    (hα : StrictAnti α) (B : AltFormFamily α μ) (hB : AltFormCoeffs α μ B)
    (V : altFormSubgroup α μ hα B) (hV : V ∈ altFormUnipotentSubgroup α μ hα B) :
    ∃ (W₀ : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
      (U₀ : altFormSubgroup α μ hα B) (l : List (altFormSubgroup α μ hα B)),
      U₀ ∈ altFormUnipotentSubgroup α μ hα B ∧
      (∀ r (h0 : 0 < α r), W₀ r ⟨0, h0⟩ = 1) ∧
      (U₀.1.1.val : Matrix _ _ ℂ) = blockDiagFin (fun r => upperToeplitz (W₀ r)) ∧
      (∀ U ∈ l, IsUnitriangularStep hB U) ∧ V = U₀ * l.prod := by
  have elim_cell : ∀ (t p : Fin N) (_hpt : p < t) (k : ℕ) (_hk : k ≤ α t)
      (W : altFormSubgroup α μ hα B), W ∈ altFormUnipotentSubgroup α μ hα B →
      (∀ r s : Fin N, r < t → s < r → extractBlock α μ W.1.1.val r s = 0) →
      (∀ s : Fin N, s < p → extractBlock α μ W.1.1.val t s = 0) →
      ∃ (W' : altFormSubgroup α μ hα B) (l : List (altFormSubgroup α μ hα B)),
        W' ∈ altFormUnipotentSubgroup α μ hα B ∧ (∀ U ∈ l, IsUnitriangularStep hB U) ∧
        (∀ r s : Fin N, r < t → s < r → extractBlock α μ W'.1.1.val r s = 0) ∧
        (∀ s : Fin N, s < p → extractBlock α μ W'.1.1.val t s = 0) ∧
        (∀ j < k, extractCoeff α μ W'.1.1.val t p j = 0) ∧ W' = l.prod * W := by
    intro t p hpt k; induction k with
    | zero =>
      intro _ W hW hrows hcols
      exact ⟨W, [], hW, fun _ h => absurd h (List.not_mem_nil), hrows, hcols,
        fun _ h => absurd h (Nat.not_lt_zero _), by rw [List.prod_nil, one_mul]⟩
    | succ k ih =>
      intro hk W hW hrows hcols
      obtain ⟨W1, l1, hW1, hl1, hr1, hc1, hj1, hprod1⟩ := ih (Nat.le_of_succ_le hk) W hW hrows hcols
      have hstep := left_mul_step_preserves_and_clears hα hB W1 hW1 p t hpt k hk hr1 hc1 hj1
      let F := -extractCoeff α μ W1.1.1.val t p k
      let H := mkUnitriangularStep hα hB p t k F
      refine ⟨H * W1, H :: l1, (altFormUnipotentSubgroup α μ hα B).mul_mem
        (mkUnitriangularStep_mem_unipotent hα hB p t k F) hW1, ?_,
        hstep.1, hstep.2.1, hstep.2.2, by rw [List.prod_cons, mul_assoc, ← hprod1]⟩
      intro U hU; rcases List.mem_cons.mp hU with rfl | hu
      · exact (isUnitriangularStep_iff hB H).mpr ⟨p, t, hpt, k, hk, F, rfl⟩
      · exact hl1 U hu
  have elim_col : ∀ (t : Fin N) (p_cnt : ℕ) (_hp_cnt : p_cnt ≤ (t : ℕ))
      (W : altFormSubgroup α μ hα B), W ∈ altFormUnipotentSubgroup α μ hα B →
      (∀ r s : Fin N, r < t → s < r → extractBlock α μ W.1.1.val r s = 0) →
      ∃ (W' : altFormSubgroup α μ hα B) (l : List (altFormSubgroup α μ hα B)),
        W' ∈ altFormUnipotentSubgroup α μ hα B ∧ (∀ U ∈ l, IsUnitriangularStep hB U) ∧
        (∀ r s : Fin N, r < t → s < r → extractBlock α μ W'.1.1.val r s = 0) ∧
        (∀ s : Fin N, (s : ℕ) < p_cnt → extractBlock α μ W'.1.1.val t s = 0) ∧
        W' = l.prod * W := by
    intro t p_cnt; induction p_cnt with
    | zero =>
      intro _ W hW hrows
      exact ⟨W, [], hW, fun _ h => absurd h (List.not_mem_nil), hrows,
        fun _ h => absurd h (Nat.not_lt_zero _), by rw [List.prod_nil, one_mul]⟩
    | succ p_cnt ih =>
      intro hpc W hW hrows
      obtain ⟨W1, l1, hW1, hl1, hr1, hc1, hprod1⟩ := ih (Nat.le_of_succ_le hpc) W hW hrows
      let p : Fin N := ⟨p_cnt, by omega⟩
      obtain ⟨W2, l2, hW2, hl2, hr2, hc2, htp, hprod2⟩ :=
        elim_cell t p hpc (α t) le_rfl W1 hW1 hr1 fun s hs => hc1 s hs
      have hW2T := (mem_toeplitzBlockGroup_iff α μ hα W2.1.1).mp W2.1.2
      refine ⟨W2, l2 ++ l1, hW2, fun U hU => by
          rcases List.mem_append.mp hU with h | h <;> [exact hl2 U h; exact hl1 U h],
        hr2, fun s hs => ?_, by rw [List.prod_append, mul_assoc, ← hprod1, ← hprod2]⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
      · exact hc2 s hlt
      · subst heq; refine extractBlock_eq_zero_of_extractCoeff_eq_zero hW2T fun j hj => ?_
        have := hα hpc; rw [min_eq_left this.le] at hj; exact htp j hj
  have elim_row : ∀ (t_cnt : ℕ) (_ht_cnt : t_cnt ≤ N)
      (W : altFormSubgroup α μ hα B), W ∈ altFormUnipotentSubgroup α μ hα B →
      ∃ (W' : altFormSubgroup α μ hα B) (l : List (altFormSubgroup α μ hα B)),
        W' ∈ altFormUnipotentSubgroup α μ hα B ∧ (∀ U ∈ l, IsUnitriangularStep hB U) ∧
        (∀ r s : Fin N, (r : ℕ) < t_cnt → s < r → extractBlock α μ W'.1.1.val r s = 0) ∧
        W' = l.prod * W := by
    intro t_cnt; induction t_cnt with
    | zero =>
      intro _ W hW
      exact ⟨W, [], hW, fun _ h => absurd h (List.not_mem_nil),
        fun _ _ h => absurd h (Nat.not_lt_zero _), by rw [List.prod_nil, one_mul]⟩
    | succ t_cnt ih =>
      intro htc W hW
      obtain ⟨W1, l1, hW1, hl1, hr1, hprod1⟩ := ih (Nat.le_of_succ_le htc) W hW
      let t : Fin N := ⟨t_cnt, htc⟩
      obtain ⟨W2, l2, hW2, hl2, hr2, hc2, hprod2⟩ :=
        elim_col t (t : ℕ) le_rfl W1 hW1 fun r s hrt hsr => hr1 r s hrt hsr
      refine ⟨W2, l2 ++ l1, hW2, fun U hU => by
          rcases List.mem_append.mp hU with h | h <;> [exact hl2 U h; exact hl1 U h],
        fun r s hr hsr => ?_, by rw [List.prod_append, mul_assoc, ← hprod1, ← hprod2]⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
      · exact hr2 r s hlt hsr
      · subst heq; exact hc2 s hsr
  obtain ⟨W_diag, l, hW_diag, hl, hlow_zero, hprod⟩ :=
    elim_row N le_rfl V⁻¹ ((altFormUnipotentSubgroup α μ hα B).inv_mem hV)
  obtain ⟨W_pos, hW_pos_one, hW_diag_eq⟩ :=
    blockDiag_isUnitriangular_of_vanishing_lower hα hB W_diag hW_diag fun r s hsr =>
      hlow_zero r s r.2 hsr
  have hdiag_unit : ∀ r : Fin N, IsUnit (upperToeplitz (W_pos r)) := fun r => by
    have hU := hW_pos_one r (((altFormCoeffs_def α μ B).mp hB).1 r)
    let M := upperToeplitz (W_pos r)
    have hM_tri : ∀ i l : Fin (α r * μ r), (M - 1) i l ≠ 0 →
        ((mulFinEquiv (α r) (μ r)).symm i).1 < ((mulFinEquiv (α r) (μ r)).symm l).1 := by
      intro i l hil
      obtain ⟨⟨ji, xi⟩, rfl⟩ := (mulFinEquiv (α r) (μ r)).surjective i
      obtain ⟨⟨jl, xl⟩, rfl⟩ := (mulFinEquiv (α r) (μ r)).surjective l
      simp only [Equiv.symm_apply_apply]; by_contra hle; apply hil
      rw [Matrix.sub_apply]
      change upperToeplitz (W_pos r) (mulFinEquiv (α r) (μ r) (ji, xi))
          (mulFinEquiv (α r) (μ r) (jl, xl)) -
        (1 : Matrix (Fin (α r * μ r)) (Fin (α r * μ r)) ℂ)
          (mulFinEquiv (α r) (μ r) (ji, xi)) (mulFinEquiv (α r) (μ r) (jl, xl)) = 0
      rw [upperToeplitz_block_apply, Matrix.one_apply]
      by_cases heq : (ji : ℕ) = jl
      · have hj_eq : ji = jl := Fin.ext heq; subst hj_eq
        simp only [le_refl, ↓reduceDIte, Nat.sub_self, hU,
          (mulFinEquiv (α r) (μ r)).injective.eq_iff, Prod.mk.injEq, true_and]
        by_cases hxy : xi = xl <;> simp [hxy, Matrix.one_apply]
      · have hne : mulFinEquiv (α r) (μ r) (ji, xi) ≠ mulFinEquiv (α r) (μ r) (jl, xl) := by
          intro h; apply heq
          exact congrArg (Fin.val ∘ Prod.fst) ((mulFinEquiv (α r) (μ r)).injective h)
        simp [show ¬ ((ji : ℕ) ≤ jl) by omega, hne]
    have hpow : ∀ (m : ℕ) (i l : Fin (α r * μ r)), ((M - 1) ^ m) i l ≠ 0 →
        (((mulFinEquiv (α r) (μ r)).symm i).1 : ℕ) + m ≤
          (((mulFinEquiv (α r) (μ r)).symm l).1 : ℕ) := fun m => by
      induction m with
      | zero =>
        intro i l hne; obtain rfl : i = l := by
          by_contra h; rw [pow_zero, Matrix.one_apply] at hne; simp [h] at hne
        omega
      | succ m ih =>
        intro i l hne; rw [pow_succ, Matrix.mul_apply] at hne
        obtain ⟨mid, _, hmid⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have := ih i mid (left_ne_zero_of_mul hmid)
        have := hM_tri mid l (right_ne_zero_of_mul hmid); omega
    have hnil : IsNilpotent (M - 1) := ⟨α r, by
      ext i l; rw [Matrix.zero_apply]; by_contra hne
      have hb := hpow (α r) i l hne
      have := (((mulFinEquiv (α r) (μ r)).symm l).1).2; omega⟩
    rw [show upperToeplitz (W_pos r) = 1 + (M - 1) from by change M = _; abel]
    exact hnil.isUnit_one_add
  let Dinv : ∀ r : Fin N, Matrix (Fin (α r * μ r)) (Fin (α r * μ r)) ℂ :=
    fun r => (hdiag_unit r).unit⁻¹.val
  have hW_inv_eq : W_diag⁻¹.1.1.val = blockDiagFin Dinv := by
    have hmul2 : W_diag⁻¹.1.1.val * W_diag.1.1.val = 1 := by
      change (W_diag⁻¹ * W_diag).1.1.val = 1; simp
    calc W_diag⁻¹.1.1.val = W_diag⁻¹.1.1.val * (W_diag.1.1.val * blockDiagFin Dinv) := by
          have hmul1' : W_diag.1.1.val * blockDiagFin Dinv = 1 := by
            rw [hW_diag_eq, blockDiagFin_mul, ← blockDiagFin_one]
            congr 1; funext r; exact (hdiag_unit r).unit.val_inv
          rw [hmul1', Matrix.mul_one]
      _ = (W_diag⁻¹.1.1.val * W_diag.1.1.val) * blockDiagFin Dinv := by rw [Matrix.mul_assoc]
      _ = blockDiagFin Dinv := by rw [hmul2, Matrix.one_mul]
  have hWinv_low : ∀ r s : Fin N, s < r → extractBlock α μ W_diag⁻¹.1.1.val r s = 0 :=
    fun r s hsr => by rw [hW_inv_eq, extractBlock_blockDiagFin_ne α μ Dinv hsr.ne']
  obtain ⟨W₀, hW₀_one, hW₀_eq⟩ :=
    blockDiag_isUnitriangular_of_vanishing_lower hα hB W_diag⁻¹
      ((altFormUnipotentSubgroup α μ hα B).inv_mem hW_diag) hWinv_low
  refine ⟨W₀, W_diag⁻¹, l, (altFormUnipotentSubgroup α μ hα B).inv_mem hW_diag,
    hW₀_one, hW₀_eq, hl, ?_⟩
  have h1 : l.prod * V⁻¹ = W_diag := hprod.symm
  calc V = (W_diag⁻¹ * W_diag) * V := by simp
    _ = W_diag⁻¹ * (l.prod * V⁻¹) * V := by rw [← h1]
    _ = W_diag⁻¹ * l.prod := by rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]

/-- Lemma 3.3: constructive factorization of every `V ∈ 𝕍` (general `ℬ`) as
`V = U₀ * l.prod`, where `U₀ ∈ 𝕍` is block-diagonal upper unitriangular Toeplitz and every factor
`U ∈ l` lies in `𝕍`, equals `1` outside `{p, t}`, and has `(t, p)` block `N_{α_t}^k(F)`. -/
theorem altFormUnipotentSubgroup_factorization_general {N : ℕ} (α μ : Fin N → ℕ)
    (hα : StrictAnti α) (B : AltFormFamily α μ) (hB : AltFormCoeffs α μ B)
    (V : altFormSubgroup α μ hα B) (hV : V ∈ altFormUnipotentSubgroup α μ hα B) :
    ∃ (W₀ : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
      (U₀ : altFormSubgroup α μ hα B)
      (l : List (altFormSubgroup α μ hα B)),
      U₀ ∈ altFormUnipotentSubgroup α μ hα B ∧
      (∀ r (h0 : 0 < α r), W₀ r ⟨0, h0⟩ = 1) ∧
      (U₀.1.1.val : Matrix _ _ ℂ) = blockDiagFin (fun r => upperToeplitz (W₀ r)) ∧
      (∀ U ∈ l, U ∈ altFormUnipotentSubgroup α μ hα B ∧
        ∃ (p t : Fin N) (_hpt : p < t) (k : ℕ) (_hk : k < α t)
          (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ),
          (∀ r s : Fin N, r ≠ s → ¬ (r ∈ ({p, t} : Set (Fin N)) ∧ s ∈ ({p, t} : Set (Fin N))) →
            extractBlock α μ U.1.1.val r s = 0) ∧
          (∀ r : Fin N, r ∉ ({p, t} : Set (Fin N)) → extractBlock α μ U.1.1.val r r = 1) ∧
          extractBlock α μ U.1.1.val t p =
            rectUpperToeplitz (α t) (α p) (μ t) (μ p) fun j => if (j : ℕ) = k then F else 0) ∧
      V = U₀ * l.prod := by
  obtain ⟨W₀, U₀, l, hU₀, hW₀_one, hU₀_eq, hl, hV_eq⟩ := factorization_steps_aux α μ hα B hB V hV
  refine ⟨W₀, U₀, l, hU₀, hW₀_one, hU₀_eq, fun U hU => ?_, hV_eq⟩
  obtain ⟨p, t, hpt, k, hk, F, rfl⟩ := (isUnitriangularStep_iff hB U).mp (hl U hU)
  exact ⟨mkUnitriangularStep_mem_unipotent hα hB p t k F, p, t, hpt, k, hk, F,
    mkUnitriangularStep_props hα hB p t hpt k F⟩

private lemma constAltForm_conj_pow_transpose {m αr step : ℕ} {B₀r K : Matrix (Fin m) (Fin m) ℂ}
    (hdet : IsUnit B₀r.det) (hB₀r : B₀rᵀ = ((-1 : ℂ) ^ (αr - 1)) • B₀r)
    (hKB : (K * B₀r)ᵀ = ((-1 : ℂ) ^ (αr - 1) * (-1 : ℂ) ^ step) • (K * B₀r)) (n : ℕ) :
    (B₀r⁻¹ * K ^ n * B₀r)ᵀ = ((-1 : ℂ) ^ (n * step)) • (K ^ n) := by
  have hinvT : (B₀r⁻¹)ᵀ = ((-1 : ℂ) ^ (αr - 1)) • B₀r⁻¹ := by
    have hBB : B₀r * B₀r⁻¹ = 1 := mul_nonsing_inv B₀r hdet
    have h1 : (((-1 : ℂ) ^ (αr - 1)) • (B₀r⁻¹)ᵀ) * B₀r = 1 := by
      have ht := congrArg Matrix.transpose hBB
      rwa [transpose_mul, transpose_one, hB₀r, mul_smul_comm, ← smul_mul_assoc] at ht
    have h2 : ((-1 : ℂ) ^ (αr - 1)) • (B₀r⁻¹)ᵀ = B₀r⁻¹ := by
      rw [← Matrix.mul_one (((-1 : ℂ) ^ (αr - 1)) • (B₀r⁻¹)ᵀ), ← hBB, ← Matrix.mul_assoc,
        h1, one_mul]
    have hsq : (-1 : ℂ) ^ (αr - 1) * (-1 : ℂ) ^ (αr - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (B₀r⁻¹)ᵀ = ((-1 : ℂ) ^ (αr - 1) * (-1 : ℂ) ^ (αr - 1)) • (B₀r⁻¹)ᵀ := by
          rw [hsq, one_smul]
      _ = ((-1 : ℂ) ^ (αr - 1)) • B₀r⁻¹ := by rw [mul_smul, h2]
  have hKnB : (K ^ n * B₀r)ᵀ =
      ((-1 : ℂ) ^ (αr - 1) * (-1 : ℂ) ^ (n * step)) • (K ^ n * B₀r) := by
    induction n with
    | zero => simp [hB₀r]
    | succ n ih =>
      have hsplit : K ^ (n + 1) * B₀r = ((K * B₀r) * B₀r⁻¹) * (K ^ n * B₀r) := by
        rw [pow_succ', Matrix.mul_assoc K B₀r B₀r⁻¹, mul_nonsing_inv _ hdet,
          Matrix.mul_one, Matrix.mul_assoc]
      rw [hsplit, transpose_mul, ih, transpose_mul, hinvT, hKB, ← hsplit]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [show K ^ n * B₀r * (B₀r⁻¹ * (K * B₀r)) = K ^ (n + 1) * B₀r by
        rw [← Matrix.mul_assoc (K ^ n * B₀r), Matrix.mul_assoc (K ^ n) B₀r,
          mul_nonsing_inv _ hdet, Matrix.mul_one, ← Matrix.mul_assoc, ← pow_succ]]
      congr 1; rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, Nat.succ_mul]
      exact neg_one_pow_eq_of_mod_eq (by omega)
  rw [Matrix.mul_assoc, transpose_mul, hKnB, hinvT, smul_mul_assoc, mul_smul_comm, smul_smul,
    Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
  congr 1; rw [← pow_add, ← pow_add]; exact neg_one_pow_eq_of_mod_eq (by omega)

private lemma toeplitzUnipotentHDiagBlock_Z_zero {αr mr step k : ℕ} (hstep : 0 < step)
    {B₀r K : Matrix (Fin mr) (Fin mr) ℂ} (hdet : IsUnit B₀r.det)
    (hB₀r : B₀rᵀ = ((-1 : ℂ) ^ (αr - 1)) • B₀r)
    (hKB : (K * B₀r)ᵀ = ((-1 : ℂ) ^ (αr - 1) * (-1 : ℂ) ^ step) • (K * B₀r))
    {j : ℕ} (hj1 : 1 ≤ j) :
    let Vj := if (j : ℕ) = 0 then (1 : Matrix (Fin mr) (Fin mr) ℂ)
      else if step ∣ j ∧ 0 < step then
        (catalanUnipotentCoeff (j / step - 1) * (-1 : ℂ) ^ (j / step * k)) •
          (B₀r⁻¹ * K ^ (j / step) * B₀r)
      else 0
    (1 / 2 : ℂ) • (B₀r * Vj - ((-1 : ℂ) ^ j) • Vjᵀ * B₀r) = 0 := by
  intro Vj; dsimp only [Vj]; simp only [show j ≠ 0 by omega, ↓reduceIte, hstep, and_true]
  by_cases hdvd : step ∣ j
  · simp only [hdvd, ↓reduceIte, Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul]
    rw [constAltForm_conj_pow_transpose hdet hB₀r hKB (j / step)]
    have hpow : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (j / step * step) = 1 := by
      rw [Nat.div_mul_cancel hdvd, ← pow_add, ← two_mul, pow_mul]; norm_num
    have hmat : B₀r * (B₀r⁻¹ * K ^ (j / step) * B₀r) = K ^ (j / step) * B₀r := by
      rw [← Matrix.mul_assoc B₀r (B₀r⁻¹ * _), ← Matrix.mul_assoc B₀r B₀r⁻¹,
        mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [hmat, smul_mul_assoc, smul_smul, smul_smul, ← sub_smul]
    have hcoeff : catalanUnipotentCoeff (j / step - 1) * (-1 : ℂ) ^ (j / step * k) -
        (-1 : ℂ) ^ j * (catalanUnipotentCoeff (j / step - 1) * (-1 : ℂ) ^ (j / step * k)) *
          (-1 : ℂ) ^ (j / step * step) = 0 := by
      linear_combination -catalanUnipotentCoeff (j / step - 1) * (-1 : ℂ) ^ (j / step * k) * hpow
    rw [hcoeff, zero_smul, smul_zero]
  · simp [hdvd]

/-- Lemma 3.3: constructive factorization of every `V ∈ 𝕍` for constant
alternating coefficients `constAltFormCoeffs α μ B₀` as `V = U₀ * l.prod` with
`U₀ = toeplitzUnipotentAsZ α μ B₀ Z` (`(2.8)`) and every factor in `l` of the exact form
`toeplitzUnipotentH α μ B₀ p t hpt k F` (`(2.9)`). -/
theorem altFormUnipotentSubgroup_factorization_const {N : ℕ} (α μ : Fin N → ℕ)
    (hα : StrictAnti α) (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
    (hα0 : ∀ r, 0 < α r) (hdet : ∀ r, IsUnit (B₀ r).det)
    (hB₀ : ∀ r, (B₀ r)ᵀ = ((-1 : ℂ) ^ (α r - 1)) • B₀ r)
    (V : altFormSubgroup α μ hα (constAltFormCoeffs α μ B₀))
    (hV : V ∈ altFormUnipotentSubgroup α μ hα (constAltFormCoeffs α μ B₀)) :
    ∃ (Z : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
      (U₀ : altFormSubgroup α μ hα (constAltFormCoeffs α μ B₀))
      (l : List (altFormSubgroup α μ hα (constAltFormCoeffs α μ B₀))),
      (∀ r (j : Fin (α r)), 1 ≤ (j : ℕ) → (Z r j)ᵀ = ((-1 : ℂ) ^ (α r + (j : ℕ))) • Z r j) ∧
      (U₀.1.1.val : Matrix _ _ ℂ) = toeplitzUnipotentAsZ α μ B₀ Z ∧
      (∀ U ∈ l, ∃ (p t : Fin N) (hpt : p < t) (k : ℕ) (_hk : k < α t)
          (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ),
          (U.1.1.val : Matrix _ _ ℂ) = toeplitzUnipotentH α μ B₀ p t hpt k F) ∧
      V = U₀ * l.prod := by
  let B := constAltFormCoeffs α μ B₀
  have hB : AltFormCoeffs α μ B := altFormCoeffs_constAltFormCoeffs hα0 hdet hB₀
  obtain ⟨W₀, U₀, l, _, hW₀_one, hU₀_eq, hl, hV_eq⟩ := factorization_steps_aux α μ hα B hB V hV
  have hAsZ := eq_toeplitzUnipotentAsZ_of_blockDiag_unitriangular hα0 hdet hB₀ hU₀_eq hW₀_one
    ((mem_altFormSubgroup_iff α μ hα B U₀.1).mp U₀.2)
  refine ⟨_, U₀, l, hAsZ.1, hAsZ.2, fun U hU => ?_, hV_eq⟩
  obtain ⟨p, t, hpt, k, hk, F, rfl⟩ := (isUnitriangularStep_iff hB U).mp (hl U hU)
  refine ⟨p, t, hpt, k, hk, F, ?_⟩
  let H := toeplitzUnipotentH α μ B₀ p t hpt k F
  have hH_T : IsBlockUpperToeplitz α μ H :=
    isBlockUpperToeplitz_toeplitzUnipotentH α μ B₀ p t hpt k F
  have hH_sol := toeplitzUnipotentH_solves_altForm hpt (hα hpt) hα0 hdet hB₀ k F
  obtain ⟨A₀H, AlowH, ZH, _, hZH0, hZH_T, hH_mat⟩ := (lemma_eqT_iff hα hB hB H).mp ⟨hH_T, hH_sol⟩
  have hH_diag0 : ∀ r (h0r : 0 < α r), toeplitzDiagZero α μ H r h0r = 1 := fun r h0r => by
    ext x y; dsimp only [H]; rw [toeplitzDiagZero_def, Matrix.of_apply]
    by_cases hrp : r = p
    · subst hrp; simp [toeplitzUnipotentH_def, toeplitzUnipotentHDiagBlock_def]
    · by_cases hrt : r = t
      · subst hrt; simp [toeplitzUnipotentH_def, toeplitzUnipotentHDiagBlock_def, hpt.ne']
      · rw [toeplitzUnipotentH_block_outside α μ B₀ p t hpt k F (Or.inl ⟨hrp, hrt⟩)]
        simp only [↓reduceDIte, Matrix.one_apply, (mulFinEquiv (α r) (μ r)).injective.eq_iff,
          Prod.mk.injEq, true_and]
  have hA₀H : A₀H = fun _ => 1 := funext fun r => by
    have hz := hH_diag0 r (hα0 r)
    rwa [hH_mat, solveAltFormMatrix_def, blockToeplitzSeq_def, toeplitzDiagZero_blockMatrixFin,
      solveAltFormBlocks_diag_zero hα _ _ _ _ _ r (hα0 r)] at hz
  have hAlowH : AlowH = stepLow α μ p t k F := by
    ext r s hsr ⟨j, hj⟩ x y
    have hcoeffH : extractCoeff α μ H r s j = AlowH r s hsr ⟨j, hj⟩ := by
      have hj_min : j < min (α r) (α s) := lt_min hj (lt_trans hj (hα hsr))
      rw [hH_mat, solveAltFormMatrix_def, blockToeplitzSeq_def,
        extractCoeff_blockMatrixFin α μ _ hj_min, solveAltFormBlocks_low hα _ _ _ _ _ hsr hj]
    rw [← hcoeffH]
    by_cases hr_t : r = t <;> by_cases hs_p : s = p
    · subst r; subst s
      have hHtp : extractBlock α μ H t p =
          rectUpperToeplitz (α t) (α p) (μ t) (μ p) fun i => if (i : ℕ) = k then F else 0 := by
        ext a b; rw [extractBlock_apply]; simp [H, toeplitzUnipotentH_def, hpt.ne']
      have hj_min : j < min (α t) (α p) := lt_min hj (lt_trans hj (hα hsr))
      rw [extractCoeff_of_lt α μ H hj_min, stepLow_def]
      simp only [Matrix.of_apply, hHtp, rectUpperToeplitz_block_apply_eq,
        ↓reduceDIte, finCongr_refl]
      have hle : (0 : ℕ) + (α p - α t) ≤ (α p - α t) + j := by omega
      simp only [hle, ↓reduceDIte]
      split_ifs <;> simp_all
    · subst r
      have h0 : extractBlock α μ H t s = 0 := by
        ext a b; rw [extractBlock_apply]; dsimp only [H]
        rw [toeplitzUnipotentH_block_outside α μ B₀ p t hpt k F (Or.inr ⟨hs_p, hsr.ne⟩)]
        simp [hsr.ne']
      rw [extractCoeff_eq_zero_of_extractBlock_eq_zero α μ H h0 j, stepLow_def]
      simp [hs_p]
    · subst s
      have h0 : extractBlock α μ H r p = 0 := by
        ext a b; rw [extractBlock_apply]; dsimp only [H]
        rw [toeplitzUnipotentH_block_outside α μ B₀ p t hpt k F (Or.inl ⟨hsr.ne', hr_t⟩)]
        simp [hsr.ne']
      rw [extractCoeff_eq_zero_of_extractBlock_eq_zero α μ H h0 j, stepLow_def]
      simp [hr_t]
    · have hout : (r ≠ p ∧ r ≠ t) ∨ (s ≠ p ∧ s ≠ t) :=
        if hrp : r = p then Or.inr ⟨hs_p, ((hrp ▸ hsr).trans hpt).ne⟩
        else Or.inl ⟨hrp, hr_t⟩
      have h0 : extractBlock α μ H r s = 0 := by
        ext a b; rw [extractBlock_apply]; dsimp only [H]
        rw [toeplitzUnipotentH_block_outside α μ B₀ p t hpt k F hout]
        simp [hsr.ne']
      rw [extractCoeff_eq_zero_of_extractBlock_eq_zero α μ H h0 j, stepLow_def]
      simp [hr_t]
  have hZH : ZH = fun _ _ => 0 := by
    ext r ⟨j, hj⟩ x y
    by_cases hjz : j = 0
    · subst hjz; simp [hZH0 r]
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hjz
      set Ablk := solveAltFormBlocks α B B A₀H AlowH ZH
      have hdiag_pos := solveAltFormBlocks_diag_pos hα B B A₀H AlowH ZH r hj1 hj
      have hA₀Hr : A₀H r = 1 := congrFun hA₀H r
      have hB0 : B r ⟨0, hα0 r⟩ = B₀ r := constAltFormCoeffs_zero α μ B₀ r (hα0 r)
      have hBj : B r ⟨j, hj⟩ = 0 := by simp [B, constAltFormCoeffs_def, hjz]
      rw [hA₀Hr, hB0, Matrix.one_mul, hBj, zero_sub] at hdiag_pos
      set R := -altEqD α B Ablk r r j
      have hU_eq : B₀ r * Ablk r r j = (1 / 2 : ℂ) • R + ZH r ⟨j, hj⟩ := by
        dsimp only [Ablk] at *
        rw [hdiag_pos, ← Matrix.mul_assoc (B₀ r) (B₀ r)⁻¹, mul_nonsing_inv _ (hdet r),
          Matrix.one_mul, add_comm]
      have hRT : Rᵀ = (-((-1 : ℂ) ^ (α r + j))) • R := by
        dsimp only [R]; rw [Matrix.transpose_neg, altEqD_diag_transpose hB Ablk r hj1, smul_neg,
          neg_smul, pow_succ, mul_neg, mul_one, neg_smul, neg_neg]
      have hε : (-1 : ℂ) ^ (α r + j) * (-1 : ℂ) ^ (α r + j) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hZH_eq := ((skew_symm_decomp_iff hε hRT).mpr ⟨hZH_T r ⟨j, hj⟩ hj1, hU_eq⟩).2
      have hdiag_term : B₀ r * Ablk r r j + ((-1 : ℂ) ^ (α r + j)) • (B₀ r * Ablk r r j)ᵀ =
          B₀ r * Ablk r r j - ((-1 : ℂ) ^ j) • ((Ablk r r j)ᵀ * B₀ r) := by
        have hdt := diag_conj_term (j := j) (A₀ := 1) (M := Ablk r r j) (hB₀ r) (hα0 r)
        simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hdt
        rw [hdt]; abel
      rw [hdiag_term] at hZH_eq
      have hA_coeff : Ablk r r j = extractCoeff α μ H r r j := by
        rw [hH_mat, solveAltFormMatrix_def, blockToeplitzSeq_def,
          extractCoeff_blockMatrixFin α μ _ (lt_min hj hj)]
      rw [hA_coeff] at hZH_eq
      let step := 2 * k + (α p - α t)
      have hstep : 0 < step := by have := hα hpt; omega
      have hz0 : ZH r ⟨j, hj⟩ = 0 := by
        by_cases hrp : r = p
        · subst r
          have hKpB : ((Fᵀ * B₀ t * F * (B₀ p)⁻¹) * B₀ p)ᵀ =
              ((-1 : ℂ) ^ (α p - 1) * (-1 : ℂ) ^ step) •
                ((Fᵀ * B₀ t * F * (B₀ p)⁻¹) * B₀ p) := by
            have hmul : Fᵀ * B₀ t * F * (B₀ p)⁻¹ * B₀ p = Fᵀ * B₀ t * F := by
              rw [Matrix.mul_assoc (Fᵀ * B₀ t * F), nonsing_inv_mul _ (hdet p), Matrix.mul_one]
            rw [hmul, transpose_mul, transpose_mul, transpose_transpose, hB₀ t,
              Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← pow_add]
            congr 1; exact neg_one_pow_eq_of_mod_eq
              (by have := hα0 p; have := hα0 t; have := hα hpt; dsimp only [step]; omega)
          have hHpp : extractCoeff α μ H p p j = if j = 0 then 1 else
              if step ∣ j ∧ 0 < step then
                (catalanUnipotentCoeff (j / step - 1) * (-1 : ℂ) ^ (j / step * k)) •
                  ((B₀ p)⁻¹ * (Fᵀ * B₀ t * F * (B₀ p)⁻¹) ^ (j / step) * B₀ p)
              else 0 := by
            have hHpp_blk : extractBlock α μ H p p =
                toeplitzUnipotentHDiagBlock (α p) (μ p) step k (B₀ p)
                  (Fᵀ * B₀ t * F * (B₀ p)⁻¹) := by
              ext a b; rw [extractBlock_apply]; simp [H, toeplitzUnipotentH_def, step]
            have hmin : j < min (α p) (α p) := lt_min hj hj
            rw [extractCoeff_of_lt α μ H hmin]
            ext u v; simp only [Matrix.of_apply, hHpp_blk, toeplitzUnipotentHDiagBlock_def,
              upperToeplitz_block_apply, Nat.sub_self, Nat.zero_add, Nat.zero_le, ↓reduceDIte,
              Nat.sub_zero]
          have hz := toeplitzUnipotentHDiagBlock_Z_zero (k := k) hstep (hdet p) (hB₀ p) hKpB hj1
          dsimp only at hz; simp only [Matrix.smul_mul] at hz; rwa [hHpp, hz] at hZH_eq
        · by_cases hrt : r = t
          · subst r
            have hinvTp : ((B₀ p)⁻¹)ᵀ = ((-1 : ℂ) ^ (α p - 1)) • (B₀ p)⁻¹ := by
              have hBB := mul_nonsing_inv (B₀ p) (hdet p)
              have h1 : (((-1 : ℂ) ^ (α p - 1)) • ((B₀ p)⁻¹)ᵀ) * B₀ p = 1 := by
                have ht := congrArg Matrix.transpose hBB
                rwa [transpose_mul, transpose_one, hB₀ p, mul_smul_comm, ← smul_mul_assoc] at ht
              have h2 : ((-1 : ℂ) ^ (α p - 1)) • ((B₀ p)⁻¹)ᵀ = (B₀ p)⁻¹ := by
                rw [← Matrix.mul_one (((-1 : ℂ) ^ (α p - 1)) • ((B₀ p)⁻¹)ᵀ), ← hBB,
                  ← Matrix.mul_assoc, h1, one_mul]
              have hsq : (-1 : ℂ) ^ (α p - 1) * (-1 : ℂ) ^ (α p - 1) = 1 := by
                rw [← pow_add, ← two_mul, pow_mul]; norm_num
              calc ((B₀ p)⁻¹)ᵀ = ((-1 : ℂ) ^ (α p - 1) * (-1 : ℂ) ^ (α p - 1)) • ((B₀ p)⁻¹)ᵀ := by
                    rw [hsq, one_smul]
                _ = ((-1 : ℂ) ^ (α p - 1)) • (B₀ p)⁻¹ := by rw [mul_smul, h2]
            have hKtB : ((B₀ t * F * (B₀ p)⁻¹ * Fᵀ) * B₀ t)ᵀ =
                ((-1 : ℂ) ^ (α t - 1) * (-1 : ℂ) ^ step) •
                  ((B₀ t * F * (B₀ p)⁻¹ * Fᵀ) * B₀ t) := by
              simp only [transpose_mul, transpose_transpose, hB₀ t, hinvTp, Matrix.smul_mul,
                Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
              congr 1; rw [← pow_add, ← pow_add, ← pow_add]
              exact neg_one_pow_eq_of_mod_eq
                (by have := hα0 p; have := hα0 t; have := hα hpt; dsimp only [step]; omega)
            have hHtt : extractCoeff α μ H t t j = if j = 0 then 1 else
                if step ∣ j ∧ 0 < step then
                  (catalanUnipotentCoeff (j / step - 1) * (-1 : ℂ) ^ (j / step * k)) •
                    ((B₀ t)⁻¹ * (B₀ t * F * (B₀ p)⁻¹ * Fᵀ) ^ (j / step) * B₀ t)
                else 0 := by
              have hHtt_blk : extractBlock α μ H t t =
                  toeplitzUnipotentHDiagBlock (α t) (μ t) step k (B₀ t)
                    (B₀ t * F * (B₀ p)⁻¹ * Fᵀ) := by
                ext a b; rw [extractBlock_apply]; simp [H, toeplitzUnipotentH_def, hpt.ne', step]
              have hmin : j < min (α t) (α t) := lt_min hj hj
              rw [extractCoeff_of_lt α μ H hmin]
              ext u v; simp only [Matrix.of_apply, hHtt_blk, toeplitzUnipotentHDiagBlock_def,
                upperToeplitz_block_apply, Nat.sub_self, Nat.zero_add, Nat.zero_le, ↓reduceDIte,
                Nat.sub_zero]
            have hz := toeplitzUnipotentHDiagBlock_Z_zero (k := k) hstep (hdet t) (hB₀ t) hKtB hj1
            dsimp only at hz; simp only [Matrix.smul_mul] at hz; rwa [hHtt, hz] at hZH_eq
          · have hHrr : extractCoeff α μ H r r j = 0 := by
              have hHrr_blk : extractBlock α μ H r r = 1 := by
                ext a b; rw [extractBlock_apply]; dsimp only [H]
                rw [toeplitzUnipotentH_block_outside α μ B₀ p t hpt k F (Or.inl ⟨hrp, hrt⟩)]
                simp
              have hmin : j < min (α r) (α r) := lt_min hj hj
              rw [extractCoeff_of_lt α μ H hmin]
              ext u v; simp only [Matrix.of_apply, hHrr_blk, Matrix.one_apply,
                (mulFinEquiv (α r) (μ r)).injective.eq_iff, Prod.mk.injEq, Fin.ext_iff]
              simp [Ne.symm hjz]
            rw [hHrr] at hZH_eq; simpa using hZH_eq
      simp [hz0]
  have hZH0' : (0 : AltFormFamily α μ) = fun _ _ => 0 := rfl
  rw [mkUnitriangularStep_val_eq, hZH0', ← hA₀H, ← hAlowH, ← hZH, ← hH_mat]

end Papers.arxiv_2512_14871
